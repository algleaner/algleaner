#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# ============================================================================
# Run AlgLeaner, the staged pipeline. Lean checks run on a local kimina-lean-server, which this
# script starts and, when the run ends, stops again.
#
# One-time setup:  python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
#                  scripts/setup_lean.sh && scripts/setup_kimina.sh
#
# The model is chosen with BACKEND:
#
#   headless (default)   The Claude Code CLI, called non-interactively (`claude -p`) once per
#                        model response, without tools. Needs MODEL.
#                          MODEL=claude-opus-5-5 ./run.sh
#                          MODEL=claude-opus-5-5 EFFORT=max PROBLEM=leadingones ./run.sh
#   headless-lib         Another agent CLI, driven through the `headless` tool. Selected by
#                        AGENT (pi, codex, gemini, opencode, cursor, antigravity, claude).
#                          AGENT=pi MODEL=<provider>/<model> ./run.sh
#   human                Every prompt is printed (and copied to the clipboard); you paste the
#                        answer back, ending with a line containing only END. Free.
#                          BACKEND=human ./run.sh          (same as ./run_human.sh)
#   anthropic, openai, vllm, huggingface, mlx
#                        The other backends of pipeline/run_pipeline.py. Pass their options
#                        after the script name, e.g.
#                          BACKEND=vllm ./run.sh --openai-base-url http://localhost:8000/v1
#
# The headless backends cost money: read "Cost" in README.md first. The script shows what
# will be billed and asks before it starts (YES=1 skips the question). MAX_COST_USD=<dollars>
# stops the run when the cost reported by the CLI reaches that amount.
#
# Other settings (all optional):
#   PROBLEM=<card>          problem card, by name (lean/problems/cards/<name>.lean) or path
#   PIPELINE=<file>         annotated pipeline file (default: lean/problems/pipeline_optimisation_v2.lean)
#   MAX_GENERATIONS=<n>     improvement loop: generation t+1 must prove a better bound than t
#   RESUME=checkpoints/<run-name>   resume from a checkpoint (RELOAD_PIPELINE=1 re-reads PIPELINE)
#   EFFORT, INFORMAL_EFFORT reasoning effort of the formal / prose stages (default: high)
#   CLAUDE_AUTH=inherit|subscription   see "Cost" in README.md (default: inherit)
#   KEEP_SERVER=1           leave the Lean server running after the run
# Extra arguments are passed to pipeline/run_pipeline.py (see its --help). Local settings
# can also be put in config.env (see config.env.example).
# ============================================================================
set -uo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${REPO_ROOT}"

# Local settings (ports, workers, ...): config.env, if present, is sourced first. Variables
# set on the command line still win, because every setting below uses ${VAR:-default} and
# config.env is written the same way (see config.env.example).
if [ -f "${REPO_ROOT}/config.env" ]; then
    set -a   # export everything config.env defines, so the Python driver sees it too
    # shellcheck disable=SC1091
    source "${REPO_ROOT}/config.env"
    set +a
fi

# ----------------------------------------------------------------------------
# Backend and model
# ----------------------------------------------------------------------------
AGENT="${AGENT:-}"
if [ -n "${AGENT}" ]; then
    BACKEND="${BACKEND:-headless-lib}"
else
    BACKEND="${BACKEND:-headless}"
fi
MODEL="${MODEL:-${CLAUDE_MODEL:-}}"
EFFORT="${EFFORT:-high}"
INFORMAL_EFFORT="${INFORMAL_EFFORT:-${EFFORT}}"
# inherit: the claude CLI authenticates as it would in your shell (ANTHROPIC_API_KEY if set,
# else its own login). subscription: remove the API key from its environment.
CLAUDE_AUTH="${CLAUDE_AUTH:-inherit}"
# Tool permission mode of headless-lib agents: read-only or yolo.
ALLOW="${ALLOW:-read-only}"
MAX_COST_USD="${MAX_COST_USD:-}"
MAX_GENERATIONS="${MAX_GENERATIONS:-}"

case "${BACKEND}" in
    headless|headless-lib)
        if [ -z "${MODEL}" ]; then
            echo "ERROR: set MODEL, e.g.  MODEL=claude-opus-5-5 ./run.sh" >&2
            echo "  Use a full model ID: an alias such as 'opus' can move to another model between runs." >&2
            echo "  (BACKEND=human ./run.sh runs the pipeline without a model: you paste the answers.)" >&2
            exit 1
        fi
        if [ "${BACKEND}" = "headless-lib" ] && [ -z "${AGENT}" ]; then
            AGENT=pi
        fi ;;
esac

# Python interpreter for the driver (needs requirements.txt + kimina_client):
# $PIPELINE_PYTHON, else <repo>/.venv if it exists, else python3.
if [ -z "${PIPELINE_PYTHON:-}" ]; then
    if [ -x "${REPO_ROOT}/.venv/bin/python" ]; then
        PIPELINE_PYTHON="${REPO_ROOT}/.venv/bin/python"
    else
        PIPELINE_PYTHON=python3
    fi
fi
if ! "${PIPELINE_PYTHON}" -c "import wandb, rich, kimina_client" 2>/dev/null; then
    echo "ERROR: ${PIPELINE_PYTHON} is missing driver packages. Install them with:" >&2
    echo "  ${PIPELINE_PYTHON} -m pip install -r requirements.txt && scripts/setup_kimina.sh" >&2
    exit 1
fi
case "${BACKEND}" in
    headless)
        if ! command -v "${CLAUDE_BIN:-claude}" >/dev/null 2>&1; then
            echo "ERROR: the Claude Code CLI ('${CLAUDE_BIN:-claude}') is not on PATH." >&2
            echo "  Install it (https://claude.com/claude-code) or set CLAUDE_BIN to its path." >&2
            exit 1
        fi ;;
    headless-lib)
        if ! "${PIPELINE_PYTHON}" -c "import headless_cli" 2>/dev/null; then
            echo "ERROR: BACKEND=headless-lib needs the headless tool and its Python package:" >&2
            echo "  npm install -g @roberttlange/headless   (Node 22+)" >&2
            echo "  ${PIPELINE_PYTHON} -m pip install headless-cli" >&2
            exit 1
        fi ;;
esac

# Hard wall-clock limit per Lean proof check (seconds).
LEAN_TIMEOUT="${LEAN_TIMEOUT:-900}"

# Annotated pipeline file and (optional) problem card. A bare card name resolves to
# <dir of PIPELINE>/cards/<name>.lean; a path also works. Empty = the pipeline as on disk.
PIPELINE="${PIPELINE:-${REPO_ROOT}/lean/problems/pipeline_optimisation_v2.lean}"
PROBLEM="${PROBLEM:-}"

# Checkpoint to resume from (optional). With RESUME, RELOAD_PIPELINE=1 re-reads ${PIPELINE}
# (and re-applies the problem card recorded in the checkpoint) instead of the embedded copy.
RESUME="${RESUME:-}"
RELOAD_PIPELINE="${RELOAD_PIPELINE:-}"

# ----------------------------------------------------------------------------
# What this run will be billed to. Shown before anything is started.
# ----------------------------------------------------------------------------
case "${BACKEND}" in
    headless|headless-lib|anthropic)
        echo "------------------------------------------------------------------------------"
        case "${BACKEND}" in
            headless)     echo " Backend : Claude Code CLI (claude -p), model ${MODEL}, effort ${EFFORT}" ;;
            headless-lib) echo " Backend : ${AGENT} through the headless tool (tools: ${ALLOW}), model ${MODEL}, effort ${EFFORT}" ;;
            anthropic)    echo " Backend : Anthropic API${MODEL:+, model ${MODEL}}" ;;
        esac
        echo " Problem : ${PROBLEM:-the default problem of the pipeline file}"
        echo " Pipeline: ${PIPELINE}${MAX_GENERATIONS:+ (${MAX_GENERATIONS} generations)}"
        [ -n "${RESUME}" ] && echo " Resume  : ${RESUME}"
        case "${BACKEND}" in
            headless)
                if [ "${CLAUDE_AUTH}" = "subscription" ]; then
                    echo " Billing : the Claude Code login of this machine (CLAUDE_AUTH=subscription removes"
                    echo "           ANTHROPIC_API_KEY from the CLI's environment). Check: claude auth status"
                elif [ -n "${ANTHROPIC_API_KEY:-}" ]; then
                    echo " Billing : ANTHROPIC_API_KEY is set, so every call is billed to that API account."
                elif [ -n "${ANTHROPIC_AUTH_TOKEN:-}" ]; then
                    echo " Billing : ANTHROPIC_AUTH_TOKEN is set, so every call is billed to that account."
                else
                    echo " Billing : no ANTHROPIC_API_KEY in the environment, so the CLI uses its own login."
                    echo "           Check: claude auth status"
                fi ;;
            headless-lib) echo " Billing : the account that the ${AGENT} CLI is configured with." ;;
            anthropic)    echo " Billing : the API account of ANTHROPIC_API_KEY." ;;
        esac
        echo " Cost    : one run makes tens to hundreds of model calls. The completed runs of the"
        echo "           paper generated 144k to 1.1M output tokens each; calls from a fresh context,"
        echo "           as made here, used more in our test. See \"Cost\" in README.md."
        if [ -n "${MAX_COST_USD}" ]; then
            echo " Budget  : the run stops when the cost reported by the CLI reaches \$${MAX_COST_USD}."
        elif [ "${BACKEND}" != "anthropic" ]; then
            echo " Budget  : none. Set MAX_COST_USD=<dollars> to stop the run at a reported cost."
        fi
        echo "------------------------------------------------------------------------------"
        if [ "${YES:-}" != "1" ]; then
            if [ ! -t 0 ]; then
                echo "ERROR: not asking for confirmation without a terminal. Set YES=1 to start the run." >&2
                exit 1
            fi
            read -r -p "Start the run? [y/N] " REPLY
            case "${REPLY}" in
                y|Y|yes|YES) ;;
                *) echo "Not started."; exit 0 ;;
            esac
        fi ;;
esac

# ----------------------------------------------------------------------------
# Lean project, REPL and kimina-lean-server
# ----------------------------------------------------------------------------
# Lean project and REPL used by kimina-lean-server and by the driver's list_decls calls.
export LEAN_PROJECT_DIR="${LEAN_PROJECT_DIR:-${REPO_ROOT}/lean}"
export LEAN_SERVER_PROJECT_DIR="${LEAN_PROJECT_DIR}"
export LEAN_SERVER_REPL_PATH="${LEAN_SERVER_REPL_PATH:-${LEAN_PROJECT_DIR}/.lake/packages/REPL/.lake/build/bin/repl}"

# Weights & Biases logging: offline unless you set WANDB_MODE=online (and WANDB_ENTITY).
export WANDB_MODE="${WANDB_MODE:-offline}"

# Concurrency. Each prewarmed REPL loads the full import header (several GB resident);
# kimina prewarms all of them in parallel within a fixed 60s budget, so keep this small
# on a laptop. PREWARM_COUNT=0 skips prewarming (the first check then compiles the header).
export MAX_LEAN_WORKERS="${MAX_LEAN_WORKERS:-2}"
PREWARM_COUNT="${PREWARM_COUNT:-${MAX_LEAN_WORKERS}}"
# Cap on concurrent `lake exe list_decls` processes (each re-parses the growing pipeline file).
export MAX_LIST_DECLS="${MAX_LIST_DECLS:-6}"

if [ ! -x "${LEAN_SERVER_REPL_PATH}" ]; then
    echo "ERROR: no REPL binary at ${LEAN_SERVER_REPL_PATH}. Run scripts/setup_lean.sh first." >&2
    exit 1
fi
if [ -f "${LEAN_PROJECT_DIR}/.library_version" ] && [ "$(cat "${LEAN_PROJECT_DIR}/.library_version")" != "current" ]; then
    echo "ERROR: the Lean library is switched to its '$(cat "${LEAN_PROJECT_DIR}/.library_version")' version (used to" >&2
    echo "  re-check some runs of the paper). Switch back first: scripts/select_library.sh current" >&2
    exit 1
fi
# Re-patch and rebuild the REPL if patch-repl.sh changed since the binary was built.
if [ "${LEAN_PROJECT_DIR}/patch-repl.sh" -nt "${LEAN_SERVER_REPL_PATH}" ]; then
    echo "[run] patch-repl.sh is newer than the REPL binary; re-patching and rebuilding..."
    (cd "${LEAN_PROJECT_DIR}" && bash patch-repl.sh && lake build repl) \
        || { echo "ERROR: failed to patch/rebuild the REPL" >&2; exit 1; }
fi

# Port of this repository's kimina-lean-server. Deliberately not kimina's default 8000, so a
# run from this repository never touches a server another checkout is using. The server
# listens on localhost only.
export LEAN_SERVER_PORT="${LEAN_SERVER_PORT:-8100}"
export LEAN_SERVER_HOST="${LEAN_SERVER_HOST:-127.0.0.1}"
export LEAN_SERVER_API_URL="http://localhost:${LEAN_SERVER_PORT}"

# Never reuse or stop an existing server, including another run in this checkout.
PORT_PID="$(lsof -ti tcp:"${LEAN_SERVER_PORT}" -sTCP:LISTEN 2>/dev/null | head -1)"
if [ -n "${PORT_PID}" ]; then
    echo "ERROR: port ${LEAN_SERVER_PORT} is already in use (PID ${PORT_PID})." >&2
    echo "  Choose another port: LEAN_SERVER_PORT=<port> ./run.sh" >&2
    exit 1
fi
export KIMINA_REUSE_SERVER=0

# Pre-warm the server's REPL pool with the pipeline's import header (must match what the
# driver sends, including any problem card), so checks reuse a warm REPL.
if [ "${PREWARM_COUNT}" -lt 1 ]; then
    export LEAN_SERVER_INIT_REPLS='{}'
else
    export LEAN_SERVER_INIT_REPLS="$("${PIPELINE_PYTHON}" scripts/gen_init_repls.py "${PREWARM_COUNT}" "${PIPELINE}" "${PROBLEM}" 2>/dev/null || echo '{}')"
fi
# Server-side wait for a free REPL before answering 429; match the per-check timeout.
export LEAN_SERVER_MAX_WAIT="${LEAN_SERVER_MAX_WAIT:-${LEAN_TIMEOUT}}"
export KIMINA_HEALTH_WAIT_SECONDS="${KIMINA_HEALTH_WAIT_SECONDS:-180}"

# Stop the server (and its REPLs, which hold several GB) when this script ends, however it
# ends. KEEP_SERVER=1 leaves it running until explicitly stopped.
PIPELINE_DRIVER_PID=""
cleanup() {
    trap - EXIT INT TERM
    if [ -n "${PIPELINE_DRIVER_PID}" ]; then
        kill -TERM "${PIPELINE_DRIVER_PID}" 2>/dev/null || true
        wait "${PIPELINE_DRIVER_PID}" 2>/dev/null || true
    fi
    if [ "${KEEP_SERVER:-}" != "1" ] && [ "${KIMINA_STARTED:-0}" = "1" ]; then
        "${REPO_ROOT}/scripts/stop_kimina_server.sh" "${LEAN_SERVER_PORT}" >/dev/null 2>&1 || true
    fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
source scripts/start_kimina_server.sh || { echo "ERROR: kimina-lean-server failed to start" >&2; exit 1; }

# ----------------------------------------------------------------------------
# Run the driver
# ----------------------------------------------------------------------------
case "${BACKEND}" in
    headless)
        BACKEND_ARGS=(--backend headless --model "${MODEL}"
                      --reasoning-effort "${EFFORT}" --informal-reasoning-effort "${INFORMAL_EFFORT}"
                      --claude-auth "${CLAUDE_AUTH}") ;;
    headless-lib)
        BACKEND_ARGS=(--backend headless-lib --headless-agent "${AGENT}" --headless-allow "${ALLOW}"
                      --model "${MODEL}"
                      --reasoning-effort "${EFFORT}" --informal-reasoning-effort "${INFORMAL_EFFORT}") ;;
    *)
        BACKEND_ARGS=(--backend "${BACKEND}")
        [ -n "${MODEL}" ] && BACKEND_ARGS+=(--model "${MODEL}") ;;
esac

# Optional flags as an array (the ${EXTRA[@]+...} guard is for bash 3.2 on macOS under set -u).
EXTRA=()
[ -n "${PROBLEM}" ] && EXTRA+=(--problem "${PROBLEM}")
[ -n "${RESUME}" ]  && EXTRA+=(--resume  "${RESUME}")
[ -n "${RELOAD_PIPELINE}" ] && EXTRA+=(--reload-pipeline)
[ -n "${MAX_GENERATIONS}" ] && EXTRA+=(--max-generations "${MAX_GENERATIONS}")
case "${BACKEND}" in
    headless|headless-lib)
        [ -n "${MAX_COST_USD}" ] && EXTRA+=(--headless-max-cost-usd "${MAX_COST_USD}") ;;
esac

"${PIPELINE_PYTHON}" "${REPO_ROOT}/scripts/owned_process.py" run -- \
    "${PIPELINE_PYTHON}" "${REPO_ROOT}/pipeline/run_pipeline.py" \
    "${BACKEND_ARGS[@]}" \
    --lean-timeout "${LEAN_TIMEOUT}" \
    --lean-dir "${LEAN_PROJECT_DIR}" \
    --pipeline "${PIPELINE}" \
    ${EXTRA[@]+"${EXTRA[@]}"} "$@" <&0 &
PIPELINE_DRIVER_PID=$!
wait "${PIPELINE_DRIVER_PID}"
rc=$?
PIPELINE_DRIVER_PID=""
exit "${rc}"
