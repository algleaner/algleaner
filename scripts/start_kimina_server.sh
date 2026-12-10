#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# -----------------------------------------------------------------------------
# Starts kimina-lean-server in the background and waits for it to become
# healthy. This replaces the old pexpect/multiprocessing Lean REPL pool
# (pipeline/lean_checker.py) as the Lean proof-verification backend.
#
# Usage:
#   Sourced from a SLURM job script (exports LEAN_SERVER_API_URL and KIMINA_PID
#   into the caller's shell, so its own trap can kill KIMINA_PID alongside its
#   vLLM PIDs):
#       source scripts/start_kimina_server.sh
#
#   Run directly for local development (e.g. on a MacBook):
#       ./scripts/start_kimina_server.sh
#       ./scripts/stop_kimina_server.sh      # when done
#   Run it with `./` (or `bash scripts/start_kimina_server.sh`), not `source`, from
#   an interactive zsh/macOS shell — `source` runs the file's contents in whatever
#   shell you're in, and this script's path resolution needs bash's BASH_SOURCE.
#   `./...` honors the `#!/bin/bash` shebang regardless of your login shell. (This
#   only matters for interactive local use; SLURM job scripts are always bash, so
#   `source` there is fine and is how LEAN_SERVER_API_URL/KIMINA_PID reach the
#   caller's trap.) The default port (8000) works with no export needed either way,
#   since kimina_client itself defaults to http://localhost:8000.
#
# A healthy server may be reused for manual use. Automated runs set
# KIMINA_REUSE_SERVER=0 and only clean up the server they start themselves.
#
# Defaults assume this repository's layout:
#   <repo>/third_party/kimina-lean-server  <- created by scripts/setup_kimina.sh
#   <repo>/lean                            <- Lean project (Mathlib + Leanec4 + patched REPL)
# Override KIMINA_LEAN_SERVER_DIR / LEAN_SERVER_PROJECT_DIR / LEAN_SERVER_REPL_PATH /
# KIMINA_VENV if your layout differs.
# -----------------------------------------------------------------------------

_kimina_is_sourced() {
    [[ "${BASH_SOURCE[0]}" != "${0}" ]]
}

_kimina_fail() {
    # Only prints — callers must follow up with `return 1 2>/dev/null || exit 1`
    # themselves, since `return`/`exit` here would only unwind this function,
    # not the sourced script or process that called it.
    echo "[start_kimina_server] ERROR: $*" >&2
}

_kimina_pid_on_port() {
    local port="$1"
    if command -v lsof >/dev/null 2>&1; then
        lsof -ti tcp:"${port}" -sTCP:LISTEN 2>/dev/null | head -1
    elif command -v fuser >/dev/null 2>&1; then
        fuser "${port}/tcp" 2>/dev/null | tr -d ' '
    fi
}

KIMINA_SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${KIMINA_SCRIPT_DIR}/.." && pwd)"

# --- configuration (all overridable via env) ---
KIMINA_LEAN_SERVER_DIR="${KIMINA_LEAN_SERVER_DIR:-${REPO_ROOT}/third_party/kimina-lean-server}"
LEAN_SERVER_PROJECT_DIR="${LEAN_SERVER_PROJECT_DIR:-${REPO_ROOT}/lean}"
LEAN_SERVER_REPL_PATH="${LEAN_SERVER_REPL_PATH:-${LEAN_SERVER_PROJECT_DIR}/.lake/packages/REPL/.lake/build/bin/repl}"
LEAN_SERVER_LEAN_VERSION="${LEAN_SERVER_LEAN_VERSION:-v4.9.0-rc1}"
LEAN_SERVER_PORT="${LEAN_SERVER_PORT:-8000}"
# Server-side REPL pool size. Defaults to MAX_LEAN_WORKERS (same knob the old
# scheduler used for client-side concurrency — see the CPU-contention note in
# pipeline/lean_checker.py: 16 is proven stable on Sulis/Isambard head
# nodes that also run co-located vLLM servers; only raise it on a dedicated node).
LEAN_SERVER_MAX_REPLS="${LEAN_SERVER_MAX_REPLS:-${MAX_LEAN_WORKERS:-16}}"
LEAN_SERVER_MAX_REPL_USES="${LEAN_SERVER_MAX_REPL_USES:--1}"
LEAN_SERVER_MAX_REPL_MEM="${LEAN_SERVER_MAX_REPL_MEM:-12G}"
LEAN_SERVER_MAX_WAIT="${LEAN_SERVER_MAX_WAIT:-60}"

KIMINA_VENV="${KIMINA_VENV:-${KIMINA_LEAN_SERVER_DIR}/venv_kimina}"
if [ ! -x "${KIMINA_VENV}/bin/python" ]; then
    KIMINA_VENV="${KIMINA_LEAN_SERVER_DIR}/.venv"
fi

KIMINA_LOG_DIR="${KIMINA_LOG_DIR:-${REPO_ROOT}/logs}"
mkdir -p "${KIMINA_LOG_DIR}"
KIMINA_LOG_FILE="${KIMINA_LOG_FILE:-${KIMINA_LOG_DIR}/kimina-server-${LEAN_SERVER_PORT}.log}"
KIMINA_PID_FILE="${KIMINA_PID_FILE:-${KIMINA_LOG_DIR}/kimina-server-${LEAN_SERVER_PORT}.json}"
KIMINA_HEALTH_WAIT_SECONDS="${KIMINA_HEALTH_WAIT_SECONDS:-60}"
KIMINA_STARTED=0
KIMINA_PID=""
KIMINA_TOKEN=""
export KIMINA_STARTED KIMINA_PID KIMINA_TOKEN KIMINA_PID_FILE

KIMINA_HEALTH_URL="http://localhost:${LEAN_SERVER_PORT}/health"
export LEAN_SERVER_API_URL="http://localhost:${LEAN_SERVER_PORT}"

# --- idempotent: reuse an already-healthy server on this port ---
if curl -sf -m 2 "${KIMINA_HEALTH_URL}" > /dev/null 2>&1; then
    if [ "${KIMINA_REUSE_SERVER:-1}" = "0" ]; then
        _kimina_fail "port ${LEAN_SERVER_PORT} is already in use; choose another LEAN_SERVER_PORT."
        return 1 2>/dev/null || exit 1
    fi
    echo "[start_kimina_server] kimina-lean-server already healthy at ${LEAN_SERVER_API_URL} — reusing it."
    KIMINA_PID="$(_kimina_pid_on_port "${LEAN_SERVER_PORT}")"
    export KIMINA_PID
    if _kimina_is_sourced; then return 0; else exit 0; fi
fi

# --- sanity checks ---
if [ ! -x "${KIMINA_VENV}/bin/python" ]; then
    _kimina_fail "no python venv found at ${KIMINA_VENV} (set KIMINA_VENV). Run scripts/setup_kimina.sh first."
    return 1 2>/dev/null || exit 1
fi
if [ ! -d "${KIMINA_LEAN_SERVER_DIR}/server" ]; then
    _kimina_fail "kimina-lean-server not found at ${KIMINA_LEAN_SERVER_DIR} (set KIMINA_LEAN_SERVER_DIR)."
    return 1 2>/dev/null || exit 1
fi
if [ ! -x "${LEAN_SERVER_REPL_PATH}" ]; then
    _kimina_fail "Lean REPL binary not found/executable at ${LEAN_SERVER_REPL_PATH}. Build it: cd ${LEAN_SERVER_PROJECT_DIR} && bash patch-repl.sh && (cd .lake/packages/REPL && lake build repl)"
    return 1 2>/dev/null || exit 1
fi
if [ ! -d "${LEAN_SERVER_PROJECT_DIR}" ]; then
    _kimina_fail "Lean project dir not found at ${LEAN_SERVER_PROJECT_DIR} (set LEAN_SERVER_PROJECT_DIR)."
    return 1 2>/dev/null || exit 1
fi
STALE_PID="$(_kimina_pid_on_port "${LEAN_SERVER_PORT}")"
if [ -n "${STALE_PID}" ]; then
    _kimina_fail "port ${LEAN_SERVER_PORT} is already in use by PID ${STALE_PID}, but it isn't answering /health. Free it first (scripts/stop_kimina_server.sh) or set LEAN_SERVER_PORT."
    return 1 2>/dev/null || exit 1
fi

echo "[start_kimina_server] Starting kimina-lean-server (project: ${LEAN_SERVER_PROJECT_DIR}, port: ${LEAN_SERVER_PORT}, max_repls: ${LEAN_SERVER_MAX_REPLS})..."

export LEAN_SERVER_PROJECT_DIR LEAN_SERVER_REPL_PATH LEAN_SERVER_LEAN_VERSION LEAN_SERVER_PORT
export LEAN_SERVER_MAX_REPLS LEAN_SERVER_MAX_REPL_USES LEAN_SERVER_MAX_REPL_MEM LEAN_SERVER_MAX_WAIT
# LEAN_SERVER_INIT_REPLS is optional — only export if the caller set it.
[ -n "${LEAN_SERVER_INIT_REPLS+x}" ] && export LEAN_SERVER_INIT_REPLS

KIMINA_OWNER="$("${KIMINA_VENV}/bin/python" "${KIMINA_SCRIPT_DIR}/owned_process.py" start \
    --state "${KIMINA_PID_FILE}" --cwd "${KIMINA_LEAN_SERVER_DIR}" --log "${KIMINA_LOG_FILE}" \
    -- "${KIMINA_VENV}/bin/python" -m server)" || { return 1 2>/dev/null || exit 1; }
read -r KIMINA_PID KIMINA_TOKEN <<< "${KIMINA_OWNER}"
KIMINA_STARTED=1
export KIMINA_PID KIMINA_TOKEN KIMINA_STARTED
echo "[start_kimina_server] Started with PID ${KIMINA_PID}, logging to ${KIMINA_LOG_FILE}"

ready=0
for i in $(seq 1 "${KIMINA_HEALTH_WAIT_SECONDS}"); do
    if curl -sf -m 2 "${KIMINA_HEALTH_URL}" > /dev/null 2>&1; then
        KIMINA_LISTENER="$(_kimina_pid_on_port "${LEAN_SERVER_PORT}")"
        if ! "${KIMINA_VENV}/bin/python" "${KIMINA_SCRIPT_DIR}/owned_process.py" owns \
            --state "${KIMINA_PID_FILE}" --token "${KIMINA_TOKEN}" --pid "${KIMINA_LISTENER:-0}"; then
            "${KIMINA_SCRIPT_DIR}/stop_kimina_server.sh" "${LEAN_SERVER_PORT}" >/dev/null 2>&1 || true
            _kimina_fail "could not verify ownership of the listener on port ${LEAN_SERVER_PORT}."
            return 1 2>/dev/null || exit 1
        fi
        ready=1
        echo "[start_kimina_server] Healthy after ${i}s."
        break
    fi
    if ! kill -0 "${KIMINA_PID}" 2>/dev/null; then
        echo "[start_kimina_server] ERROR: server process exited before becoming healthy." >&2
        tail -n 50 "${KIMINA_LOG_FILE}" >&2
        "${KIMINA_SCRIPT_DIR}/stop_kimina_server.sh" "${LEAN_SERVER_PORT}" >/dev/null 2>&1 || true
        _kimina_fail "kimina-lean-server failed to start"
        return 1 2>/dev/null || exit 1
    fi
    sleep 1
done

if [ "${ready}" -ne 1 ]; then
    echo "[start_kimina_server] ERROR: not healthy within ${KIMINA_HEALTH_WAIT_SECONDS}s." >&2
    tail -n 50 "${KIMINA_LOG_FILE}" >&2
    "${KIMINA_SCRIPT_DIR}/stop_kimina_server.sh" "${LEAN_SERVER_PORT}" >/dev/null 2>&1 || true
    _kimina_fail "kimina-lean-server did not become healthy in time"
    return 1 2>/dev/null || exit 1
fi

echo "[start_kimina_server] kimina-lean-server ready at ${LEAN_SERVER_API_URL} (PID ${KIMINA_PID})."
echo "[start_kimina_server] Note: the *first* proof check against any new import header is slow"
echo "  (cold Mathlib elaboration, ~1-3 min); subsequent checks reusing that header are near-instant."
