#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Check the installation without calling a model (no cost): start this repository's
# kimina-lean-server, send it the Lean file of one run of the paper, the way the pipeline
# sends its proof checks, and stop the server again.
#
#   scripts/smoke_test.sh                                   # runs/04_Jumpk_Opus55 (about a minute)
#   scripts/smoke_test.sh runs/02_LeadingOnes_Opus55/final.lean [...]
#
# Passes only if every file is VERIFIED: its required runtime theorem is present,
# has only approved axioms, and there are no sorry warnings.
# Do not use it on rows 1, 6, 10 and 11, which need the legacy library (see runs/README.md).
set -uo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${REPO_ROOT}"

if [ -f config.env ]; then
    set -a
    # shellcheck disable=SC1091
    source config.env
    set +a
fi
if [ "$#" -eq 0 ]; then
    set -- runs/04_Jumpk_Opus55/final.lean
fi

export LEAN_PROJECT_DIR="${LEAN_PROJECT_DIR:-${REPO_ROOT}/lean}"
export LEAN_SERVER_PROJECT_DIR="${LEAN_PROJECT_DIR}"
export LEAN_SERVER_REPL_PATH="${LEAN_SERVER_REPL_PATH:-${LEAN_PROJECT_DIR}/.lake/packages/REPL/.lake/build/bin/repl}"
export LEAN_SERVER_PORT="${LEAN_SERVER_PORT:-8100}"
export LEAN_SERVER_HOST="${LEAN_SERVER_HOST:-127.0.0.1}"
export MAX_LEAN_WORKERS=1
export LEAN_SERVER_INIT_REPLS='{}'
export LEAN_SERVER_MAX_WAIT="${LEAN_SERVER_MAX_WAIT:-900}"
export KIMINA_HEALTH_WAIT_SECONDS="${KIMINA_HEALTH_WAIT_SECONDS:-180}"
export KIMINA_REUSE_SERVER=0

if [ ! -x "${LEAN_SERVER_REPL_PATH}" ]; then
    echo "ERROR: no REPL binary at ${LEAN_SERVER_REPL_PATH}. Run scripts/setup_lean.sh first." >&2
    exit 1
fi
# Never reuse (and then stop) a server that is already running, e.g. one a pipeline run is using.
if curl -sf -m 2 "http://localhost:${LEAN_SERVER_PORT}/health" >/dev/null 2>&1 \
   || [ -n "$(lsof -ti tcp:"${LEAN_SERVER_PORT}" -sTCP:LISTEN 2>/dev/null | head -1)" ]; then
    echo "ERROR: something is already listening on port ${LEAN_SERVER_PORT} (a pipeline run?)." >&2
    echo "  Stop it first, or use another port: LEAN_SERVER_PORT=<port> scripts/smoke_test.sh" >&2
    exit 1
fi

cleanup() {
    if [ "${KIMINA_STARTED:-0}" = "1" ]; then
        "${REPO_ROOT}/scripts/stop_kimina_server.sh" "${LEAN_SERVER_PORT}" >/dev/null 2>&1 || true
    fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
source scripts/start_kimina_server.sh || { echo "ERROR: kimina-lean-server failed to start" >&2; exit 1; }

PYTHON="${PIPELINE_PYTHON:-}"
if [ -z "${PYTHON}" ]; then
    if [ -x "${REPO_ROOT}/.venv/bin/python" ]; then PYTHON="${REPO_ROOT}/.venv/bin/python"; else PYTHON=python3; fi
fi
"${PYTHON}" scripts/check_kimina.py --require-verified --url "http://localhost:${LEAN_SERVER_PORT}" "$@"
rc=$?
if [ $rc -eq 0 ]; then
    echo "[smoke_test] OK: every selected artefact is VERIFIED."
else
    echo "[smoke_test] FAILED (exit code $rc). Server log: ${KIMINA_LOG_FILE}" >&2
fi
exit $rc
