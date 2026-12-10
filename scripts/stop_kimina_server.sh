#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Stop only the process group recorded by this checkout's start script.
# Usage: scripts/stop_kimina_server.sh [port] (default: LEAN_SERVER_PORT or 8000).
# There is deliberately no fallback to killing an arbitrary listener on the port.
set -uo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PORT="${1:-${LEAN_SERVER_PORT:-8000}}"
KIMINA_PID_FILE="${KIMINA_PID_FILE:-${KIMINA_LOG_DIR:-${REPO_ROOT}/logs}/kimina-server-${PORT}.json}"
ARGS=(stop --state "${KIMINA_PID_FILE}")
[ -n "${KIMINA_TOKEN:-}" ] && ARGS+=(--token "${KIMINA_TOKEN}")
exec "${PIPELINE_PYTHON:-python3}" "${REPO_ROOT}/scripts/owned_process.py" "${ARGS[@]}"
