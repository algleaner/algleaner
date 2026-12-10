#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# One-time setup of the Lean project in <repo>/lean:
#   1. fetch Mathlib + REPL (pinned in lean/lakefile.lean) and download the Mathlib build cache,
#   2. patch the REPL (stdout flush, needed by kimina-lean-server) and build it,
#   3. build the Leanec4 library and the `list_decls` tool used by the pipeline.
# Requires elan (https://github.com/leanprover/elan); lean-toolchain selects Lean v4.9.0-rc1.
set -euo pipefail
LEAN_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../lean" && pwd)"
cd "${LEAN_DIR}"

echo "[setup_lean] Fetching dependencies..."
lake update

echo "[setup_lean] Downloading the pre-built Mathlib cache (falls back to building from source)..."
lake exe cache get || echo "[setup_lean] Cache download failed; Mathlib will be built from source (slow)."

echo "[setup_lean] Patching and building the REPL..."
bash patch-repl.sh
lake build repl

echo "[setup_lean] Building Leanec4 and list_decls..."
lake build Leanec4 list_decls

echo "[setup_lean] Done. REPL binary: ${LEAN_DIR}/.lake/packages/REPL/.lake/build/bin/repl"
