#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# One-time setup of kimina-lean-server (https://github.com/project-numina/kimina-lean-server, MIT),
# the Lean verification server the pipeline sends its proof checks to.
#
#   * clones it into <repo>/third_party/kimina-lean-server at the pinned commit,
#   * applies third_party/kimina-split-keep-mathlib-imports.patch (keep a snippet's specific
#     `import Mathlib.*` lines instead of rewriting them into a blanket `import Mathlib`, which
#     is not import-equivalent and changes instance resolution),
#   * creates the server's own venv (venv_kimina) and installs it,
#   * installs the client package into the DRIVER's Python ($PIPELINE_PYTHON, default python3).
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
KIMINA_DIR="${KIMINA_LEAN_SERVER_DIR:-${REPO_ROOT}/third_party/kimina-lean-server}"
KIMINA_REV="fb2393de3461db35eda4c714e3fd21187e92ec90"
PATCH="${REPO_ROOT}/third_party/kimina-split-keep-mathlib-imports.patch"
# Driver Python: $PIPELINE_PYTHON, else <repo>/.venv if it exists, else python3.
if [ -z "${PIPELINE_PYTHON:-}" ]; then
    if [ -x "${REPO_ROOT}/.venv/bin/python" ]; then
        PIPELINE_PYTHON="${REPO_ROOT}/.venv/bin/python"
    else
        PIPELINE_PYTHON=python3
    fi
fi
echo "[setup_kimina] Driver Python: ${PIPELINE_PYTHON}"

if [ ! -d "${KIMINA_DIR}/.git" ]; then
    git clone https://github.com/project-numina/kimina-lean-server.git "${KIMINA_DIR}"
fi
cd "${KIMINA_DIR}"
git checkout -q "${KIMINA_REV}"
if git apply --reverse --check "${PATCH}" 2>/dev/null; then
    echo "[setup_kimina] Patch already applied."
else
    git apply "${PATCH}"
    echo "[setup_kimina] Patch applied."
fi

if [ ! -x venv_kimina/bin/python ]; then
    python3 -m venv venv_kimina
fi
venv_kimina/bin/pip install -q -r requirements.txt
venv_kimina/bin/pip install -q -e .
# Bootstrap Prisma's fallback Node cache with a stable version. Upstream's
# "latest" selects Node 27 alpha, which nodeenv 1.9.1 cannot parse. Invoke
# nodeenv directly: this Prisma/Pydantic version cannot parse list-valued
# PRISMA_NODEENV_EXTRA_ARGS from the environment.
venv_kimina/bin/python - <<'PY'
import importlib.util
import shutil
import subprocess
import sys
from prisma._config import config

packaged = config.use_nodejs_bin and importlib.util.find_spec("nodejs") is not None
global_node = config.use_global_node and shutil.which("node") is not None
cache = config.nodeenv_cache_dir
if not packaged and not global_node and not (cache / "bin/node").is_file():
    subprocess.run([sys.executable, "-m", "nodeenv", str(cache),
                    "--node=22.24.0", "--force", *config.nodeenv_extra_args], check=True)
PY
# The prisma generator runs `prisma-client-py` via PATH, so put the venv's bin/ first.
PATH="${PWD}/venv_kimina/bin:${PATH}" venv_kimina/bin/python -m prisma generate --schema prisma/schema.prisma

# The pipeline driver talks to the server through the `kimina_client` package.
"${PIPELINE_PYTHON}" -m pip install -q -e "${KIMINA_DIR}"
echo "[setup_kimina] Done."
