#!/usr/bin/env bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Check saved Lean artefacts against runs/verification_manifest.json.
# Outcomes: VERIFIED, EXPECTED_INCOMPLETE, FAILED. Exit 0 means expectations match;
# --require-verified additionally rejects expected incomplete results.
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "${REPO_ROOT}"
PYTHON="${PIPELINE_PYTHON:-python3}"
exec "${PYTHON}" "${REPO_ROOT}/scripts/check_runs.py" "$@"
