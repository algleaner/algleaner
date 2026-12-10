#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# write_card.sh — from a description of an optimisation problem in plain English to a problem card.
#
#   MODEL=claude-opus-5-5 ./write_card.sh examples/project_selection.txt
#   MODEL=claude-opus-5-5 ./write_card.sh my_problem.txt my_card_name
#   BACKEND=human ./write_card.sh my_problem.txt          # no model: you paste the three answers
#
# What happens:
#   1. The text file is wrapped in an input card (English only, no Lean).
#   2. run.sh runs lean/problems/pipeline_problem_card.lean on it. A language model commits to a
#      formalisation (Stage P0), writes it as five Lean definitions (P1) and proves five facts that
#      rule out a degenerate formalisation (P2). Lean checks P1 and P2.
#   3. pipeline/write_card.py writes lean/problems/cards/<name>.lean and checks with Lean that the
#      card compiles in the preamble of the design pipeline (pipeline_optimisation_v2.lean).
# Then:  MODEL=... PROBLEM=<name> ./run.sh   designs an algorithm for the problem.
#
# Lean checks that the card is well-typed and that the five facts hold. It cannot check that the
# definitions mean what your text says. READ THE CARD BEFORE YOU USE IT: every runtime bound proved
# afterwards holds for the problem as the card defines it.
#
# The settings of run.sh apply (MODEL, BACKEND, EFFORT, CLAUDE_AUTH, MAX_COST_USD, YES, ...), and
# anything after the card name is passed on to it. This is three stages against 28 for a design
# run, so it costs a small fraction of one; run.sh shows what is billed and asks before it starts.
# FORCE=1 overwrites an existing card of the same name.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

if [ $# -lt 1 ] || [ "$1" = "-h" ] || [ "$1" = "--help" ]; then
    sed -n '2,24p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'
    exit 0
fi

DESCRIPTION="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"
[ -f "${DESCRIPTION}" ] || { echo "ERROR: no such file: $1" >&2; exit 1; }
shift
if [ $# -ge 1 ] && [ "${1#-}" = "$1" ]; then NAME="$1"; shift; else NAME="$(basename "${DESCRIPTION%.*}")"; fi
NAME="$(printf '%s' "${NAME}" | tr 'A-Z -' 'a-z__' | tr -cd 'a-z0-9_')"
[ -n "${NAME}" ] || { echo "ERROR: the card name must contain letters or digits" >&2; exit 1; }

cd "${REPO_ROOT}"
CARD="${REPO_ROOT}/lean/problems/cards/${NAME}.lean"
if [ -e "${CARD}" ] && [ "${FORCE:-}" != "1" ]; then
    echo "ERROR: lean/problems/cards/${NAME}.lean exists. Choose another name, or set FORCE=1." >&2
    exit 1
fi

if [ -z "${PIPELINE_PYTHON:-}" ]; then
    if [ -x "${REPO_ROOT}/.venv/bin/python" ]; then PIPELINE_PYTHON="${REPO_ROOT}/.venv/bin/python"; else PIPELINE_PYTHON=python3; fi
fi
export PIPELINE_PYTHON

WORK="${REPO_ROOT}/results/cards/${NAME}"
mkdir -p "${WORK}"
"${PIPELINE_PYTHON}" pipeline/write_card.py prepare "${DESCRIPTION}" "${WORK}/input_card.lean"

echo "write_card: running the three formalisation stages (pipeline_problem_card.lean) ..."
PIPELINE="${REPO_ROOT}/lean/problems/pipeline_problem_card.lean" \
PROBLEM="${WORK}/input_card.lean" \
MAX_GENERATIONS="" \
    "${REPO_ROOT}/run.sh" --generation-output-dir "${WORK}/runs" "$@"

"${PIPELINE_PYTHON}" pipeline/write_card.py assemble --name "${NAME}" --description "${DESCRIPTION}" \
    --runs "${WORK}/runs" --out "${CARD}" --model "${MODEL:-${BACKEND:-}}"
