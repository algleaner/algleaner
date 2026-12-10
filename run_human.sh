#!/bin/bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# ============================================================================
# Run the staged pipeline locally with the HUMAN backend: every prompt is printed
# (and copied to the clipboard); you paste the model's answer back, ending with a
# line containing only END. Lean checks run on a local kimina-lean-server.
#
# This is ./run.sh with BACKEND=human; all of its settings apply. Examples:
#   ./run_human.sh                                  # pipeline_optimisation_v2 on its built-in problem (OneMax)
#   PROBLEM=onemax ./run_human.sh                   # with the problem card lean/problems/cards/onemax.lean
#   RESUME=checkpoints/<run-name> ./run_human.sh    # resume from a checkpoint
# Extra arguments are passed to pipeline/run_pipeline.py (see --help).
#
# This is the "CLI backend" of the paper: there, an interactive agent session read the
# prompts from this script's output and typed the answers.
# ============================================================================
BACKEND=human exec "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/run.sh" "$@"
