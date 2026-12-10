#!/usr/bin/env bash
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Switch the Leanec4 library between its two versions and rebuild it.
#
#   scripts/select_library.sh legacy    # the library before the change described below
#   scripts/select_library.sh current   # the library as released (what the pipeline uses)
#
# This is only needed to re-check the four runs of the paper that were made before the change
# (rows 1, 6, 10 and 11); scripts/check_runs.sh does it automatically.
#
# The two versions differ only in lean/Leanec4/CombinatorialRuntime.lean and
# lean/Leanec4/RandomSearch.lean. In the current version the mass hypotheses of the
# combinatorial drift theorems (p_mass, q_mass, r_mass, jump_mass of
# `runtime_bbalg_of_combinatorial_natural` and the lemmas it is built from) may additionally
# assume that the state is reachable (`ReachableWith ...`). This only weakens the hypotheses,
# but runs made before the change pass proofs of the old, stronger statements, which no longer
# unify syntactically. Each run's README.md says which version it was produced with. Only
# these two modules and their dependents are rebuilt (a few minutes).
#
# Do not switch while a pipeline run is using this checkout: its Lean server would start
# loading the other version. run.sh refuses to start unless the current version is selected.
set -eu
LEAN_DIR="$(cd "$(dirname "$0")/../lean" && pwd)"
cd "${LEAN_DIR}"
v=${1:-}
case "$v" in
  current|legacy) ;;
  *) echo "usage: $0 current|legacy" >&2; exit 2 ;;
esac
active=$(cat .library_version 2>/dev/null || echo current)
modules="CombinatorialRuntime RandomSearch"

# The two modules in Leanec4/ must be an unmodified copy of the active version, so that
# switching never overwrites an edit.
for m in $modules; do
  if ! cmp -s "library_versions/$active/Leanec4/$m.lean" "Leanec4/$m.lean"; then
    echo "error: lean/Leanec4/$m.lean differs from lean/library_versions/$active/Leanec4/$m.lean." >&2
    echo "  Refusing to overwrite it. If you edited the library, copy your version to" >&2
    echo "  lean/library_versions/$active/Leanec4/ first." >&2
    exit 1
  fi
done

if [ "$active" != "$v" ]; then
  for m in $modules; do
    cp "library_versions/$v/Leanec4/$m.lean" "Leanec4/$m.lean"
  done
  echo "$v" > .library_version
fi
lake build Leanec4
echo "Leanec4 library: $v version"
