-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

import Lake
open Lake DSL

package «leanec4» where

-- Lean v4.9.0-rc1 (see lean-toolchain) with the official Mathlib and Lean REPL at the
-- revisions the pipeline was developed against:
--   * Mathlib d1d1e4b72 (2024-06-12). The pipeline was originally run on a fork of Mathlib
--     (xinhjBrant/mathlib4 @ 2f65ba7) whose only change on top of this commit is to its build
--     configuration (it adds the REPL dependency and the `pp.proofs.withType` option).
--   * REPL 7df77c0 ("move to v4.9.0-rc1"). `patch-repl.sh` adds a stdout flush that
--     kimina-lean-server needs; run it and rebuild the REPL after `lake update`.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d1d1e4b72c6e009edd97cabe1d661b021fe8eeae"

require REPL from git
  "https://github.com/leanprover-community/repl" @ "7df77c0a1c9188ab58c76d4138a06ae5e0c32282"

@[default_target]
lean_lib «Leanec4» where

-- Used by the pipeline driver to extract and splice top-level declarations.
lean_exe «list_decls» where
  root := `Leanec4.ListDecls
  supportInterpreter := true
