-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — onemax.

  Applied to a pipeline file by `--problem onemax`: each section below replaces the region between
  the matching `-- @<section>_begin` / `-- @<section>_end` sentinels in the pipeline file. The
  sentinels in the pipeline file delimit this same content, so the pipeline file also elaborates
  standalone in VS Code with onemax baked in, and running without `--problem` is a no-op.

  To add a problem, copy this file, change the three sections, and check:
   · @problem_imports  — the module defining your FunctionClass, if it is not already imported.
   · @problem_binding  — real Lean, compiled into the preamble of EVERY stage. Must define
                         `problemClass` (reducible `abbrev`) and `problemWitness`.
   · @problem_facts    — Lean line comments, spliced into @global_prompt's THE PROBLEM block.
                         These are the ONLY facts about the objective the model is given.

  ⚠ The rendered prompt has `NEXT` → t and `PREV` → t-1 applied to it by a blind string replace,
    so avoid those substrings in a card except where you actually mean the algorithm index.
-/

-- @problem_imports
-- (onemax needs no import of its own: onemax_class comes in via Leanec4.RandomSearch. A problem
--  defined in its own module adds the import here, via its card's @problem_imports section.)

-- @problem_binding
abbrev problemClass (n : PNat) := onemax_class n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩

-- @problem_facts
-- THIS RUN'S PROBLEM IS ONEMAX. For an unknown z : Bitstring n we maximise, over x : Bitstring n,
--   def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)
--   abbrev onemax_class (n : ℕ+) : FunctionClass (Bitstring n) where
--     indexType := Bitstring n
--     Instances := allBitstrings n         -- ALL bitstrings of length n qualify
--     F z x     := onemax (xorBitstring x ↑z)
--     -- (`nonempty` and `measurable` are discharged in the library; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := onemax_class n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE:
--  · `(problemClass n).F z x` is DEFINITIONALLY `onemax (xorBitstring x ↑z)` (`onemax_class` is an
--    `abbrev`, hence reducible, and so is `problemClass`): BOTH `rfl` AND
--    `simp [problemClass, onemax_class]` close that equation. `show` also works, and is what you
--    want when a `rw` cannot see through the projection.
--  · RANGE:  lemma onemax_lb (x : Bitstring n) : 0 ≤ onemax x
--            lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
--    So `(problemClass n).F z x ∈ [0, n]` for every x, and the fitness GAP of a query is its number
--    of wrong bits. So any quantity you derive from the objective and normalise by n lands in
--    [0,1]. This block says what is TRUE of the objective; it does not say what to build from it.
--  · OPTIMALITY: the optimum is UNIQUE and is `bitstringCompl ↑z` —
--      lemma onemax_class_optimality (n : ℕ+) (z : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y : Bitstring n, ((problemClass n).F z) y ≤ ((problemClass n).F z) x)
--          ↔ x = bitstringCompl ↑z
--    Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any
--    statement about the query being optimal into an equation between bitstrings in one step.
--    Write `bitstringCompl z.val`, not `bitstringCompl ↑z`, in TERM position (see the coercion
--    warning above) — the length index is a metavariable there and the bare `↑z` will hang.
--    ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--      lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--      argument needs a single named optimum does not survive a change of problem, so prefer a
--      zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--  · A POINT OF INTERMEDIATE FITNESS: any query at Hamming distance 1 from the optimum has n − 1,
--    strictly between 0 and n once n ≥ 2.
--    `flipBit (bitstringCompl z.val) i` for a concrete `i : Fin n` is such a point, with
--    `i = ⟨0, n.pos⟩`; evaluate it with getBit_flipBit_same / getBit_flipBit_ne and the
--    xor_bitstring_* lemmas.
