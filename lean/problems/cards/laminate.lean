-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — laminate cover.  (This header is NOT sent to the model: `parse_problem_card`
  ignores everything before the first `-- @<section>` line. Only the sections below are spliced.)

  BLIND-EVALUATION CARD. This problem exists to test the agent on an objective it has no contextual
  information about, so the @problem_facts section deliberately contains NO interpretation: it does
  not say what the objective measures, which strings score well, why, or how it compares to onemax.
  It carries the definition and the minimum set of formal facts without which the pipeline's own
  obligations cannot be stated or discharged. When editing it, the line to hold is:

      formal facts needed to discharge a stage obligation  →  in
      any account of what the objective MEANS                →  out

  DELIBERATELY WITHHELD, though both are proved in Leanec4.CombinatorialOptimisation:
    · `objB_opt` / `objB_attained` — an explicit maximiser. Naming it would hand over the structure of
      the optimum, which is most of what there is to discover here. Cost: a Jump set (Stages
      10d/10i) cannot be written as "the draw that outputs <this point>" and must instead be cut
      out by the optimality property, whose mass is then harder to bound.
    · `objB_all_ones` — the objective's value at the all-ones string. Cost: Stage 9d must find and
      evaluate its own point of intermediate fitness.
  If runs stall at 9d or 10i and you want to trade blindness for progress, adding either lemma to
  @problem_facts is a one-line change. Adding them back is the intended escape hatch; rewriting the
  prose to explain the objective is not.

  NAMING: the Lean declarations are `objB_*` rather than named after the problem, because the model
  is shown the preamble and a descriptive identifier ("laminate cover" is a literature term) would
  tell it what the objective is. The library's module docstring says what `objB_class` really is;
  that docstring is never sent to the model. Keep it that way when editing — if you add a lemma to
  @problem_facts, check its NAME carries no interpretation either.
-/

-- @problem_imports
-- (the class lives in Leanec4.CombinatorialOptimisation, which Leanec4.RandomSearch already
--  imports, so no extra import is needed.)

-- @problem_binding
abbrev problemClass (n : PNat) := objB_class n

def problemWitness (n : PNat) : (problemClass n).Instances := objB_witness n

-- @problem_facts
-- THE OBJECTIVE FOR THIS RUN. An instance is a PERMUTATION of the n coordinates — not a bitstring,
-- so `↑z` is an `Equiv.Perm (Fin n)` and there is no `xorBitstring`-style relationship between an
-- instance and a search point.
--
-- ⚠ YOU ARE GIVEN THE DEFINITION AND FOUR FACTS, AND NOTHING ELSE. No account of what this
--   objective measures, which strings score well, or why, is available to you — not in this prompt
--   and not anywhere you can look it up. That is deliberate. Derive what you need from the
--   definition below, and state in your Stage-0 and Stage-9a reasoning what you actually derived
--   versus what you assumed; an assumption about the objective's behaviour that you did not derive
--   is the most likely reason a later stage fails.
--
-- DEFINITION. `(problemClass n).F z x` is DEFINITIONALLY `objB_eval n ↑z x`
-- (`objB_class` and `problemClass` are both `abbrev`, hence reducible), so `rfl`, `show` and
-- `simp [problemClass, objB_class]` all see through the projection:
--   def objB_half (n : ℕ+) : ℕ := (n : ℕ) / 2
--   def objB_bit  (n) (σ) (x) (i : ℕ) : ℕ := if getBit x (σ ⟨i % n, _⟩) then 1 else 0
--   def objB_count (n) (σ) (x) : ℕ :=
--     ∑ j : Fin (objB_half n), (objB_bit n σ x j + objB_bit n σ x (objB_half n + j))
--   def objB_guard (n) (σ) (x) : Prop :=
--     ∀ j : Fin (objB_half n),
--       objB_bit n σ x j + objB_bit n σ x (objB_half n + j) ≤ 1 ∧
--       objB_bit n σ x j + objB_bit n σ x (objB_half n + (j + 1) % objB_half n) ≤ 1
--   def objB_eval (n) (σ) (x) : ℝ :=
--     if objB_guard n σ x then 2 * (objB_half n : ℝ) + (objB_count n σ x : ℝ)
--     else (objB_count n σ x : ℝ)
--   abbrev objB_class (n : ℕ+) : FunctionClass (Bitstring n) where
--     indexType := Equiv.Perm (Fin n)
--     Instances := { p | p : Equiv.Perm (Fin n) }
--     F σ x     := objB_eval n σ x
--
-- ⚠ NOTE WHERE THE INSTANCE ACTS. `objB_bit n σ x i` reads `getBit x (σ i)` — the permutation is
--   applied to the INDEX, not to the bitstring's value at that index. So the quantity the guard
--   and the count are computed from is `x` READ THROUGH `σ`, and a claim about "the first half of
--   x" is not a claim about the first half of what the objective sees. `σ` is unknown to the
--   algorithm; it is the whole content of an instance.
--
-- FACTS. All four hold for EVERY n : ℕ+ — no parity hypothesis and no `2 < n`:
--  (1) lemma objB_class_lb (n) (σ) (x) : 0 ≤ (problemClass n).F σ x
--  (2) lemma objB_class_ub (n) (σ) (x) : (problemClass n).F σ x ≤ 3 * (objB_half n : ℝ)
--      So the objective lies in [0, 3 * objB_half n], and a potential normalised by that bound lands
--      in [0,1]. Both bounds are tight.
--  (3) lemma objB_optimality (n) (σ : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y : Bitstring n, (problemClass n).F σ y ≤ (problemClass n).F σ x)
--          ↔ (problemClass n).F σ x = 3 * (objB_half n : ℝ)
--      The left-hand side is exactly the right-hand side of the Stage-9c obligation, so one `rw`
--      with it turns that obligation into an equation between real numbers.
--  (4) `problemWitness n : (problemClass n).Instances` is a concrete instance, for the Stage-9d
--      existential.
--
-- ⚠ THE OPTIMUM IS NOT UNIQUE, and no optimal point is named anywhere in this prompt. There is no
--   "the optimal search point" to compare a query against, so build the zero set of your potential
--   from the fitness VALUE — fact (3) — never from an equation between bitstrings. A design that
--   needs to name an optimum must first prove one exists in the form it needs.
--
-- ⚠ WRITE `(objB_half n : ℝ)`, NEVER `((n : ℕ)/2 : ℝ)`. The latter is REAL division and the two
--   differ at every odd n. This is the easiest way to state a goal here that is simply false.
--
-- ⚠ DEGENERATE SIZES ARE REAL HERE, and Stages 9b/9c quantify over every n : ℕ+ with no lower
--   bound. At n = 1, `objB_half n = 0`, so the upper bound in (2) reads `F ≤ 0`, which with (1)
--   forces the objective to be constantly 0 — and then by (3) EVERY state is optimal, so your
--   potential must be ≤ 0 everywhere at n = 1. A potential of the form
--   `(3 * objB_half n - F) / (3 * objB_half n)` is `0/0` there, which Lean evaluates to 0, so it still
--   satisfies the opt obligation; a potential with a `+ 1` or a clamp away from 0 may not. Check
--   your g at n = 1 before you submit it.
