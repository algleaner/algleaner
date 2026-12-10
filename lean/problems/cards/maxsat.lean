-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — MaxSAT.

  Applied to a pipeline file by `--problem maxsat`: each section below replaces the region between
  the matching `-- @<section>_begin` / `-- @<section>_end` sentinels in the pipeline file. The
  sentinels in the pipeline file delimit this same content, so the pipeline file also elaborates
  standalone in VS Code with maxsat baked in, and running without `--problem` is a no-op.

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
-- (maxsat needs no import of its own: maxsat_class comes in via Leanec4.RandomSearch. A problem
--  defined in its own module adds the import here, via its card's @problem_imports section.)

import Leanec4.Common
import Leanec4.Mutation


-- @problem_binding
def literal (n : PNat) := Fin n × Bool
def clause (n : PNat) (k : Nat) := Fin k → literal n
def maxsatInstance (n : PNat) (m : PNat) (k : Nat) := Fin m → clause n k

-- `maxsatInstance n m k = Fin m → Fin k → Fin n × Bool` is a finite type, so take the discrete
-- σ-algebra, exactly as `bitstringsInstMeasurable` does for `Bitstring n` (Mutation.lean:207).
-- Every function out of it is then measurable by `fun ⦃_⦄ _ => trivial`.
instance maxsatInstance_Measurable (n : PNat) (m : PNat) (k : Nat) :
    MeasurableSpace (maxsatInstance n m k) := ⊤

instance maxsatInstance_DiscreteMeasurable (n : PNat) (m : PNat) (k : Nat) :
    DiscreteMeasurableSpace (maxsatInstance n m k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance maxsatInstance_MeasurableSingleton (n : PNat) (m : PNat) (k : Nat) :
    MeasurableSingletonClass (maxsatInstance n m k) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩


-- Projection form (`(c i).1`/`(c i).2`, not `let (j, b) := c i`): the destructuring `let`
-- elaborates to a `match`, and `Decidable` cannot be synthesised through it.
def clauseSatisfied (n : PNat) (c : clause n k) (x : Bitstring n) : Prop :=
  ∃ i : Fin k, getBit x (c i).1 = (c i).2

instance clauseSatisfied_decidable (n : PNat) (c : clause n k) (x : Bitstring n) :
    Decidable (clauseSatisfied n c x) := by
  unfold clauseSatisfied; infer_instance

def allLiterals (n : PNat) : Set (literal n) := { p | p : literal n }

def allClauses (n : PNat) (k : Nat) : Set (clause n k) :=
  { f : Fin k → literal n | ∀ i : Fin k, f i ∈ allLiterals n }

lemma allLiterals_eq_univ (n : PNat) : allLiterals n = Set.univ := by simp [allLiterals]

lemma allClauses_eq_univ (n : PNat) (k : Nat) : allClauses n k = Set.univ := by
  ext c; simp [allClauses, allLiterals]; trivial

def allInstances (n : PNat) (m : PNat) (k : Nat) : Set (Fin m → (clause n k) ) :=
  { z | z : maxsatInstance n m k }

abbrev maxsatClass (n : PNat) (m : PNat) (k : ℕ) : FunctionClass (Bitstring n) where
  indexType := maxsatInstance n m k
  Instances := allInstances n m k
  nonempty := by
    apply Set.nonempty_of_mem
    use fun _ => fun _ => (0, true)

  -- `z : ↥(allInstances n m k)`, so it is `z.val` that is the `Fin m → clause n k`.
  F z x := ∑ j : Fin m, if clauseSatisfied n (z.val j) x then 1 else 0

  measurable := by exact fun i ⦃t⦄ a => trivial

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter (see pipeline_optimisation.lean:2583). So the card must pin
-- the clause count and the clause width as functions of n. ⇩ CHANGE THESE TWO LINES to re-shape
-- the benchmark; nothing below them depends on the particular choice.
abbrev maxsatK : ℕ := 3                      -- clause width (3-SAT)
abbrev maxsatM (n : PNat) : PNat := n        -- number of clauses

abbrev problemClass (n : PNat) := maxsatClass n (maxsatM n) maxsatK

-- Every clause is the single literal `x₀ = true`, repeated. Membership is trivial because
-- `allInstances` is the whole type; `simp` discharges it exactly as `objB_witness` does
-- (CombinatorialOptimisation.lean:319).
def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨fun _ _ => (⟨0, n.pos⟩, true), by simp [allInstances]⟩


-- @problem_facts
-- This is the 3-MaxSAT problem over n clauses and n variables.
