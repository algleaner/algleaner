-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — Submodular minimisation.
-/

-- @problem_imports

import Leanec4.Common
import Leanec4.RandomSearch
import Leanec4.Mutation

-- @problem_binding
def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y

lemma onemaxIsSubmodular (n : PNat) : isSubmodular n onemax := by
  intro x y
  --simp [andBitstring, orBitstring, getBit, bool_to_real]
  have h : ∀ a b : Bool, bool_to_real (and a b) + bool_to_real (or a b) ≤ bool_to_real a + bool_to_real b := by
    intro a b
    cases a <;> cases b <;> simp [bool_to_real]
  have h2 (x y : Bitstring n)( i : Fin n): (getBit (andBitstring x y) i) = ((getBit x i) && ((getBit y i) )) := by
    unfold getBit andBitstring; simp [bitstring_ofFn]
    unfold getBit
    simp[Bool.and_eq_true]
  have h3 (x y : Bitstring n)( i : Fin n): (getBit (orBitstring x y) i) = ((getBit x i) || ((getBit y i) )) := by
    unfold getBit orBitstring; simp [bitstring_ofFn]
    unfold getBit
    simp[Bool.or_eq_true]

  unfold onemax
  simp_rw[(Finset.sum_add_distrib).symm]
  apply Finset.sum_le_sum
  intro i _
  rw[(h2 x y i)]
  rw[(h3 x y i)]

  exact h _ _

lemma onemaxBounds (n : PNat) : (∀ x : Bitstring n, 0 ≤ onemax x) ∧ (∀ x : Bitstring n, onemax x ≤ n) ∧ (∃ x : Bitstring n, onemax x = 0) := by
  constructor
  exact onemax_lb
  constructor
  exact onemax_ub
  use all_zeros_bitstring n
  apply onemax_all_zeros n

abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := (Bitstring n → ℝ)
  Instances := { f  : Bitstring n → ℝ | isSubmodular n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ n) ∧ ∃ x , f x = 0}
  nonempty := by
    apply Set.nonempty_of_mem
    use onemaxIsSubmodular n
    exact onemaxBounds n

  F f x := - (f.val x)

  measurable := by exact fun i ⦃t⦄ a => trivial

def problemWitness (n : PNat) : (problemClass n).Instances := by
  use onemax
  simp only [Set.mem_setOf_eq]
  constructor
  apply onemaxIsSubmodular n
  apply onemaxBounds n

lemma submod_optimality (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) ↔ f.val x = 0 := by
      obtain ⟨_, h2⟩ := f.property
      obtain ⟨lb, _, opt⟩ := h2
      obtain ⟨x_opt, hx_opt⟩ := opt
      have s (x : Bitstring n): (problemClass n).F f x = - f.val x := by exact rfl
      simp only [s, neg_le_neg_iff]
      constructor

      intro h
      apply le_antisymm
      exact le_of_le_of_eq (h x_opt) hx_opt
      exact lb x

      intro h
      intro y
      exact le_of_eq_of_le h (lb y)

-- RANGE of the objective (note the sign flip relative to the bounds on f)
lemma submod_F_ub (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F f x ≤ 0 := by
  have := f.property.2.1 x; show -(f.val x) ≤ 0; linarith

lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    -(n:ℝ) ≤ (problemClass n).F f x := by
  have := f.property.2.2.1 x; show -(n:ℝ) ≤ -(f.val x); linarith

-- the WITNESS evaluates definitionally, so the model can compute with it
lemma submod_witness_eval (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = -(onemax x) := rfl

-- a point of INTERMEDIATE fitness, for Stage 9d
lemma submod_witness_intermediate (n : PNat) :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
  show -(onemax (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) = -1
  have h : onemax (flipBit (all_zeros_bitstring n) (⟨0, n.pos⟩ : Fin n)) = 1 := by
    unfold onemax
    rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
    · simp [getBit_flipBit_same, getBit_all_zeros, bool_to_real]
    · intro j _ hj
      simp [getBit_flipBit_ne _ _ _ (Ne.symm hj), getBit_all_zeros, bool_to_real]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h]

-- @problem_facts
--
-- The problem is submodular minimisation where we assume the minimum value is 0 for at least one x and the maximum function value is at most n.
--
-- The set of problem instances is defined as
--    { f  : Bitstring n → ℝ | isSubmodular n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ n) ∧ ∃ x , f x = 0}
--
-- where we have defined
--
-- def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
--  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y
--
-- The objective function is defined as follows:
--
--  F f x := - (f.val x)
--
-- where f is the submodular function and x is a bitstring of length n. The goal is to find the bitstring x that minimises the function f.
-- Note that we apply negation because our framework is maximisation-based, so we convert the minimisation problem into a maximisation problem.
--
-- We have the following immediate facts about the problem:
--
--   lemma submod_optimality (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
--       (∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) ↔ f.val x = 0
--
-- The range of the objective function is [-(n:ℝ), 0], as shown by the following lemmas:
-- lemma submod_F_ub (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : (problemClass n).F f x ≤ 0
-- lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : -(n:ℝ) ≤ (problemClass n).F f x
-- lemma submod_witness_eval (n : PNat) (x : Bitstring n) : (problemClass n).F (problemWitness n) x = -(onemax x)
-- lemma submod_witness_intermediate (n : PNat) : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
