-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/-
  PROBLEM CARD — Submodular minimisation, INTEGER-VALUED instances.

  Same class as `submodular_minimisation.lean`, except that every instance is required to take
  only integer values, in the range {0, 1, …, B} with B = n^c for a class constant c ≥ 1.  The
  fitness function handed to the framework stays REAL-valued (the `FunctionClass` interface
  demands `F : Instances → X → ℝ`); integrality is carried as a side condition on the instance,
  `isIntegerValued`, from which the card derives the facts that make it worth having: a
  non-optimal point has fitness at most -1, and two distinct fitness values are at least 1 apart.

  The two assumptions only pay off together.  Integrality gives a unit gap between distinct
  fitness values; the range bound says there are at most B + 1 values in total, hence at most B
  improving steps.  With an unbounded range the unit gap certifies nothing.
-/

-- @problem_imports

import Leanec4.Common
import Leanec4.RandomSearch
import Leanec4.Mutation

-- @problem_binding

-- =========================================================================
-- THE VALUE RANGE OF AN INSTANCE:  B = n^c,  c ≥ 1 a constant of the class.
-- =========================================================================
-- `c` is deliberately OPAQUE: only `one_le_rangeExp` escapes, so every statement about the class
-- is uniform in `c` and no proof can be closed by computing with the particular value fixed here.
-- To retarget the class, change the witness inside `rangeExpImpl` (and nothing else).
opaque rangeExpImpl : {k : ℕ // 1 ≤ k} := ⟨2, by norm_num⟩

/-- The exponent `c ≥ 1` of the range bound `B = n^c`. -/
def rangeExp : ℕ := rangeExpImpl.val

lemma one_le_rangeExp : 1 ≤ rangeExp := rangeExpImpl.property

/-- `B = n^c`: the uniform upper bound on the values an instance may take. -/
def rangeBound (n : PNat) : ℕ := (n : ℕ) ^ rangeExp

lemma rangeBound_pos (n : PNat) : 0 < rangeBound n := Nat.pos_pow_of_pos _ n.pos

lemma one_le_rangeBound (n : PNat) : (1:ℝ) ≤ (rangeBound n : ℝ) := by
  exact_mod_cast rangeBound_pos n

/-- `n ≤ B`, because `c ≥ 1`.  This is what keeps `onemax` inside the class. -/
lemma n_le_rangeBound (n : PNat) : (n:ℝ) ≤ (rangeBound n : ℝ) := by
  have : (n:ℕ) ≤ rangeBound n := Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp one_le_rangeExp) _
  exact_mod_cast this

/-- The cast form, for `push_cast`-style rearrangement. -/
lemma rangeBound_cast (n : PNat) : ((rangeBound n : ℕ) : ℝ) = (n:ℝ) ^ rangeExp := by
  unfold rangeBound; push_cast; ring

def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y

/-- `f` is integer-valued: it is real-valued, as the framework requires, but every value it
    takes is the image of an integer. -/
def isIntegerValued (n : PNat) (f : Bitstring n → ℝ) : Prop :=
  ∀ x : Bitstring n, ∃ k : ℤ, f x = (k : ℝ)

lemma onemaxIsSubmodular (n : PNat) : isSubmodular n onemax := by
  intro x y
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

lemma onemaxIsIntegerValued (n : PNat) : isIntegerValued n onemax := by
  intro x
  have key : ∀ s : Finset (Fin n), ∃ k : ℤ, ∑ i ∈ s, bool_to_real (getBit x i) = (k : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨k, hk⟩ := ih
        cases hb : getBit x a with
        | false => exact ⟨k, by rw [Finset.sum_insert ha, hk, hb]; simp [bool_to_real]⟩
        | true  => exact ⟨k + 1, by rw [Finset.sum_insert ha, hk, hb]; simp [bool_to_real, add_comm]⟩
  exact key Finset.univ

lemma onemaxBounds (n : PNat) : (∀ x : Bitstring n, 0 ≤ onemax x) ∧ (∀ x : Bitstring n, onemax x ≤ (rangeBound n : ℝ)) ∧ (∃ x : Bitstring n, onemax x = 0) := by
  refine ⟨onemax_lb, ?_, ?_⟩
  · intro x
    exact le_trans (onemax_ub x) (n_le_rangeBound n)
  · exact ⟨all_zeros_bitstring n, onemax_all_zeros n⟩

abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := (Bitstring n → ℝ)
  Instances := { f  : Bitstring n → ℝ | isSubmodular n f ∧ isIntegerValued n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ (rangeBound n : ℝ)) ∧ ∃ x , f x = 0}
  nonempty := by
    exact ⟨onemax, onemaxIsSubmodular n, onemaxIsIntegerValued n, onemaxBounds n⟩

  F f x := - (f.val x)

  measurable := by exact fun i ⦃t⦄ a => trivial

def problemWitness (n : PNat) : (problemClass n).Instances := by
  use onemax
  simp only [Set.mem_setOf_eq]
  exact ⟨onemaxIsSubmodular n, onemaxIsIntegerValued n, onemaxBounds n⟩

lemma submod_optimality (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) ↔ f.val x = 0 := by
      obtain ⟨_, h2⟩ := f.property
      obtain ⟨_, lb, _, opt⟩ := h2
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
  have := f.property.2.2.1 x; show -(f.val x) ≤ 0; linarith

lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    -(rangeBound n : ℝ) ≤ (problemClass n).F f x := by
  have := f.property.2.2.2.1 x; show -(rangeBound n : ℝ) ≤ -(f.val x); linarith

-- INTEGRALITY of the instance, and of the objective
lemma submod_int_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℤ, f.val x = (k : ℝ) := f.property.2.1 x

lemma submod_F_int (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℤ, (problemClass n).F f x = (k : ℝ) := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  refine ⟨-k, ?_⟩
  show -(f.val x) = ((-k : ℤ) : ℝ)
  rw [hk]; push_cast; ring

-- f takes its values in {0, 1, …, B}
lemma submod_nat_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℕ, f.val x = (k : ℝ) ∧ k ≤ rangeBound n := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  have hlb : (0:ℝ) ≤ (k:ℝ) := hk ▸ f.property.2.2.1 x
  have hub : (k:ℝ) ≤ (rangeBound n : ℝ) := hk ▸ f.property.2.2.2.1 x
  have hk0 : (0:ℤ) ≤ k := by exact_mod_cast hlb
  have hkn : k ≤ (rangeBound n : ℤ) := by exact_mod_cast hub
  refine ⟨k.toNat, ?_, ?_⟩
  · rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  · exact Int.toNat_le.mpr hkn

-- INTEGRALITY, in the form a drift argument wants it: the fitness of a non-optimal point is
-- bounded away from the optimal fitness by a whole unit.
lemma submod_one_le_of_ne_zero (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n)
    (h : f.val x ≠ 0) : 1 ≤ f.val x := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  have hnn : (0:ℝ) ≤ (k:ℝ) := hk ▸ f.property.2.2.1 x
  have hk0 : (0:ℤ) ≤ k := by exact_mod_cast hnn
  have hkne : k ≠ 0 := by
    intro h0; exact h (by rw [hk, h0]; norm_num)
  have : (1:ℤ) ≤ k := by omega
  have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast this
  rw [hk]; exact this

lemma submod_F_le_neg_one_of_not_optimal (n : PNat) (f : (problemClass n).Instances)
    (x : Bitstring n) (h : ¬ ∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) :
    (problemClass n).F f x ≤ -1 := by
  have hne : f.val x ≠ 0 := fun hx => h ((submod_optimality n f x).mpr hx)
  have := submod_one_le_of_ne_zero n f x hne
  show -(f.val x) ≤ -1; linarith

-- any two DISTINCT objective values are at least 1 apart
lemma submod_F_gap (n : PNat) (f : (problemClass n).Instances) (x y : Bitstring n)
    (h : (problemClass n).F f x < (problemClass n).F f y) :
    (problemClass n).F f x + 1 ≤ (problemClass n).F f y := by
  obtain ⟨a, ha⟩ := submod_int_valued n f x
  obtain ⟨b, hb⟩ := submod_int_valued n f y
  have hxy : f.val y < f.val x := by
    have h' : -(f.val x) < -(f.val y) := h
    linarith
  have hba : (b:ℝ) < (a:ℝ) := by rw [ha, hb] at hxy; exact hxy
  have : b < a := by exact_mod_cast hba
  have h1 : (b:ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast this
  show -(f.val x) + 1 ≤ -(f.val y)
  rw [ha, hb]; linarith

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
-- The problem is submodular minimisation over INTEGER-VALUED functions of BOUNDED RANGE: for at
-- least one x the value is 0, every value is at most B = n^c, and every value is an integer.
-- The constant c ≥ 1 is fixed for the whole class. The fitness function itself is real-valued, as
-- the framework requires; integrality is a side condition on the instance.
--
-- Note that this is a challenging problem domain where naive algorithmic designs, such as
-- elitist hill-climbing with a single individual, are unlikely to succeed.
-- Current efforts in designing efficient evolutionary algorithms for this problem are ongoing, so
-- your design must be innovative and well-justified. You need to carefully
-- consider the properties of submodular functions and how to exploit them in your algorithm design.
-- Note that the minimisatiof sub-modular functions is a well-studied problem in combinatorial optimisation
-- which allows for polynomial time algorithms.
--
-- The set of problem instances is defined as
--    { f  : Bitstring n → ℝ | isSubmodular n f ∧ isIntegerValued n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ (rangeBound n : ℝ)) ∧ ∃ x , f x = 0}
--
-- where we have defined
--
-- def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
--  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y
--
-- def isIntegerValued (n : PNat) (f : Bitstring n → ℝ) : Prop :=
--  ∀ x : Bitstring n, ∃ k : ℤ, f x = (k : ℝ)
--
-- def rangeExp : ℕ            -- the exponent c, a constant of the class, with 1 ≤ c
-- def rangeBound (n : PNat) : ℕ := (n : ℕ) ^ rangeExp     -- B = n^c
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
-- The range of the objective function is [-(rangeBound n : ℝ), 0], as shown by the following lemmas:
-- lemma submod_F_ub (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : (problemClass n).F f x ≤ 0
-- lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : -(rangeBound n : ℝ) ≤ (problemClass n).F f x
--
-- ⚠ `rangeExp` IS OPAQUE: c is a fixed but unspecified constant, so `rangeBound n` does NOT
--   reduce to a numeral and `decide` / `norm_num` / `rfl` will not evaluate it. Every argument
--   must be uniform in c. These are the only facts about it, and they are enough:
--     lemma one_le_rangeExp : 1 ≤ rangeExp
--     lemma rangeBound_pos (n : PNat) : 0 < rangeBound n
--     lemma one_le_rangeBound (n : PNat) : (1:ℝ) ≤ (rangeBound n : ℝ)
--     lemma n_le_rangeBound (n : PNat) : (n:ℝ) ≤ (rangeBound n : ℝ)
--     lemma rangeBound_cast (n : PNat) : ((rangeBound n : ℕ) : ℝ) = (n:ℝ) ^ rangeExp
--   In particular `rangeBound n` is strictly positive, so dividing by it is safe, and any
--   quantity derived from the objective and normalised by it lands in [0,1]. This block says what
--   is TRUE of the objective; it does not say what to build from it.
--
-- INTEGRALITY gives the objective a DISCRETE range: every value of F is an integer in
-- {-(rangeBound n), …, 0}, a non-optimal point has objective value at most -1, and two distinct
-- objective values are at least 1 apart. So there are at most rangeBound n + 1 fitness levels and
-- at most rangeBound n improving steps.
-- lemma submod_int_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℤ, f.val x = (k : ℝ)
-- lemma submod_F_int (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℤ, (problemClass n).F f x = (k : ℝ)
-- lemma submod_nat_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℕ, f.val x = (k : ℝ) ∧ k ≤ rangeBound n
-- lemma submod_one_le_of_ne_zero (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) (h : f.val x ≠ 0) : 1 ≤ f.val x
-- lemma submod_F_le_neg_one_of_not_optimal (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n)
--     (h : ¬ ∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) : (problemClass n).F f x ≤ -1
-- lemma submod_F_gap (n : PNat) (f : (problemClass n).Instances) (x y : Bitstring n)
--     (h : (problemClass n).F f x < (problemClass n).F f y) : (problemClass n).F f x + 1 ≤ (problemClass n).F f y
--
-- THE WITNESS is onemax, which is MINIMISED here, so its optimum is the ALL-ZEROS string (not the
-- all-ones string), with objective value 0. Its range only reaches n, well inside [0, n^c].
-- lemma submod_witness_eval (n : PNat) (x : Bitstring n) : (problemClass n).F (problemWitness n) x = -(onemax x)
-- lemma submod_witness_intermediate (n : PNat) : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
