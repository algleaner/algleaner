-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  PROBLEM CARD — LeadingOnes under a hidden permutation of the positions.

  Applied to a pipeline file by `--problem leadingones`.

  An instance is a PAIR: a hidden bitstring z and a hidden permutation p of the positions. The
  objective is the LeadingOnes value of the p-reindexing of x XOR z, i.e. the length of the longest
  prefix — IN THE HIDDEN ORDER p — on which x agrees with the complement of z.

  WHY THE PERMUTATION IS PART OF THE INSTANCE. With an XOR shift alone the positions keep their
  identity, and the objective is solved in n queries by "flip the bit whose index equals the
  current fitness": the fitness value itself names the position to change next. That is a
  decode-then-solve strategy of exactly the kind the pipeline exists to discourage, and it makes
  the benchmark trivial. Hiding the ORDER of the positions as well as their target values removes
  the shortcut — a one-bit flip at position j moves the fitness to the level p⁻¹ j, which the
  algorithm cannot compute. The optimum is unaffected: a permutation fixes the all-ones string, so
  it is still `bitstringCompl z`, and the optimality characterisation stays as simple as in the
  unpermuted class.

  `lo.lean` is the ablation sibling of this card: same objective and same class, with the names
  and all the derived facts withheld.
-/

-- @problem_imports

import Leanec4.Common
import Leanec4.RandomSearch
import Leanec4.Mutation

-- @problem_binding

/-- An instance: a hidden target bitstring and a hidden permutation of the positions. -/
structure LeadingOnesInstance (n : PNat) where
  z : Bitstring n
  perm : Equiv.Perm (Fin n)

/-- `permBitstring p x` — the bitstring whose bit at position `i` is the bit of `x` at `p i`. -/
def permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
  bitstring_ofFn (fun i => getBit x (p i))

lemma getBit_permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) (i : Fin n) :
    getBit (permBitstring p x) i = getBit x (p i) := getBit_ofFn _ _

lemma permBitstring_refl {n : ℕ} (x : Bitstring n) :
    permBitstring (Equiv.refl (Fin n)) x = x := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  rw [getBit_permBitstring]; rfl

/-- A permutation fixes the all-ones string, and only the all-ones string maps to it. -/
lemma permBitstring_eq_all_ones_iff {n : PNat} (p : Equiv.Perm (Fin n)) (x : Bitstring n) :
    permBitstring p x = all_ones_bitstring n ↔ x = all_ones_bitstring n := by
  constructor
  · intro h
    refine (bitstring_ext_iff _ _).mp (fun j => ?_)
    have := congrArg (fun y => getBit y (p.symm j)) h
    simp only [getBit_permBitstring, Equiv.apply_symm_apply] at this
    simp [this, all_ones_bitstring_i]
  · intro h; subst h
    refine (bitstring_ext_iff _ _).mp (fun j => ?_)
    rw [getBit_permBitstring, all_ones_bitstring_i, all_ones_bitstring_i]

/-- A bit flip at position `i` becomes a bit flip at position `p⁻¹ i` after reindexing. -/
lemma permBitstring_flipBit {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) (i : Fin n) :
    permBitstring p (flipBit x i) = flipBit (permBitstring p x) (p.symm i) := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  by_cases h : p.symm i = j
  · subst h
    simp [getBit_permBitstring, getBit_flipBit_same]
  · have hij : i ≠ p j := by
      intro hc; exact h (by rw [hc, Equiv.symm_apply_apply])
    rw [getBit_permBitstring, getBit_flipBit_ne _ _ _ hij, getBit_flipBit_ne _ _ _ h,
      getBit_permBitstring]

/-- A bit flip commutes with an XOR shift. -/
lemma xor_flipBit {n : ℕ} (y z : Bitstring n) (i : Fin n) :
    xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  by_cases h : i = j
  · subst h
    rw [getBit_xorBitstring, getBit_flipBit_same, getBit_flipBit_same, getBit_xorBitstring]
    cases getBit y i <;> cases getBit z i <;> rfl
  · rw [getBit_xorBitstring, getBit_flipBit_ne _ _ _ h, getBit_flipBit_ne _ _ _ h,
      getBit_xorBitstring]

/-- LeadingOnes: the length of the leading all-ones prefix of `x`, written in the standard
    algebraic form `∑ i, ∏ j ≤ i, x j`, so that each summand is 1 exactly while the prefix
    survives and 0 once it has been broken. -/
def leadingones (n : PNat) (x : Bitstring n) : ℝ :=
  ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)

lemma bool_to_real_le_one (b : Bool) : bool_to_real b ≤ 1 := by
  cases b <;> simp [bool_to_real]

lemma leadingones_term_nonneg (n : PNat) (x : Bitstring n) (i : Fin n) :
    0 ≤ ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j) :=
  Finset.prod_nonneg (fun _ _ => bool_to_real_nonneg _)

lemma leadingones_term_le_one (n : PNat) (x : Bitstring n) (i : Fin n) :
    (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => bool_to_real_nonneg _) (fun _ _ => bool_to_real_le_one _)

-- RANGE
lemma leadingones_lb (n : PNat) (x : Bitstring n) : 0 ≤ leadingones n x :=
  Finset.sum_nonneg (fun i _ => leadingones_term_nonneg n x i)

lemma leadingones_ub (n : PNat) (x : Bitstring n) : leadingones n x ≤ n := by
  calc leadingones n x ≤ ∑ _i : Fin n, (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => leadingones_term_le_one n x i)
    _ = n := by simp

-- THE PREFIX STRUCTURE: the value is the index of the first zero bit.
lemma leadingones_eq_of_first_false (n : PNat) (x : Bitstring n) (i : Fin n)
    (hlt : ∀ j : Fin n, j < i → getBit x j = true) (hi : getBit x i = false) :
    leadingones n x = (i : ℕ) := by
  have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit x j))
      = if k ∈ Finset.Iio i then 1 else 0 := by
    intro k
    by_cases hk : k < i
    · rw [if_pos (Finset.mem_Iio.mpr hk)]
      refine Finset.prod_eq_one (fun j hj => ?_)
      rw [hlt j (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hk)]
      simp [bool_to_real]
    · rw [if_neg (by simpa [Finset.mem_Iio] using hk)]
      exact Finset.prod_eq_zero (Finset.mem_Iic.mpr (not_lt.mp hk))
        (by rw [hi]; simp [bool_to_real])
  unfold leadingones
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]

lemma leadingones_all_true (n : PNat) (x : Bitstring n) (h : ∀ i, getBit x i = true) :
    leadingones n x = n := by
  have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) = 1 := by
    intro k
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [h j]; simp [bool_to_real]
  unfold leadingones
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

lemma leadingones_all_ones (n : PNat) : leadingones n (all_ones_bitstring n) = n :=
  leadingones_all_true n _ (fun i => all_ones_bitstring_i _ i)

-- Only the all-ones string has value n.
lemma leadingones_eq_n_iff (n : PNat) (x : Bitstring n) :
    leadingones n x = n ↔ x = all_ones_bitstring n := by
  constructor
  · intro h
    have key : ∀ i : Fin n, (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) = 1 := by
      intro i
      by_contra hne
      have hlt : leadingones n x < (n:ℝ) := by
        have := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun k => ∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) (g := fun _ => (1:ℝ))
          (fun k _ => leadingones_term_le_one n x k)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (leadingones_term_le_one n x i) hne⟩
        simpa [leadingones] using this
      rw [h] at hlt; exact lt_irrefl _ hlt
    have hall : ∀ i, getBit x i = true := by
      intro i
      by_contra hb
      have hfalse : getBit x i = false := by simpa using hb
      have hzero : (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Iic.mpr le_rfl) (by rw [hfalse]; simp [bool_to_real])
      rw [key i] at hzero; norm_num at hzero
    exact (bitstring_ext_iff x (all_ones_bitstring n)).mp
      (fun i => by rw [hall i, all_ones_bitstring_i])
  · intro h; subst h; exact leadingones_all_ones n

-- Flipping bit i of the all-ones string leaves value exactly i.
lemma leadingones_flip_all_ones (n : PNat) (i : Fin n) :
    leadingones n (flipBit (all_ones_bitstring n) i) = (i : ℕ) := by
  refine leadingones_eq_of_first_false n _ i (fun j hj => ?_) ?_
  · rw [getBit_flipBit_ne _ _ _ (ne_of_gt hj)]; exact all_ones_bitstring_i _ j
  · rw [getBit_flipBit_same, all_ones_bitstring_i]; rfl

abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := LeadingOnesInstance n
  Instances := Set.univ
  nonempty := ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

  F i x := leadingones n (permBitstring i.val.perm (xorBitstring x i.val.z))

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

-- RANGE of the objective
lemma leadingones_F_lb (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    0 ≤ (problemClass n).F i x := leadingones_lb n _

lemma leadingones_F_ub (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F i x ≤ n := leadingones_ub n _

-- OPTIMALITY: the optimum is unique and is `bitstringCompl z`; the permutation does not move it.
lemma leadingones_class_optimality (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (problemClass n).F i y ≤ (problemClass n).F i x)
      ↔ x = bitstringCompl i.val.z := by
  constructor
  · intro h
    have h2 : (n:ℝ) ≤ leadingones n (permBitstring i.val.perm (xorBitstring x i.val.z)) := by
      calc (n:ℝ) = leadingones n (all_ones_bitstring n) := (leadingones_all_ones n).symm
        _ = leadingones n (permBitstring i.val.perm
              (xorBitstring (bitstringCompl i.val.z) i.val.z)) := by
              rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.perm _).mpr rfl]
        _ ≤ leadingones n (permBitstring i.val.perm (xorBitstring x i.val.z)) :=
              h (bitstringCompl i.val.z)
    have h4 : leadingones n (permBitstring i.val.perm (xorBitstring x i.val.z)) = n :=
      le_antisymm (leadingones_ub n _) h2
    have h5 : xorBitstring x i.val.z = all_ones_bitstring n :=
      (permBitstring_eq_all_ones_iff i.val.perm _).mp ((leadingones_eq_n_iff n _).mp h4)
    refine xor_bitstring_reduce x (bitstringCompl i.val.z) i.val.z ?_
    rw [h5, xor_complement]
  · intro h; subst h
    intro y
    show leadingones n (permBitstring i.val.perm (xorBitstring y i.val.z))
        ≤ leadingones n (permBitstring i.val.perm
            (xorBitstring (bitstringCompl i.val.z) i.val.z))
    rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.perm _).mpr rfl, leadingones_all_ones]
    exact leadingones_ub n _

/-- A SEARCH POINT OF EVERY FITNESS LEVEL — but the level of a one-bit flip is decided by the
HIDDEN permutation: flipping bit `j` of the optimum gives fitness `p⁻¹ j`. -/
lemma leadingones_level (n : PNat) (i : (problemClass n).Instances) (j : Fin n) :
    (problemClass n).F i (flipBit (bitstringCompl i.val.z) j) = (i.val.perm.symm j : ℕ) := by
  show leadingones n (permBitstring i.val.perm
      (xorBitstring (flipBit (bitstringCompl i.val.z) j) i.val.z)) = (i.val.perm.symm j : ℕ)
  rw [xor_flipBit, xor_complement, permBitstring_flipBit,
    (permBitstring_eq_all_ones_iff i.val.perm (all_ones_bitstring n)).mpr rfl]
  exact leadingones_flip_all_ones n _

-- the WITNESS: both the shift and the reindexing are trivial there
lemma leadingones_witness_eval (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = leadingones n x := by
  show leadingones n (permBitstring (Equiv.refl (Fin n)) (xorBitstring x (all_zeros_bitstring n)))
      = leadingones n x
  rw [permBitstring_refl, xor_bitstring_all_zeros]

-- a point of INTERMEDIATE fitness, for Stage 9d
lemma leadingones_witness_intermediate (n : PNat) (i : Fin n) :
    (problemClass n).F (problemWitness n) (flipBit (all_ones_bitstring n) i) = (i : ℕ) := by
  rw [leadingones_witness_eval]
  exact leadingones_flip_all_ones n i

-- @problem_facts
-- THIS RUN'S PROBLEM IS LEADINGONES UNDER A HIDDEN PERMUTATION OF THE POSITIONS. An instance is a
-- PAIR: a bitstring z and a permutation p of the positions, both hidden. We maximise, over
-- x : Bitstring n, the length of the leading all-ones prefix — IN THE HIDDEN ORDER p — of
-- x XOR z:
--   structure LeadingOnesInstance (n : PNat) where
--     z : Bitstring n
--     perm : Equiv.Perm (Fin n)
--   def permBitstring (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
--     bitstring_ofFn (fun i => getBit x (p i))
--   def leadingones (n : PNat) (x : Bitstring n) : ℝ :=
--     ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)
--   abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
--     indexType := LeadingOnesInstance n       -- fields z, perm
--     Instances := Set.univ                    -- EVERY (z, perm) pair qualifies
--     F i x     := leadingones n (permBitstring i.val.perm (xorBitstring x i.val.z))
--     -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩
--
-- BOTH COMPONENTS OF THE INSTANCE ARE HIDDEN. They are vocabulary for the ANALYSIS only, never
-- available to `query`/`step`, which observe fitness values alone. In particular the algorithm
-- cannot compute `p i` or `p.symm i`: the ORDER in which positions matter to the objective is not
-- observable, only the fitness values it produces. An argument that has the algorithm act on a
-- particular position BECAUSE of where it sits in `p` is not implementable. (Without the
-- permutation the objective would be solved in n queries by flipping the bit whose index equals
-- the current fitness; that is exactly the shortcut the permutation closes.)
--
-- HOW THIS DIFFERS FROM A SUM-OF-BITS OBJECTIVE: the summand for index i is 1 exactly while every
-- bit up to i is correct, and 0 from the first wrong bit onwards. So the fitness is the index of
-- the FIRST wrong bit in the hidden order, the bits beyond it are invisible to the objective, and
-- one bit flip can change the fitness by much more than 1 (correcting the first wrong bit reveals
-- however many already-correct bits follow it). A quantity that counts wrong bits is NOT this
-- objective.
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE:
--  · `(problemClass n).F i x` is DEFINITIONALLY `leadingones n (permBitstring i.val.perm
--    (xorBitstring x i.val.z))` (`problemClass` is an `abbrev`, hence reducible): BOTH `rfl` AND
--    `simp [problemClass]` close that equation. `show` also works, and is what you want when a
--    `rw` cannot see through the projection. In TERM position write `i.val.z` / `i.val.perm`, not
--    a bare `↑i` — the length index is a metavariable there and `↑i` will hang.
--  · RANGE:  lemma leadingones_lb (n) (x) : 0 ≤ leadingones n x
--            lemma leadingones_ub (n) (x) : leadingones n x ≤ n
--    and the same two bounds stated on the objective itself:
--            lemma leadingones_F_lb (n) (i) (x) : 0 ≤ (problemClass n).F i x
--            lemma leadingones_F_ub (n) (i) (x) : (problemClass n).F i x ≤ n
--    So `(problemClass n).F i x ∈ [0, n]` for every x, and any quantity you derive from the
--    objective and normalise by n lands in [0,1]. This block says what is TRUE of the objective;
--    it does not say what to build from it.
--  · THE FITNESS IS THE INDEX OF THE FIRST WRONG BIT IN THE HIDDEN ORDER:
--      lemma leadingones_eq_of_first_false (n) (x : Bitstring n) (i : Fin n)
--        (hlt : ∀ j : Fin n, j < i → getBit x j = true) (hi : getBit x i = false) :
--        leadingones n x = (i : ℕ)
--    applied to the reindexed string `permBitstring i.val.perm (xorBitstring x i.val.z)`; use
--    `getBit_permBitstring` and `getBit_xorBitstring` to turn one of its bits into a bit of x and
--    a bit of z at the permuted position.
--  · INTEGRALITY: the objective takes only the values 0, 1, …, n, so distinct fitness values are
--    at least 1 apart. `leadingones_eq_of_first_false` and `leadingones_all_true` give the value
--    as a cast natural number in every case.
--      lemma leadingones_all_true (n) (x) (h : ∀ i, getBit x i = true) : leadingones n x = n
--  · OPTIMALITY: the optimum is UNIQUE and is `bitstringCompl z` — the permutation fixes the
--    all-ones string, so it does not move the optimum:
--      lemma leadingones_class_optimality (n) (i : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y : Bitstring n, ((problemClass n).F i) y ≤ ((problemClass n).F i) x)
--          ↔ x = bitstringCompl i.val.z
--    Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any
--    statement about the query being optimal into an equation between bitstrings in one step.
--    ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--      lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--      argument needs a single named optimum does not survive a change of problem, so prefer a
--      zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--  · A SEARCH POINT OF EVERY FITNESS LEVEL, AT A POSITION THE ALGORITHM CANNOT SEE: flipping bit
--    j of the optimum has fitness exactly `p⁻¹ j`, so every level 0, 1, …, n−1 is realised by an
--    explicit point — but WHICH level a given flip reaches depends on the hidden permutation.
--      lemma leadingones_level (n) (i : (problemClass n).Instances) (j : Fin n) :
--        (problemClass n).F i (flipBit (bitstringCompl i.val.z) j) = (i.val.perm.symm j : ℕ)
--    For the witness, whose permutation is the identity and whose optimum is the all-ones string:
--      lemma leadingones_witness_eval (n) (x) : F (problemWitness n) x = leadingones n x
--      lemma leadingones_witness_intermediate (n) (i : Fin n) :
--        F (problemWitness n) (flipBit (all_ones_bitstring n) i) = (i : ℕ)
--    ⚠ The witness is ONE instance and its permutation is the identity. Nothing else in the class
--      has that shape, so a fact proved about the witness is not a fact about the class.
--  · REINDEXING AND FLIPPING, which is how a fact about a concrete bitstring is carried to an
--    arbitrary instance:
--      lemma getBit_permBitstring (p) (x) (i) : getBit (permBitstring p x) i = getBit x (p i)
--      lemma permBitstring_refl (x) : permBitstring (Equiv.refl (Fin n)) x = x
--      lemma permBitstring_eq_all_ones_iff (p) (x) :
--        permBitstring p x = all_ones_bitstring n ↔ x = all_ones_bitstring n
--      lemma permBitstring_flipBit (p) (x) (i) :
--        permBitstring p (flipBit x i) = flipBit (permBitstring p x) (p.symm i)
--      lemma xor_flipBit (y z) (i) :
--        xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i
