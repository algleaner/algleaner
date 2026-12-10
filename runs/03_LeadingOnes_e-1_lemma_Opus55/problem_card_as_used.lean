-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- ABLATION CARD.  Same objective and same class as its sibling card `leadingones.lean`, with two
things removed:

  (1) EVERY NAME.  No identifier and no line of spliced prose names the problem or the classical
      notions involved.  This matters beyond the prompt: Lean error messages quote identifiers
      back to the model during repair, so a revealing name in the binding leaks even though the
      binding is never shown.  The `∑ i, ∏ j ∈ Finset.Iic i` shape is still visible in the
      definition — a deliberate choice, not an oversight; only the NAME is withheld, and a model
      may well recognise the objective from its definition.

      Decode table, for maintaining this file:

          Inst n         an instance: a hidden bitstring z and a hidden permutation p of positions
          permBitstring  reindex a bitstring's positions by a permutation
          value_v n x    the objective on one bitstring: how many true bits precede the first
                         false one, written in the algebraic form ∑ i, ∏ j ≤ i, x_j
          objClass n     the class: F i x = value_v (p-reindexing of (x XOR z))
          obj_*          facts stated about the objective F; obj_witness_* about problemWitness
          value_v_*      facts about value_v alone, at the level of bare bitstrings

      The three withheld facts that would give the game away carry letter names, so that an
      identifier quoted back in a Lean error message says nothing:

          value_v_fact_a  the value is the INDEX OF THE FIRST FALSE BIT — the level structure
          value_v_fact_b  flipping bit i of the all-ones string leaves value exactly i
          obj_fact_c      flipping bit j of the optimum leaves fitness exactly p⁻¹ j, so every
                          level 0 … n-1 is realised — but by a position the algorithm cannot see

  (2) EVERY DERIVED FACT.  The `@problem_facts` block carries only what the pipeline structurally
      needs: the objective's definition, the class, the witness arithmetic that Stage 9d's
      existential requires, and the optimality characterisation that Stage 9c is stated against.
      The RANGE bounds, the level structure (that the fitness is the index of the first wrong bit
      in the hidden order, hence that every value 0 … n−1 is realised by flipping one bit of the
      optimum), the all-correct evaluation and the response to a single bit flip are all
      WITHHELD — the point of this card is to find out whether the model derives them unaided.
      The level structure in particular is the whole content of a runtime analysis of this
      objective, and handing it over is handing over the answer.

  WHY THE PERMUTATION IS PART OF THE INSTANCE.  With an XOR shift alone the positions keep their
  identity, and the objective is solved in n queries by "flip the bit whose index equals the
  current fitness" — a decode-then-solve strategy that the pipeline explicitly exists to
  discourage, and one that makes the benchmark trivial.  Hiding the ORDER of the positions as well
  as their target values removes that shortcut: a one-bit flip at position j moves the fitness to
  a level determined by p⁻¹ j, which the algorithm cannot compute.  The optimum is unaffected —
  it is still `bitstringCompl z`, since a permutation fixes the all-ones string — so the
  optimality characterisation stays as simple as in the unpermuted class.

  The withheld lemmas are still PROVED below, immediately after the advertised ones and clearly
  marked, for two reasons: the card then compiles as a self-contained check that the advertised
  facts are consistent with the rest, and promoting any withheld fact back into the ablation is an
  edit to the facts block alone.  They are unadvertised, so the model is not told they exist.

  Nothing in this header comment is spliced: only text after the first `-- @<section>` header
  reaches the pipeline.

  Run with

    PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=lo ./goedel-human.sh
-/

-- @problem_imports

import Leanec4.Common
import Leanec4.RandomSearch
import Leanec4.Mutation

-- @problem_binding

/-- An instance on `Fin n`: a hidden bitstring and a hidden permutation of the positions. -/
structure Inst (n : PNat) where
  z : Bitstring n
  p : Equiv.Perm (Fin n)

/-- `permBitstring p x` — the bitstring whose bit at position `i` is the bit of `x` at `p i`. -/
def permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
  bitstring_ofFn (fun i => getBit x (p i))

lemma getBit_permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) (i : Fin n) :
    getBit (permBitstring p x) i = getBit x (p i) := getBit_ofFn _ _

lemma permBitstring_refl {n : ℕ} (x : Bitstring n) :
    permBitstring (Equiv.refl (Fin n)) x = x := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  rw [getBit_permBitstring]; rfl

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

/-- `value_v n x` — the objective on one bitstring. -/
def value_v (n : PNat) (x : Bitstring n) : ℝ :=
  ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)

abbrev objClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Inst n
  Instances := Set.univ
  nonempty := ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

  F i x := value_v n (permBitstring i.val.p (xorBitstring x i.val.z))

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.
abbrev problemClass (n : PNat) := objClass n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

-- ---------------------------------------------------------------------------------------------
-- Generic bitstring facts (nothing problem-specific; advertised as helpers).
-- ---------------------------------------------------------------------------------------------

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

lemma bool_to_real_le_one (b : Bool) : bool_to_real b ≤ 1 := by
  cases b <;> simp [bool_to_real]

-- ---------------------------------------------------------------------------------------------
-- Generic analytic facts (about real arithmetic; nothing problem-specific).  The only input is
-- `Real.add_one_le_exp : t + 1 ≤ exp t`.
-- ---------------------------------------------------------------------------------------------

/-- `1 - 1/r ≥ exp(-1/(r-1))`, from `exp t ≥ 1 + t` at `t = 1/(r-1)`. -/
lemma exp_neg_le_one_sub_inv (r : ℝ) (hr : 1 < r) :
    Real.exp (-(1 / (r - 1))) ≤ 1 - 1 / r := by
  have hr1 : (0:ℝ) < r - 1 := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have h1 : (1 / (r - 1)) + 1 ≤ Real.exp (1 / (r - 1)) := Real.add_one_le_exp _
  have h2 : (1 / (r - 1)) + 1 = r / (r - 1) := by field_simp
  have h3 : r / (r - 1) ≤ Real.exp (1 / (r - 1)) := by rw [← h2]; exact h1
  have h4 : (0:ℝ) < Real.exp (1 / (r - 1)) := Real.exp_pos _
  have hc : (0:ℝ) < 1 - 1 / r := by
    rw [sub_pos, div_lt_one hr0]; linarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff h4]
  calc (1:ℝ) = (1 - 1 / r) * (r / (r - 1)) := by field_simp
    _ ≤ (1 - 1 / r) * Real.exp (1 / (r - 1)) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hc)

/-- The same, raised to a natural power: `(1 - 1/r)^m ≥ exp(-m/(r-1))`. -/
lemma exp_neg_le_pow_one_sub_inv (r : ℝ) (hr : 1 < r) (m : ℕ) :
    Real.exp (-(m / (r - 1))) ≤ (1 - 1 / r) ^ m := by
  have hsplit : Real.exp (-(m / (r - 1))) = (Real.exp (-(1 / (r - 1)))) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hsplit]
  exact pow_le_pow_left (le_of_lt (Real.exp_pos _)) (exp_neg_le_one_sub_inv r hr) m

/-- `(1 - 1/r)^(n-1) ≥ exp(-r/n)`.  The hypothesis `n ≤ r` is REQUIRED, not a convenience: at
`r = 2, n = 100` the left side is 2⁻⁹⁹ and the right side is about 0.98.  At `r = n` the two sides
are `(1 - 1/n)^(n-1)` and `1/e`, which is the classical instance below. -/
lemma exp_neg_ratio_le_pow (n : PNat) (r : ℝ) (hr : 1 < r) (hnr : (n : ℝ) ≤ r) :
    Real.exp (-(r / n)) ≤ (1 - 1 / r) ^ ((n : ℕ) - 1) := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hr1 : (0:ℝ) < r - 1 := by linarith
  have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1n : (1:ℕ) ≤ (n : ℕ) := n.pos
    push_cast [Nat.cast_sub h1n]
    ring
  have hkey : ((n : ℝ) - 1) / (r - 1) ≤ r / n := by
    rw [div_le_div_iff hr1 hn0]
    nlinarith [hnr, hn0]
  calc Real.exp (-(r / n)) ≤ Real.exp (-(((n : ℝ) - 1) / (r - 1))) := by
        rw [Real.exp_le_exp]; linarith
    _ = Real.exp (-((((n : ℕ) - 1 : ℕ) : ℝ) / (r - 1))) := by rw [hcast]
    _ ≤ (1 - 1 / r) ^ ((n : ℕ) - 1) := exp_neg_le_pow_one_sub_inv r hr _

/-- The classical instance `r = n`: `(1 - 1/n)^(n-1) ≥ 1/e`. -/
lemma exp_neg_one_le_pow_one_sub_inv (n : PNat) (hn : 2 ≤ (n : ℕ)) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ ((n : ℕ) - 1) := by
  have hn1 : (1:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := exp_neg_ratio_le_pow n (n : ℝ) hn1 le_rfl
  have hn0 : ((n : ℝ)) ≠ 0 := by positivity
  rwa [div_self hn0] at h

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED.  Exactly these appear in the `@problem_facts` block below.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- The objective, unfolded.  `objClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma obj_F_eq (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F i x = value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := rfl

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- WITHHELD.  Proved so that this card is a self-contained consistency check, and so that any of
-- them can be promoted by editing the facts block alone.  NOT advertised: the ablation is about
-- whether the model derives these unaided.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

section Withheld

variable (n : PNat)

lemma value_v_term_nonneg (x : Bitstring n) (i : Fin n) :
    0 ≤ ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j) :=
  Finset.prod_nonneg (fun _ _ => bool_to_real_nonneg _)

lemma value_v_term_le_one (x : Bitstring n) (i : Fin n) :
    (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => bool_to_real_nonneg _) (fun _ _ => bool_to_real_le_one _)

lemma value_v_lb (x : Bitstring n) : 0 ≤ value_v n x :=
  Finset.sum_nonneg (fun i _ => value_v_term_nonneg n x i)

lemma value_v_ub (x : Bitstring n) : value_v n x ≤ n := by
  calc value_v n x ≤ ∑ _i : Fin n, (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => value_v_term_le_one n x i)
    _ = n := by simp

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_a (x : Bitstring n) (i : Fin n)
    (hlt : ∀ j : Fin n, j < i → getBit x j = true) (hi : getBit x i = false) :
    value_v n x = (i : ℕ) := by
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
  unfold value_v
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_b (i : Fin n) :
    value_v n (flipBit (all_ones_bitstring n) i) = (i : ℕ) := by
  refine value_v_fact_a n _ i (fun j hj => ?_) ?_
  · rw [getBit_flipBit_ne _ _ _ (ne_of_gt hj)]; exact all_ones_bitstring_i _ j
  · rw [getBit_flipBit_same, all_ones_bitstring_i]; rfl

/-- Withheld; see the decode table in this file's header. -/
lemma obj_fact_c (i : (problemClass n).Instances) (j : Fin n) :
    (problemClass n).F i (flipBit (bitstringCompl i.val.z) j) = (i.val.p.symm j : ℕ) := by
  rw [obj_F_eq, xor_flipBit, xor_complement, permBitstring_flipBit,
    (permBitstring_eq_all_ones_iff i.val.p (all_ones_bitstring n)).mpr rfl]
  exact value_v_fact_b n _

lemma obj_F_lb (i : (problemClass n).Instances) (x : Bitstring n) :
    0 ≤ (problemClass n).F i x := value_v_lb n _

lemma obj_F_ub (i : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F i x ≤ n := value_v_ub n _

end Withheld

-- Needed by the advertised optimality lemma below, so proved here; not advertised.
lemma value_v_all_true (n : PNat) (x : Bitstring n) (h : ∀ i, getBit x i = true) :
    value_v n x = n := by
  have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) = 1 := by
    intro k
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [h j]; simp [bool_to_real]
  unfold value_v
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

lemma value_v_all_ones (n : PNat) : value_v n (all_ones_bitstring n) = n :=
  value_v_all_true n _ (fun i => all_ones_bitstring_i _ i)

lemma value_v_eq_n_iff (n : PNat) (x : Bitstring n) :
    value_v n x = n ↔ x = all_ones_bitstring n := by
  constructor
  · intro h
    have key : ∀ i : Fin n, (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) = 1 := by
      intro i
      by_contra hne
      have hlt : value_v n x < (n:ℝ) := by
        have := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun k => ∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) (g := fun _ => (1:ℝ))
          (fun k _ => value_v_term_le_one n x k)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (value_v_term_le_one n x i) hne⟩
        simpa [value_v] using this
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
  · intro h; subst h; exact value_v_all_ones n

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED (continued): the Stage-9c optimality characterisation and the Stage-9d witness.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- OPTIMALITY: `x` is fitness-maximal iff it is the complement of the hidden bitstring.  The
hidden permutation does not move the optimum: it fixes the all-ones string. -/
lemma obj_optimality (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (problemClass n).F i y ≤ (problemClass n).F i x)
      ↔ x = bitstringCompl i.val.z := by
  constructor
  · intro h
    have h2 : (n:ℝ) ≤ value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := by
      calc (n:ℝ) = value_v n (all_ones_bitstring n) := (value_v_all_ones n).symm
        _ = value_v n (permBitstring i.val.p
              (xorBitstring (bitstringCompl i.val.z) i.val.z)) := by
              rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.p _).mpr rfl]
        _ ≤ value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := h (bitstringCompl i.val.z)
    have h4 : value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) = n :=
      le_antisymm (value_v_ub n _) h2
    have h5 : xorBitstring x i.val.z = all_ones_bitstring n :=
      (permBitstring_eq_all_ones_iff i.val.p _).mp ((value_v_eq_n_iff n _).mp h4)
    refine xor_bitstring_reduce x (bitstringCompl i.val.z) i.val.z ?_
    rw [h5, xor_complement]
  · intro h; subst h
    intro y
    show value_v n (permBitstring i.val.p (xorBitstring y i.val.z))
        ≤ value_v n (permBitstring i.val.p (xorBitstring (bitstringCompl i.val.z) i.val.z))
    rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.p _).mpr rfl, value_v_all_ones]
    exact value_v_ub n _

/-- On the witness both the shift and the reindexing are trivial, so the objective is
`value_v n x`. -/
lemma obj_witness_F (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = value_v n x := by
  rw [obj_F_eq]
  show value_v n (permBitstring (Equiv.refl (Fin n)) (xorBitstring x (all_zeros_bitstring n)))
      = value_v n x
  rw [permBitstring_refl, xor_bitstring_all_zeros]

/-- A point of strictly intermediate fitness on the witness: value `1`, strictly between the
value `0` at the all-zeros string and the value `n` at the optimum, once `n ≥ 2`. -/
lemma obj_witness_F_flip_zero (n : PNat) :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1 := by
  rw [obj_witness_F]
  unfold value_v
  rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
  · refine Finset.prod_eq_one (fun j hj => ?_)
    have hj0 : j = (⟨0, n.pos⟩ : Fin n) :=
      Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (Finset.mem_Iic.mp hj)))
    rw [hj0, getBit_flipBit_same, getBit_all_zeros]
    simp [bool_to_real]
  · intro k _ hk
    exact Finset.prod_eq_zero (Finset.mem_Iic.mpr le_rfl)
      (by rw [getBit_flipBit_ne _ _ _ (Ne.symm hk), getBit_all_zeros]; simp [bool_to_real])
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

-- @problem_facts
-- THE OBJECTIVE. The hidden instance carries TWO things: a bitstring z : Bitstring n and a
-- permutation p : Equiv.Perm (Fin n) of the positions. A search point is a bitstring
-- x : Bitstring n. We maximise, over x,
--   F i x := value_v n (permBitstring i.p (xorBitstring x i.z))                (a real number)
-- where
--   structure Inst (n : PNat) where
--     z : Bitstring n
--     p : Equiv.Perm (Fin n)
--   def permBitstring (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
--     bitstring_ofFn (fun i => getBit x (p i))
--   def value_v (n : PNat) (x : Bitstring n) : ℝ :=
--     ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)
-- and `bool_to_real b` is `1` for `true` and `0` for `false`.
--
-- BOTH COMPONENTS OF THE INSTANCE ARE HIDDEN. They are vocabulary for the ANALYSIS only, never
-- available to `query`/`step`, which observe fitness values alone. In particular the algorithm
-- cannot compute `p i` or `p.symm i` for any i: the ORDER in which positions matter to the
-- objective is not observable, only the fitness values it produces. An argument that has the
-- algorithm act on a particular position BECAUSE of where it sits in `p` is not implementable.
--
-- The class (`objClass n`) has
--   indexType := Inst n                       -- fields z, p
--   Instances := Set.univ                     -- EVERY (z, p) pair qualifies
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := objClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩
-- There is no further parameter and no extra typeclass: `n` is the only argument.
--
-- `(problemClass n).F i x` is DEFINITIONALLY the expression above (`objClass` and `problemClass`
-- are both `abbrev`s), so `rfl` and `show` see through it, and
--   lemma obj_F_eq (n) (i) (x) : F i x = value_v n (permBitstring i.val.p (xorBitstring x i.val.z))
-- is that equation as a rewrite rule. In term position write `i.val.z` and `i.val.p`, not `↑i`
-- (see the coercion warning above) — the length index is a metavariable there and a bare `↑i`
-- will hang. F abbreviates `(problemClass n).F` throughout this block.
--
-- OPTIMALITY (this is what Stage 9c's opt-iff is stated against):
--   lemma obj_optimality (n) (i : (problemClass n).Instances) (x : Bitstring n) :
--     (∀ y : Bitstring n, F i y ≤ F i x) ↔ x = bitstringCompl i.val.z
-- Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any statement
-- about the query being optimal into an equation between bitstrings in one step. The permutation
-- does not appear: it fixes the all-ones string, so it does not move the optimum.
--   ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--     lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--     argument needs a single named optimum does not survive a change of problem, so prefer a
--     zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--
-- THE WITNESS. On `problemWitness n` both the shift and the reindexing are trivial, so the
-- objective is `value_v n x`:
--   lemma obj_witness_F (n) (x) : F (problemWitness n) x = value_v n x
-- and a point of strictly intermediate fitness on it, for the Stage-9d existential:
--   lemma obj_witness_F_flip_zero (n) :
--     F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1
-- ⚠ The witness is ONE instance and its permutation is the identity. Nothing else in the class
--   has that shape, so a fact proved about the witness is not a fact about the class.
--
-- GENERIC HELPERS (about bitstrings, not about this objective):
--   `getBit_permBitstring (p) (x) (i) : getBit (permBitstring p x) i = getBit x (p i)`
--   `permBitstring_refl (x) : permBitstring (Equiv.refl (Fin n)) x = x`
--   `permBitstring_eq_all_ones_iff (p) (x) :
--       permBitstring p x = all_ones_bitstring n ↔ x = all_ones_bitstring n`
--   `permBitstring_flipBit (p) (x) (i) :
--       permBitstring p (flipBit x i) = flipBit (permBitstring p x) (p.symm i)`
--   `getBit_xorBitstring (x y) (i) : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)`
--   `getBit_flipBit_same (x) (i) : getBit (flipBit x i) i = ! getBit x i`
--   `getBit_flipBit_ne (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j`
--   `getBit_ofFn (f) (i) : getBit (bitstring_ofFn f) i = f i`
--   `xor_flipBit (y z) (i) : xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i`
--   `xor_complement (x) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n`
--   `xor_bitstring_all_zeros (x) : xorBitstring x (all_zeros_bitstring n) = x`
--   `xor_bitstring_reduce (x y z) (h : xorBitstring x z = xorBitstring y z) : x = y`
--   `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`
--   `bool_to_real_nonneg (b) : 0 ≤ bool_to_real b`
--   `bool_to_real_le_one (b) : bool_to_real b ≤ 1`
--   `all_ones_bitstring_i (n) (i) : getBit (all_ones_bitstring n) i = true`
--   `getBit_all_zeros (n) (i) : getBit (all_zeros_bitstring n) i = false`
--
-- GENERIC ANALYTIC HELPERS (about real arithmetic; nothing to do with this objective). These are
-- the usual route from a per-draw probability to a bound that survives being raised to a power —
-- the only analytic input is `Real.add_one_le_exp : t + 1 ≤ Real.exp t`:
--   `exp_neg_le_one_sub_inv (r) (hr : 1 < r) : Real.exp (-(1/(r-1))) ≤ 1 - 1/r`
--   `exp_neg_le_pow_one_sub_inv (r) (hr : 1 < r) (m : ℕ) :
--       Real.exp (-(m/(r-1))) ≤ (1 - 1/r)^m`
--   `exp_neg_ratio_le_pow (n) (r) (hr : 1 < r) (hnr : (n:ℝ) ≤ r) :
--       Real.exp (-(r/n)) ≤ (1 - 1/r)^(n-1)`
--   `exp_neg_one_le_pow_one_sub_inv (n) (hn : 2 ≤ (n:ℕ)) :
--       Real.exp (-1) ≤ (1 - 1/(n:ℝ))^(n-1)`
--   ⚠ `exp_neg_ratio_le_pow` NEEDS `(n:ℝ) ≤ r`: at r = 2, n = 100 the left side is 2⁻⁹⁹ and the
--     right side is about 0.98, so the inequality is false without it. The last lemma is the
--     r = n instance, and is the one that applies to a per-bit rate of 1/n.
--
-- THAT IS THE COMPLETE LIST OF SUPPLIED FACTS ABOUT THIS OBJECTIVE. Anything else you need about
-- it — how F ranges, what its possible values are, how F responds to a single bit flip, which
-- search points realise which values, what role the permutation plays — is TRUE BUT NOT GIVEN,
-- and you must state and prove it yourself from the definitions above before using it.
