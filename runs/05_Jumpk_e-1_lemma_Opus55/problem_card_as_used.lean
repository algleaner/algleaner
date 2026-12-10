-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- ABLATION CARD — VARIANT OF `jump_k.lean` CARRYING THE EXPONENTIAL INEQUALITY.

  Identical to `jump_k.lean` in every respect — same objective, same class, same opaque constant,
  same advertised/withheld split — except that it additionally advertises the generic analytic
  facts built on `1 - 1/r ≥ exp(-1/(r-1))`, exactly as `lo.lean` does.  They are about real
  arithmetic alone, say nothing about the objective, and so do not weaken the ablation; the pair
  (`jump_k`, `jump_k_exp`) isolates what handing the model that inequality is worth.

  Written to the same discipline as `wcvc.lean` and `lo.lean`: the objective is
given, the derived facts are not.

  (1) EVERY NAME.  No identifier and no line of spliced prose names the problem or the classical
      notions involved.  This matters beyond the prompt: Lean error messages quote identifiers
      back to the model during repair, so a revealing name in the binding leaks even though the
      binding is never shown.  The two-branch shape is of course visible in the definition — that
      is the objective, and it cannot be withheld; only the NAME is withheld, and a model may well
      recognise the objective from its definition.

      Decode table, for maintaining this file:

          param_k        the constant k of the class, k ≥ 2, OPAQUE (see below)
          value_v n x    the objective on one bitstring: onemax x + k on the low region and at the
                         top, and n - onemax x on the deceptive region just below the top
          objClass n     the class: an instance hides a bitstring z, and F z x = value_v (x XOR z)
          obj_*          facts stated about the objective F; obj_witness_* about problemWitness
          value_v_*      facts about value_v alone, at the level of bare bitstrings

      The withheld facts that would give the game away carry letter names, so that an identifier
      quoted back in a Lean error message says nothing:

          value_v_fact_a  the value on the low region: onemax x ≤ n - k → value = k + onemax x
          value_v_fact_b  the value on the deceptive region, and that it is at most k there
          value_v_fact_c  the range: 0 ≤ value ≤ k + n, with k + n attained only at all-ones
          value_v_fact_d  a point of the low region at its top, from which the optimum is exactly
                          k bit flips away and every nearer point is worse

  (2) EVERY DERIVED FACT.  The `@problem_facts` block carries only what the pipeline structurally
      needs: the objective's definition, the class, the constant and its one usable property, the
      witness arithmetic that Stage 9d's existential requires, and the optimality characterisation
      that Stage 9c is stated against.  The RANGE, the per-branch evaluation, the width of the
      deceptive region and the k-bit-flip structure are WITHHELD — the point of this card is to
      find out whether the model derives them unaided.

  (3) k IS A CONSTANT OF THE CLASS, AND IT IS OPAQUE.  The pipeline contract fixes the arity of
      `problemClass` at `(n : PNat)`, so k cannot be an extra argument; it is fixed here instead.
      Only `two_le_param_k` escapes the `opaque`, so every proof is uniform in k and none can be
      closed by computing with the particular value fixed below.  To retarget the class, change
      the witness inside `param_kImpl` (and nothing else).  k ≥ 2 rather than k ≥ 1 because at
      k = 1 the deceptive region is empty and the objective collapses to a shifted bit count —
      and, concretely, because the Stage-9d point advertised below is then the worst point rather
      than an intermediate one.

  The withheld lemmas are still PROVED below, immediately after the advertised ones and clearly
  marked, for two reasons: the card then compiles as a self-contained check that the advertised
  facts are consistent with the rest, and promoting any withheld fact back into the ablation is an
  edit to the facts block alone.  They are unadvertised, so the model is not told they exist.

  Nothing in this header comment is spliced: only text after the first `-- @<section>` header
  reaches the pipeline.

  Run with

    PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=jump_k_exp ./goedel-human.sh
-/

-- @problem_imports

import Leanec4.Common
import Leanec4.OnePlusOne
import Leanec4.RandomSearch
import Leanec4.Mutation

-- @problem_binding

-- The objective branches on a real comparison, so it is noncomputable.  (The pipeline preamble is
-- already inside a `noncomputable section`; this inner one keeps the card standalone-compilable.)
noncomputable section

-- =========================================================================
-- THE CONSTANT k OF THE CLASS.  k ≥ 2, fixed, and opaque.
-- =========================================================================
opaque param_kImpl : {k : ℕ // 2 ≤ k} := ⟨2, by norm_num⟩

/-- The constant `k` of the class. -/
def param_k : ℕ := param_kImpl.val

lemma two_le_param_k : 2 ≤ param_k := param_kImpl.property

lemma param_k_pos : 0 < param_k := lt_of_lt_of_le (by norm_num) two_le_param_k

lemma one_lt_param_k_real : (1:ℝ) < (param_k : ℝ) := by
  have : (2:ℕ) ≤ param_k := two_le_param_k
  have : (2:ℝ) ≤ (param_k : ℝ) := by exact_mod_cast this
  linarith

/-- `value_v n x` — the objective on one bitstring. -/
noncomputable def value_v (n : PNat) (x : Bitstring n) : ℝ :=
  if onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  then (param_k : ℝ) + onemax x
  else (n : ℝ) - onemax x

abbrev objClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n
  nonempty := by
    apply Set.nonempty_of_mem
    exact allBitstrings_mem (all_ones_bitstring ↑n)

  F z x := value_v n (xorBitstring x z)

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.  k is a constant of the class, not a further argument.
abbrev problemClass (n : PNat) := objClass n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩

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
lemma obj_F_eq (n : PNat) (z : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F z x = value_v n (xorBitstring x z.val) := rfl

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- WITHHELD.  Proved so that this card is a self-contained consistency check, and so that any of
-- them can be promoted by editing the facts block alone.  NOT advertised.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_a (n : PNat) (x : Bitstring n)
    (h : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n) :
    value_v n x = (param_k : ℝ) + onemax x := by
  unfold value_v; rw [if_pos h]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_b (n : PNat) (x : Bitstring n)
    (h : ¬ (onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n)) :
    value_v n x = (n : ℝ) - onemax x ∧ value_v n x ≤ (param_k : ℝ) := by
  have hv : value_v n x = (n : ℝ) - onemax x := by unfold value_v; rw [if_neg h]
  refine ⟨hv, ?_⟩
  push_neg at h
  obtain ⟨hreg, -⟩ := h
  have hcast : ((n : ℝ) - (param_k : ℝ)) ≤ ((n - param_k : ℕ) : ℝ) := by
    rcases le_or_lt (param_k : ℕ) (n : ℕ) with hle | hlt
    · rw [Nat.cast_sub hle]
    · have h1 : ((n : ℝ) - (param_k : ℝ)) ≤ 0 := by
        have : (n : ℝ) ≤ (param_k : ℝ) := by exact_mod_cast le_of_lt hlt
        linarith
      exact le_trans h1 (Nat.cast_nonneg _)
  rw [hv]; linarith

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_all_ones (n : PNat) : value_v n (all_ones_bitstring n) = (param_k : ℝ) + n := by
  rw [value_v_fact_a n _ (Or.inr (onemax_all_ones n)), onemax_all_ones]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_c (n : PNat) (x : Bitstring n) :
    0 ≤ value_v n x ∧ value_v n x ≤ (param_k : ℝ) + n := by
  by_cases h : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  · rw [value_v_fact_a n x h]
    exact ⟨by linarith [onemax_lb x, (Nat.cast_nonneg (α := ℝ) param_k)],
           by linarith [onemax_ub x]⟩
  · obtain ⟨hv, hle⟩ := value_v_fact_b n x h
    refine ⟨by rw [hv]; linarith [onemax_ub x], ?_⟩
    have : (0:ℝ) ≤ (param_k : ℝ) := Nat.cast_nonneg _
    linarith [onemax_lb x, hv ▸ hle]

/-- Withheld: every non-optimal point is strictly below the all-ones value. -/
lemma value_v_lt_of_ne (n : PNat) (x : Bitstring n) (h : x ≠ all_ones_bitstring n) :
    value_v n x < (param_k : ℝ) + n := by
  have hfalse : ∃ i, getBit x i = false := by
    by_contra hc
    push_neg at hc
    exact h ((bitstring_ext_iff x (all_ones_bitstring n)).mp
      (fun i => by rw [all_ones_bitstring_i]; simpa using hc i))
  have hub : onemax x ≤ (n : ℝ) - 1 := onemax_non_opt_cond3 x hfalse
  by_cases hb : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  · rw [value_v_fact_a n x hb]; linarith
  · obtain ⟨_, hle⟩ := value_v_fact_b n x hb
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    linarith

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED (continued): the Stage-9c optimality characterisation and the Stage-9d witness.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- OPTIMALITY: `x` is fitness-maximal iff it is the complement of the hidden bitstring. -/
lemma obj_optimality (n : PNat) (z : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ x = bitstringCompl z.val := by
  constructor
  · intro h
    have hmax : (param_k : ℝ) + n ≤ value_v n (xorBitstring x z.val) := by
      calc (param_k : ℝ) + n = value_v n (all_ones_bitstring n) := (value_v_all_ones n).symm
        _ = value_v n (xorBitstring (bitstringCompl z.val) z.val) := by rw [xor_complement]
        _ ≤ value_v n (xorBitstring x z.val) := h (bitstringCompl z.val)
    have heq : xorBitstring x z.val = all_ones_bitstring n := by
      by_contra hne
      exact absurd hmax (not_le.mpr (value_v_lt_of_ne n _ hne))
    refine xor_bitstring_reduce x (bitstringCompl z.val) z.val ?_
    rw [heq, xor_complement]
  · intro h; subst h
    intro y
    show value_v n (xorBitstring y z.val)
        ≤ value_v n (xorBitstring (bitstringCompl z.val) z.val)
    rw [xor_complement, value_v_all_ones]
    by_cases hy : xorBitstring y z.val = all_ones_bitstring n
    · rw [hy, value_v_all_ones]
    · exact le_of_lt (value_v_lt_of_ne n _ hy)

/-- On the witness the shift is trivial, so the objective is `value_v n x`. -/
lemma obj_witness_F (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = value_v n x := by
  rw [obj_F_eq]
  show value_v n (xorBitstring x (all_zeros_bitstring n)) = value_v n x
  rw [xor_bitstring_all_zeros]

/-- A point of strictly intermediate fitness on the witness, for the Stage-9d existential: the
all-zeros string has value exactly `k`, which is `> 0` and `< k + n`, the value at the optimum. -/
lemma obj_witness_F_zeros (n : PNat) :
    (problemClass n).F (problemWitness n) (all_zeros_bitstring n) = (param_k : ℝ) := by
  rw [obj_witness_F, value_v_fact_a n _ (Or.inl ?_), onemax_all_zeros]
  · ring
  · rw [onemax_all_zeros]; exact Nat.cast_nonneg _

end

-- @problem_facts
-- THE OBJECTIVE. The hidden instance z is a bitstring of length n. A search point is a bitstring
-- x : Bitstring n. We maximise, over x,
--   F z x := value_v n (xorBitstring x z)                                    (a real number)
-- where, writing `onemax y` for the number of true bits of y,
--   noncomputable def value_v (n : PNat) (x : Bitstring n) : ℝ :=
--     if onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
--     then (param_k : ℝ) + onemax x
--     else (n : ℝ) - onemax x
-- The instance is HIDDEN: it is vocabulary for the ANALYSIS only, never available to
-- `query`/`step`, which observe fitness values alone.
--
-- THE CONSTANT k. `param_k : ℕ` is a constant of the class — the same value for every n and every
-- instance — and it is OPAQUE: it does NOT reduce to a numeral, so `decide`, `norm_num`, `rfl`
-- and `simp` will not evaluate it, and `(n - param_k : ℕ)` is TRUNCATED natural subtraction. Every
-- argument must be uniform in k. This is the only fact about it you are given, and it is enough:
--   lemma two_le_param_k : 2 ≤ param_k
-- Cast it into ℝ with `Nat.cast_le` / `exact_mod_cast` when you need `(2:ℝ) ≤ (param_k:ℝ)`;
-- `Nat.cast_nonneg param_k` gives `0 ≤ (param_k:ℝ)`. Nothing relates k to n: for small n the
-- truncation bites, and an argument that needs `k ≤ n` must carry that hypothesis itself.
--
-- The class (`objClass n`) has
--   indexType := Bitstring n
--   Instances := allBitstrings n              -- ALL bitstrings of length n qualify
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := objClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
-- There is no further parameter and no extra typeclass: `n` is the only argument.
--
-- `(problemClass n).F z x` is DEFINITIONALLY the expression above (`objClass` and `problemClass`
-- are both `abbrev`s), so `rfl` and `show` see through it, and
--   lemma obj_F_eq (n) (z) (x) : F z x = value_v n (xorBitstring x z.val)
-- is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
-- warning above) — the length index is a metavariable there and the bare `↑z` will hang.
-- F abbreviates `(problemClass n).F` throughout this block. To evaluate `value_v` at a point you
-- must first decide which branch that point is in; `unfold value_v` then `rw [if_pos …]` /
-- `rw [if_neg …]` is the way in.
--
-- OPTIMALITY (this is what Stage 9c's opt-iff is stated against):
--   lemma obj_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--     (∀ y : Bitstring n, F z y ≤ F z x) ↔ x = bitstringCompl z.val
-- Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any statement
-- about the query being optimal into an equation between bitstrings in one step.
--   ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--     lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--     argument needs a single named optimum does not survive a change of problem, so prefer a
--     zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--
-- THE WITNESS. On `problemWitness n` the shift is trivial, so the objective is `value_v n x`:
--   lemma obj_witness_F (n) (x) : F (problemWitness n) x = value_v n x
-- and a point of strictly intermediate fitness on it, for the Stage-9d existential:
--   lemma obj_witness_F_zeros (n) : F (problemWitness n) (all_zeros_bitstring n) = (param_k : ℝ)
--
-- GENERIC HELPERS (about bitstrings, not about this objective):
--   `onemax_lb (x) : 0 ≤ onemax x`
--   `onemax_ub (x) : onemax x ≤ n`
--   `onemax_all_ones (n) : onemax (all_ones_bitstring n) = n`
--   `onemax_all_zeros (n) : onemax (all_zeros_bitstring n) = 0`
--   `onemax_eq_n_iff (n) (x) : onemax x = n ↔ x = all_ones_bitstring n`
--   `onemax_non_opt_cond3 (x) (h : ∃ i, getBit x i = false) : onemax x ≤ (n:ℝ) - 1`
--   `getBit_xorBitstring (x y) (i) : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)`
--   `getBit_flipBit_same (x) (i) : getBit (flipBit x i) i = ! getBit x i`
--   `getBit_flipBit_ne (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j`
--   `xor_flipBit (y z) (i) : xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i`
--   `xor_complement (x) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n`
--   `xor_bitstring_all_zeros (x) : xorBitstring x (all_zeros_bitstring n) = x`
--   `xor_bitstring_reduce (x y z) (h : xorBitstring x z = xorBitstring y z) : x = y`
--   `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`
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
--
-- THAT IS THE COMPLETE LIST OF SUPPLIED FACTS ABOUT THIS OBJECTIVE. Anything else you need about
-- it — how F ranges, what it evaluates to on each branch, how large the region below the top is,
-- how F responds to a single bit flip, which points are reachable from which — is TRUE BUT NOT
-- GIVEN, and you must state and prove it yourself from the definition above before using it.
