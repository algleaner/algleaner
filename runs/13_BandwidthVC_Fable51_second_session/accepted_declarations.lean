-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

abbrev Alg1State (n : PNat) : Type := Bitstring n × Bool × Bitstring n × ℝ

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx) := state
  let (cb, cf) :=
    if isInitialised then
      (if fx' ≥ fx then (x', fx') else (x, fx))
    else
      (x', fx')
  -- alg1_bias n cb cf, inlined: per-bit flip rate of the mask read off the incumbent cb and its fitness cf.
  -- Non-cover phase (cf < -n): chosen bits drop with rate 1/(n+1)^2, unchosen bits are added with rate 1/2.
  -- Cover phase (cf ≥ -n): every bit flips with rate 1/(n+1).
  let biasVec : Fin n → ENNReal :=
    fun i => if cf < -((n:ℕ):ℝ)
             then (if getBit cb i then 1 / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2)
             else 1 / ((n:ENNReal) + 1)
  let nextQuery := xorBitstring cb (rand_bits_of_rand2_vec n biasVec rand)
  (nextQuery, true, cb, cf)






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  -- 0. XOR of the incumbent with the sampled mask: a function out of the countable type Bitstring n × Bitstring n
  try any_goals (refine (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (Measurable.prod_mk ?_ ?_) <;> (try measurable_tuple) <;> (try measurable_proj))
  -- 1. the state-dependent-bias sampler (the bias lambda is index-split by measurable_tuple)
  try any_goals (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  -- 2. getBit reads of the (post-selection) incumbent inside the bias lambda
  try any_goals (refine (measurable_getBit _).comp ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  -- 3. leftovers: selection-`if` projections and plain projections
  try any_goals (measurable_tuple <;> (try measurable_proj))
  all_goals measurable_proj





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, best, fbest⟩ := state
  -- Feed back f := fbest: then `fbest ≥ fbest` holds, so BOTH selection branches keep the current
  -- query q as the incumbent (cb = q, cf = fbest). The mask is XOR-composed with q, so the seed
  -- for target x is xorBitstring q x (CASE A: all per-bit rates are constants < 1).
  refine ⟨rand_of_bitstring n (xorBitstring q x), fbest, ?_⟩
  have hlt : ∀ (b : Bitstring n) (fb : ℝ) (i : Fin n),
      (if fb < -((n:ℕ):ℝ) then (if getBit b i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) < 1 := by
    intro b fb i
    have h1 : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := one_div_succ_lt_one n
    have hle : (n:ENNReal) + 1 ≤ ((n:ENNReal) + 1) * ((n:ENNReal) + 1) := by
      first
        | exact le_mul_of_one_le_left (zero_le _) le_add_self
        | exact le_mul_of_one_le_right (zero_le _) le_add_self
        | exact le_self_mul_of_one_le le_add_self
    have hsq : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 :=
      lt_of_le_of_lt (ENNReal.div_le_div_left hle 1) h1
    have hhalf : (1:ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    split_ifs <;> assumption
  -- bit-level identity: q ⊕ (q ⊕ x) = x
  have hxor : ∀ (a b : Bitstring n), xorBitstring a (xorBitstring a b) = b := by
    intro a b
    first
      | exact xor_bitstring_xxy a b
      | exact xor_bitstring_xxy
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp only [getBit_xorBitstring]; cases getBit a i <;> cases getBit b i <;> rfl)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring])
  -- the per-bit rate vector at the incumbent (q, fbest)
  have hps : ∀ i : Fin n, (fun i : Fin n => if fbest < -((n:ℕ):ℝ) then (if getBit q i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) i < 1 :=
    fun i => hlt q fbest i
  -- What one step does at this state with f := fbest, in both cases of the flag.
  have hstep : algorithm1_step n (rand_of_bitstring n (xorBitstring q x), (q, isInit, best, fbest), fbest)
      = (xorBitstring q (rand_bits_of_rand2_vec n (fun i : Fin n => if fbest < -((n:ℕ):ℝ) then (if getBit q i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) (rand_of_bitstring n (xorBitstring q x))), true, q, fbest) := by
    cases isInit
    · -- not initialised: the current query becomes the incumbent unconditionally
      first
        | rfl
        | (unfold algorithm1_step; simp only [Bool.false_eq_true, if_false, ite_false, ↓reduceIte])
        | (unfold algorithm1_step; simp)
    · -- initialised: `fbest ≥ fbest` holds, so the current query is kept
      first
        | (unfold algorithm1_step; simp only [if_pos (show fbest ≥ fbest from le_refl fbest), eq_self_iff_true, if_true, ite_true, ↓reduceIte])
        | (unfold algorithm1_step; simp only [ge_iff_le, le_refl, eq_self_iff_true, if_true, ite_true, ↓reduceIte])
        | (unfold algorithm1_step; simp only [ge_iff_le, le_refl, eq_self_iff_true, if_true, ite_true, ↓reduceIte, Prod.mk.injEq, and_self])
        | (unfold algorithm1_step; simp)
        | rfl
      -- whatever is left is a `Decidable.rec … (instDecidableEqBool true true)` that reduces by whnf
      all_goals (first | rfl | exact rfl | (simp only []; rfl) | skip)
  rw [hstep]
  show xorBitstring q (rand_bits_of_rand2_vec n (fun i : Fin n => if fbest < -((n:ℕ):ℝ) then (if getBit q i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) (rand_of_bitstring n (xorBitstring q x))) = x
  rw [rand_inverse_vec n _ hps]
  exact hxor q x





lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, isInit, best, fbest⟩ := state
  -- all per-bit rates are constants < 1 (CASE A)
  have hlt : ∀ (b : Bitstring n) (fb : ℝ) (i : Fin n),
      (if fb < -((n:ℕ):ℝ) then (if getBit b i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) < 1 := by
    intro b fb i
    have h1 : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := one_div_succ_lt_one n
    have hle : (n:ENNReal) + 1 ≤ ((n:ENNReal) + 1) * ((n:ENNReal) + 1) := by
      first
        | exact le_mul_of_one_le_left (zero_le _) le_add_self
        | exact le_mul_of_one_le_right (zero_le _) le_add_self
        | exact le_self_mul_of_one_le le_add_self
    have hsq : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 :=
      lt_of_le_of_lt (ENNReal.div_le_div_left hle 1) h1
    have hhalf : (1:ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
    split_ifs <;> assumption
  -- bit-level identity: a ⊕ (a ⊕ b) = b
  have hxor : ∀ (a b : Bitstring n), xorBitstring a (xorBitstring a b) = b := by
    intro a b
    first
      | exact xor_bitstring_xxy a b
      | exact xor_bitstring_xxy
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp only [getBit_xorBitstring]; cases getBit a i <;> cases getBit b i <;> rfl)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring])
  -- Generic inversion: once the step is known to be "XOR the incumbent (cb, cf) with the mask",
  -- the seeds for the targets all_zeros / all_ones are xorBitstring cb all_zeros / all_ones.
  have key : ∀ (cb : Bitstring n) (cf : ℝ),
      (∀ rand : (ℕ → Set.Icc (0:ℝ) 1), algorithm1_step n (rand, (q, isInit, best, fbest), f)
        = (xorBitstring cb (rand_bits_of_rand2_vec n (fun i : Fin n => if cf < -((n:ℕ):ℝ) then (if getBit cb i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2) else 1 / ((n:ENNReal) + 1)) rand), true, cb, cf)) →
      ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
        algorithm1_query n (algorithm1_step n (rand1, (q, isInit, best, fbest), f)) ≠
        algorithm1_query n (algorithm1_step n (rand2, (q, isInit, best, fbest), f)) := by
    intro cb cf hstep
    refine ⟨rand_of_bitstring n (xorBitstring cb (all_zeros_bitstring n)),
            rand_of_bitstring n (xorBitstring cb (all_ones_bitstring n)), ?_⟩
    rw [hstep, hstep]
    unfold algorithm1_query
    rw [rand_inverse_vec n _ (fun i => hlt cb cf i), rand_inverse_vec n _ (fun i => hlt cb cf i), hxor, hxor]
    exact (all_ones_ne_all_zeros n).symm
  cases isInit with
  | false =>
    -- not initialised: the current query q (with fitness f) becomes the incumbent unconditionally
    refine key q f (fun rand => ?_)
    first
      | rfl
      | (unfold algorithm1_step; simp only [Bool.false_eq_true, if_false, ite_false, ↓reduceIte])
      | (unfold algorithm1_step; simp)
  | true =>
    by_cases hf : f ≥ fbest
    · -- accepted: incumbent becomes (q, f)
      refine key q f (fun rand => ?_)
      first
        | (unfold algorithm1_step; simp only [if_pos hf, eq_self_iff_true, if_true, ite_true, ↓reduceIte])
        | (unfold algorithm1_step; simp only [if_pos hf, eq_self_iff_true, if_true, ite_true, ↓reduceIte, Prod.mk.injEq, and_self])
        | (unfold algorithm1_step; simp [hf])
        | rfl
      all_goals (first | rfl | exact rfl | (simp only []; rfl) | skip)
    · -- rejected: incumbent stays (best, fbest)
      refine key best fbest (fun rand => ?_)
      first
        | (unfold algorithm1_step; simp only [if_neg hf, eq_self_iff_true, if_true, ite_true, ↓reduceIte])
        | (unfold algorithm1_step; simp only [if_neg hf, eq_self_iff_true, if_true, ite_true, ↓reduceIte, Prod.mk.injEq, and_self])
        | (unfold algorithm1_step; simp [hf])
        | rfl
      all_goals (first | rfl | exact rfl | (simp only []; rfl) | skip)


/-- The constantly-1 random seed: rand_const_one i = 1 for every i.  Used as the witness rand
    in the shortcut lemma `not_rs_corollary1` below. -/
def rand_const_one (_: ℕ) := (1 : Set.Icc (0:ℝ) 1)

/-- Shortcut witness: rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n (every
    threshold 1 ≤ 0.5 fails, so every bit samples to 0).  Consequently, if the algorithm under
    rand_const_one and zero fitness produces any bitstring OTHER than all_zeros, the triple
    (rand_const_one, state, f = 0) is already a valid witness for
    algorithm1_not_random_search. -/
lemma not_rs_corollary1 (n : PNat)
  ( state : Alg1State n )
  ( hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state )
  ( h : algorithm1_query n (algorithm1_step n ((rand_const_one, state, 0)))
      ≠ all_zeros_bitstring n ) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  refine ⟨rand_const_one, state, 0, hreach, ?_⟩
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  rw [hz]
  exact h


lemma algorithm1_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  -- the cover-phase rate 1/(n+1) differs from 1/2, so some rand separates the two samplers
  have hp_lt : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := one_div_succ_lt_one n
  have hhalf : (1:ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hne : (1:ENNReal) / ((n:ENNReal) + 1) ≠ 1/2 := one_div_succ_ne_half n n_gt_two
  obtain ⟨rand, hrand⟩ :=
    rand_bits_of_rand2_neq n ((1:ENNReal) / ((n:ENNReal) + 1)) (1/2) hne (le_of_lt hp_lt) (le_of_lt hhalf)
  -- witness state: the init state seeded so that its first query is all_zeros; with f = 0 the
  -- first step makes (all_zeros, 0) the incumbent (cover phase), so the next query is the
  -- 1/(n+1)-rate draw XOR all_zeros, i.e. the 1/(n+1)-rate draw itself.
  refine ⟨rand, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), 0,
          ReachableState.base _, ?_⟩
  have hq0 : rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)) = all_zeros_bitstring n :=
    rand_inverse' n _
  have hzero_xor : ∀ y : Bitstring n, xorBitstring (all_zeros_bitstring n) y = y := by
    intro y
    first
      | exact xor_bitstring_all_zeros y
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp only [getBit_xorBitstring, getBit_all_zeros]; cases getBit y i <;> rfl)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring, getBit_all_zeros])
  have hnotlt : ¬ ((0:ℝ) < -((n:ℕ):ℝ)) := by
    have : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
    linarith
  -- one step from the init state (flag = false: the current query becomes the incumbent), with the
  -- real-comparison `if` of the bias left intact so that the equation is definitional
  have hstep : algorithm1_step n (rand, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), 0)
      = (xorBitstring (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)))
            (rand_bits_of_rand2_vec n
              (fun i : Fin n => if (0:ℝ) < -((n:ℕ):ℝ)
                 then (if getBit (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n))) i
                       then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2)
                 else 1 / ((n:ENNReal) + 1)) rand),
         true, rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)), (0:ℝ)) := by
    first
      | rfl
      | exact rfl
      | (unfold algorithm1_step algorithm1_init; simp only [Bool.false_eq_true, if_false, ite_false, ↓reduceIte])
      | (unfold algorithm1_step algorithm1_init; simp)
    all_goals (first | rfl | exact rfl | skip)
  rw [hstep]
  unfold algorithm1_query
  rw [hq0, hzero_xor]
  simp only [if_neg hnotlt, rand_bits_of_rand2_vec_const]
  exact hrand





lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  -- rand' separates the cover-phase rate 1/(n+1) from the non-cover rate 1/2 on unchosen bits
  have hp_lt : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := one_div_succ_lt_one n
  have hhalf : (1:ENNReal) / 2 < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  have hne : (1:ENNReal) / ((n:ENNReal) + 1) ≠ 1/2 := one_div_succ_ne_half n n_gt_two
  obtain ⟨rand', hrand⟩ :=
    rand_bits_of_rand2_neq n ((1:ENNReal) / ((n:ENNReal) + 1)) (1/2) hne (le_of_lt hp_lt) (le_of_lt hhalf)
  have hq0 : rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)) = all_zeros_bitstring n :=
    rand_inverse' n _
  have hzero_xor : ∀ y : Bitstring n, xorBitstring (all_zeros_bitstring n) y = y := by
    intro y
    first
      | exact xor_bitstring_all_zeros y
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp only [getBit_xorBitstring, getBit_all_zeros]; cases getBit y i <;> rfl)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring, getBit_all_zeros])
  have hn0 : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  -- f1 = 0 (incumbent read as a cover), f2 = -(n+1) (read as a non-cover); f = -(n+2) is rejected by both
  have hf1 : ¬ ((-(((n:ℕ):ℝ) + 2)) ≥ (0:ℝ)) := by intro h; linarith
  have hf2 : ¬ ((-(((n:ℕ):ℝ) + 2)) ≥ -(((n:ℕ):ℝ) + 1)) := by intro h; linarith
  have hlt1 : ¬ ((0:ℝ) < -((n:ℕ):ℝ)) := by intro h; linarith
  have hlt2 : -(((n:ℕ):ℝ) + 1) < -((n:ℕ):ℝ) := by linarith
  -- STEP 1 from the (all_zeros-seeded) init state: flag = false, so (q₀, fx) becomes the incumbent.
  have hstep1 : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (fx : ℝ),
      algorithm1_step n (rand, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), fx)
      = (xorBitstring (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)))
            (rand_bits_of_rand2_vec n
              (fun i : Fin n => if fx < -((n:ℕ):ℝ)
                 then (if getBit (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n))) i
                       then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2)
                 else 1 / ((n:ENNReal) + 1)) rand),
         true, rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)), fx) := by
    intro rand fx
    first
      | rfl
      | exact rfl
      | (unfold algorithm1_step algorithm1_init; simp only [Bool.false_eq_true, if_false, ite_false, ↓reduceIte])
      | (unfold algorithm1_step algorithm1_init; simp)
    all_goals (first | rfl | exact rfl | skip)
  -- STEP 2 at an initialised state whose incumbent is (q₀, fx), with a REJECTED fitness f: the
  -- incumbent is kept, so the query is the mask at (q₀, fx) XOR q₀.
  have hstep2 : ∀ (X : Bitstring n) (fx : ℝ), ¬ ((-(((n:ℕ):ℝ) + 2)) ≥ fx) →
      algorithm1_step n (rand', (X, true, rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)), fx), -(((n:ℕ):ℝ) + 2))
      = (xorBitstring (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)))
            (rand_bits_of_rand2_vec n
              (fun i : Fin n => if fx < -((n:ℕ):ℝ)
                 then (if getBit (rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n))) i
                       then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else 1/2)
                 else 1 / ((n:ENNReal) + 1)) rand'),
         true, rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_zeros_bitstring n)), fx) := by
    intro X fx hfx
    first
      | (unfold algorithm1_step; simp only [if_neg hfx, eq_self_iff_true, if_true, ite_true, ↓reduceIte])
      | (unfold algorithm1_step; simp only [if_neg hfx, eq_self_iff_true, if_true, ite_true, ↓reduceIte, Prod.mk.injEq, and_self])
      | (unfold algorithm1_step; simp [hfx])
      | rfl
    all_goals (first | rfl | exact rfl | (simp only []; rfl) | skip)
  refine ⟨algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), ReachableState.base _,
          rand', rand', (0:ℝ), -(((n:ℕ):ℝ) + 1), -(((n:ℕ):ℝ) + 2), ?_⟩
  rw [hstep1 rand' (0:ℝ), hstep1 rand' (-(((n:ℕ):ℝ) + 1))]
  rw [hstep2 _ (0:ℝ) hf1, hstep2 _ (-(((n:ℕ):ℝ) + 1)) hf2]
  unfold algorithm1_query
  rw [hq0]
  simp only [hzero_xor, if_neg hlt1, if_pos hlt2, getBit_all_zeros, Bool.false_eq_true, if_false,
    ite_false, ↓reduceIte, rand_bits_of_rand2_vec_const]
  exact hrand





lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  -- same nextQuery, different flag (query reads only .1)
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩
  first
    | exact ne_of_apply_ne (fun s => s.2.1) (by simp)
    | (intro h; have h' := congrArg (fun s : Alg1State n => s.2.1) h; exact Bool.noConfusion h')
    | simp




def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd






lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  first
    | (measurable_tuple; all_goals exact measurable_rand_bits_of_rand2 n (1/2))
    | (refine Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2)) ?_
       exact Measurable.prod_mk measurable_const (Measurable.prod_mk measurable_const measurable_const))
    | measurability
    | (apply Measurable.prod_mk <;> [exact measurable_rand_bits_of_rand2 n (1/2); measurability])





lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  first
    | exact measurable_fst
    | measurable_proj
    | exact m_nth 0




noncomputable abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg1State n
  instMState   := Alg1State_ms n
  instTState   := Alg1State_ts n
  instPMState  := Alg1State_pms n
  instBState   := Alg1State_borel n
  instSCTState := Alg1State_sct n
  query        := algorithm1_query n
  ms_query     := algorithm1_query_meas n
  init         := algorithm1_init n
  ms_init      := algorithm1_init_meas n
  step         := algorithm1_step n
  ms_step      := algorithm1_step_meas n


theorem algorithm1_type (n : PNat) :
    ((algorithm1 n : BlackBoxAlgorithm (Bitstring n)) = algorithm1 n) ∧
    ((algorithm1 n).State = Alg1State n) ∧
    ((algorithm1 n).query = algorithm1_query n) ∧
    ((algorithm1 n).step  = algorithm1_step n) :=
  ⟨rfl, rfl, rfl, rfl⟩





-- Expose instances so `Potential (problemClass n) (algorithm1 n)` and
-- `Measurable (potential1_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithm1_instMState (n : PNat) :
    MeasurableSpace (algorithm1 n).State := (algorithm1 n).instMState
private noncomputable instance algorithm1_instTState (n : PNat) :
    TopologicalSpace (algorithm1 n).State := (algorithm1 n).instTState
private noncomputable instance algorithm1_instBState (n : PNat) :
    BorelSpace (algorithm1 n).State := (algorithm1 n).instBState
private noncomputable instance algorithm1_instSCTState (n : PNat) :
    SecondCountableTopology (algorithm1 n).State := (algorithm1 n).instSCTState

/-- Potential (Stage-9a shortlist #1, "additive three-term deficit"):

  g z s = if (∀ y, F z y ≤ F z s.1) then 0
          else (1 + (if s.2.1 then 0 else 1) + (-(F z s.2.2.1)) / N) / 3,
  N := (n+1) * (k*n + 1).

ZERO SET: the outer guard is literally the statement "the QUERY s.1 is fitness-maximal", so g = 0
there; on every other state the else-branch is at least 1/3 > 0 (each summand is ≥ 0, since
-F ≥ 0 by vc_F_ub), so nothing but query-optimality can drive g to 0. The [LEARNED] incumbent
s.2.2.1 enters only through the non-negative deficit term, which the step drives down. -/
noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  @ite ℝ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z state.1)
    (Classical.propDecidable _)
    0
    ((1 + (if state.2.1 then (0:ℝ) else 1)
        + (-((problemClass n).F z state.2.2.1))
            / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1))) / 3)


lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  unfold potential1_fun
  have hub : (problemClass n).F z s.2.2.1 ≤ 0 := by
    first
      | exact vc_F_ub n z _
      | exact vc_F_ub z _
      | exact vc_F_ub _
      | exact vc_F_ub
      | exact vc_F_ub (x := s.2.2.1)
  have hN : (0:ℝ) < (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1) := by positivity
  have hd : 0 ≤ (-((problemClass n).F z s.2.2.1))
      / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1)) :=
    div_nonneg (by linarith) hN.le
  split_ifs <;> linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  unfold potential1_fun
  have hN : (0:ℝ) < (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1) := by positivity
  -- range lower bound: -F ≤ (n+1)*(k*n) + n
  have hlb : -((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ)) + ((n:ℕ):ℝ))
      ≤ (problemClass n).F z s.2.2.1 := by
    first
      | exact vc_F_lb n z s.2.2.1
      | exact vc_F_lb z s.2.2.1
      | exact vc_F_lb s.2.2.1
      | exact vc_F_lb
      | (have h := vc_F_lb n z s.2.2.1; push_cast at h ⊢; linarith)
      | (have h := vc_F_lb z s.2.2.1; push_cast at h ⊢; linarith)
      | (have h := vc_F_lb s.2.2.1; push_cast at h ⊢; linarith)
      | (have h := vc_F_lb (x := s.2.2.1); push_cast at h ⊢; linarith)
      | (have h := vc_F_lb n z s.2.2.1; push_cast at h ⊢; nlinarith)
      | (have h := vc_F_lb z s.2.2.1; push_cast at h ⊢; nlinarith)
  have hsplit : (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1)
      = (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ)) + ((n:ℕ):ℝ) + 1 := by ring
  have hkey : -((problemClass n).F z s.2.2.1)
      ≤ (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1) := by
    rw [hsplit]; linarith
  have hd : (-((problemClass n).F z s.2.2.1))
      / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1)) ≤ 1 := by
    rw [div_le_one hN]; exact hkey
  split_ifs <;> linarith





lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  unfold potential1_fun
  -- the else-branch is ≥ 1/3 > 0: every summand is non-negative
  have hub : (problemClass n).F z s.2.2.1 ≤ 0 := by
    first
      | exact vc_F_ub n z _
      | exact vc_F_ub z _
      | exact vc_F_ub _
      | exact vc_F_ub
      | exact vc_F_ub (x := s.2.2.1)
  have hN : (0:ℝ) < (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1) := by positivity
  have hd : 0 ≤ (-((problemClass n).F z s.2.2.1))
      / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1)) :=
    div_nonneg (by linarith) hN.le
  constructor
  · -- (→) g ≤ 0 forces the OPT branch, since the else-branch is strictly positive
    intro h
    by_contra hopt
    rw [if_neg hopt] at h
    split_ifs at h <;> linarith
  · -- (←) the guard is exactly query-optimality
    intro hopt
    exact le_of_eq (if_pos hopt)





lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  -- edgeless witness; query = one chosen vertex (F = -1, not optimal), flag = true,
  -- incumbent = all_zeros (F = 0): g = (1 + 0 + 0)/3 = 1/3.
  refine ⟨problemWitness n,
          ((flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, all_zeros_bitstring n, (0:ℝ)) :
            (algorithm1 n).State), ?_⟩
  have hz : (problemClass n).F (problemWitness n) (all_zeros_bitstring n) = 0 := by
    first
      | (rw [vc_witness_F]; simp [onemax_all_zeros])
      | (rw [vc_witness_F n]; simp [onemax_all_zeros])
      | simp [vc_witness_F, onemax_all_zeros]
      | (rw [vc_witness_F]; rw [(onemax_eq_zero_iff _).mpr rfl]; simp)
  have hflip : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
    first
      | exact vc_witness_F_flip_zero n
      | exact vc_witness_F_flip_zero
      | exact vc_witness_F_flip_zero (n := n)
      | (rw [vc_witness_F]; simp [onemax_flipBit_of_false, getBit_all_zeros, onemax_all_zeros])
  have hopt : ¬ (∀ y : Bitstring n, (problemClass n).F (problemWitness n) y ≤
      (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) := by
    intro h
    have h1 := h (all_zeros_bitstring n)
    rw [hz, hflip] at h1
    linarith
  -- the incumbent's fitness, stated on the literal projection so that `rw` matches the goal
  have hz' : (problemClass n).F (problemWitness n)
      (((flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, all_zeros_bitstring n, (0:ℝ)) :
        (algorithm1 n).State).2.2.1) = 0 := hz
  unfold potential1_fun
  rw [if_neg hopt]
  first
    | (rw [hz']; norm_num)
    | (simp only [hz']; norm_num)
    | (have hu : uncovered n bandwidthBound (problemWitness n).val (all_zeros_bitstring n) = 0 := by
         first
           | exact (vc_uncovered_eq_zero_iff).mpr (vc_witness_isCover _)
           | exact (vc_uncovered_eq_zero_iff _ _ _).mpr (vc_witness_isCover _)
           | (rw [vc_uncovered_eq_zero_iff]; exact vc_witness_isCover _)
           | (rw [vc_uncovered_eq_zero_iff]; exact vc_witness_isCover n _)
       have ho : onemax (all_zeros_bitstring n) = 0 := by
         first
           | exact onemax_all_zeros n
           | exact onemax_all_zeros
           | exact (onemax_eq_zero_iff _).mpr rfl
           | simp [onemax_all_zeros]
       norm_num [hu, ho])
    | (norm_num [hz, onemax_all_zeros, vc_witness_isCover, vc_uncovered_eq_zero_iff])





lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  -- (a) the query-optimality guard cuts out a measurable set: every subset of Bitstring n is
  --     measurable (⊤ σ-algebra / countable with measurable singletons), pulled back along s ↦ s.1
  have hS : MeasurableSet {x : Bitstring n |
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x} := by
    first
      | exact MeasurableSpace.measurableSet_top
      | exact (Set.to_countable _).measurableSet
      | exact MeasurableSet.of_discrete
      | trivial
      | exact measurable_from_top (MeasurableSet.of_discrete)
  have hP : MeasurableSet {s : (algorithm1 n).State |
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1} :=
    measurable_fst hS
  -- (b) the graded branch: Bool guard, real arithmetic, one fitness leaf at the incumbent
  have hh : Measurable (fun s : (algorithm1 n).State =>
      (1 + (if s.2.1 then (0:ℝ) else 1)
        + (-((problemClass n).F z s.2.2.1))
            / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1))) / 3) := by
    first
      | exact (measurable_of_countable (fun t : Bool × Bitstring n =>
            (1 + (if t.1 then (0:ℝ) else 1)
              + (-((problemClass n).F z t.2))
                  / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1))) / 3)).comp
          ((measurable_fst.comp measurable_snd).prod_mk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      | (measurable_tuple
         all_goals (first
           | (refine ((problemClass n).measurable z).comp ?_; measurable_proj)
           | (refine (measurable_from_top).comp ?_; measurable_proj)
           | (refine (measurable_of_countable _).comp ?_; measurable_proj)
           | measurable_proj))
      | (measurable_tuple <;> (refine ((problemClass n).measurable z).comp ?_ <;> measurable_proj))
  unfold potential1_fun
  first
    | exact Measurable.ite hP measurable_const hh
    | (refine Measurable.ite hP measurable_const ?_; exact hh)
    | exact (measurable_of_countable (fun t : Bitstring n × Bool × Bitstring n =>
          @ite ℝ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z t.1)
            (Classical.propDecidable _) 0
            ((1 + (if t.2.1 then (0:ℝ) else 1)
              + (-((problemClass n).F z t.2.2))
                  / ((((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1))) / 3))).comp
        (measurable_fst.prod_mk ((measurable_fst.comp measurable_snd).prod_mk
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))




noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n


theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := rfl







noncomputable def ε1  (n : PNat) : ℝ :=
  1 / (3 * (((n:ℕ):ℝ) + 1) * (((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) + 1))

noncomputable def pGood1  (n : PNat) : ℝ :=
  (1 / (((n:ℕ):ℝ) + 1)) ^ (n:ℕ)

noncomputable def pj1 (n : PNat) : ℝ :=
  (1 / ((((n:ℕ):ℝ) + 1) * (((n:ℕ):ℝ) + 1))) ^ (n:ℕ)
