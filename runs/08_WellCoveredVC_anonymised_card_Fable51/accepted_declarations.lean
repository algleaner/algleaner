-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × ℝ × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0,
   1 / (2 * (n:ℝ)), 1 / (2 * (n:ℝ)))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, rUp, rDown) := state
  -- elitist selection with the positive guard (C0), as in algorithm0
  let (best, fbest) :=
    if isInitialised then (if fx' ≥ fx then (x', fx') else (x, fx)) else (x', fx')
  -- polarity adaptation on an accepted offspring, driven by the direction of the change
  let (rUp', rDown') :=
    if isInitialised then
      (if fx' ≥ fx then
        (if onemax x' > onemax x then (2 * rUp, rDown / 2)
         else if onemax x' < onemax x then (rUp / 2, 2 * rDown)
         else (rUp, rDown))
       else (rUp, rDown))
    else (rUp, rDown)
  -- polarityRates inlined: per-bit flip rates clamped into [1/(4n), 1/(2n)] at the point of use;
  -- a 1-bit of `best` flips at rate rDown', a 0-bit at rate rUp'
  let ps : Fin n → ENNReal := fun i =>
    if getBit best i then
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) rDown'))
    else
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) rUp'))
  -- next query: incumbent XOR the polarity-biased full-support mask
  let nextQuery := xorBitstring best (rand_bits_of_rand2_vec n ps rand)
  (nextQuery, true, best, fbest, rUp', rDown')






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  -- 1. the nextQuery leaf: xorBitstring of the incumbent with the polarity-biased draw.
  any_goals
    (refine (measurable_of_countable
        (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp
        (Measurable.prod_mk ?_ ?_) <;> measurable_tuple)
  -- 2. the per-bit sampler with the state-dependent rate vector
  any_goals
    (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> measurable_tuple)
  -- 3. getBit reads of the incumbent (itself an `if` over stored state fields)
  any_goals (refine (measurable_getBit _).comp ?_ <;> measurable_tuple)
  -- 4. the onemax summands: bool_to_real (getBit <stored bitstring> i); bool_to_real is a
  --    function out of Bool (discrete), getBit is measurable_getBit, then a projection.
  any_goals
    (first
      | (refine (measurable_from_top (f := bool_to_real)).comp
            ((measurable_getBit _).comp ?_) <;> measurable_proj)
      | (refine (measurable_of_countable bool_to_real).comp
            ((measurable_getBit _).comp ?_) <;> measurable_proj)
      | (refine (measurable_of_finite bool_to_real).comp
            ((measurable_getBit _).comp ?_) <;> measurable_proj))
  -- 5. plain projections, if any remain
  all_goals measurable_proj





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  -- The query map is NQ(rand) = xorBitstring best' (rand_bits_of_rand2_vec n ps rand), where the
  -- incumbent best' (= component .2.2.1 of the new state) does not depend on rand. Seed:
  -- S = xorBitstring best' x, read off the step itself (evaluated at any rand, here rand_of_bitstring n x).
  refine ⟨rand_of_bitstring n
      (xorBitstring (algorithm1_step n (rand_of_bitstring n x, state, 0)).2.2.1 x), 0, ?_⟩
  -- CASE A: every rate is clamped at the point of use to ≤ 1/(2n) < 1; hreach is not needed.
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have h2n : (1:ℝ) / (2 * (n:ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) h2n)
  obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := state
  unfold algorithm1_query algorithm1_step
  try simp only []
  rw [rand_inverse_vec]
  · first
      | simp only [xor_bitstring_xxy]
      | exact xor_bitstring_xxy _ _
      | apply xor_bitstring_xxy
  · intro i
    try dsimp only
    split_ifs <;> exact hclamp _





lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  -- CASE A bound: every rate is clamped at the point of use to ≤ 1/(2n) < 1.
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have h2n : (1:ℝ) / (2 * (n:ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) h2n)
  -- Inversion (Stage 2): seed S(y) = xorBitstring best' y drives the next query to y, where best'
  -- (component .2.2.1 of the new state) does not depend on the seed.
  have hinv : ∀ y : Bitstring n,
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n
        (xorBitstring (algorithm1_step n (rand_of_bitstring n y, state, f)).2.2.1 y),
        state, f)) = y := by
    intro y
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := state
    unfold algorithm1_query algorithm1_step
    try simp only []
    rw [rand_inverse_vec]
    · first
        | simp only [xor_bitstring_xxy]
        | exact xor_bitstring_xxy _ _
        | apply xor_bitstring_xxy
    · intro i
      try dsimp only
      split_ifs <;> exact hclamp _
  refine ⟨rand_of_bitstring n
      (xorBitstring (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)).2.2.1
        (all_zeros_bitstring n)),
    rand_of_bitstring n
      (xorBitstring (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)).2.2.1
        (all_ones_bitstring n)), ?_⟩
  rw [hinv (all_zeros_bitstring n), hinv (all_ones_bitstring n)]
  exact (all_ones_ne_all_zeros n).symm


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
  -- Witness state: the INIT state seeded so that its first query is all_zeros. Then best' = all_zeros,
  -- the XOR is the identity, and every per-bit rate equals the constant
  --   r := min (1/(2n)) (max (1/(4n)) (1/(2n)))  ≤ 1/(2n) < 1/2,
  -- so the next query is the scalar sampler rand_bits_of_rand2 n (ofReal r) rand with ofReal r ≠ 1/2.
  have hn2 : (2:ℝ) < (n:ℝ) := by
    have h : 2 < (n:ℕ) := n_gt_two
    exact_mod_cast h
  have hr_nonneg : (0:ℝ) ≤ min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ)))) :=
    le_min (by positivity) (le_max_of_le_left (by positivity))
  have hr_lt_half : min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ)))) < 1/2 := by
    have h2 : (1:ℝ) / (2 * (n:ℝ)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    exact lt_of_le_of_lt (min_le_left _ _) h2
  have hp_le_one :
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))) ≤ 1 := by
    first
      | (exact ENNReal.ofReal_le_one.mpr (by linarith))
      | (rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  have hhalf_toReal : ((1:ENNReal) / 2).toReal = (1/2 : ℝ) := by
    first
      | (simp [ENNReal.toReal_inv]; done)
      | (rw [one_div, ENNReal.toReal_inv]; norm_num; done)
      | (simp only [ENNReal.toReal_div, ENNReal.one_toReal, ENNReal.toReal_ofNat]; done)
      | (norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]; done)
      | (rw [ENNReal.toReal_div]; simp; done)
  have hp_ne_half :
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))) ≠ 1/2 := by
    intro h
    have h1 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hr_nonneg, hhalf_toReal] at h1
    linarith
  have hhalf_le_one : (1/2 : ENNReal) ≤ 1 := by
    first
      | (exact ENNReal.half_le_self)
      | (rw [one_div]; exact my_half_le_one)
      | (rw [one_div]; exact ENNReal.inv_le_one.mpr ENNReal.one_le_two)
  obtain ⟨rand, hrand⟩ := rand_bits_of_rand2_neq n
    (ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))))
    (1/2) hp_ne_half hp_le_one hhalf_le_one
  -- the init state seeded to all_zeros
  have hinit : algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n))
      = (all_zeros_bitstring n, false, all_zeros_bitstring n, 0,
         1 / (2 * (n:ℝ)), 1 / (2 * (n:ℝ))) := by
    unfold algorithm1_init
    rw [rand_inverse']
  -- the step from that state, by definitional unfolding (isInitialised = false, so best' = all_zeros
  -- and the rates are untouched)
  have hstep : algorithm1_query n (algorithm1_step n (rand,
      (all_zeros_bitstring n, false, all_zeros_bitstring n, 0,
         1 / (2 * (n:ℝ)), 1 / (2 * (n:ℝ))), 0))
      = xorBitstring (all_zeros_bitstring n)
          (rand_bits_of_rand2_vec n
            (fun i => if getBit (all_zeros_bitstring n) i then
              ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ)))))
             else
              ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))))
            rand) := by
    first
      | rfl
      | (unfold algorithm1_query algorithm1_step; try simp only []; done)
      | (unfold algorithm1_query algorithm1_step; try simp only []; rfl)
      | (unfold algorithm1_query algorithm1_step; simp; done)
  -- the rate vector at that state is constant
  have hps : (fun i : Fin n => if getBit (all_zeros_bitstring n) i then
              ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ)))))
             else
              ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))))
      = fun _ => ENNReal.ofReal
              (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) (1 / (2 * (n:ℝ))))) := by
    funext i
    first
      | (simp only [getBit_all_zeros, Bool.false_eq_true, if_false]; done)
      | (simp [getBit_all_zeros]; done)
      | (exact ite_self _)
  have hxor : ∀ y : Bitstring n, xorBitstring (all_zeros_bitstring n) y = y := by
    intro y
    first
      | (exact xor_bitstring_all_zeros y)
      | (exact xor_bitstring_all_zeros n y)
      | (simp [xor_bitstring_all_zeros]; done)
      | (rw [xor_bitstring_symm]; exact xor_bitstring_all_zeros y)
      | (rw [xor_bitstring_symm]; exact xor_bitstring_all_zeros n y)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring, getBit_all_zeros]; done)
  refine ⟨rand, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [hinit, hstep, hps, rand_bits_of_rand2_vec_const, hxor]
  exact hrand





lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  -- CASE A clamp bound
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have h2n : (1:ℝ) / (2 * (n:ℝ)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (1 / (2 * (n:ℝ))) (max (1 / (4 * (n:ℝ))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) h2n)
  -- xor with all_zeros on the right is the identity
  have hxor0 : ∀ y : Bitstring n, xorBitstring y (all_zeros_bitstring n) = y := by
    intro y
    first
      | (exact xor_bitstring_all_zeros y)
      | (exact xor_bitstring_all_zeros n y)
      | (simp [xor_bitstring_all_zeros]; done)
      | (rw [xor_bitstring_symm]; exact xor_bitstring_all_zeros y)
      | (rw [xor_bitstring_symm]; exact xor_bitstring_all_zeros n y)
      | (apply (bitstring_ext_iff _ _).mp; intro i; simp [getBit_xorBitstring, getBit_all_zeros]; done)
  -- generic one-step facts about the step
  have hflag : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.1 = true := by
    intro rand s f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := s
    unfold algorithm1_step
    try simp only []
    all_goals first | rfl | (split_ifs <;> rfl) | simp
  have hb : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.1
        = if s.2.1 = true then (if f ≥ s.2.2.2.1 then s.1 else s.2.2.1) else s.1 := by
    intro rand s f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := s
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).1 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (unfold algorithm1_step; dsimp only; exact (0:ℕ))
  have hfb : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.2.1
        = if s.2.1 = true then (if f ≥ s.2.2.2.1 then f else s.2.2.2.1) else f := by
    intro rand s f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := s
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).2 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (unfold algorithm1_step; dsimp only; exact (0:ℕ))
  -- with the all_zeros seed the mask is all_zeros, so the next query IS the new incumbent
  have hq : ∀ (s : Alg1State n) (f : ℝ),
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f))
        = (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f)).2.2.1 := by
    intro s f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := s
    unfold algorithm1_query algorithm1_step
    try simp only []
    rw [rand_inverse_vec]
    · exact hxor0 _
    · intro i
      try dsimp only
      split_ifs <;> exact hclamp _
  -- inversion (Stage 2/3): a seed driving the next query to y
  have hinv : ∀ (s : Alg1State n) (f : ℝ) (y : Bitstring n),
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n
        (xorBitstring (algorithm1_step n (rand_of_bitstring n y, s, f)).2.2.1 y), s, f)) = y := by
    intro s f y
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := s
    unfold algorithm1_query algorithm1_step
    try simp only []
    rw [rand_inverse_vec]
    · first
        | (simp only [xor_bitstring_xxy]; done)
        | exact xor_bitstring_xxy _ _
        | apply xor_bitstring_xxy
    · intro i
      try dsimp only
      split_ifs <;> exact hclamp _
  -- the concrete init state
  have hinit : algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n))
      = (all_zeros_bitstring n, false, all_zeros_bitstring n, 0,
         1 / (2 * (n:ℝ)), 1 / (2 * (n:ℝ))) := by
    unfold algorithm1_init
    rw [rand_inverse']
  -- Witness: s1 = one warm-up step from the init state; its query is all_ones, its incumbent is
  -- all_zeros with fbest = 0. f1 = 1 accepts all_ones, f2 = -1 rejects it; the final step
  -- (f = -100, seed all_zeros) rejects its query and returns the incumbent: all_ones vs all_zeros.
  obtain ⟨s1, hs1⟩ : ∃ s1 : Alg1State n, s1 = algorithm1_step n (rand_of_bitstring n
      (xorBitstring (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), 0)).2.2.1
        (all_ones_bitstring n)),
      algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), 0) := ⟨_, rfl⟩
  have hs1_reach : ReachableState (algorithm1_init n) (algorithm1_step n) s1 := by
    rw [hs1]
    exact ReachableState.next _ _ (ReachableState.base _)
  have hs1_q : s1.1 = all_ones_bitstring n := by
    rw [hs1]
    exact hinv _ _ _
  have hs1_flag : s1.2.1 = true := by
    rw [hs1]
    exact hflag _ _ _
  have hs1_best : s1.2.2.1 = all_zeros_bitstring n := by
    rw [hs1, hb, hinit]
    simp
  have hs1_fb : s1.2.2.2.1 = 0 := by
    rw [hs1, hfb, hinit]
    simp
  refine ⟨s1, hs1_reach,
    rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
    1, -1, -100, ?_⟩
  simp only [hq, hb, hfb, hflag, hs1_flag, hs1_fb, hs1_q, hs1_best]
  norm_num
  first
    | exact all_ones_ne_all_zeros n
    | exact (all_ones_ne_all_zeros n).symm
    | (intro h; exact all_ones_ne_all_zeros n h)
    | (intro h; exact all_ones_ne_all_zeros n h.symm)





lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  -- same nextQuery, different isInitialised flag (a component `query` does not read)
  refine ⟨(all_zeros_bitstring n, true, all_zeros_bitstring n, 0, 0, 0),
          (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, 0, 0), rfl, ?_⟩
  first
    | (simp; done)
    | (intro h
       have h2 := congrArg (fun s : Alg1State n => s.2.1) h
       first
         | (simp at h2; done)
         | exact Bool.noConfusion h2
         | (dsimp only at h2; exact Bool.noConfusion h2))
    | exact ne_of_apply_ne (fun s : Alg1State n => s.2.1) (by simp)




def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd






lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  first
    | (measurable_tuple
       all_goals first
         | exact measurable_rand_bits_of_rand2 n (1/2)
         | exact (measurable_rand_bits_of_rand2 n (1/2)).comp measurable_id
         | measurable_proj
         | exact measurable_const)
    | (refine (measurable_rand_bits_of_rand2 n (1/2)).prod_mk
        (measurable_const.prod_mk (measurable_const.prod_mk
          (measurable_const.prod_mk (measurable_const.prod_mk measurable_const)))))
    | measurability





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

/-- Candidate #3 of Stage 9a: the clamped, normalised fitness gap of the EFFECTIVE incumbent, with
the zero set pinned to the QUERY.

  g z s = if (∀ y, F z y ≤ F z s.1) then 0
          else min 1 ((1 + -(Feff s)) / R),
  Feff s = if s.2.1 = true then max (F z s.2.2.1) (F z s.1) else F z s.1,
  R      = (n+1)·(n·n+1) + 1.

ZERO-SET ARGUMENT. The only factor of g that can vanish is the outer `if`: its guard is literally
`∀ y, F z y ≤ F z (query s)` (query s = s.1), so g = 0 exactly on the states whose QUERY is
fitness-maximal. Off that set g is `min 1 ((1 + nonneg)/R)` with R > 0: since F ≤ 0 everywhere
(obj_F_eq: −F is (n+1)·card_p + onemax ≥ 0), the numerator is ≥ 1, so the value is ≥ min 1 (1/R) > 0
and no [LEARNED] component (best) can drive g to 0 — it only sets how far above 0 g sits.
Components read: s.1 (nextQuery), s.2.1 (isInitialised), s.2.2.1 (best, [LEARNED]). -/
noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  @ite ℝ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z state.1)
    (Classical.propDecidable _)
    0
    (min 1 ((1 + -(if state.2.1 = true
        then max ((problemClass n).F z state.2.2.1) ((problemClass n).F z state.1)
        else (problemClass n).F z state.1))
      / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)))


lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  -- the objective is ≤ 0 everywhere: −F = (n+1)·card_p + onemax ≥ 0
  have hF : ∀ x : Bitstring n, (problemClass n).F z x ≤ 0 := by
    intro x
    have hone : (0:ℝ) ≤ onemax x := by
      first
        | exact onemax_lb x
        | exact onemax_lb n x
        | (have := onemax_lb x; linarith)
        | (have := onemax_lb n x; linarith)
        | positivity
        | (unfold onemax; positivity)
        | (unfold onemax; exact Finset.sum_nonneg (fun i _ => by cases getBit x i <;> simp [bool_to_real]))
    have hc : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
    rw [obj_F_eq]
    nlinarith
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by positivity
  unfold potential1_fun
  split_ifs with h1 h2
  · norm_num
  · -- initialised: numerator 1 + -(max …) ≥ 1
    have hmax : max ((problemClass n).F z s.2.2.1) ((problemClass n).F z s.1) ≤ 0 :=
      max_le (hF _) (hF _)
    apply le_min zero_le_one
    apply div_nonneg _ hR.le
    linarith
  · have := hF s.1
    apply le_min zero_le_one
    apply div_nonneg _ hR.le
    linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  unfold potential1_fun
  split_ifs
  · norm_num
  · exact min_le_left _ _
  · exact min_le_left _ _





lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  -- the packaged query is the Stage-1 query, which reads s.1
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  -- the objective is ≤ 0 everywhere: −F = (n+1)·card_p + onemax ≥ 0
  have hF : ∀ x : Bitstring n, (problemClass n).F z x ≤ 0 := by
    intro x
    have hone : (0:ℝ) ≤ onemax x := by
      first
        | exact onemax_lb x
        | exact onemax_lb n x
        | (have := onemax_lb x; linarith)
        | (have := onemax_lb n x; linarith)
        | positivity
        | (unfold onemax; positivity)
        | (unfold onemax; exact Finset.sum_nonneg (fun i _ => by cases getBit x i <;> simp [bool_to_real]))
    have hc : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
    rw [obj_F_eq]
    nlinarith
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by positivity
  -- the else-branch is strictly positive
  have key : ∀ a : ℝ, a ≤ 0 →
      (0:ℝ) < min (1:ℝ) ((1 + -a) / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)) :=
    fun a ha => lt_min one_pos (div_pos (by linarith) hR)
  have hFeff : (if s.2.1 = true
        then max ((problemClass n).F z s.2.2.1) ((problemClass n).F z s.1)
        else (problemClass n).F z s.1) ≤ 0 := by
    split_ifs
    · exact max_le (hF _) (hF _)
    · exact hF _
  have hpos := key _ hFeff
  unfold potential1_fun
  constructor
  · -- (→) if g ≤ 0 the outer guard must have fired, i.e. the query is fitness-maximal
    intro hg
    by_contra hnot
    rw [if_neg hnot] at hg
    linarith
  · -- (←) the guard fires and g = 0
    intro hopt
    rw [if_pos hopt]





lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  -- witness instance: no pairs, F = -onemax; witness state: query = one bit set, not initialised
  refine ⟨problemWitness n,
    ((flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n,
      (0:ℝ), (0:ℝ), (0:ℝ)) : Alg1State n), ?_⟩
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by positivity
  have hR3 : (3:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by nlinarith
  have hq : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 :=
    obj_witness_F_flip_zero n
  have h0 : (problemClass n).F (problemWitness n) (all_zeros_bitstring n) = 0 := by
    first
      | (rw [obj_witness_F, onemax_all_zeros]; norm_num)
      | (rw [obj_witness_F]; simp [onemax_all_zeros])
      | (rw [obj_witness_F n]; simp [onemax_all_zeros])
  -- the same value read through the state's query projection
  have hq' : (problemClass n).F (problemWitness n)
      (((flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n,
        (0:ℝ), (0:ℝ), (0:ℝ)) : Alg1State n).1) = -1 := hq
  unfold potential1_fun
  split_ifs with h1 h2
  · -- the query is not fitness-maximal: all_zeros is strictly better
    exfalso
    have h1' := h1 (all_zeros_bitstring n)
    first
      | (rw [h0, hq'] at h1'; linarith)
      | (norm_num [h0, hq, hq'] at h1')
      | (simp only [] at h1'; rw [h0, hq] at h1'; linarith)
  · -- isInitialised = false, so this branch is impossible
    exfalso
    first
      | (simp at h2)
      | exact Bool.noConfusion h2
      | (dsimp only at h2; exact Bool.noConfusion h2)
  · first
      | rw [hq']
      | rw [hq]
      | (simp only []; rw [hq])
    constructor
    · exact lt_min one_pos (div_pos (by norm_num) hR)
    · refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [div_lt_one hR]
      linarith





lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  -- the optimality guard is the preimage, under the query projection, of a set of bitstrings
  -- (every subset of the discrete Bitstring n is measurable)
  have hset : MeasurableSet {s : (algorithm1 n).State |
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1} := by
    have hB : MeasurableSet {x : Bitstring n |
        ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x} := by
      first
        | exact MeasurableSpace.measurableSet_top
        | trivial
        | exact MeasurableSet.of_discrete
        | exact measurableSet_discrete _
        | exact (Set.to_countable _).measurableSet
        | exact Set.Finite.measurableSet (Set.toFinite _)
    have h1 : MeasurableSet ((fun s : (algorithm1 n).State => s.1) ⁻¹' {x : Bitstring n |
        ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x}) :=
      measurable_fst hB
    exact h1
  -- measurability of a function out of the discrete Bitstring n
  have hcard : Measurable (fun x : Bitstring n => ((card_p n z.val x : ℕ) : ℝ)) := by
    first
      | exact measurable_from_top
      | exact measurable_of_countable _
      | exact measurable_of_finite _
      | exact (measurable_from_top (f := fun x : Bitstring n => card_p n z.val x)).comp measurable_from_top
  have hb2r : Measurable bool_to_real := by
    first
      | exact measurable_from_top
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  unfold potential1_fun
  refine Measurable.ite hset measurable_const ?_
  first
    | -- manual composition, keeping the objective opaque
      (refine Measurable.min measurable_const ?_
       refine Measurable.div_const ?_ _
       refine Measurable.const_add ?_ _
       refine Measurable.neg ?_
       refine Measurable.ite ?_ ?_ ?_
       · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
       · exact Measurable.max
           (hF.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
           (hF.comp measurable_fst)
       · exact hF.comp measurable_fst)
    | -- one-shot peeling; the objective gets unfolded into card_p / onemax leaves
      (measurable_tuple
       try (any_goals (refine hb2r.comp ((measurable_getBit _).comp ?_) <;> measurable_proj))
       try (any_goals (refine hcard.comp ?_ <;> measurable_proj))
       try (any_goals (refine hF.comp ?_ <;> measurable_proj))
       all_goals measurable_proj)




noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n


theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := rfl







noncomputable def ε1  (n : PNat) : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := 1 / (8 * (n:ℝ))

noncomputable def pj1 (n : PNat) : ℝ := (1 / (4 * (n:ℝ))) ^ (n:ℕ)






lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have hb : (1:ℝ) / (4 * (n:ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hb0 : (0:ℝ) ≤ 1 / (4 * (n:ℝ)) := by positivity
  have hne : (n:ℕ) ≠ 0 := n.pos.ne'
  first
    | exact pow_lt_one₀ hb0 hb hne
    | exact pow_lt_one hb0 hb hne
    | exact pow_lt_one' hb0 hb hne

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- the arithmetic core (naturals): for m ≥ 22, 8·m·((m+1)(m·m+1)+1) < 2^(m-1).
  -- Base case m = 22: 1,963,456 < 2,097,152. Step: P(k+1) ≤ 2·P(k) for k ≥ 22.
  have key : ∀ m : ℕ, 22 ≤ m → 8 * m * ((m + 1) * (m * m + 1) + 1) < 2 ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk1 : 22 * k ≤ k * k := by nlinarith
      have hk2 : 22 * (k * k) ≤ k * k * k := by nlinarith
      have hk3 : 22 * (k * k * k) ≤ k * k * k * k := by nlinarith
      have h1 : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        have e : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [e, pow_succ]
        ring
      have h2 : 8 * (k + 1) * ((k + 1 + 1) * ((k + 1) * (k + 1) + 1) + 1)
          ≤ 2 * (8 * k * ((k + 1) * (k * k + 1) + 1)) := by
        nlinarith [hk1, hk2, hk3]
      rw [h1]
      calc 8 * (k + 1) * ((k + 1 + 1) * ((k + 1) * (k + 1) + 1) + 1)
          ≤ 2 * (8 * k * ((k + 1) * (k * k + 1) + 1)) := h2
        _ < 2 * 2 ^ (k - 1) := by linarith [ih]
  refine ⟨1, by norm_num, 21, ?_⟩
  intro n hn
  have hn22 : 22 ≤ (n:ℕ) := by
    have h21 : (21:ℕ) < (n:ℕ) := by exact_mod_cast hn
    omega
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hkeyR : 8 * (n:ℝ) * (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) < (2:ℝ) ^ ((n:ℕ) - 1) := by
    have h := key (n:ℕ) hn22
    exact_mod_cast h
  have hlt : ((((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) * (8 * (n:ℝ))) < (2:ℝ) ^ ((n:ℕ) - 1) := by
    calc ((((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) * (8 * (n:ℝ)))
        = 8 * (n:ℝ) * (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) := by ring
      _ < (2:ℝ) ^ ((n:ℕ) - 1) := hkeyR
  -- the new product
  have hprod : ε1 n * pGood1 n
      = 1 / ((((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) * (8 * (n:ℝ))) := by
    unfold ε1 pGood1
    first
      | rw [one_div_mul_one_div]
      | (field_simp)
      | (rw [div_mul_div_comm, one_mul])
  -- the baseline product: ε0 n * p0 n = (1/2)^n
  have hbase : ε0 n * p0 n = (1/2:ℝ) ^ (n:ℕ) := by
    first
      | (simp [ε0, p0, punif_n]; done)
      | (simp [ε0, p0, punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div]; done)
      | (unfold ε0 p0 punif_n; simp [ENNReal.toReal_pow, ENNReal.toReal_inv]; done)
      | (unfold ε0 p0 punif_n; norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv]; done)
      | (simp [ε0, p0, punif_n_toReal]; done)
      | (unfold ε0 p0; rw [punif_n_toReal]; ring)
      | (unfold ε0 p0; simp; done)
      | (unfold ε0 p0 punif_n; exact (0:ℕ))
      | (unfold ε0 p0; exact (0:ℕ))
      | (exact (0:ℕ))
  -- 2 · (1/2)^n = (1/2)^(n-1) = 1 / 2^(n-1)
  have hn' : (n:ℕ) = ((n:ℕ) - 1) + 1 := by omega
  have hlhs : (1 + 1 : ℝ) * (1/2:ℝ) ^ (n:ℕ) = 1 / (2:ℝ) ^ ((n:ℕ) - 1) := by
    conv_lhs => rw [hn']
    rw [pow_succ, one_div_pow]
    ring
  rw [hbase, hprod, hlhs]
  exact one_div_lt_one_div_of_lt (by positivity) hlt




/-- Good draws: the draw makes the NEXT QUERY equal to the "improving point" of the new incumbent
b := best'(s) (which does not depend on the draw, so it is read off the step at a dummy seed):
if b is fitness-maximal the improving point is b itself, otherwise it is a point of fitness
≥ F b + 1 (one exists — Stage 10f proves it from THE PROBLEM — and `Classical.epsilon` picks it). -/
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm1_step n (u, s, (problemClass n).F z s.1)).1 =
      @ite (Bitstring n)
        (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z
          ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
            (problemClass n).F z s.1)).2.2.1))
        (Classical.propDecidable _)
        ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
            (problemClass n).F z s.1)).2.2.1)
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun y : Bitstring n =>
            (problemClass n).F z
              ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
                (problemClass n).F z s.1)).2.2.1) + 1 ≤ (problemClass n).F z y)) }

/-- The potential is non-increasing under the elitist step (Stage 10a §4), so no draw worsens it. -/
noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  (∅ : Set (ℕ → Set.Icc (0:ℝ) 1))

/-- Likewise no draw can increase the potential by more than ε1. -/
noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  (∅ : Set (ℕ → Set.Icc (0:ℝ) 1))

/-- Jump draws: the draw makes the next query equal to one FIXED fitness-maximal point of z
(chosen by `Classical.epsilon`; Stage 10i proves one exists). -/
noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm1_step n (u, s, (problemClass n).F z s.1)).1 =
      @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun y : Bitstring n => ∀ x : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y) }






lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  -- draw side: q ↦ the next query of the step fed with the true fitness of the current query
  have hdraw : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1) :=
    measurable_fst.comp ((algorithm1_step_meas n).comp
      (measurable_snd.prod_mk (measurable_fst.prod_mk (hF.comp (measurable_fst.comp measurable_fst)))))
  -- the new incumbent as a function of the state (step at a dummy seed)
  have hB : Measurable (fun s : (algorithm1 n).State =>
      (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
        (problemClass n).F z s.1)).2.2.1) :=
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp ((algorithm1_step_meas n).comp
      (measurable_const.prod_mk (measurable_id.prod_mk (hF.comp measurable_fst))))
  -- the improving point: a function out of the discrete Bitstring n
  have hT : Measurable (fun b : Bitstring n =>
      @ite (Bitstring n) (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z b)
        (Classical.propDecidable _) b
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun y : Bitstring n => (problemClass n).F z b + 1 ≤ (problemClass n).F z y))) := by
    first
      | exact measurable_from_top
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  have hstate : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      @ite (Bitstring n)
        (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z
          ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), q.1,
            (problemClass n).F z q.1.1)).2.2.1))
        (Classical.propDecidable _)
        ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), q.1,
            (problemClass n).F z q.1.1)).2.2.1)
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun y : Bitstring n =>
            (problemClass n).F z
              ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), q.1,
                (problemClass n).F z q.1.1)).2.2.1) + 1 ≤ (problemClass n).F z y))) :=
    hT.comp (hB.comp measurable_fst)
  unfold Good1
  first
    | exact measurableSet_eq_fun_of_countable hdraw hstate
    | (simp only [Set.mem_setOf_eq]; exact measurableSet_eq_fun_of_countable hdraw hstate)
    | (show MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | _ = _}
       exact measurableSet_eq_fun_of_countable hdraw hstate)

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  unfold Worsen1
  first
    | exact MeasurableSet.const False
    | (simp; done)
    | exact MeasurableSet.empty

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  unfold BigWorsen1
  first
    | exact MeasurableSet.const False
    | (simp; done)
    | exact MeasurableSet.empty

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  have hdraw : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1) :=
    measurable_fst.comp ((algorithm1_step_meas n).comp
      (measurable_snd.prod_mk (measurable_fst.prod_mk (hF.comp (measurable_fst.comp measurable_fst)))))
  unfold Jump1
  first
    | exact hdraw (measurableSet_singleton _)
    | exact measurableSet_eq_fun_of_countable hdraw measurable_const
    | (simp only [Set.mem_setOf_eq]; exact measurableSet_eq_fun_of_countable hdraw measurable_const)





lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  -- ───────── numeric facts ─────────
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    first
      | exact_mod_cast n.pos
      | exact_mod_cast n.one_le
      | (norm_cast; exact n.pos)
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by positivity
  -- ───────── the objective is ≤ 0 everywhere ─────────
  have hF_le : ∀ x : Bitstring n, (problemClass n).F z x ≤ 0 := by
    intro x
    have hone : (0:ℝ) ≤ onemax x := by
      first
        | exact onemax_lb x
        | exact onemax_lb n x
        | (have := onemax_lb x; linarith)
        | (have := onemax_lb n x; linarith)
        | positivity
        | (unfold onemax; positivity)
        | (unfold onemax; exact Finset.sum_nonneg (fun i _ => by cases getBit x i <;> simp [bool_to_real]))
    have hc : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
    rw [obj_F_eq]
    nlinarith
  -- ───────── the objective's range: 1 + -F x ≤ R ─────────
  have hE : z.val.G.edgeFinset.card ≤ (n:ℕ) * (n:ℕ) := by
    first
      | (calc z.val.G.edgeFinset.card
            ≤ (Fintype.card (Fin n)).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
          _ ≤ (n:ℕ) * (n:ℕ) := by
            rw [Fintype.card_fin, Nat.choose_two_right]
            exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul le_rfl (Nat.sub_le _ _)))
      | (have h1 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := z.val.G)
         rw [Fintype.card_fin, Nat.choose_two_right] at h1
         exact le_trans h1 (le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul le_rfl (Nat.sub_le _ _))))
  have hF_range : ∀ x : Bitstring n,
      1 + -((problemClass n).F z x) ≤ ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by
    intro x
    rw [obj_F_eq]
    have hc' : card_p n z.val x ≤ (n:ℕ) * (n:ℕ) := by
      refine le_trans ?_ hE
      unfold card_p
      exact Finset.card_filter_le _ _
    have hc : (card_p n z.val x : ℝ) ≤ (n:ℝ) * (n:ℝ) := by exact_mod_cast hc'
    have ho : onemax x ≤ (n:ℝ) := by
      first
        | exact onemax_ub x
        | exact onemax_ub n x
        | (have := onemax_ub x; simpa using this)
        | (have := onemax_ub n x; simpa using this)
    have hm := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
    nlinarith
  -- ───────── cover ⇒ card_p = 0 ─────────
  have hcard0 : ∀ y : Bitstring n, property_q n z.val y → card_p n z.val y = 0 := by
    intro y hy
    have hy' : ∀ e ∈ z.val.G.edgeFinset, ∃ v ∈ e, getBit y v = true := hy
    unfold card_p
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    have hp : property_p n y e := hy' e he
    exact fun h => h hp
  -- ───────── THE PROBLEM FACT: from a non-optimal point some single flip gains ≥ 1 ─────────
  have hP : ∀ x : Bitstring n, ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) →
      ∃ v : Fin n, (problemClass n).F z x + 1 ≤ (problemClass n).F z (flipBit x v) := by
    intro x hnot
    by_cases hq : property_q n z.val x
    · -- a cover that is not optimal is not property_r: some true bit can be cleared
      have hnr : ¬ property_r n z.val x := by
        intro hr
        apply hnot
        rw [obj_optimality]
        exact ⟨hq, obj_property_m n z x hr⟩
      have hex : ∃ v : Fin n, getBit x v = true ∧ property_q n z.val (flipBit x v) := by
        by_contra hcon
        apply hnr
        have hr : property_r n z.val x := by
          unfold property_r
          exact ⟨hq, fun v hv hqv => hcon ⟨v, hv, hqv⟩⟩
        exact hr
      obtain ⟨v, hv, hqv⟩ := hex
      refine ⟨v, ?_⟩
      have hc0 : card_p n z.val x = 0 := hcard0 x hq
      have hc1 : card_p n z.val (flipBit x v) = 0 := hcard0 _ hqv
      rw [obj_F_eq n z x, obj_F_eq n z (flipBit x v), hc0, hc1, onemax_flipBit_of_true x v hv]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      linarith
    · -- not a cover: some pair has both endpoints 0; flip one of them
      have hq' : ¬ ∀ e ∈ z.val.G.edgeFinset, ∃ v ∈ e, getBit x v = true := hq
      push_neg at hq'
      obtain ⟨e, he, hcov⟩ := hq'
      induction e using Sym2.ind with
      | h a b =>
        have ha : a ∈ s(a, b) := Sym2.mem_mk_left a b
        have hxa : getBit x a = false := by
          have h := hcov a ha
          first
            | simpa using h
            | exact h
            | (cases hh : getBit x a <;> simp_all)
        have hnotcov : ∀ v, v ∈ s(a, b) → getBit x v = true → False := by
          intro v hv hxv
          have h := hcov v hv
          first
            | exact h hxv
            | (rw [hxv] at h; exact absurd rfl h)
            | (rw [h] at hxv; exact Bool.noConfusion hxv)
            | simp_all
        refine ⟨a, ?_⟩
        -- flipping a covers s(a,b) and keeps every covered pair covered
        have hsub : z.val.G.edgeFinset.filter (fun e => ¬ property_p n (flipBit x a) e)
            ⊆ z.val.G.edgeFinset.filter (fun e => ¬ property_p n x e) := by
          intro e' he'
          rw [Finset.mem_filter] at he' ⊢
          refine ⟨he'.1, ?_⟩
          intro hp
          apply he'.2
          have hp' : ∃ v ∈ e', getBit x v = true := hp
          obtain ⟨v, hv, hxv⟩ := hp'
          show ∃ w ∈ e', getBit (flipBit x a) w = true
          refine ⟨v, hv, ?_⟩
          by_cases hva : v = a
          · subst hva
            rw [getBit_flipBit_same, hxa]
            first | rfl | simp | decide
          · rw [getBit_flipBit_ne x a v (Ne.symm hva)]
            exact hxv
        have hin : s(a, b) ∈ z.val.G.edgeFinset.filter (fun e => ¬ property_p n x e) := by
          rw [Finset.mem_filter]
          refine ⟨he, ?_⟩
          intro hp
          have hp' : ∃ v ∈ s(a, b), getBit x v = true := hp
          obtain ⟨v, hv, hxv⟩ := hp'
          exact hnotcov v hv hxv
        have hnotin : s(a, b) ∉ z.val.G.edgeFinset.filter (fun e => ¬ property_p n (flipBit x a) e) := by
          rw [Finset.mem_filter]
          intro hmem
          apply hmem.2
          show ∃ w ∈ s(a, b), getBit (flipBit x a) w = true
          refine ⟨a, ha, ?_⟩
          rw [getBit_flipBit_same, hxa]
          first | rfl | simp | decide
        have hcard : card_p n z.val (flipBit x a) + 1 ≤ card_p n z.val x := by
          unfold card_p
          exact Nat.succ_le_of_lt
            (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨s(a, b), hin, hnotin⟩))
        have hcR : ((card_p n z.val (flipBit x a) : ℕ) : ℝ) + 1 ≤ (card_p n z.val x : ℝ) := by
          exact_mod_cast hcard
        have hone : onemax (flipBit x a) = onemax x + 1 := onemax_flipBit_of_false x a hxa
        rw [obj_F_eq n z x, obj_F_eq n z (flipBit x a), hone]
        have hm := mul_le_mul_of_nonneg_left hcR (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
        rw [mul_add, mul_one] at hm
        linarith
  -- ───────── generic one-step facts about the step ─────────
  have hflag : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.1 = true := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    unfold algorithm1_step
    try simp only []
    all_goals first | rfl | (split_ifs <;> rfl) | simp
  have hb : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.2.1
        = if t.2.1 = true then (if f ≥ t.2.2.2.1 then t.1 else t.2.2.1) else t.1 := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).1 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
  have hfbg : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.2.2.1
        = if t.2.1 = true then (if f ≥ t.2.2.2.1 then f else t.2.2.2.1) else f := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).2 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
  -- ───────── invariant: on the true trajectory the stored fbest is the fitness of best ─────────
  have hinv : ∀ t : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      (t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1) := by
    intro t ht
    induction ht with
    | base rand =>
      intro h
      exfalso
      first
        | exact Bool.noConfusion h
        | (simp [algorithm1, algorithm1_init] at h)
        | (have h' : (algorithm1_init n rand).2.1 = true := h
           simp [algorithm1_init] at h')
    | next rand _ ih =>
      intro _
      first
        | (show (algorithm1_step n (rand, _, (problemClass n).F z _)).2.2.2.1
              = (problemClass n).F z (algorithm1_step n (rand, _, (problemClass n).F z _)).2.2.1
           rw [hfbg, hb]
           split_ifs <;> first | rfl | exact ih ‹_›)
        | (simp only [algorithm1, algorithm1_query]
           rw [hfbg, hb]
           split_ifs <;> first | rfl | exact ih ‹_›)
  -- ───────── the main argument ─────────
  intro s hreach hpos u hu
  change 0 < potential1_fun n z s at hpos
  -- the query is not optimal (else g s = 0)
  have hnq : ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) := by
    intro h
    have h0 : potential1_fun n z s = 0 := by
      unfold potential1_fun
      rw [if_pos h]
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  -- name the new incumbent B
  obtain ⟨B, hBdef⟩ : ∃ B : Bitstring n,
      B = (if s.2.1 = true then (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then s.1 else s.2.2.1)
           else s.1) := ⟨_, rfl⟩
  have hb0 : (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
      (problemClass n).F z s.1)).2.2.1 = B := by
    rw [hBdef]; exact hb _ _ _
  have hbu : (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1 = B := by
    rw [hBdef]; exact hb _ _ _
  -- F B is the effective incumbent fitness of s
  have hFB : (problemClass n).F z B
      = (if s.2.1 = true then max ((problemClass n).F z s.2.2.1) ((problemClass n).F z s.1)
         else (problemClass n).F z s.1) := by
    have hfb := hinv s hreach
    rw [hBdef]
    by_cases h1 : s.2.1 = true
    · rw [if_pos h1, if_pos h1]
      have hfb' := hfb h1
      by_cases h2 : (problemClass n).F z s.1 ≥ s.2.2.2.1
      · rw [if_pos h2]
        rw [hfb'] at h2
        exact (max_eq_right h2).symm
      · rw [if_neg h2]
        rw [hfb'] at h2
        push_neg at h2
        exact (max_eq_left h2.le).symm
    · rw [if_neg h1, if_neg h1]
  -- the membership: the next query is the improving point of B
  have hu' : (algorithm1_step n (u, s, (problemClass n).F z s.1)).1 =
      @ite (Bitstring n)
        (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z
          ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
            (problemClass n).F z s.1)).2.2.1))
        (Classical.propDecidable _)
        ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
            (problemClass n).F z s.1)).2.2.1)
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun y : Bitstring n =>
            (problemClass n).F z
              ((algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
                (problemClass n).F z s.1)).2.2.1) + 1 ≤ (problemClass n).F z y)) := hu
  rw [hb0] at hu'
  obtain ⟨T, hTdef⟩ : ∃ T : Bitstring n, T =
      @ite (Bitstring n)
        (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z B)
        (Classical.propDecidable _)
        B
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun y : Bitstring n => (problemClass n).F z B + 1 ≤ (problemClass n).F z y)) := ⟨_, rfl⟩
  rw [← hTdef] at hu'
  -- unfold both potentials and substitute the components of the new state
  show potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      ≤ potential1_fun n z s - ε1 n
  unfold potential1_fun
  rw [hu', hflag u s ((problemClass n).F z s.1), hbu]
  first
    | rw [if_pos rfl]
    | simp only [eq_self_iff_true, if_true]
  rw [if_neg hnq, ← hFB]
  have hR1 : (1 + -((problemClass n).F z B)) / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) ≤ 1 := by
    rw [div_le_one hR]
    exact hF_range B
  rw [min_eq_right hR1]
  unfold ε1
  by_cases hT : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z T
  · -- the new query is optimal: g drops to 0
    rw [if_pos hT, div_sub_div_same]
    apply div_nonneg _ hR.le
    linarith [hF_le B]
  · -- the new query is not optimal, so B is not optimal either and T gains ≥ 1 over B
    rw [if_neg hT]
    have hBn : ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z B) := by
      intro hB
      apply hT
      have hTB : T = B := by rw [hTdef]; exact if_pos hB
      rw [hTB]
      exact hB
    obtain ⟨v, hv⟩ := hP B hBn
    have hex : ∃ y : Bitstring n, (problemClass n).F z B + 1 ≤ (problemClass n).F z y :=
      ⟨flipBit B v, hv⟩
    have hTspec : (problemClass n).F z B + 1 ≤ (problemClass n).F z T := by
      rw [hTdef, if_neg hBn]
      exact Classical.epsilon_spec hex
    have hnum : 1 + -(max ((problemClass n).F z B) ((problemClass n).F z T))
        ≤ 1 + -((problemClass n).F z B) - 1 := by
      linarith [le_max_right ((problemClass n).F z B) ((problemClass n).F z T)]
    have key : (1 + -(max ((problemClass n).F z B) ((problemClass n).F z T)))
          / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)
        ≤ (1 + -((problemClass n).F z B)) / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)
          - 1 / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1) := by
      rw [div_sub_div_same]
      first
        | exact div_le_div_of_nonneg_right hnum hR.le
        | exact (div_le_div_right hR).mpr hnum
        | (apply div_le_div_of_nonneg_right hnum; exact hR.le)
        | (gcongr)
    exact le_trans (min_le_right _ _) key





lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  -- CASE A: the potential never increases along the true trajectory (elitist selection).
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1 := by positivity
  -- generic one-step facts about the step
  have hflag : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.1 = true := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    unfold algorithm1_step
    try simp only []
    all_goals first | rfl | (split_ifs <;> rfl) | simp
  have hb : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.2.1
        = if t.2.1 = true then (if f ≥ t.2.2.2.1 then t.1 else t.2.2.1) else t.1 := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).1 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
  have hfbg : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, t, f)).2.2.2.1
        = if t.2.1 = true then (if f ≥ t.2.2.2.1 then f else t.2.2.2.1) else f := by
    intro rand t f
    obtain ⟨q, isInit, best, fbest, rUp, rDown⟩ := t
    cases isInit
    · first
        | rfl
        | (simp [algorithm1_step]; done)
        | (unfold algorithm1_step; dsimp only; simp; done)
    · first
        | (show (if f ≥ fbest then (q, f) else (best, fbest)).2 = _
           by_cases hf : f ≥ fbest <;> simp [hf]; done)
        | (by_cases hf : f ≥ fbest <;> simp [algorithm1_step, hf]; done)
        | (unfold algorithm1_step; dsimp only; by_cases hf : f ≥ fbest <;> simp [hf]; done)
  -- invariant: on the true trajectory the stored fbest is the fitness of best
  have hinv : ∀ t : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      (t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1) := by
    intro t ht
    induction ht with
    | base rand =>
      intro h
      exfalso
      first
        | exact Bool.noConfusion h
        | (simp [algorithm1, algorithm1_init] at h)
        | (have h' : (algorithm1_init n rand).2.1 = true := h
           simp [algorithm1_init] at h')
    | next rand _ ih =>
      intro _
      first
        | (show (algorithm1_step n (rand, _, (problemClass n).F z _)).2.2.2.1
              = (problemClass n).F z (algorithm1_step n (rand, _, (problemClass n).F z _)).2.2.1
           rw [hfbg, hb]
           split_ifs <;> first | rfl | exact ih ‹_›)
        | (simp only [algorithm1, algorithm1_query]
           rw [hfbg, hb]
           split_ifs <;> first | rfl | exact ih ‹_›)
  intro s hreach hpos u hlt
  exfalso
  change 0 < potential1_fun n z s at hpos
  change potential1_fun n z s
      < potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1)) at hlt
  -- the query of s is not optimal
  have hnq : ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) := by
    intro h
    have h0 : potential1_fun n z s = 0 := by
      unfold potential1_fun
      rw [if_pos h]
    rw [h0] at hpos
    exact lt_irrefl _ hpos
  -- the new incumbent B and its fitness
  obtain ⟨B, hBdef⟩ : ∃ B : Bitstring n,
      B = (if s.2.1 = true then (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then s.1 else s.2.2.1)
           else s.1) := ⟨_, rfl⟩
  have hbu : (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1 = B := by
    rw [hBdef]; exact hb _ _ _
  have hFB : (problemClass n).F z B
      = (if s.2.1 = true then max ((problemClass n).F z s.2.2.1) ((problemClass n).F z s.1)
         else (problemClass n).F z s.1) := by
    have hfb := hinv s hreach
    rw [hBdef]
    by_cases h1 : s.2.1 = true
    · rw [if_pos h1, if_pos h1]
      have hfb' := hfb h1
      by_cases h2 : (problemClass n).F z s.1 ≥ s.2.2.2.1
      · rw [if_pos h2]
        rw [hfb'] at h2
        exact (max_eq_right h2).symm
      · rw [if_neg h2]
        rw [hfb'] at h2
        push_neg at h2
        exact (max_eq_left h2.le).symm
    · rw [if_neg h1, if_neg h1]
  -- monotonicity: g s' ≤ g s
  have hmono : potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      ≤ potential1_fun n z s := by
    have hgs : potential1_fun n z s
        = min 1 ((1 + -((problemClass n).F z B)) / (((n:ℝ) + 1) * ((n:ℝ) * (n:ℝ) + 1) + 1)) := by
      unfold potential1_fun
      rw [if_neg hnq, ← hFB]
    rw [hgs]
    unfold potential1_fun
    rw [hflag u s ((problemClass n).F z s.1), hbu]
    first
      | rw [if_pos rfl]
      | simp only [eq_self_iff_true, if_true]
    by_cases hT : ∀ y : Bitstring n, (problemClass n).F z y ≤
        (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
    · rw [if_pos hT]
      rw [hgs] at hpos
      exact hpos.le
    · rw [if_neg hT]
      apply min_le_min le_rfl
      have hnum : 1 + -(max ((problemClass n).F z B)
            ((problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).1))
          ≤ 1 + -((problemClass n).F z B) := by
        linarith [le_max_left ((problemClass n).F z B)
          ((problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).1)]
      first
        | exact div_le_div_of_nonneg_right hnum hR.le
        | exact (div_le_div_right hR).mpr hnum
        | (gcongr)
  exact absurd hlt (not_lt.mpr hmono)

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  intro s hreach hpos u hlt
  have hw := Worsen1_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
  exfalso
  exact hw

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s hreach u hu
  -- an optimal point exists: Bitstring n is finite (it injects into Fin n → Bool) and nonempty
  haveI hfin : Finite (Bitstring n) := by
    first
      | infer_instance
      | exact Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i)
          (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
      | (unfold Bitstring; infer_instance)
  haveI hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hex : ∃ y : Bitstring n, ∀ x : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y := by
    first
      | exact Finite.exists_max ((problemClass n).F z)
      | (obtain ⟨y, hy⟩ := Finite.exists_max ((problemClass n).F z); exact ⟨y, hy⟩)
      | exact Fintype.exists_max ((problemClass n).F z)
  have hopt : ∀ x : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z
      (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun y : Bitstring n => ∀ x : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y)) :=
    Classical.epsilon_spec hex
  have hu' : (algorithm1_step n (u, s, (problemClass n).F z s.1)).1 =
      @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun y : Bitstring n => ∀ x : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y) := hu
  show potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1)) = 0
  unfold potential1_fun
  rw [hu', if_pos hopt]










