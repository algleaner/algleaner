-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

abbrev Alg1State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  -- lswRank: rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- lswLevel: the k coordinates of largest lam
  let lswLevel : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if lswRank lam i < k then true else false)
  -- lswMask: sparse noise mask, bias 1/(n+1)
  let lswMask : Bitstring n := rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand
  (xorBitstring (lswLevel (fun _ => (1/2 : ℝ)) 0) lswMask, false, (fun _ => (1/2 : ℝ)), 0,
   (fun _ => (0 : ℝ)), 0, lswLevel (fun _ => (1/2 : ℝ)) 0, false)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
  -- lswRank: rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- lswLevel: the k coordinates of largest lam
  let lswLevel : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if lswRank lam i < k then true else false)
  let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let lswEta : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  -- sparse noise mask, bias 1/(n+1)
  let mask : Bitstring n := rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand
  if isInitialised then
    if found then
      (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, true)
    else if fx' ≥ 0 then
      (xorBitstring x' mask, true, lam, k, gacc, prevF, x', true)
    else if x' = tgt then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k < (n:ℝ) then
        let S := lswLevel lam (k + 1)
        (xorBitstring S mask, true, lam, k + 1, gacc', fx', S, false)
      else
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
        let S := lswLevel lam' 0
        (xorBitstring S mask, true, lam', 0, (fun _ => (0 : ℝ)), 0, S, false)
    else
      (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, false)
  else
    let S := lswLevel lam 0
    (xorBitstring S mask, true, lam, 0, (fun _ => (0 : ℝ)), 0, S, false)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    first
      | exact (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
      | exact (measurable_from_top (f := fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
  have hofFn : ∀ {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Fin n → Bool},
      (∀ i, Measurable (fun a => g a i)) → Measurable (fun a => bitstring_ofFn (g a)) := by
    intro g hg
    first
      | exact (measurable_of_countable (fun h : Fin n → Bool => bitstring_ofFn h)).comp (measurable_pi_lambda _ hg)
      | exact (measurable_from_top (f := fun h : Fin n → Bool => bitstring_ofFn h)).comp (measurable_pi_lambda _ hg)
  have hlt1 : ∀ {F G : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable G → Measurable (fun a => if F a < G a + 1 then true else false) := by
    intro F G hF hG
    exact Measurable.ite (measurableSet_lt hF (hG.add_const 1)) measurable_const measurable_const
  have hlt : ∀ {F G : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable G → Measurable (fun a => if F a < G a then true else false) := by
    intro F G hF hG
    exact Measurable.ite (measurableSet_lt hF hG) measurable_const measurable_const
  have hclamp : ∀ {F : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable (fun a => if F a > 1 then (1:ℝ) else if F a < 0 then 0 else F a) := by
    intro F hF
    exact Measurable.ite (measurableSet_lt measurable_const hF) measurable_const
      (Measurable.ite (measurableSet_lt hF measurable_const) measurable_const hF)
  have hL : ∀ j : Fin n, Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => a.2.1.2.2.1 j) := by
    intro j
    exact (measurable_pi_apply j).comp (by measurable_proj)
  have hrank : ∀ {L : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Fin n → ℝ},
      (∀ j, Measurable (fun a => L a j)) → ∀ i : Fin n,
      Measurable (fun a => ∑ j : Fin n, (if L a i < L a j then (1:ℝ)
        else if L a j = L a i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)) := by
    intro L hL' i
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact Measurable.ite (measurableSet_lt (hL' i) (hL' j)) measurable_const
      (Measurable.ite (measurableSet_eq_fun (hL' j) (hL' i))
        (Measurable.ite (MeasurableSet.const _) measurable_const measurable_const) measurable_const)
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  any_goals (refine hxor ?_ ?_)
  any_goals (exact (measurable_rand_bits_of_rand2 n _).comp measurable_fst)
  any_goals (refine hofFn (fun i => ?_))
  any_goals (refine hlt1 ?_ ?_)
  any_goals (refine hlt ?_ ?_)
  any_goals (exact hrank (L := fun a => a.2.1.2.2.1) hL _)
  any_goals (refine Finset.measurable_sum _ (fun j _ => ?_))
  any_goals (refine Measurable.ite (measurableSet_lt ?_ ?_) measurable_const (Measurable.ite (measurableSet_eq_fun ?_ ?_) (Measurable.ite (MeasurableSet.const _) measurable_const measurable_const) measurable_const))
  any_goals (refine hclamp ?_)
  any_goals (refine Measurable.sub ?_ (Measurable.const_mul ?_ _))
  any_goals (refine Measurable.ite (measurableSet_eq_fun (Measurable.add_const ?_ 1) ?_) ?_ ?_)
  any_goals (exact hrank (L := fun a => a.2.1.2.2.1) hL _)
  any_goals (refine Measurable.sub ?_ ?_ <;> measurable_proj)
  all_goals first
    | exact measurable_const
    | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
    | measurable_proj
    | (measurable_tuple <;> first
        | exact measurable_const
        | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
        | measurable_proj)

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  cases isInit
  · refine ⟨rand_of_bitstring n (xorBitstring (bitstring_ofFn (fun i => if (∑ j : Fin n,
        (if lam i < lam j then (1:ℝ) else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0)
          else 0)) < (0:ℝ) then true else false)) x), 0, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [rand_inverse_general' n _ hp]
    first
      | exact xor_bitstring_xxy
      | exact xor_bitstring_xxy _ _
  · cases found
    · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      dsimp only
      simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
      rw [rand_inverse_general' n _ hp]
      first
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _
    · refine ⟨rand_of_bitstring n (xorBitstring tgt x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      dsimp only
      simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
      rw [rand_inverse_general' n _ hp]
      first
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have key : ∀ T : Bitstring n,
      xorBitstring T (all_zeros_bitstring n) ≠ xorBitstring T (all_ones_bitstring n) := by
    intro T h
    have h2 := congrArg (xorBitstring T) h
    rw [xor_bitstring_xxy, xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  have h0 := rand_inverse_general' n _ hp (all_zeros_bitstring n)
  have h1 := rand_inverse_general' n _ hp (all_ones_bitstring n)
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  cases isInit
  · simp only [Bool.false_eq_true, if_false]
    rw [h0, h1]
    first | exact key _ | (dsimp only; exact key _)
  · cases found
    · simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
      by_cases hf : f ≥ 0
      · simp only [hf, if_true]
        rw [h0, h1]
        first | exact key _ | (dsimp only; exact key _)
      · simp only [hf, if_false]
        by_cases hq : q = tgt
        · subst hq
          simp only [eq_self_iff_true, if_true]
          by_cases hk : k < (n:ℝ)
          · simp only [hk, if_true]
            rw [h0, h1]
            first | exact key _ | (dsimp only; exact key _)
          · simp only [hk, if_false]
            rw [h0, h1]
            first | exact key _ | (dsimp only; exact key _)
        · simp only [hq, if_false]
          rw [h0, h1]
          first | exact key _ | (dsimp only; exact key _)
    · simp only [eq_self_iff_true, if_true]
      rw [h0, h1]
      first | exact key _ | (dsimp only; exact key _)

-- ==================== Stage 5 ====================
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
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hlt : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hp) ENNReal.one_ne_top).mpr hp
    simpa using h
  have hmask : rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand_const_one
      = all_zeros_bitstring n := by
    have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
    rw [← allzeros]
    unfold rand_bits_of_rand2
    congr 1
    funext i
    have hn : ¬ ((rand_const_one i : ℝ) ≤ ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal) := by
      unfold rand_const_one
      simp only [Set.Icc.coe_one]
      exact not_le.mpr hlt
    simp only [hn, if_false]
  obtain ⟨r1, f1, h1⟩ := algorithm1_completeness1 n n_gt_two (all_ones_bitstring n)
    (algorithm1_init n rand_const_one) (ReachableState.base _)
  have hr1 : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)) :=
    ReachableState.next r1 f1 (ReachableState.base _)
  have e1 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.1 = true := by
    simp [algorithm1_step, algorithm1_init]
  have e2 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.2 = false := by
    simp [algorithm1_step, algorithm1_init]
  unfold algorithm1_query at h1
  generalize hs : algorithm1_step n (r1, algorithm1_init n rand_const_one, f1) = s1 at h1 hr1 e1 e2
  obtain ⟨q1, b1, lam1, k1, g1, pf1, t1, fd1⟩ := s1
  dsimp only at h1 e1 e2
  subst h1 e1 e2
  apply not_rs_corollary1 n _ hr1
  unfold algorithm1_query algorithm1_step
  dsimp only
  simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
  rw [hmask]
  intro h
  have h2 := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h2

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hlt : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hp) ENNReal.one_ne_top).mpr hp
    simpa using h
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  have hmask : rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand_const_one
      = all_zeros_bitstring n := by
    rw [← allzeros]
    unfold rand_bits_of_rand2
    congr 1
    funext i
    have hn : ¬ ((rand_const_one i : ℝ) ≤ ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal) := by
      unfold rand_const_one
      simp only [Set.Icc.coe_one]
      exact not_le.mpr hlt
    simp only [hn, if_false]
  obtain ⟨r1, f1, h1⟩ := algorithm1_completeness1 n n_gt_two (all_ones_bitstring n)
    (algorithm1_init n rand_const_one) (ReachableState.base _)
  have hr1 : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)) :=
    ReachableState.next r1 f1 (ReachableState.base _)
  have e1 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.1 = true := by
    simp [algorithm1_step, algorithm1_init]
  have e2 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.2 = false := by
    simp [algorithm1_step, algorithm1_init]
  have e3 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.1
      = all_zeros_bitstring n := by
    rw [← allzeros]
    unfold algorithm1_step algorithm1_init
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    congr 1
    funext i
    rw [if_neg]
    exact not_lt.mpr (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num))
  unfold algorithm1_query at h1
  generalize hs : algorithm1_step n (r1, algorithm1_init n rand_const_one, f1) = s1 at h1 hr1 e1 e2 e3
  obtain ⟨q1, b1, lam1, k1, g1, pf1, t1, fd1⟩ := s1
  dsimp only at h1 e1 e2 e3
  subst h1 e1 e2 e3
  have hne : all_ones_bitstring n ≠ all_zeros_bitstring n := all_ones_ne_all_zeros n
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  -- first step with f1 = 0: freeze on the current query
  have hA : algorithm1_step n (rand_const_one,
      (all_ones_bitstring n, true, lam1, k1, g1, pf1, all_zeros_bitstring n, false), 0)
      = (xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_ones_bitstring n, true) := by
    unfold algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [hmask]
  -- first step with f2 = -1: noisy retry of the target
  have hC : algorithm1_step n (rand_const_one,
      (all_ones_bitstring n, true, lam1, k1, g1, pf1, all_zeros_bitstring n, false), -1)
      = (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_zeros_bitstring n, false) := by
    unfold algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, hneg, hne]
    rw [hmask]
  have hB : algorithm1_query n (algorithm1_step n (rand_const_one,
      (xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_ones_bitstring n, true), 0))
      = xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n) := by
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true]
    rw [hmask]
  have hD : algorithm1_query n (algorithm1_step n (rand_const_one,
      (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_zeros_bitstring n, false), 0))
      = xorBitstring (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n))
          (all_zeros_bitstring n) := by
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [hmask]
  refine ⟨_, hr1, rand_const_one, rand_const_one, 0, -1, 0, ?_⟩
  rw [hA, hC, hB, hD]
  intro h
  have h2 := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  simp only [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h2
  simp at h2

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, (fun _ => (0:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false),
          (all_zeros_bitstring n, false, (fun _ => (0:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false),
          rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  exact Bool.noConfusion h2

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := by
  first | exact Prod.instMeasurableSpace | infer_instance

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := by
  first | exact instTopologicalSpaceProd | infer_instance

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by
  first | exact pseudoMetrizableSpace_prod | infer_instance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by
  first | exact Prod.borelSpace | infer_instance

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by
  first | exact instSecondCountableTopologyProd | infer_instance

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    first
      | exact (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
      | exact (measurable_from_top (f := fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
  unfold algorithm1_init
  dsimp only
  refine Measurable.prod_mk ?_ measurable_const
  exact hxor measurable_const (measurable_rand_bits_of_rand2 n _)

-- ==================== Stage 10 ====================
lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  first
    | exact measurable_fst
    | measurable_proj

-- ==================== Stage 11 ====================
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
    ((algorithm1 n).step  = algorithm1_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- /- potential_proposals
-- 
-- Notation (all term-mode; s = (q, isInit, lam, k, gacc, prevF, tgt, found)):
--   F      := (problemClass n).F z                     (F ≤ 0, F = −f, integer valued)
--   B      := (rangeBound n : ℝ)                        (B ≥ 1)
--   η      := 1 / ((n:ℝ) * B^2)                         (the step size used by algorithm1_step; 0 < η ≤ 1)
--   c      := η / (2*(n:ℝ) + 4)                          (walk-progress unit; c·(2n+3) ≤ η ≤ 1)
--   ystar  := Classical.epsilon (fun x : Bitstring n => F x = 0)    (a fixed minimiser of f; exists
--             because some x has f x = 0; F ystar = 0 by Classical.epsilon_spec)
--   ybit i := if getBit ystar i then (1:ℝ) else 0
--   Φ(lam) := ∑ i, (lam i − ybit i)^2                    (squared distance of lam to 1_{ystar})
--   kc     := max 0 (min k (n:ℝ))                        (k clamped to [0,n]; = k on reachable states)
-- 
-- CANDIDATE 1 (level-set walk potential)
--   g z s = if F q ≥ 0 then 0 else core s / ((n:ℝ) + 1), where
--      core s = if found then c
--               else min (Φ lam) (n:ℝ)
--                    + (if isInit then c * (2*((n:ℝ) + 1 − kc) − (if q = tgt then 1 else 0))
--                       else c * (2*(n:ℝ) + 3))
--   state components read: q (query), isInit, lam [LEARNED], k, tgt, found.
--   R1 OPT-IFF: g z s ≤ 0 exactly when q is fitness-maximal, because
--      (→) if F q < 0 then core s ≥ c > 0 (min Φ n ≥ 0 and the walk term is ≥ c since kc ≤ n,
--          or core = c when found), so g > 0; hence g ≤ 0 forces F q ≥ 0, and with submod_F_ub
--          F q = 0, i.e. z.val q = 0, which is optimality by submod_optimality;
--      (←) if q is optimal then z.val q = 0 (submod_optimality) so F q = 0 ≥ 0 and g = 0.
--      Holds for every s of the type and every n (the clamps min/max make core well-behaved on
--      unreachable values; no 2 < n needed).
--   R2 BOUNDS: 0 ≤ core ≤ n + c(2n+3) ≤ n + 1 (min Φ n ≤ n; kc ∈ [0,n] so the walk term is in
--      [c, c(2n+2)] or equals c(2n+3); c(2n+3) ≤ η ≤ 1 by one_le_rangeBound), so g ∈ [0,1] after
--      dividing by n+1.
--   R3 MEASURABILITY STYLE: atomic ifs (F q ≥ 0 via measurable_from_top on the query projection;
--      Bool guards isInit/found; q = tgt equality of Bitstrings, ite_eq_countable), a Finset sum of
--      squares of (pi-read lam i − constant), min/max of reals, real arithmetic. Leaves: projections,
--      `a.2.1.2.2.1 i` pi reads, `F (a.1)` (from_top), constants.
--   R4 DRIFT COMPATIBILITY (the Stage-0 story made exact): at every reachable non-optimal state the
--      potential NEVER increases, and it drops by at least c/(n+1) whenever the fresh mask is zero
--      (probability (n/(n+1))ⁿ ≥ 1/e):
--        · clean level-set observation with k < n: k → k+1, walk term drops by ≥ c for EVERY draw;
--        · noisy retry: unchanged, or drops by c when the new mask is 0 (query = tgt);
--        · clean observation with k = n (walk complete): lam' = clamp(lam − η g) with g the fitness-
--          difference vector along the level-set chain of lam, a subgradient of the Lovász extension
--          L_f at lam. No level set of the walk was optimal (else found would be set), so all have
--          f ≥ 1 (integrality), L_f(lam) ≥ 1, ⟨g, lam − 1_{ystar}⟩ ≥ L_f(lam) − f(ystar) ≥ 1,
--          |g_i| ≤ B, and Φ(lam') ≤ Φ − 2η + η²nB² = Φ − η; the walk term rises by at most
--          c(2n+1), so core drops by ≥ η − c(2n+1) = 3c for EVERY draw;
--        · first step from the init state (isInit = false): walk term c(2n+3) → ≤ c(2n+2);
--        · found phase: core = c, and a zero mask re-queries the stored optimum (g → 0).
--      Order: ε1 = c/(n+1) = 1/(n B² (2n+4)(n+1)) = 1/poly(n) (B = n^c), pGood ≈ 1/e, Worsen = ∅;
--      so ε·p = 1/poly(n) versus 2⁻ⁿ.
--   R5 FINE-GRAINED: for problemWitness (onemax, optimum all-zeros) and the state
--      (all_ones_bitstring n, true, (fun _ => 1/2), 0, (fun _ => 0), 0, all_ones_bitstring n, true)
--      (found phase, query all-ones, F = −n < 0), g = c/(n+1) ∈ (0,1).
-- 
-- CRITIQUE OF CANDIDATE 1, then CANDIDATE 2.
--   Candidate 1 is correct but heavy: the k = n transition needs the Lovász subgradient inequality
--   (a telescoping/Abel-summation argument over the rank order plus submodularity on consecutive
--   level sets) and an invariant that gacc/prevF hold the true fitness differences of the current walk.
--   A structurally different attempt that avoids this reads only the fitness of the query:
-- CANDIDATE 2 (pure fitness gap)
--   g z s = −F q / B.
--   components read: q only.  R1 holds (g ≤ 0 ⇔ F q = 0 ⇔ optimal); R2 holds (F ∈ [−B,0]);
--   R3 trivial; R5 holds (onemax, one-bit point: g = 1/B).
--   R4 FAILS: the level-set queries are not monotone in fitness — consecutive level sets S_k, S_{k+1}
--   can have arbitrary f-values, and the walk deliberately visits bad sets to measure differences;
--   g jumps up with probability ≈ 1 at many reachable states, so Worsen has mass ≈ 1 > p/2. The
--   [LEARNED] component lam does not appear, so it cannot drive this g. Rejected.
-- 
-- CRITIQUE OF CANDIDATES 1–2, then CANDIDATE 3.
--   Candidate 2 ignores lam; candidate 1 couples Φ(lam) with the walk index. A lighter variant keeps
--   only the Φ(lam) term:
-- CANDIDATE 3 (distance only)
--   g z s = if F q ≥ 0 then 0 else (min (Φ lam) n + c) / (n+1).
--   R1, R2, R3, R5 hold as for candidate 1 (R5: same witness, g = (Φ+c)/(n+1) ∈ (0,1) for lam = 1/2).
--   R4 FAILS at the mid-walk states: lam is constant during a walk, so for the n clean observations
--   and all noisy retries between two lam-updates the potential does not move at all — no draw set of
--   positive mass decreases it at those reachable states, violating the per-step drift requirement.
--   (It would certify the walk-level drift only.) Rejected.
-- 
-- RANKED SHORTLIST
--   1. Candidate 1 — the only one passing R1–R5: lam drives Φ down by η per walk, and the walk term
--      turns that into a per-step drop of c/(n+1) with Worsen = ∅, pGood ≈ 1/e.
--   (Candidates 2 and 3 fail R4.)
-- -/
-- 
-- -- (no Lean declaration; potential_proposals is consumed by Stage 9b via the ledger)
-- 
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================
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
noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  let s : Alg1State n := state
  let B : ℝ := (rangeBound n : ℝ)
  let η : ℝ := 1 / ((n:ℝ) * B ^ 2)
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let ystar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x : Bitstring n => (problemClass n).F z x = 0)
  let Φ : ℝ := ∑ i : Fin n, (s.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0)) ^ 2
  let kc : ℝ := max 0 (min s.2.2.2.1 (n:ℝ))
  if (problemClass n).F z s.1 ≥ 0 then 0
  else
    (if s.2.2.2.2.2.2.2 then c
     else min Φ (n:ℝ) +
       (if s.2.1 then c * (2 * ((n:ℝ) + 1 - kc) - (if s.1 = s.2.2.2.2.2.2.1 then 1 else 0))
        else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  show (0:ℝ) ≤ _
  unfold potential1_fun
  dsimp only
  split_ifs
  · exact le_refl 0
  · positivity
  all_goals
    apply div_nonneg _ (by positivity)
    apply add_nonneg (by positivity)
    apply mul_nonneg hc.le
    linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hη1 : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hcη : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3)
      ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by
    have hηpos : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by positivity
    have hfrac : (2 * (n:ℝ) + 3) / (2 * (n:ℝ) + 4) ≤ 1 := by
      rw [div_le_one (show (0:ℝ) < 2 * (n:ℝ) + 4 by positivity)]
      linarith
    calc 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3)
        = 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) * ((2 * (n:ℝ) + 3) / (2 * (n:ℝ) + 4)) := by ring
      _ ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hfrac hηpos.le
      _ = 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := mul_one _
  have hcb : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3) ≤ 1 :=
    le_trans hcη hη1
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  have hkc0 : 0 ≤ max 0 (min k (n:ℝ)) := le_max_left _ _
  unfold potential1_fun
  dsimp only
  split_ifs
  · norm_num
  · rw [div_le_one (by positivity)]
    nlinarith
  all_goals
    rw [div_le_one (by positivity)]
    refine le_trans (add_le_add (min_le_right _ _) (?_ : _ ≤ (1:ℝ))) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) hcb

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  show potential1_fun n z (q, b, lam, k, g, pf, t, fd) ≤ 0 ↔
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z q
  rw [submod_optimality n z q]
  have hF : (problemClass n).F z q = -(z.val q) := by
    first
      | rfl
      | simp [problemClass]
      | (unfold problemClass; rfl)
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  constructor
  · intro h
    by_contra hne
    have h1 : 1 ≤ z.val q := submod_one_le_of_ne_zero n z q hne
    have hng : ¬ ((problemClass n).F z q ≥ 0) := by
      rw [hF]
      linarith
    have hpos : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := by
      unfold potential1_fun
      dsimp only
      rw [if_neg hng]
      split_ifs
      · positivity
      all_goals
        apply div_pos _ (by positivity)
        apply add_pos_of_nonneg_of_pos (by positivity)
        apply mul_pos hc
        linarith
    linarith
  · intro h0
    unfold potential1_fun
    dsimp only
    rw [if_pos]
    first
      | (rw [hF, h0]; norm_num)
      | (rw [h0]; norm_num)
      | simp [h0]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n, (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, (fun _ => (1/2:ℝ)), 0,
    (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, true), ?_⟩
  have hF := submod_witness_intermediate n
  have hng : ¬ ((problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) ≥ 0) := by
    rw [hF]
    norm_num
  have hnpos : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hη : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by positivity
  have hη1 : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
    nlinarith
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hcle : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4)
      ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := div_le_self hη.le (by linarith)
  unfold potential1_fun
  dsimp only
  rw [if_neg hng, if_pos rfl]
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hq : ∀ h : Bitstring n → ℝ, Measurable (fun a : Alg1State n => h a.1) := by
    intro h
    first
      | exact (measurable_from_top (f := h)).comp measurable_fst
      | exact (measurable_of_countable h).comp measurable_fst
  dsimp [potential1_fun]
  measurable_tuple
  all_goals first
    | exact measurable_const
    | exact hq _
    | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
    | measurable_proj
    | (measurable_tuple <;> first
        | exact measurable_const
        | exact hq _
        | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
        | measurable_proj)

-- ==================== Stage 17 ====================
noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n
theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := by
  rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- ```lean4
-- /- drift_design
-- 
-- Notation. s = (q, b, lam, k, gacc, prevF, t, fd) (query, isInit, lam [LEARNED], walk index, subgradient
-- accumulator, previous clean fitness, target, found). F := (problemClass n).F z (F ≤ 0, integer, F = −f).
-- B := (rangeBound n : ℝ), η := 1/(n·B²), c := η/(2n+4). p := 1/((n:ENNReal)+1) (the mask bias).
-- mask u := rand_bits_of_rand2 n p u. rank lam i := ∑ j, (if lam i < lam j then 1 else if lam j = lam i
-- then (if j < i then 1 else 0) else 0) (a natural number in [0, n−1]; distinct for distinct i).
-- level lam m := bitstring_ofFn (fun i => if rank lam i < m then true else false) (the m coordinates with
-- largest lam; level lam 0 = all-zeros, level lam n = all-ones). ystar := Classical.epsilon (F · = 0).
-- 
-- 1. RECALL.
--    g z s = if F q ≥ 0 then 0 else core s / (n+1), with
--      core s = if fd then c else min Φ n + (if b then c·(2(n+1−kc) − [q = t]) else c·(2n+3)),
--      Φ = ∑ i (lam i − [getBit ystar i])², kc = max 0 (min k n).
--    [LEARNED] component read: lam (through Φ); bookkeeping: k, t, q, b, fd.
--    Sampler: SCALAR rand_bits_of_rand2 n (1/((n:ENNReal)+1)) u, used as an XOR mask:
--    nextQuery = xorBitstring T (mask u) with T independent of u in every branch.
-- 
--    REACHABILITY INVARIANT INV(s) (proved once by induction on ReachableWith; the fitness fed to step
--    is the TRUE fitness F q):
--      (I0) ∀ i, 0 ≤ lam i ≤ 1  (init 1/2; lswClamp keeps [0,1]).  Hence Φ ≤ n, so min Φ n = Φ.
--      (I1) b = false → k = 0 ∧ fd = false  (only the init state has b = false).
--      (I2) b = true ∧ fd = false → ∃ m : ℕ, m ≤ n ∧ k = m ∧ t = level lam m
--             ∧ (∀ j < m, F (level lam j) ≤ −1)
--             ∧ (1 ≤ m → prevF = F (level lam (m−1)))
--             ∧ (∀ i, rank lam i + 2 ≤ m → gacc i = F (level lam (rank i)) − F (level lam (rank i + 1))).
--      (I3) fd = true → F t = 0 (t is optimal).
--    Preservation: init → m = 0; found branch keeps t; `fx' ≥ 0` branch stores t := q with F q = fx' ≥ 0,
--    so F q = 0 (submod_F_ub); clean k = m < n: the observation F q = F (level lam m) = fx' < 0 gives
--    F (level lam m) ≤ −1 (submod_F_le_neg_one_of_not_optimal / integrality), prevF := F(level m), and the
--    coordinate with rank m−1 gets gacc := F(level(m−1)) − F(level m); clean k = n: reset to m = 0 with
--    lam' = clamp ∈ [0,1]; noisy: only q changes.
-- 
-- 2. GOOD SET AND ε1.
--    Good1 n z s = {u | rand_bits_of_rand2 n (1/((n:ENNReal)+1)) u = all_zeros_bitstring n}
--    (state-independent: the zero mask, i.e. the next query is exactly the intended target T).
--    ε1 n = 1 / ((n:ℝ) * (rangeBound n : ℝ)^2 * (2*(n:ℝ) + 4) * ((n:ℝ) + 1))   ( = c/(n+1) ).
--    WHY (for every reachable s with g s > 0, i.e. F q ≤ −1, and u ∈ Good1): case analysis on the step.
--      · b = false (init state): next state has b = true, k = 0; core goes from Φ + c(2n+3) to at most
--        Φ + c(2n+2) (or g' = 0): drop ≥ c/(n+1) for EVERY u.
--      · fd = true: core = c; zero mask ⇒ next query = t, optimal by (I3) ⇒ g' = 0: drop = c/(n+1).
--      · b ∧ ¬fd, q ≠ t (noisy retry): lam, k, t unchanged; zero mask ⇒ next query = t ⇒ the indicator
--        [q' = t] switches on: core drops by exactly c.
--      · b ∧ ¬fd, q = t, k = m < n (clean observation): k → m+1: walk term 2(n+1−m)−1 → ≤ 2(n−m): drop ≥ c
--        for EVERY u.
--      · b ∧ ¬fd, q = t, k = n (walk complete — the WORST case of the argument): by (I2) and F q ≤ −1 all
--        level sets S_j = level lam j, j = 0..n, have f_j := −F(S_j) ≥ 1, and gacc' = g with
--        g_i = f(S_{r_i+1}) − f(S_{r_i}) (r_i = rank lam i). Lovász-extension facts (proved inline):
--          (L1) ∑ g_i lam_i ≥ 1 − f_0  [reindex by the rank bijection: ∑_k (f_{k+1} − f_k) μ_k with
--               μ_k = lam of the rank-k coordinate, non-increasing in k, in [0,1]; induction on m:
--               ∑_{k<m}(f_{k+1}−f_k)μ_k + f_0 ≥ 1 + μ_{m−1}(f_m − 1)];
--          (L2) ∑ g_i ystar_i ≤ f(ystar) − f_0 = −f_0  [each rank-k term ≤ f(Y∩S_{k+1}) − f(Y∩S_k) by
--               isSubmodular applied to S_k and Y∩S_{k+1}; telescopes to f(Y) − f(∅)];
--          (L3) |g_i| ≤ B (values of f lie in [0,B]).
--        Hence ∑ g_i (lam_i − ystar_i) ≥ 1 and, clamping being non-expansive toward a 0/1 point,
--        Φ(lam') ≤ Φ − 2η + η²·n·B² = Φ − η. The walk term restarts at ≤ c(2n+2) from c, so
--        core' ≤ Φ − η + c(2n+2) = core − (η − c(2n+1)) = core − 3c: drop ≥ 3c/(n+1) ≥ ε1 for EVERY u.
--    Every case drops by ≥ c/(n+1) = ε1 on Good1. (No case needs 2 < n.)
-- 
-- 3. pGood1 n = 1/3.
--    P[mask = all-zeros] = ∏_i (1 − 1/(n+1)) = (n/(n+1))ⁿ = 1/(1 + 1/n)ⁿ ≥ 1/e > 1/3, using
--    (1 + 1/n)ⁿ ≤ exp(1/n)ⁿ = e < 3 (Real.add_one_le_exp, Real.exp_one_lt_d9). Via
--    prob_rand_bits_of_unif3_toReal with x = all_zeros (every getBit false), p.toReal = 1/(n+1) ∈ [0,1].
--    Uniform over ALL states (the set does not depend on s).
-- 
-- 4. NEGATIVE SETS. Can g increase from a reachable non-optimal state? NO.
--    The case analysis of item 2 holds for EVERY draw u (not only zero masks): the init step, clean
--    observations and walk completion drop core for every u; noisy retries and the found phase leave core
--    unchanged unless the mask is zero (then it drops); and g' = 0 whenever the next query is optimal.
--    Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--    One-line fact for Stage 10g: "a draw that increases g would contradict the per-branch bound
--    g z (step (u, s, F q)) ≤ g z s (walk term non-increasing, and Φ(lam') ≤ Φ − η at walk completion by
--    the Lovász inequality)".
-- 
-- 5. JUMP SET AND pj1.
--    Jump1 n z s = {u | potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s))) = 0}
--    pj1 n = (1 / ((n:ℝ) + 1)) ^ (n:ℕ)   (0 < pj1 < 1 since n ≥ 1).
--    Every u ∈ Jump1 makes g exactly 0 by definition.
--    Mass: for every state s (reachable or not) and fitness f, let T := algorithm1_query n (algorithm1_step
--    n (rand_of_bitstring n (all_zeros_bitstring n), s, f)). Structural lemma (case analysis as in Stage 3):
--    ∀ u, algorithm1_query n (algorithm1_step n (u, s, f)) = xorBitstring T (mask u). Draws with
--    mask u = xorBitstring T ystar give next query ystar (xor_bitstring_xxy), which is optimal
--    (F ystar = 0), so g' = 0: {u | mask u = xorBitstring T ystar} ⊆ Jump1 s. Its probability is
--    ∏_i (if bit then 1/(n+1) else n/(n+1)) ≥ (1/(n+1))ⁿ (each factor ≥ 1/(n+1)). Uniform in s (F2 OK).
-- 
-- 6. SPEEDUP CERTIFICATE.
--    ε1·pGood1 = 1 / (3·n·B²·(2n+4)·(n+1)), B = n^c (c = rangeExp ≥ 1).
--    With δ = 1: need 2·2⁻ⁿ < 1/(3 n B² (2n+4)(n+1)), i.e. 6·n·n^{2c}·(2n+4)(n+1) < 2ⁿ.
--    Since (2n+4)(n+1) ≤ 12 n² for n ≥ 1, it suffices that 72·n^{2c+3} < 2ⁿ. This is "polynomial <
--    exponential for large n": it holds for all n > n0 with n0 depending only on the class constant c
--    (e.g. from Mathlib's `tendsto_pow_const_div_const_pow_of_one_lt` / eventually-atTop, or an explicit
--    induction: once 72·n^{d} < 2ⁿ with d = 2c+3 and n ≥ 2d·(something), the ratio ((n+1)/n)^d ≤ 2 keeps
--    it). Base case at n0 = 2^{2c+10}-scale; the certificate is asymptotic in n with c fixed. This is the
--    hardest arithmetic obligation (10c).
-- 
-- 7. LEAN PROVABILITY.
--    10e: Good1 idiom (ii) (sampler = constant all_zeros); Worsen1, BigWorsen1 idiom (i)
--         (MeasurableSet.const False / empty); Jump1: preimage of {0} under the measurable map
--         q ↦ potential1_fun n z ((algorithm1 n).step (q.2, q.1, F ((algorithm1 n).query q.1)))
--         (potential1_measurable ∘ ms_step ∘ (snd, fst, F∘query∘fst)), via measurableSet_eq_fun / singleton.
--    10f: needs INV (I0–I3) via reachableState? NO — INV uses the TRUE fitness, so it is proved by
--         induction on ReachableWith directly (not via reachableState_of_reachableWith); plus the rank
--         facts and the Lovász inequalities L1–L3 for the walk-completion case.
--    10g: Worsen/BigWorsen = ∅: same case analysis for arbitrary u (non-increase); jumps: by definition.
--    10h: Good1_mass: prob_rand_bits_of_unif3_toReal with p = 1/(n+1), hps from one_div_succ_toReal
--         (value 1/(n+1) ∈ [0,1]); then (n/(n+1))ⁿ ≥ 1/3. Worsen/BigWorsen mass: measure of ∅ = 0.
--    10i: prob_rand_bits_of_unif3_toReal at x = xorBitstring T ystar, product ≥ (1/(n+1))ⁿ factorwise,
--         monotonicity of measure through the inclusion; uniform in s (F2).
-- -/
-- 
-- -- (no Lean declaration; drift design is consumed by Stages 10b/10d via the ledger)
-- 
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ :=
  1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))

noncomputable def pGood1  (n : PNat) : ℝ := 1 / 3

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 1)) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  norm_num

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have h1 : 1 / ((n:ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h0 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
  first
    | exact pow_lt_one h0 h1 (by exact_mod_cast n.ne_zero)
    | exact pow_lt_one₀ h0 h1 (by exact_mod_cast n.ne_zero)

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * rangeExp + 3) (by norm_num : (1:ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (m:ℝ) ^ (2 * rangeExp + 3) / (2:ℝ) ^ m < 1 / 72 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 72))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, by norm_num, ⟨N + 1, Nat.succ_pos N⟩, fun n hn => ?_⟩
  have hnN : N ≤ (n:ℕ) := by
    have : (N + 1 : ℕ) < (n:ℕ) := hn
    omega
  have key := hN n hnN
  have hx : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hn0 : (0:ℝ) ≤ n := by linarith
  have h2n : (0:ℝ) < (2:ℝ) ^ (n:ℕ) := by positivity
  have hkey' : 72 * (n:ℝ) ^ (2 * rangeExp + 3) < (2:ℝ) ^ (n:ℕ) := by
    have k2 := (div_lt_iff h2n).mp key
    linarith
  have hP : 0 ≤ (n:ℝ) ^ (2 * rangeExp) := by positivity
  have hpoly : 6 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      ≤ 72 * (n:ℝ) ^ (2 * rangeExp + 3) := by
    have e1 : ((n:ℝ) ^ rangeExp) ^ 2 = (n:ℝ) ^ (2 * rangeExp) := by
      rw [← pow_mul, mul_comm]
    have e2 : (n:ℝ) ^ (2 * rangeExp + 3) = (n:ℝ) ^ (2 * rangeExp) * (n:ℝ) ^ 3 := by
      rw [pow_add]
    rw [e1, e2]
    have h3 : 12 * (n:ℝ) ^ 2 + 36 * (n:ℝ) + 24 ≤ 72 * (n:ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hP hn0)
    nlinarith [h4]
  have hD : 0 < (n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1) := by positivity
  have h6 : 6 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1)) < (2:ℝ) ^ (n:ℕ) :=
    lt_of_le_of_lt hpoly hkey'
  have e : ε0 n * p0 n = (1 / 2 : ℝ) ^ (n:ℕ) := by
    first
      | (simp [ε0, p0]; done)
      | (unfold ε0 p0; norm_num; done)
      | (unfold ε0 p0; simp [one_div_pow]; done)
      | (unfold ε0 p0; simp [punif_n, ENNReal.toReal_pow, one_div]; done)
      | (unfold ε0 p0; norm_num [punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv]; done)
      | (unfold ε0 p0; rfl)
  rw [e]
  unfold ε1 pGood1
  rw [rangeBound_cast]
  rw [show (1:ℝ) / ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1)) * (1 / 3)
      = 1 / (3 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))) by
        first
          | (rw [one_div_mul_one_div, mul_comm])
          | (rw [div_mul_div_comm, one_mul, mul_comm])
          | (field_simp)
          | (field_simp; ring)]
  rw [show (1 + 1 : ℝ) * ((1 / 2 : ℝ) ^ (n:ℕ)) = 2 / (2:ℝ) ^ (n:ℕ) by rw [one_div_pow]; ring]
  rw [div_lt_div_iff h2n (by positivity)]
  linarith

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u = all_zeros_bitstring n }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u =
      xorBitstring
        (algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
          (problemClass n).F z (algorithm1_query n s))))
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0)) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  simp only [Good1, Set.mem_setOf_eq]
  exact ((measurable_rand_bits_of_rand2 n _).comp measurable_snd) (measurableSet_singleton _)

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen1]

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen1]

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  simp only [Jump1, Set.mem_setOf_eq]
  have h1 : Measurable (fun s : (algorithm1 n).State =>
      (rand_of_bitstring n (all_zeros_bitstring n), s, (problemClass n).F z (algorithm1_query n s))) :=
    measurable_const.prod_mk (measurable_id.prod_mk (((problemClass n).measurable z).comp (algorithm1_query_meas n)))
  have h2 := (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp h1)
  have hT : Measurable (fun s : (algorithm1 n).State =>
      xorBitstring
        (algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
          (problemClass n).F z (algorithm1_query n s))))
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0))) := by
    first
      | exact (measurable_from_top (f := fun b : Bitstring n => xorBitstring b
          (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x : Bitstring n => (problemClass n).F z x = 0)))).comp h2
      | exact (measurable_of_countable (fun b : Bitstring n => xorBitstring b
          (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x : Bitstring n => (problemClass n).F z x = 0)))).comp h2
  exact measurableSet_eq_fun_of_countable ((measurable_rand_bits_of_rand2 n _).comp measurable_snd)
    (hT.comp measurable_fst)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  have hclampsq : ∀ a y : ℝ, (y = 0 ∨ y = 1) → (clamp a - y) ^ 2 ≤ (a - y) ^ 2 := by
    intro a y hy
    show ((if a > 1 then 1 else if a < 0 then 0 else a) - y) ^ 2 ≤ (a - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ a : ℝ, 0 ≤ clamp a ∧ clamp a ≤ 1 := by
    intro a
    show 0 ≤ (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ∧
      (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ≤ 1
    split_ifs <;> constructor <;> linarith
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by η
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ Φ lam - η := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by simp
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2 := by
      show ∑ i : Fin n, (clamp (lam i - η * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      apply Finset.sum_le_sum
      intro i _
      rw [hgac i, ← hGdef i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2
        = Φ lam - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) + η ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      show _ = (∑ i : Fin n, (lam i - ybit i) ^ 2) - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i))
        + η ^ 2 * ∑ i : Fin n, G i ^ 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h1 : 2 * η * 1 ≤ 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : η ^ 2 * (∑ i : Fin n, G i ^ 2) ≤ η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h3 : η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = η := by
      rw [pow_two, mul_assoc, hηB, mul_one]
    linarith [hΦU, hexp]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm1 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ) ∧ s.2.2.2.2.2.2.1 = level s.2.2.1 (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm1 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm1 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm1_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        · show (0:ℝ) = ((0:ℕ):ℝ)
          norm_num
        · show level lam 0 = level lam ((0:ℕ):ℝ)
          norm_num
      · cases fd
        · obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have ht' : t = level lam (m:ℝ) := ht
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk ht hlow hpf hg
          subst hk' ht'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hqt : q = level lam (m:ℝ)
            · rw [if_pos hqt]
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · show level lam ((m:ℝ) + 1) = level lam ((m + 1 : ℕ) : ℝ)
                  rw [Nat.cast_succ]
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · show 0 ≤ clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ∧
                    clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ≤ 1
                  exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  · show (0:ℝ) = ((0:ℕ):ℝ)
                    norm_num
                  · show level (lamU lam (m:ℝ) g pf (F q)) 0 = level (lamU lam (m:ℝ) g pf (F q)) ((0:ℕ):ℝ)
                    norm_num
            · rw [if_neg hqt]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT
  ------------------------------------------------------------------
  intro s hreach hpos u hu
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hmask : mask u = all_zeros_bitstring n := hu
  have hpos' : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  show potential1_fun n z (algorithm1_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential1_fun n z (q, b, lam, k, g, pf, t, fd) - ε1 n
  have hdiv : ∀ A B : ℝ, A ≤ B - c → A / ((n:ℝ) + 1) ≤ B / ((n:ℝ) + 1) - ε1 n := by
    intro A B h
    rw [hε, div_sub_div_same]
    gcongr
  have hdiv0 : ∀ B : ℝ, c ≤ B → (0:ℝ) ≤ B / ((n:ℝ) + 1) - ε1 n := by
    intro B h
    rw [hε, div_sub_div_same]
    apply div_nonneg (by linarith) (by positivity)
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) ^ 2
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hΦ0 : ∀ lam' : Fin n → ℝ, 0 ≤ min (Φ lam') (n:ℝ) := fun lam' => le_min (hΦpos lam') hn.le
  cases b
  · -- the init state
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
    rw [hs_init, hpot, hpot, hmask, hxz, if_neg hFq]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    have hk0 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
    rw [hk0]
    split_ifs <;> first
      | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc])
      | (apply hdiv; nlinarith [hΦ0 lam, hc])
  · cases fd
    · -- walk states
      obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have ht' : t = level lam (m:ℝ) := ht
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      clear hk ht hlow hpf hg
      subst hk' ht'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      rw [hs_walk, if_neg hFq]
      by_cases hqt : q = level lam (m:ℝ)
      · rw [if_pos hqt]
        by_cases hkn : (m:ℝ) < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hkc1 : max 0 (min (m:ℝ) (n:ℝ)) = m := by
            rw [min_eq_left hkn.le, max_eq_right (Nat.cast_nonneg m)]
          have hm1 : (m:ℝ) + 1 ≤ n := by
            have h1 : m < (n:ℕ) := by exact_mod_cast hkn
            have h2 : m + 1 ≤ (n:ℕ) := h1
            exact_mod_cast h2
          have hkc2 : max 0 (min ((m:ℝ) + 1) (n:ℝ)) = (m:ℝ) + 1 := by
            rw [min_eq_left hm1, max_eq_right (by positivity)]
          rw [hkc1, hkc2]
          split_ifs <;> first
            | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
            | (apply hdiv; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
        · -- walk complete: the Lovász step
          have hmn : m = (n:ℕ) := by
            have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
            rw [hrank_nat lam i]
            by_cases hr : rk lam i + 1 = (n:ℕ)
            · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
              rw [hpf' (by omega)]
              have e1 : (n:ℕ) - 1 = rk lam i := by omega
              rw [e1, hqt, hr]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
              exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j (n:ℕ) with h | h
            · exact hlow' j h
            · have hjn : j = (n:ℕ) := by omega
              rw [hjn, ← hqt]
              exact hFq1
          have hL := hlov lam g pf (F q) hI0' hlowall hgacc
          have hk00 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
          have hknn : max 0 (min ((n:ℕ):ℝ) ((n:ℕ):ℝ)) = ((n:ℕ):ℝ) := by
            rw [min_self, max_eq_right hn.le]
          rw [hk00, hknn, min_eq_left hΦn]
          have hcη' : c * (2 * (n:ℝ) + 1) ≤ η := by nlinarith [hcη, hc]
          have hminU := min_le_left (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))) ((n:ℕ):ℝ)
          split_ifs <;> first
            | exact hdiv0 _ (by nlinarith [hΦpos lam, hc])
            | (apply hdiv; nlinarith [hminU, hL, hcη', hc, hΦpos lam])
      · -- noisy retry
        rw [if_neg hqt, hpot, hpot, hmask, hxz, if_neg hFq, if_neg hqt]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        have hkcn : max 0 (min (m:ℝ) (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
        split_ifs <;> first
          | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
          | (apply hdiv; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
    · -- found phase
      have hFt : F t = 0 := hI3' rfl
      have hFt' : F t ≥ 0 := le_of_eq hFt.symm
      rw [hs_found, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hFt']
      simp only [eq_self_iff_true, if_true]
      rw [hε]
      linarith

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  have hclampsq : ∀ a y : ℝ, (y = 0 ∨ y = 1) → (clamp a - y) ^ 2 ≤ (a - y) ^ 2 := by
    intro a y hy
    show ((if a > 1 then 1 else if a < 0 then 0 else a) - y) ^ 2 ≤ (a - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ a : ℝ, 0 ≤ clamp a ∧ clamp a ≤ 1 := by
    intro a
    show 0 ≤ (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ∧
      (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ≤ 1
    split_ifs <;> constructor <;> linarith
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by η
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ Φ lam - η := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by simp
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2 := by
      show ∑ i : Fin n, (clamp (lam i - η * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      apply Finset.sum_le_sum
      intro i _
      rw [hgac i, ← hGdef i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2
        = Φ lam - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) + η ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      show _ = (∑ i : Fin n, (lam i - ybit i) ^ 2) - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i))
        + η ^ 2 * ∑ i : Fin n, G i ^ 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h1 : 2 * η * 1 ≤ 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : η ^ 2 * (∑ i : Fin n, G i ^ 2) ≤ η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h3 : η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = η := by
      rw [pow_two, mul_assoc, hηB, mul_one]
    linarith [hΦU, hexp]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm1 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ) ∧ s.2.2.2.2.2.2.1 = level s.2.2.1 (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm1 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm1 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm1_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        · show (0:ℝ) = ((0:ℕ):ℝ)
          norm_num
        · show level lam 0 = level lam ((0:ℕ):ℝ)
          norm_num
      · cases fd
        · obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have ht' : t = level lam (m:ℝ) := ht
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk ht hlow hpf hg
          subst hk' ht'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hqt : q = level lam (m:ℝ)
            · rw [if_pos hqt]
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · show level lam ((m:ℝ) + 1) = level lam ((m + 1 : ℕ) : ℝ)
                  rw [Nat.cast_succ]
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · show 0 ≤ clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ∧
                    clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ≤ 1
                  exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  · show (0:ℝ) = ((0:ℕ):ℝ)
                    norm_num
                  · show level (lamU lam (m:ℝ) g pf (F q)) 0 = level (lamU lam (m:ℝ) g pf (F q)) ((0:ℕ):ℝ)
                    norm_num
            · rw [if_neg hqt]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT: the potential never increases from a reachable non-optimal state
  ------------------------------------------------------------------
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  apply absurd hlt
  apply not_lt.mpr
  show potential1_fun n z (algorithm1_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential1_fun n z (q, b, lam, k, g, pf, t, fd)
  have hle : ∀ A B : ℝ, A ≤ B → A / ((n:ℝ) + 1) ≤ B / ((n:ℝ) + 1) := by
    intro A B h
    gcongr
  have hle0 : ∀ B : ℝ, 0 ≤ B → (0:ℝ) ≤ B / ((n:ℝ) + 1) := by
    intro B h
    exact div_nonneg h (by positivity)
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) ^ 2
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hΦ0 : ∀ lam' : Fin n → ℝ, 0 ≤ min (Φ lam') (n:ℝ) := fun lam' => le_min (hΦpos lam') hn.le
  cases b
  · -- the init state
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
    rw [hs_init, hpot, hpot, if_neg hFq]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    have hk0 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
    rw [hk0]
    split_ifs <;> first
      | exact hle0 _ (by nlinarith [hΦ0 lam, hc])
      | (apply hle; nlinarith [hΦ0 lam, hc])
  · cases fd
    · -- walk states
      obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have ht' : t = level lam (m:ℝ) := ht
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      clear hk ht hlow hpf hg
      subst hk' ht'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      rw [hs_walk, if_neg hFq]
      by_cases hqt : q = level lam (m:ℝ)
      · rw [if_pos hqt]
        by_cases hkn : (m:ℝ) < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hpot, hpot, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hkc1 : max 0 (min (m:ℝ) (n:ℝ)) = m := by
            rw [min_eq_left hkn.le, max_eq_right (Nat.cast_nonneg m)]
          have hm1 : (m:ℝ) + 1 ≤ n := by
            have h1 : m < (n:ℕ) := by exact_mod_cast hkn
            have h2 : m + 1 ≤ (n:ℕ) := h1
            exact_mod_cast h2
          have hkc2 : max 0 (min ((m:ℝ) + 1) (n:ℝ)) = (m:ℝ) + 1 := by
            rw [min_eq_left hm1, max_eq_right (by positivity)]
          rw [hkc1, hkc2]
          split_ifs <;> first
            | exact hle0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
            | (apply hle; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
        · -- walk complete: the Lovász step
          have hmn : m = (n:ℕ) := by
            have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hpot, hpot, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
            rw [hrank_nat lam i]
            by_cases hr : rk lam i + 1 = (n:ℕ)
            · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
              rw [hpf' (by omega)]
              have e1 : (n:ℕ) - 1 = rk lam i := by omega
              rw [e1, hqt, hr]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
              exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j (n:ℕ) with h | h
            · exact hlow' j h
            · have hjn : j = (n:ℕ) := by omega
              rw [hjn, ← hqt]
              exact hFq1
          have hL := hlov lam g pf (F q) hI0' hlowall hgacc
          have hk00 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
          have hknn : max 0 (min ((n:ℕ):ℝ) ((n:ℕ):ℝ)) = ((n:ℕ):ℝ) := by
            rw [min_self, max_eq_right hn.le]
          rw [hk00, hknn, min_eq_left hΦn]
          have hcη' : c * (2 * (n:ℝ) + 1) ≤ η := by nlinarith [hcη, hc]
          have hminU := min_le_left (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))) ((n:ℕ):ℝ)
          split_ifs <;> first
            | exact hle0 _ (by nlinarith [hΦpos lam, hc])
            | (apply hle; nlinarith [hminU, hL, hcη', hc, hΦpos lam])
      · -- noisy retry
        rw [if_neg hqt, hpot, hpot, if_neg hFq, if_neg hqt]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        have hkcn : max 0 (min (m:ℝ) (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
        split_ifs <;> first
          | exact hle0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
          | (apply hle; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
    · -- found phase
      rw [hs_found, hpot, hpot, if_neg hFq]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> first
        | exact hle0 _ hc.le
        | exact le_refl _

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  intro s hreach hpos u hlt
  have h := Worsen1_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
  exact absurd h (by simp [Worsen1])

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- structure: every next query is (target independent of the draw) XOR mask
  ------------------------------------------------------------------
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hm0 : mask (rand_of_bitstring n (all_zeros_bitstring n)) = all_zeros_bitstring n :=
    rand_inverse_general' n _ hp (all_zeros_bitstring n)
  have hstruct : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_query n (algorithm1_step n (u, s, f))
      = xorBitstring (algorithm1_query n (algorithm1_step n
          (rand_of_bitstring n (all_zeros_bitstring n), s, f))) (mask u) := by
    intro u s f
    obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
    cases b
    · rw [hs_init, hs_init]
      unfold algorithm1_query
      simp only [hm0, hxz]
    · cases fd
      · rw [hs_walk, hs_walk]
        split_ifs <;> (unfold algorithm1_query; simp only [hm0, hxz])
      · rw [hs_found, hs_found]
        unfold algorithm1_query
        simp only [hm0, hxz]
  intro s hreach u hu
  have hq : (algorithm1 n).query
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = ystar := by
    show algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))) = ystar
    rw [hstruct u s _]
    have hu' : mask u = xorBitstring (algorithm1_query n (algorithm1_step n
        (rand_of_bitstring n (all_zeros_bitstring n), s, F (algorithm1_query n s)))) ystar := hu
    rw [hu', xor_bitstring_xxy]
  have hystar' : (problemClass n).F z ystar = 0 := hystar
  have hle : (potential1 n).g z
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ 0 := by
    apply (potential1_fun_opt n z _).mpr
    intro y
    rw [hq, hystar']
    exact submod_F_ub n z y
  exact le_antisymm hle (potential1_nonneg n z _)

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s _ _
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn' : (n:ℝ) ≠ 0 := ne_of_gt hn
  have hset : {ω | rand (t+1) ω ∈ Good1 n z s}
      = {ω | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) (rand (t+1) ω)
          = all_zeros_bitstring n} := by exact rfl
  have hpr : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | exact one_div_succ_toReal (n:ℕ)
      | (rw [ENNReal.toReal_div]; simp)
  have hp : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [hpr]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
  rw [hset, prob_rand_bits_of_unif3_toReal n _ hp rand h_rand (t+1) (all_zeros_bitstring n)]
  simp only [getBit_all_zeros, Bool.false_eq_true, if_false]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpr]
  unfold pGood1
  have e1 : (1:ℝ) - 1 / ((n:ℝ) + 1) = 1 / (1 + 1 / (n:ℝ)) := by
    field_simp
  rw [e1, div_pow, one_pow]
  have hexp : (1 + 1 / (n:ℝ)) ^ (n:ℕ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (n:ℝ))
    calc (1 + 1 / (n:ℝ)) ^ (n:ℕ) ≤ (Real.exp (1 / (n:ℝ))) ^ (n:ℕ) :=
          pow_le_pow_left (by positivity) (by linarith) _
      _ = Real.exp (((n:ℕ):ℝ) * (1 / (n:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1
          field_simp
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hpr : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | exact one_div_succ_toReal (n:ℕ)
      | (rw [ENNReal.toReal_div]; simp)
  have hp : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [hpr]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
  obtain ⟨X, hX⟩ : ∃ X : Bitstring n, Jump1 n z s
      = {u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u = X} := ⟨_, rfl⟩
  rw [hX]
  show pj1 n ≤ (μ {ω | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) (rand (t+1) ω) = X}).toReal
  rw [prob_rand_bits_of_unif3_toReal n _ hp rand h_rand (t+1) X, hpr]
  unfold pj1
  rw [show (1 / ((n:ℝ) + 1)) ^ (n:ℕ) = ∏ i : Fin n, (1 / ((n:ℝ) + 1)) by simp]
  have h12 : 1 / ((n:ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    split_ifs
    · exact le_refl _
    · linarith

-- ==================== Stage 27 ====================
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  apply runtime_bbalg_of_combinatorial_natural
      fm prob_meas rand
      h_rand.1
      h_rand.2.1
      (problemClass n) z (algorithm1 n) (potential1 n)
      (ε1 n) (pGood1 n)
      (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
      (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
      (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
  apply Good1_improves n n_gt_two
  apply Worsen1_worsens n n_gt_two
  apply BigWorsen1_bigworsens n n_gt_two
  apply Jump1_jumps n n_gt_two
  apply pj1_pos n n_gt_two
  apply pj1_lt_one n n_gt_two
  apply Good1_mass n n_gt_two z rand h_rand
  apply Worsen1_mass n n_gt_two z rand h_rand
  apply BigWorsen1_mass n n_gt_two z rand h_rand
  apply Jump1_mass n n_gt_two z rand h_rand