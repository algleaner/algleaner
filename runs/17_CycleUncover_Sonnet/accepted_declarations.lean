-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- Accepted declarations of run `vague-river-759` (Stages 0-10g), extracted from the last passing
-- prompt log `prompt_logs/vague-river-759/r256_c2_pass.txt`, section CODE TO LEAN, from
-- `abbrev Alg1State` onwards (everything before it is the pipeline preamble and problem card).
-- That round's LEAN ERRORS section is empty. The run did not pass Stage 10h, so there is no
-- runtime theorem.

abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bitstring n × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, all_zeros_bitstring n, 2 * (objB_half n : ℝ))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', best, fbest) := state
  let (newBest, newBestFitness) := if fx' > fbest then (x', fx') else (best, fbest)
  let nextQuery := rand_bits_of_rand2_vec n
    (fun i => if getBit newBest i then (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) else (1:ENNReal) / (n:ENNReal)) rand
  (nextQuery, newBest, newBestFitness)






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  try any_goals (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> measurable_tuple)
  try any_goals measurable_proj
  try any_goals (refine (measurable_getBit _).comp ?_ <;> measurable_proj)
  try any_goals (refine Measurable.ite_bool ?_ ?_ ?_ <;> measurable_proj)
  try any_goals (refine Measurable.ite_gt ?_ ?_ ?_ ?_ <;> measurable_proj)
  try any_goals (refine Measurable.prod_mk ?_ ?_ <;> measurable_proj)
  try any_goals exact measurable_const
  try any_goals measurable_proj
  all_goals measurable_proj





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have hmatch : (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) < 1 := by
    have hden : (n:ENNReal) ≠ 0 := by exact_mod_cast n.pos.ne'
    have hnum : (((n:ℕ) - 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.toReal_lt_toReal (ENNReal.div_lt_top hnum hden).ne (by norm_num)]
    rw [ENNReal.toReal_div, ENNReal.toReal_nat, ENNReal.toReal_nat, ENNReal.one_toReal]
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    rw [Nat.cast_sub hn1]
    push_cast
    rw [div_lt_one (by positivity)]
    have hn2 : (2:ℕ) < (n:ℕ) := n_gt_two
    have : (2:ℝ) < (n:ℝ) := by exact_mod_cast hn2
    linarith
  refine ⟨rand_of_bitstring n x, 0, ?_⟩
  unfold algorithm1_query algorithm1_step
  simp only []
  apply rand_inverse_vec
  intro i
  split_ifs <;> first | exact hmatch | exact one_div_lt_one n n_gt_two





lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  have hmatch : (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) < 1 := by
    have hden : (n:ENNReal) ≠ 0 := by exact_mod_cast n.pos.ne'
    have hnum : (((n:ℕ) - 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.toReal_lt_toReal (ENNReal.div_lt_top hnum hden).ne (by norm_num)]
    rw [ENNReal.toReal_div, ENNReal.toReal_nat, ENNReal.toReal_nat, ENNReal.one_toReal]
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    rw [Nat.cast_sub hn1]
    push_cast
    rw [div_lt_one (by positivity)]
    have hn2 : (2:ℕ) < (n:ℕ) := n_gt_two
    have : (2:ℝ) < (n:ℝ) := by exact_mod_cast hn2
    linarith
  intro state hreach f
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  have hq1 : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f))
      = all_zeros_bitstring n := by
    unfold algorithm1_query algorithm1_step
    simp only []
    apply rand_inverse_vec
    intro i
    split_ifs <;> first | exact hmatch | exact one_div_lt_one n n_gt_two
  have hq2 : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f))
      = all_ones_bitstring n := by
    unfold algorithm1_query algorithm1_step
    simp only []
    apply rand_inverse_vec
    intro i
    split_ifs <;> first | exact hmatch | exact one_div_lt_one n n_gt_two
  rw [hq1, hq2]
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
  have hne : (1/(n:ENNReal)) ≠ (1/2:ENNReal) := one_div_ne_half n n_gt_two
  have hle1 : (1/(n:ENNReal)) ≤ 1 := le_of_lt (one_div_lt_one n n_gt_two)
  have hle2 : (1/2:ENNReal) ≤ 1 := by norm_num
  obtain ⟨rand2, hrand2⟩ := rand_bits_of_rand2_neq n (1/n) (1/2) hne hle1 hle2
  set rand0 := rand_of_bitstring n (all_zeros_bitstring n) with hrand0
  have hb1 : (algorithm1_init n rand0).2.1 = all_zeros_bitstring n := rfl
  refine ⟨rand2, algorithm1_init n rand0, -1, ReachableState.base rand0, ?_⟩
  have hfbest_nonneg : (0:ℝ) ≤ (algorithm1_init n rand0).2.2 := by
    show (0:ℝ) ≤ 2 * (objB_half n : ℝ); positivity
  have hpair : (if (-1:ℝ) > (algorithm1_init n rand0).2.2 then
        ((algorithm1_init n rand0).1, (-1:ℝ))
      else ((algorithm1_init n rand0).2.1, (algorithm1_init n rand0).2.2)).1
      = all_zeros_bitstring n := by
    rw [if_neg (by linarith)]
    exact hb1
  have hq : algorithm1_query n (algorithm1_step n (rand2, algorithm1_init n rand0, -1))
      = rand_bits_of_rand2 n (1/n) rand2 := by
    show rand_bits_of_rand2_vec n
        (fun i => if getBit
              (if (-1:ℝ) > (algorithm1_init n rand0).2.2 then
                ((algorithm1_init n rand0).1, (-1:ℝ))
              else ((algorithm1_init n rand0).2.1, (algorithm1_init n rand0).2.2)).1 i
            then (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) else (1:ENNReal) / (n:ENNReal))
        rand2 = rand_bits_of_rand2 n (1/n) rand2
    rw [hpair]
    have hfun : (fun i : Fin n => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) else (1:ENNReal) / (n:ENNReal))
        = (fun _ : Fin n => (1:ENNReal)/(n:ENNReal)) := by
      funext i
      rw [getBit_all_zeros]
      simp
    rw [hfun, rand_bits_of_rand2_vec_const]
  rw [hq]
  exact hrand2





lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f)) := by
  have hmatch : (((n:ℕ) - 1 : ℕ) : ENNReal) / (n:ENNReal) < 1 := by
    have hden : (n:ENNReal) ≠ 0 := by exact_mod_cast n.pos.ne'
    have hnum : (((n:ℕ) - 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.toReal_lt_toReal (ENNReal.div_lt_top hnum hden).ne (by norm_num)]
    rw [ENNReal.toReal_div, ENNReal.toReal_nat, ENNReal.toReal_nat, ENNReal.one_toReal]
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    rw [Nat.cast_sub hn1]
    push_cast
    rw [div_lt_one (by positivity)]
    have hn2 : (2:ℕ) < (n:ℕ) := n_gt_two
    have : (2:ℝ) < (n:ℝ) := by exact_mod_cast hn2
    linarith
  have hne : (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) ≠ (1/(n:ENNReal)) := by
    intro heq
    have hden : (n:ENNReal) ≠ 0 := by exact_mod_cast n.pos.ne'
    have hdentop : (n:ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_div_iff hden hdentop hden hdentop] at heq
    rw [mul_one] at heq
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have heq2 : (n:ENNReal) * (((n:ℕ)-1:ℕ):ENNReal) = ((n:ℕ) * ((n:ℕ)-1) : ℕ) := by
      push_cast; ring
    rw [heq2] at heq
    have : (n:ℕ) * ((n:ℕ) - 1) = (n:ℕ) := by exact_mod_cast heq
    have hn2 : (2:ℕ) < (n:ℕ) := n_gt_two
    have hnpos : 0 < (n:ℕ) := n.pos
    nlinarith [Nat.sub_add_cancel hn1]
  have hle1 : (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) ≤ 1 := le_of_lt hmatch
  have hle2 : (1/(n:ENNReal)) ≤ 1 := le_of_lt (one_div_lt_one n n_gt_two)
  obtain ⟨randp, hrandp⟩ := rand_bits_of_rand2_neq n ((((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal)) (1/(n:ENNReal)) hne hle1 hle2
  set rand0 := rand_of_bitstring n (all_zeros_bitstring n) with hrand0
  set randv := rand_of_bitstring n (all_ones_bitstring n) with hrandv
  have hb1 : (algorithm1_init n rand0).1 = all_zeros_bitstring n := rand_inverse' n (all_zeros_bitstring n)
  have hb2 : (algorithm1_init n rand0).2.1 = all_zeros_bitstring n := rfl
  have hb3 : (algorithm1_init n rand0).2.2 = 2 * (objB_half n : ℝ) := rfl
  have hpair0 : (if (2 * (objB_half n : ℝ)) > (algorithm1_init n rand0).2.2 then
        ((algorithm1_init n rand0).1, 2 * (objB_half n : ℝ))
      else ((algorithm1_init n rand0).2.1, (algorithm1_init n rand0).2.2))
      = (all_zeros_bitstring n, 2 * (objB_half n : ℝ)) := by
    rw [hb3]
    rw [if_neg (by simp)]
    rw [hb2]
  have hs1_1 : (algorithm1_step n (randv, algorithm1_init n rand0, 2 * (objB_half n : ℝ))).1
      = all_ones_bitstring n := by
    show rand_bits_of_rand2_vec n (fun i => if getBit
          (if (2 * (objB_half n : ℝ)) > (algorithm1_init n rand0).2.2 then
            ((algorithm1_init n rand0).1, 2 * (objB_half n : ℝ))
          else ((algorithm1_init n rand0).2.1, (algorithm1_init n rand0).2.2)).1 i
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv = all_ones_bitstring n
    rw [hpair0]
    have hfun : (fun i : Fin n => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))
        = (fun _ : Fin n => (1:ENNReal)/(n:ENNReal)) := by
      funext i; rw [getBit_all_zeros]; simp
    rw [hfun, rand_bits_of_rand2_vec_const]
    exact rand_inverse_general' n (1/(n:ENNReal)) (one_div_lt_one n n_gt_two) (all_ones_bitstring n)
  have hs1_2 : (algorithm1_step n (randv, algorithm1_init n rand0, 2 * (objB_half n : ℝ))).2
      = (all_zeros_bitstring n, 2 * (objB_half n : ℝ)) := by
    show (if (2 * (objB_half n : ℝ)) > (algorithm1_init n rand0).2.2 then
        ((algorithm1_init n rand0).1, 2 * (objB_half n : ℝ))
      else ((algorithm1_init n rand0).2.1, (algorithm1_init n rand0).2.2)) = (all_zeros_bitstring n, 2 * (objB_half n : ℝ))
    exact hpair0
  set state1 := algorithm1_step n (randv, algorithm1_init n rand0, 2 * (objB_half n : ℝ)) with hstate1def
  have hstate1_2 : state1.2.2 = 2 * (objB_half n:ℝ) := by rw [show state1.2 = _ from hs1_2]
  have hstate1_21 : state1.2.1 = all_zeros_bitstring n := by rw [show state1.2 = _ from hs1_2]
  refine ⟨state1, ReachableState.next randv (2 * (objB_half n : ℝ)) (ReachableState.base rand0),
    randv, randp, 2*(objB_half n:ℝ) - 1, 2*(objB_half n:ℝ) + 1, 2*(objB_half n:ℝ), ?_⟩
  have hstepA : algorithm1_step n (randv, state1, 2*(objB_half n:ℝ) - 1)
      = (rand_bits_of_rand2_vec n (fun i => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_zeros_bitstring n, 2 * (objB_half n:ℝ)) := by
    show (rand_bits_of_rand2_vec n (fun i => if getBit
          (if (2*(objB_half n:ℝ) - 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) - 1)) else (state1.2.1, state1.2.2)).1 i
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        (if (2*(objB_half n:ℝ) - 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) - 1)) else (state1.2.1, state1.2.2)).1,
        (if (2*(objB_half n:ℝ) - 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) - 1)) else (state1.2.1, state1.2.2)).2)
      = (rand_bits_of_rand2_vec n (fun i => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_zeros_bitstring n, 2 * (objB_half n:ℝ))
    rw [hstate1_2, if_neg (by linarith)]
    rw [hstate1_21]
  have hstepB : algorithm1_step n (randv, state1, 2*(objB_half n:ℝ) + 1)
      = (rand_bits_of_rand2_vec n (fun i => if getBit (all_ones_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_ones_bitstring n, 2 * (objB_half n:ℝ) + 1) := by
    show (rand_bits_of_rand2_vec n (fun i => if getBit
          (if (2*(objB_half n:ℝ) + 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) + 1)) else (state1.2.1, state1.2.2)).1 i
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        (if (2*(objB_half n:ℝ) + 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) + 1)) else (state1.2.1, state1.2.2)).1,
        (if (2*(objB_half n:ℝ) + 1) > state1.2.2
            then (state1.1, (2*(objB_half n:ℝ) + 1)) else (state1.2.1, state1.2.2)).2)
      = (rand_bits_of_rand2_vec n (fun i => if getBit (all_ones_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_ones_bitstring n, 2 * (objB_half n:ℝ) + 1)
    simp only [hstate1_2, if_pos (show (2*(objB_half n:ℝ) + 1) > 2*(objB_half n:ℝ) by linarith)]
    rw [hs1_1]
  rw [hstepA, hstepB]
  have hqA : algorithm1_query n (algorithm1_step n (randp,
      (rand_bits_of_rand2_vec n (fun i => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_zeros_bitstring n, 2 * (objB_half n:ℝ)), 2*(objB_half n:ℝ)))
      = rand_bits_of_rand2 n (1/(n:ENNReal)) randp := by
    show rand_bits_of_rand2_vec n (fun i => if getBit
          (if (2*(objB_half n:ℝ)) > 2*(objB_half n:ℝ)
            then (rand_bits_of_rand2_vec n (fun i => if getBit (all_zeros_bitstring n) i then
                (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv, 2*(objB_half n:ℝ))
          else (all_zeros_bitstring n, 2 * (objB_half n:ℝ))).1 i
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randp
      = rand_bits_of_rand2 n (1/(n:ENNReal)) randp
    rw [if_neg (by simp)]
    have hfun : (fun i : Fin n => if getBit (all_zeros_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))
        = (fun _ : Fin n => (1:ENNReal)/(n:ENNReal)) := by
      funext i; rw [getBit_all_zeros]; simp
    rw [hfun, rand_bits_of_rand2_vec_const]
  have hqB : algorithm1_query n (algorithm1_step n (randp,
      (rand_bits_of_rand2_vec n (fun i => if getBit (all_ones_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv,
        all_ones_bitstring n, 2 * (objB_half n:ℝ) + 1), 2*(objB_half n:ℝ)))
      = rand_bits_of_rand2 n ((((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal)) randp := by
    show rand_bits_of_rand2_vec n (fun i => if getBit
          (if (2*(objB_half n:ℝ)) > 2*(objB_half n:ℝ) + 1
            then (rand_bits_of_rand2_vec n (fun i => if getBit (all_ones_bitstring n) i then
                (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randv, 2*(objB_half n:ℝ))
          else (all_ones_bitstring n, 2 * (objB_half n:ℝ) + 1)).1 i
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) randp
      = rand_bits_of_rand2 n ((((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal)) randp
    rw [if_neg (by linarith)]
    have hfun : (fun i : Fin n => if getBit (all_ones_bitstring n) i then
          (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))
        = (fun _ : Fin n => ((((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal))) := by
      funext i; rw [getBit_all_ones]; simp
    rw [hfun, rand_bits_of_rand2_vec_const]
  rw [hqA, hqB]
  exact fun h => hrandp h.symm





lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, all_zeros_bitstring n, 0),
          (all_zeros_bitstring n, all_ones_bitstring n, 0), rfl, ?_⟩
  intro h
  have h2 : all_zeros_bitstring n = all_ones_bitstring n := congrArg (fun p => p.2.1) h
  exact (all_ones_ne_all_zeros n) h2.symm




def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := by exact Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := by exact instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by exact pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by exact Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by exact instSecondCountableTopologyProd






lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  measurability





lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  measurability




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
  refine ⟨rfl, rfl, rfl, rfl⟩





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
  (3 * (objB_half n : ℝ) - (problemClass n).F z state.1) / (3 * (objB_half n : ℝ))


lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  unfold potential1_fun
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ 3*(objB_half n:ℝ)) with h0 | h0
  · simp [← h0]
  · apply div_nonneg
    · linarith [objB_class_ub n z s.1]
    · linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  unfold potential1_fun
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ 3*(objB_half n:ℝ)) with h0 | h0
  · simp [← h0]
  · rw [div_le_one h0]
    linarith [objB_class_lb n z s.1]





lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  show potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z (algorithm1_query n s)
  rw [objB_optimality n z (algorithm1_query n s)]
  unfold potential1_fun algorithm1_query problemClass
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ 3*(objB_half n:ℝ) by positivity) with h0 | h0
  · have hle := objB_class_ub n z s.1
    have hge := objB_class_lb n z s.1
    constructor
    · intro _; linarith
    · intro _; simp [← h0]
  · rw [div_le_iff h0, zero_mul]
    constructor
    · intro h; linarith [objB_class_ub n z s.1]
    · intro h; linarith





lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  have hcount : objB_count n (problemWitness n).val (all_zeros_bitstring n) = 0 := by
    unfold objB_count objB_bit
    simp [getBit_all_zeros]
  have hguard : objB_guard n (problemWitness n).val (all_zeros_bitstring n) := by
    unfold objB_guard objB_bit
    intro j
    simp [getBit_all_zeros]
  have heval : (problemClass n).F (problemWitness n) (all_zeros_bitstring n)
      = 2*(objB_half n:ℝ) := by
    show objB_eval n (problemWitness n).val (all_zeros_bitstring n) = 2*(objB_half n:ℝ)
    unfold objB_eval
    rw [if_pos hguard, hcount]
    norm_num
  have hhalf_pos : 0 < objB_half n := by
    have hn' : 2 ≤ (n:ℕ) := hn
    unfold objB_half
    omega
  refine ⟨problemWitness n, (all_zeros_bitstring n, all_zeros_bitstring n, 0), ?_, ?_⟩
  · unfold potential1_fun
    show 0 < (3*(objB_half n:ℝ) - (problemClass n).F (problemWitness n) (all_zeros_bitstring n)) / (3*(objB_half n:ℝ))
    rw [heval]
    have : (0:ℝ) < (objB_half n:ℝ) := by exact_mod_cast hhalf_pos
    apply div_pos <;> linarith
  · unfold potential1_fun
    show (3*(objB_half n:ℝ) - (problemClass n).F (problemWitness n) (all_zeros_bitstring n)) / (3*(objB_half n:ℝ)) < 1
    rw [heval]
    have : (0:ℝ) < (objB_half n:ℝ) := by exact_mod_cast hhalf_pos
    rw [div_lt_one (by linarith)]
    linarith





lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  unfold potential1_fun
  have hF : Measurable (fun x : Bitstring n => (problemClass n).F z x) := measurable_of_finite _
  exact (measurable_const.sub (hF.comp measurable_fst)).div_const _




noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n


theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := by rfl







noncomputable def ε1  (n : PNat) : ℝ := 1 / (3 * (objB_half n : ℝ))

noncomputable def pGood1  (n : PNat) : ℝ := Real.exp (-1) / (n : ℝ)

noncomputable def pj1 (n : PNat) : ℝ := Real.exp (-1) / (n : ℝ)






lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hn' : 2 < (n:ℕ) := n_gt_two
  have hhalf : 0 < objB_half n := by unfold objB_half; omega
  have : (0:ℝ) < (objB_half n : ℝ) := by exact_mod_cast hhalf
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn' : 2 < (n:ℕ) := n_gt_two
  have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'
  have he : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  rw [div_lt_one (by linarith : (0:ℝ) < (n:ℝ))]
  linarith

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have key : ∀ n : ℕ, 10 ≤ n → 10 * n^2 < 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : (n+1)^2 ≤ 2*n^2 := by nlinarith
      calc 10*(n+1)^2 ≤ 10*(2*n^2) := by nlinarith
        _ = 2*(10*n^2) := by ring
        _ < 2*2^n := by linarith
        _ = 2^(n+1) := by rw [pow_succ]; ring
  refine ⟨1, by norm_num, 11, ?_⟩
  intro n hn
  have hn' : 11 < (n:ℕ) := hn
  have hp0 : p0 n = (1/2:ℝ)^(n:ℕ) := by
    unfold p0 punif_n
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have he0 : ε0 n = 1 := rfl
  have hhalf_le : (objB_half n : ℝ) ≤ (n:ℝ)/2 := by
    have h1 : 2 * objB_half n ≤ (n:ℕ) := objB_half_two_le n
    have h2 : (2:ℝ) * (objB_half n : ℝ) ≤ (n:ℝ) := by exact_mod_cast h1
    linarith
  have hhalf_pos : 0 < objB_half n := by unfold objB_half; omega
  have hhalfR_pos : (0:ℝ) < (objB_half n : ℝ) := by exact_mod_cast hhalf_pos
  have hnR : (11:ℝ) < (n:ℝ) := by exact_mod_cast hn'
  have hnpos : (0:ℝ) < (n:ℝ) := by linarith
  have hexpub : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp_pos : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  have hexp_inv : Real.exp (-1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
  have hexp_lb : (1:ℝ)/3 < Real.exp (-1) := by
    rw [hexp_inv, show (Real.exp 1)⁻¹ = 1 / Real.exp 1 by rw [one_div],
      div_lt_div_iff (by norm_num) hexp_pos]
    have h3 : (2.7182818286:ℝ) < 3 := by norm_num
    nlinarith [hexpub, h3]
  have hn0 : (10:ℕ) ≤ (n:ℕ) := by omega
  have hkey := key (n:ℕ) hn0
  have h2n_pos : (0:ℝ) < (2:ℝ)^(n:ℕ) := by positivity
  have h3halfn_pos : (0:ℝ) < 3 * (objB_half n:ℝ) * (n:ℝ) := by positivity
  have hpow : (1/2:ℝ)^(n:ℕ) = 1/(2:ℝ)^(n:ℕ) := by rw [div_pow, one_pow]
  rw [he0, hp0, hpow]
  unfold ε1 pGood1
  rw [show (1+1:ℝ) * (1 * (1/(2:ℝ)^(n:ℕ))) = 2/(2:ℝ)^(n:ℕ) by ring,
      show (1/(3*(objB_half n:ℝ))) * (Real.exp (-1)/(n:ℝ))
        = Real.exp (-1) / (3 * (objB_half n:ℝ) * (n:ℝ)) by
        field_simp]
  rw [div_lt_div_iff h2n_pos h3halfn_pos]
  have hkeyR : (9:ℝ) * (n:ℝ)^2 < (2:ℝ)^(n:ℕ) := by
    have h10 : (10:ℝ) * (n:ℝ)^2 < (2:ℝ)^(n:ℕ) := by exact_mod_cast hkey
    nlinarith [sq_nonneg (n:ℝ)]
  have hchain : 6 * (objB_half n:ℝ) * (n:ℝ) < Real.exp (-1) * (2:ℝ)^(n:ℕ) := by
    have h1 : 6 * (objB_half n:ℝ) * (n:ℝ) ≤ 3 * (n:ℝ)^2 := by nlinarith [hhalf_le]
    have h2 : (3:ℝ) * (n:ℝ)^2 < Real.exp (-1) * (2:ℝ)^(n:ℕ) := by
      have h3 : (1/3:ℝ) * (2:ℝ)^(n:ℕ) < Real.exp (-1) * (2:ℝ)^(n:ℕ) :=
        mul_lt_mul_of_pos_right hexp_lb h2n_pos
      nlinarith [hkeyR]
    linarith
  nlinarith [hchain]




noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ∃ j : Fin n, (j:ℕ) < 2 * objB_half n ∧
      objB_bit n z.val (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j = 0 ∧
      (¬ objB_guard n z.val (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) ∨
        (objB_bit n z.val (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1)
            (if (j:ℕ) < objB_half n then objB_half n + (j:ℕ) else (j:ℕ) - objB_half n) = 0 ∧
         objB_bit n z.val (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1)
            (if (j:ℕ) < objB_half n then objB_half n + ((j:ℕ)+1) % objB_half n
             else ((j:ℕ) - objB_half n + objB_half n - 1) % objB_half n) = 0)) ∧
      rand_bits_of_rand2_vec n
        (fun k => if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) k
            then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      = flipBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) (z.val j) }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (fun j => if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
          then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      ≠ (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) }

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (fun j => if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
          then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      ≠ (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) }

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (fun j => if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
          then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      = objB_opt n z.val }






lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hF : Measurable (fun s : Alg1State n => (problemClass n).F z s.1) :=
    (measurable_of_finite (fun x : Bitstring n => (problemClass n).F z x)).comp measurable_fst
  have hfbest : Measurable (fun s : Alg1State n => s.2.2) := measurable_snd.comp measurable_snd
  have hnb : Measurable (fun s : Alg1State n => if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) :=
    Measurable.ite_gt hF hfbest measurable_fst (measurable_fst.comp measurable_snd)
  have hbias : Measurable (fun s : Alg1State n => (fun j : Fin n =>
      if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))) := by
    rw [measurable_pi_iff_forall_measurable]
    intro j
    have hbj : Measurable (fun s : Alg1State n =>
        getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j) :=
      (measurable_from_top (f := fun b : Bitstring n => getBit b j)).comp hnb
    exact Measurable.ite_bool hbj measurable_const measurable_const
  have hFq : Measurable (fun q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (fun j => if getBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) j
            then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) q.2) :=
    measurable_rand_bits_of_rand2_vec_joint n (hbias.comp measurable_fst) measurable_snd
  simp only [Good1, Set.mem_setOf_eq]
  have heq : {q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) |
      ∃ j : Fin n, (j:ℕ) < 2 * objB_half n ∧
        objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) j = 0 ∧
        (¬ objB_guard n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) ∨
          (objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1)
              (if (j:ℕ) < objB_half n then objB_half n + (j:ℕ) else (j:ℕ) - objB_half n) = 0 ∧
           objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1)
              (if (j:ℕ) < objB_half n then objB_half n + ((j:ℕ)+1) % objB_half n
               else ((j:ℕ) - objB_half n + objB_half n - 1) % objB_half n) = 0)) ∧
        rand_bits_of_rand2_vec n
          (fun k => if getBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) k
              then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) q.2
        = flipBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) (z.val j)}
      = ⋃ j : Fin n,
        ({q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) |
            (j:ℕ) < 2 * objB_half n ∧
            objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) j = 0 ∧
            (¬ objB_guard n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) ∨
              (objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1)
                  (if (j:ℕ) < objB_half n then objB_half n + (j:ℕ) else (j:ℕ) - objB_half n) = 0 ∧
               objB_bit n z.val (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1)
                  (if (j:ℕ) < objB_half n then objB_half n + ((j:ℕ)+1) % objB_half n
                   else ((j:ℕ) - objB_half n + objB_half n - 1) % objB_half n) = 0))} ∩
         {q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) |
            rand_bits_of_rand2_vec n
              (fun k => if getBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) k
                  then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) q.2
            = flipBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) (z.val j)}) := by
    ext q; simp [and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion (fun j => MeasurableSet.inter ?_ ?_)
  · exact (hnb.comp measurable_fst)
      (show MeasurableSet {b : Bitstring n | (j:ℕ) < 2 * objB_half n ∧
          objB_bit n z.val b j = 0 ∧
          (¬ objB_guard n z.val b ∨
            (objB_bit n z.val b
                (if (j:ℕ) < objB_half n then objB_half n + (j:ℕ) else (j:ℕ) - objB_half n) = 0 ∧
             objB_bit n z.val b
                (if (j:ℕ) < objB_half n then objB_half n + ((j:ℕ)+1) % objB_half n
                 else ((j:ℕ) - objB_half n + objB_half n - 1) % objB_half n) = 0))} from trivial)
  · have hgi : Measurable (fun q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) =>
        flipBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) (z.val j)) :=
      (measurable_from_top (f := fun b : Bitstring n => flipBit b (z.val j))).comp (hnb.comp measurable_fst)
    exact measurableSet_eq_fun_of_countable hFq hgi

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  have hF : Measurable (fun s : Alg1State n => (problemClass n).F z s.1) :=
    (measurable_of_finite (fun x : Bitstring n => (problemClass n).F z x)).comp measurable_fst
  have hfbest : Measurable (fun s : Alg1State n => s.2.2) := measurable_snd.comp measurable_snd
  have hnb : Measurable (fun s : Alg1State n => if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) :=
    Measurable.ite_gt hF hfbest measurable_fst (measurable_fst.comp measurable_snd)
  have hbias : Measurable (fun s : Alg1State n => (fun j : Fin n =>
      if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))) := by
    rw [measurable_pi_iff_forall_measurable]
    intro j
    have hbj : Measurable (fun s : Alg1State n =>
        getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j) :=
      (measurable_from_top (f := fun b : Bitstring n => getBit b j)).comp hnb
    exact Measurable.ite_bool hbj measurable_const measurable_const
  have hFq : Measurable (fun q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (fun j => if getBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) j
            then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) q.2) :=
    measurable_rand_bits_of_rand2_vec_joint n (hbias.comp measurable_fst) measurable_snd
  have hg : Measurable (fun q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) =>
      if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) :=
    hnb.comp measurable_fst
  simp only [Worsen1, Set.mem_setOf_eq]
  exact (measurableSet_eq_fun_of_countable hFq hg).compl

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} :=
  ms_Worsen1 n z

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hF : Measurable (fun s : Alg1State n => (problemClass n).F z s.1) :=
    (measurable_of_finite (fun x : Bitstring n => (problemClass n).F z x)).comp measurable_fst
  have hfbest : Measurable (fun s : Alg1State n => s.2.2) := measurable_snd.comp measurable_snd
  have hnb : Measurable (fun s : Alg1State n => if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) :=
    Measurable.ite_gt hF hfbest measurable_fst (measurable_fst.comp measurable_snd)
  have hbias : Measurable (fun s : Alg1State n => (fun j : Fin n =>
      if getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j
        then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal))) := by
    rw [measurable_pi_iff_forall_measurable]
    intro j
    have hbj : Measurable (fun s : Alg1State n =>
        getBit (if (problemClass n).F z s.1 > s.2.2 then s.1 else s.2.1) j) :=
      (measurable_from_top (f := fun b : Bitstring n => getBit b j)).comp hnb
    exact Measurable.ite_bool hbj measurable_const measurable_const
  have hFq : Measurable (fun q : Alg1State n × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (fun j => if getBit (if (problemClass n).F z q.1.1 > q.1.2.2 then q.1.1 else q.1.2.1) j
            then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) q.2) :=
    measurable_rand_bits_of_rand2_vec_joint n (hbias.comp measurable_fst) measurable_snd
  simp only [Jump1, Set.mem_setOf_eq]
  exact hFq (measurableSet_singleton (objB_opt n z.val))





lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have objB_bit_lt : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (k : ℕ) (hk : k < n),
      objB_bit n σ x k = if getBit x (σ ⟨k, hk⟩) then 1 else 0 := by
    intro n σ x k hk
    unfold objB_bit
    congr 2
    · congr 1
      ext
      simp [Nat.mod_eq_of_lt hk]
  have objB_bit_flip_eq : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n) (k : ℕ) (hk : k < n),
      objB_bit n σ (flipBit x (σ j)) k =
        if (k : ℕ) = (j : ℕ) then 1 - objB_bit n σ x k else objB_bit n σ x k := by
    intro n σ x j k hk
    rw [objB_bit_lt n σ (flipBit x (σ j)) k hk, objB_bit_lt n σ x k hk]
    by_cases hkj : (k:ℕ) = (j:ℕ)
    · have hfin : (⟨k, hk⟩ : Fin n) = j := Fin.ext hkj
      rw [hfin]
      simp only [hkj, if_true]
      rw [getBit_flipBit_same]
      cases getBit x (σ j) <;> simp
    · have hfin : (⟨k, hk⟩ : Fin n) ≠ j := fun heq => hkj (congrArg Fin.val heq)
      have hne : σ j ≠ σ (⟨k,hk⟩ : Fin n) := fun heq => hfin (σ.injective heq.symm)
      simp only [hkj, if_false]
      rw [getBit_flipBit_ne x (σ j) (σ ⟨k,hk⟩) hne]
  have objB_bit_flip_eq' : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj0 : objB_bit n σ x (j:ℕ) = 0) (k : ℕ) (hk : k < n),
      objB_bit n σ (flipBit x (σ j)) k = objB_bit n σ x k + (if k = (j:ℕ) then 1 else 0) := by
    intro n σ x j hj0 k hk
    rw [objB_bit_flip_eq n σ x j k hk]
    by_cases h : k = (j:ℕ)
    · simp [h, hj0]
    · simp [h]
  have objB_count_step : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj2m : (j:ℕ) < 2 * objB_half n) (hj0 : objB_bit n σ x (j:ℕ) = 0),
      objB_count n σ (flipBit x (σ j)) = objB_count n σ x + 1 := by
    intro n σ x j hj2m hj0
    set m := objB_half n with hm
    have hmn := objB_half_two_le n
    unfold objB_count
    have hterm : ∀ j' : Fin m,
        objB_bit n σ (flipBit x (σ j)) (j':ℕ) + objB_bit n σ (flipBit x (σ j)) (m + (j':ℕ))
          = (objB_bit n σ x (j':ℕ) + objB_bit n σ x (m + (j':ℕ)))
            + ((if (j':ℕ) = (j:ℕ) then 1 else 0) + (if (m + (j':ℕ)) = (j:ℕ) then 1 else 0)) := by
      intro j'
      have h1 : (j':ℕ) < n := lt_of_lt_of_le j'.isLt (by omega)
      have h2 : (m + (j':ℕ)) < n := by omega
      rw [objB_bit_flip_eq' n σ x j hj0 (j':ℕ) h1, objB_bit_flip_eq' n σ x j hj0 (m+(j':ℕ)) h2]
      ring
    rw [Finset.sum_congr rfl (fun j' _ => hterm j')]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_add_distrib]
    by_cases hjm : (j:ℕ) < m
    · have hsum1 : ∑ j' : Fin m, (if (j':ℕ) = (j:ℕ) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨(j:ℕ), hjm⟩ : Fin m)]
        · simp
        · intro j'' _ hne
          have hnej : ¬ (j'':ℕ) = (j:ℕ) := fun h => hne (Fin.ext h)
          simp [hnej]
        · intro h; exact absurd (Finset.mem_univ (⟨(j:ℕ), hjm⟩ : Fin m)) h
      have hsum2 : ∑ j' : Fin m, (if (m + (j':ℕ)) = (j:ℕ) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j' _
        have hne2 : m + (j':ℕ) ≠ (j:ℕ) := by omega
        simp [hne2]
      rw [hsum1, hsum2]
    · push_neg at hjm
      have hk0m : (j:ℕ) - m < m := by omega
      have hsum1 : ∑ j' : Fin m, (if (j':ℕ) = (j:ℕ) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j' _
        have hne1 : (j':ℕ) ≠ (j:ℕ) := by have := j'.isLt; omega
        simp [hne1]
      have hsum2 : ∑ j' : Fin m, (if (m + (j':ℕ)) = (j:ℕ) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨(j:ℕ) - m, hk0m⟩ : Fin m)]
        · show (if m + ((j:ℕ) - m) = (j:ℕ) then (1:ℕ) else 0) = 1
          rw [if_pos (by omega)]
        · intro j'' _ hne
          have hnej : ¬ m + (j'':ℕ) = (j:ℕ) := by
            intro h
            exact hne (Fin.ext (show (j'':ℕ) = (j:ℕ) - m by omega))
          simp [hnej]
        · intro h; exact absurd (Finset.mem_univ (⟨(j:ℕ) - m, hk0m⟩ : Fin m)) h
      rw [hsum1, hsum2]
  have objB_bit_mono_step : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj0 : objB_bit n σ x (j:ℕ) = 0) (k : ℕ) (hk : k < n),
      objB_bit n σ x k ≤ objB_bit n σ (flipBit x (σ j)) k := by
    intro n σ x j hj0 k hk
    rw [objB_bit_flip_eq' n σ x j hj0 k hk]; omega
  have objB_guard_false_step : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj0 : objB_bit n σ x (j:ℕ) = 0) (hguard : ¬ objB_guard n σ x),
      ¬ objB_guard n σ (flipBit x (σ j)) := by
    intro n σ x j hj0 hguard hguard'
    apply hguard
    set m := objB_half n with hm
    have hmn := objB_half_two_le n
    unfold objB_guard at hguard' ⊢
    intro j''
    obtain ⟨h1, h2⟩ := hguard' j''
    have hb1 : (j'':ℕ) < n := lt_of_lt_of_le j''.isLt (by omega)
    have hb2 : (m + (j'':ℕ)) < n := by omega
    have hb3 : (m + ((j'':ℕ)+1) % m) < n := by
      have : ((j'':ℕ)+1) % m < m := Nat.mod_lt _ (by omega)
      omega
    constructor
    · exact le_trans (_root_.add_le_add (objB_bit_mono_step n σ x j hj0 (j'':ℕ) hb1)
        (objB_bit_mono_step n σ x j hj0 (m+(j'':ℕ)) hb2)) h1
    · exact le_trans (_root_.add_le_add (objB_bit_mono_step n σ x j hj0 (j'':ℕ) hb1)
        (objB_bit_mono_step n σ x j hj0 (m+((j'':ℕ)+1)%m) hb3)) h2
  have pair_sum_step : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj0 : objB_bit n σ x (j:ℕ) = 0) (k1 k2 : ℕ) (hk1 : k1 < n) (hk2 : k2 < n) (hne : k1 ≠ k2)
      (hsum : objB_bit n σ x k1 + objB_bit n σ x k2 ≤ 1)
      (hsafe1 : k1 = (j:ℕ) → objB_bit n σ x k2 = 0)
      (hsafe2 : k2 = (j:ℕ) → objB_bit n σ x k1 = 0),
      objB_bit n σ (flipBit x (σ j)) k1 + objB_bit n σ (flipBit x (σ j)) k2 ≤ 1 := by
    intro n σ x j hj0 k1 k2 hk1 hk2 hne hsum hsafe1 hsafe2
    rw [objB_bit_flip_eq' n σ x j hj0 k1 hk1, objB_bit_flip_eq' n σ x j hj0 k2 hk2]
    by_cases h1 : k1 = (j:ℕ) <;> by_cases h2 : k2 = (j:ℕ) <;> simp_all <;> omega
  let nbrOne : ℕ → ℕ → ℕ := fun m j0 => if j0 < m then m + j0 else j0 - m
  let nbrTwo : ℕ → ℕ → ℕ := fun m j0 => if j0 < m then m + (j0+1) % m else (j0 - m + m - 1) % m
  have mod_pred_helper : ∀ (m j'' k0 : ℕ) (hm : 0 < m) (hj : j'' < m) (hk : k0 < m)
      (heq : (j''+1) % m = k0), j'' = (k0+m-1) % m := by
    intro m j'' k0 hm hj hk heq
    rcases Nat.lt_or_ge (j''+1) m with h | h
    · rw [Nat.mod_eq_of_lt h] at heq
      subst heq
      have heq2 : j'' + 1 + m - 1 = j'' + m := by omega
      rw [heq2, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt hj).symm
    · have hjm : j'' + 1 = m := by omega
      rw [hjm, Nat.mod_self] at heq
      subst heq
      simp only [Nat.zero_add]
      have hjeq : j'' = m - 1 := by omega
      rw [hjeq]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  have objB_guard_true_step : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (j : Fin n)
      (hj2m : (j:ℕ) < 2 * objB_half n) (hj0 : objB_bit n σ x (j:ℕ) = 0)
      (hguard : objB_guard n σ x)
      (hn1 : objB_bit n σ x (nbrOne (objB_half n) (j:ℕ)) = 0)
      (hn2 : objB_bit n σ x (nbrTwo (objB_half n) (j:ℕ)) = 0),
      objB_guard n σ (flipBit x (σ j)) := by
    intro n σ x j hj2m hj0 hguard hn1 hn2
    set m := objB_half n with hm
    have hmn := objB_half_two_le n
    unfold objB_guard at hguard ⊢
    intro j''
    obtain ⟨h1, h2⟩ := hguard j''
    have hb1 : (j'':ℕ) < n := lt_of_lt_of_le j''.isLt (by omega)
    have hb2 : (m + (j'':ℕ)) < n := by omega
    have hmod1 : ((j'':ℕ)+1) % m < m := Nat.mod_lt _ (by omega)
    have hb3 : (m + ((j'':ℕ)+1) % m) < n := by omega
    by_cases hjm : (j:ℕ) < m
    · simp only [nbrOne, nbrTwo, hjm, if_true] at hn1 hn2
      refine ⟨?_, ?_⟩
      · exact pair_sum_step n σ x j hj0 (j'':ℕ) (m+(j'':ℕ)) hb1 hb2 (by omega) h1
          (fun heq => by rw [heq]; exact hn1) (fun _ => by omega)
      · exact pair_sum_step n σ x j hj0 (j'':ℕ) (m+((j'':ℕ)+1)%m) hb1 hb3 (by omega) h2
          (fun heq => by rw [heq]; exact hn2) (fun _ => by omega)
    · push_neg at hjm
      set k0 := (j:ℕ) - m with hk0
      have hk0m : k0 < m := by omega
      simp only [nbrOne, nbrTwo, hjm.not_lt, if_false] at hn1 hn2
      refine ⟨?_, ?_⟩
      · exact pair_sum_step n σ x j hj0 (j'':ℕ) (m+(j'':ℕ)) hb1 hb2 (by omega) h1
          (fun _ => by omega)
          (fun heq => by
            have hjeq : (j'':ℕ) = k0 := by omega
            rw [hjeq]; exact hn1)
      · exact pair_sum_step n σ x j hj0 (j'':ℕ) (m+((j'':ℕ)+1)%m) hb1 hb3 (by omega) h2
          (fun _ => by omega)
          (fun heq => by
            have hmodeq : ((j'':ℕ)+1) % m = k0 := by omega
            have hjeq : (j'':ℕ) = (k0 + m - 1) % m := mod_pred_helper m (j'':ℕ) k0 (by omega) j''.isLt hk0m hmodeq
            rw [hjeq]; exact hn2)
  have objB_eval_all_zeros : ∀ (n : PNat) (z : (problemClass n).Instances),
      (problemClass n).F z (all_zeros_bitstring n) = 2*(objB_half n:ℝ) := by
    intro n z
    have hcount : objB_count n z.val (all_zeros_bitstring n) = 0 := by
      unfold objB_count objB_bit
      simp [getBit_all_zeros]
    have hguard : objB_guard n z.val (all_zeros_bitstring n) := by
      unfold objB_guard objB_bit
      intro j
      simp [getBit_all_zeros]
    show objB_eval n z.val (all_zeros_bitstring n) = 2*(objB_half n:ℝ)
    unfold objB_eval
    rw [if_pos hguard, hcount]
    norm_num
  have fbest_correct : ∀ (n : PNat) (z : (problemClass n).Instances),
      ∀ s : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
        s.2.2 = (problemClass n).F z s.2.1 := by
    intro n z s hs
    induction hs with
    | base rand =>
      show (algorithm1_init n rand).2.2 = (problemClass n).F z (algorithm1_init n rand).2.1
      unfold algorithm1_init
      dsimp only
      show (2*(objB_half n:ℝ)) = (problemClass n).F z (all_zeros_bitstring n)
      rw [objB_eval_all_zeros]
    | @next s' rand hs' ih =>
      obtain ⟨x', best, fbest⟩ := s'
      show (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.2
          = (problemClass n).F z (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.1
      simp only [algorithm1_step, algorithm1_query]
      rcases fbest.decidableLT (objB_eval n z.val x') with h | h
      · exact ih
      · rfl
  have algorithm1_step_eq2 : ∀ (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) (x' best : Bitstring n) (fbest fx' : ℝ),
      (algorithm1_step n (rand, (x',best,fbest), fx')).1 =
        rand_bits_of_rand2_vec n
          (fun i => if getBit (if fx' > fbest then x' else best) i
              then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) rand := by
    intro n rand x' best fbest fx'
    simp only [algorithm1_step]
    rcases fbest.decidableLT fx' with hd | hd
    · simp [if_neg hd]
    · simp [if_pos hd]
  intro s hreach hpos u hu
  obtain ⟨x', best, fbest⟩ := s
  obtain ⟨j, hj2m, hj0, hguard_case, hsample⟩ := hu
  have hinv : fbest = (problemClass n).F z best := fbest_correct n z (x', best, fbest) hreach
  set nb : Bitstring n := if (problemClass n).F z x' > fbest then x' else best with hnb_def
  clear_value nb
  have hcount_step : objB_count n z.val (flipBit nb (z.val j)) = objB_count n z.val nb + 1 :=
    objB_count_step n z.val nb j hj2m hj0
  have heval_step : (problemClass n).F z (flipBit nb (z.val j)) = (problemClass n).F z nb + 1 := by
    rcases Classical.em (objB_guard n z.val nb) with hg | hg
    · have hsafe := hguard_case.resolve_left (fun hnp => hnp hg)
      have hg' : objB_guard n z.val (flipBit nb (z.val j)) :=
        objB_guard_true_step n z.val nb j hj2m hj0 hg hsafe.1 hsafe.2
      show objB_eval n z.val (flipBit nb (z.val j)) = objB_eval n z.val nb + 1
      unfold objB_eval
      rw [if_pos hg', if_pos hg, hcount_step]
      push_cast; ring
    · have hg' : ¬ objB_guard n z.val (flipBit nb (z.val j)) :=
        objB_guard_false_step n z.val nb j hj0 hg
      show objB_eval n z.val (flipBit nb (z.val j)) = objB_eval n z.val nb + 1
      unfold objB_eval
      rw [if_neg hg', if_neg hg, hcount_step]
      push_cast; ring
  have hFnb_ge : (problemClass n).F z nb ≥ (problemClass n).F z x' := by
    rw [hnb_def]
    split_ifs with h
    · exact le_refl _
    · push_neg at h
      rw [← hinv]
      exact h
  have hFstep_ge : (problemClass n).F z (flipBit nb (z.val j)) ≥ (problemClass n).F z x' + 1 := by
    rw [heval_step]; linarith
  have hquery_eq : ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest)))).1
      = flipBit nb (z.val j) := by
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).1
        = flipBit nb (z.val j)
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z x')).1 = flipBit nb (z.val j)
    rw [algorithm1_step_eq2 n u x' best fbest ((problemClass n).F z x'), ← hnb_def]
    exact hsample
  show potential1_fun n z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest))))
      ≤ potential1_fun n z (x',best,fbest) - ε1 n
  unfold potential1_fun ε1
  rw [hquery_eq]
  have hhalf_pos : (0:ℝ) < (objB_half n : ℝ) := by
    have hn' : 2 < (n:ℕ) := n_gt_two
    have : 0 < objB_half n := by unfold objB_half; omega
    exact_mod_cast this
  rw [show (3 * (objB_half n:ℝ) - (problemClass n).F z x') / (3 * (objB_half n:ℝ)) - 1 / (3 * (objB_half n:ℝ))
      = (3 * (objB_half n:ℝ) - (problemClass n).F z x' - 1) / (3 * (objB_half n:ℝ)) by ring]
  rw [div_le_div_iff (by positivity) (by positivity)]
  nlinarith [hFstep_ge]










/- @task
Three more pointwise obligations. Like Stage 10f, none of them mentions a measure.

  Worsen1_worsens    : any draw that INCREASES the potential lies in Worsen1 n z s
  BigWorsen1_bigworsens : any draw that increases it by MORE THAN ε1 n lies in BigWorsen1 n z s
  Jump1_jumps        : every draw in Jump1 n z s sends the potential to EXACTLY 0

READ THE FIRST TWO AS CONTRAPOSITIVES. You are not describing what the sets contain; you are
proving that nothing OUTSIDE them can increase the potential. Which proof you write depends on
which case Stage 10a step 4 recorded.

CASE A — Stage 10a determined the potential cannot increase, so the sets are `∅`. The statement is
then "no draw increases the potential from a reachable non-optimal state", and the proof is:

  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr <the non-increase fact, applied to s and u>)

Prove that fact ONCE as a `have` — for a keep-the-better-of selection rule it comes from the `if`
in `algorithm1_step` by `split_ifs` plus the potential's monotonicity in the stored component —
and reuse it for both lemmas. `BigWorsen1_bigworsens` then follows from the SAME fact plus
`eps1_pos`, since `g s + ε < g s'` implies `g s < g s'`:

  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr <the same fact>)

CASE B — the sets are genuine. You must show that any draw increasing the potential LIES IN the
set you defined at Stage 10d. This is usually the easier direction of the two, because you get to
argue contrapositively from the set's own description:

  intro s hreach hpos u hlt
  by_contra hu
  dsimp [Worsen1] at hu            -- hu : the sampler output is NOT of the described shape
  -- derive from hu that g z (step (u, s, …)) ≤ g z s, contradicting hlt
  exact absurd hlt (not_lt.mpr <the bound that holds off the Worsen set>)

The looser your Stage-10d set, the easier this is — a set that already contains every draw you
cannot easily reason about turns this into a short case split. Note that
`BigWorsen1_bigworsens` may still be CASE A (with `BigWorsen1 = ∅`) even when
`Worsen1_worsens` is CASE B: it only has to catch draws that overshoot by a whole ε1.

Jump1_jumps is the mirror image of Stage 10f and usually EASIER, because the conclusion is an
equation rather than an inequality: reduce `query (step (u, s, …))` with cookbook C7, rewrite with
the membership hypothesis (which by construction says the sampler output IS an optimal point of z,
named via THE PROBLEM's optimality fact), then `dsimp [potential1,
potential1_fun]` and finish from `potential1_fun_opt` (Stage 9c), whose whole content is that
the potential's zero set is exactly the optimal-query states. For a g with an `if` guard on the
query this is `if_pos rfl`; for a gap-shaped g it is arithmetic that the gap is 0 there.

NOTE the missing hypothesis in Jump1_jumps: there is NO `0 < g z s`. The statement must hold
from every reachable state, including one that is already optimal. If your Jump1 set is the
"sampler outputs a fixed optimal point of z" set, this is automatic — the next query is optimal
regardless
of where you started. If it is not, this is the first place that will break, and Stage 10i is the
second.

IF A CASE-A PROOF WILL NOT CLOSE — you find a concrete draw that increases the potential — then
Stage 10a step 4 answered its question wrongly, and the fix is at Stage 10d: replace `∅` with a
genuine set and pay for it at Stage 10h with the `≤ pGood1 n / 2` mass bound. Report that
specifically, WITH the offending draw. Do not weaken the statement here, and do not conclude that
the design is unworkable: a non-empty Worsen set is an ordinary outcome, not a failure.
-/

lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have objB_eval_all_zeros : ∀ (n : PNat) (z : (problemClass n).Instances),
      (problemClass n).F z (all_zeros_bitstring n) = 2*(objB_half n:ℝ) := by
    intro n z
    have hcount : objB_count n z.val (all_zeros_bitstring n) = 0 := by
      unfold objB_count objB_bit
      simp [getBit_all_zeros]
    have hguard : objB_guard n z.val (all_zeros_bitstring n) := by
      unfold objB_guard objB_bit
      intro j
      simp [getBit_all_zeros]
    show objB_eval n z.val (all_zeros_bitstring n) = 2*(objB_half n:ℝ)
    unfold objB_eval
    rw [if_pos hguard, hcount]
    norm_num
  have fbest_correct : ∀ (n : PNat) (z : (problemClass n).Instances),
      ∀ s : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
        s.2.2 = (problemClass n).F z s.2.1 := by
    intro n z s hs
    induction hs with
    | base rand =>
      show (algorithm1_init n rand).2.2 = (problemClass n).F z (algorithm1_init n rand).2.1
      unfold algorithm1_init
      dsimp only
      show (2*(objB_half n:ℝ)) = (problemClass n).F z (all_zeros_bitstring n)
      rw [objB_eval_all_zeros]
    | @next s' rand hs' ih =>
      obtain ⟨x', best, fbest⟩ := s'
      show (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.2
          = (problemClass n).F z (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.1
      simp only [algorithm1_step, algorithm1_query]
      rcases fbest.decidableLT (objB_eval n z.val x') with h | h
      · exact ih
      · rfl
  have algorithm1_step_eq2 : ∀ (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) (x' best : Bitstring n) (fbest fx' : ℝ),
      (algorithm1_step n (rand, (x',best,fbest), fx')).1 =
        rand_bits_of_rand2_vec n
          (fun i => if getBit (if fx' > fbest then x' else best) i
              then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) rand := by
    intro n rand x' best fbest fx'
    simp only [algorithm1_step]
    rcases fbest.decidableLT fx' with hd | hd
    · simp [if_neg hd]
    · simp [if_pos hd]
  intro s hreach hpos u hlt
  obtain ⟨x', best, fbest⟩ := s
  have hinv : fbest = (problemClass n).F z best := fbest_correct n z (x', best, fbest) hreach
  set nb : Bitstring n := if (problemClass n).F z x' > fbest then x' else best with hnb_def
  clear_value nb
  have hFnb_ge : (problemClass n).F z nb ≥ (problemClass n).F z x' := by
    rw [hnb_def]
    split_ifs with h
    · exact le_refl _
    · push_neg at h
      rw [← hinv]
      exact h
  by_contra hu
  dsimp only [Worsen1] at hu
  rw [← hnb_def] at hu
  have hsample : rand_bits_of_rand2_vec n
      (fun i => if getBit nb i then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      = nb := not_not.mp hu
  have hquery_eq : ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest)))).1
      = nb := by
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).1 = nb
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z x')).1 = nb
    rw [algorithm1_step_eq2 n u x' best fbest ((problemClass n).F z x')]
    rw [← hnb_def]
    exact hsample
  have hgoal : (potential1 n).g z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest))))
      ≤ (potential1 n).g z (x',best,fbest) := by
    show potential1_fun n z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest))))
        ≤ potential1_fun n z (x',best,fbest)
    unfold potential1_fun
    rw [hquery_eq]
    have hhalf_pos : (0:ℝ) < (objB_half n : ℝ) := by
      have hn' : 2 < (n:ℕ) := n_gt_two
      have : 0 < objB_half n := by unfold objB_half; omega
      exact_mod_cast this
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [hFnb_ge]
  linarith [hlt, hgoal]

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have objB_eval_all_zeros : ∀ (n : PNat) (z : (problemClass n).Instances),
      (problemClass n).F z (all_zeros_bitstring n) = 2*(objB_half n:ℝ) := by
    intro n z
    have hcount : objB_count n z.val (all_zeros_bitstring n) = 0 := by
      unfold objB_count objB_bit
      simp [getBit_all_zeros]
    have hguard : objB_guard n z.val (all_zeros_bitstring n) := by
      unfold objB_guard objB_bit
      intro j
      simp [getBit_all_zeros]
    show objB_eval n z.val (all_zeros_bitstring n) = 2*(objB_half n:ℝ)
    unfold objB_eval
    rw [if_pos hguard, hcount]
    norm_num
  have fbest_correct : ∀ (n : PNat) (z : (problemClass n).Instances),
      ∀ s : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
        s.2.2 = (problemClass n).F z s.2.1 := by
    intro n z s hs
    induction hs with
    | base rand =>
      show (algorithm1_init n rand).2.2 = (problemClass n).F z (algorithm1_init n rand).2.1
      unfold algorithm1_init
      dsimp only
      show (2*(objB_half n:ℝ)) = (problemClass n).F z (all_zeros_bitstring n)
      rw [objB_eval_all_zeros]
    | @next s' rand hs' ih =>
      obtain ⟨x', best, fbest⟩ := s'
      show (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.2
          = (problemClass n).F z (algorithm1_step n (rand, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).2.1
      simp only [algorithm1_step, algorithm1_query]
      rcases fbest.decidableLT (objB_eval n z.val x') with h | h
      · exact ih
      · rfl
  have algorithm1_step_eq2 : ∀ (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) (x' best : Bitstring n) (fbest fx' : ℝ),
      (algorithm1_step n (rand, (x',best,fbest), fx')).1 =
        rand_bits_of_rand2_vec n
          (fun i => if getBit (if fx' > fbest then x' else best) i
              then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) rand := by
    intro n rand x' best fbest fx'
    simp only [algorithm1_step]
    rcases fbest.decidableLT fx' with hd | hd
    · simp [if_neg hd]
    · simp [if_pos hd]
  intro s hreach hpos u hlt
  obtain ⟨x', best, fbest⟩ := s
  have hinv : fbest = (problemClass n).F z best := fbest_correct n z (x', best, fbest) hreach
  set nb : Bitstring n := if (problemClass n).F z x' > fbest then x' else best with hnb_def
  clear_value nb
  have hFnb_ge : (problemClass n).F z nb ≥ (problemClass n).F z x' := by
    rw [hnb_def]
    split_ifs with h
    · exact le_refl _
    · push_neg at h
      rw [← hinv]
      exact h
  by_contra hu
  dsimp only [BigWorsen1] at hu
  rw [← hnb_def] at hu
  have hsample : rand_bits_of_rand2_vec n
      (fun i => if getBit nb i then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) u
      = nb := not_not.mp hu
  have hquery_eq : ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest)))).1
      = nb := by
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).1 = nb
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z x')).1 = nb
    rw [algorithm1_step_eq2 n u x' best fbest ((problemClass n).F z x')]
    rw [← hnb_def]
    exact hsample
  have hgoal : (potential1 n).g z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest))))
      ≤ (potential1 n).g z (x',best,fbest) := by
    show potential1_fun n z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest))))
        ≤ potential1_fun n z (x',best,fbest)
    unfold potential1_fun
    rw [hquery_eq]
    have hhalf_pos : (0:ℝ) < (objB_half n : ℝ) := by
      have hn' : 2 < (n:ℕ) := n_gt_two
      have : 0 < objB_half n := by unfold objB_half; omega
      exact_mod_cast this
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [hFnb_ge]
  have heps_pos : 0 < ε1 n := eps1_pos n n_gt_two
  linarith [hlt, hgoal, heps_pos]

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have algorithm1_step_eq2 : ∀ (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) (x' best : Bitstring n) (fbest fx' : ℝ),
      (algorithm1_step n (rand, (x',best,fbest), fx')).1 =
        rand_bits_of_rand2_vec n
          (fun i => if getBit (if fx' > fbest then x' else best) i
              then (((n:ℕ)-1:ℕ):ENNReal)/(n:ENNReal) else (1:ENNReal)/(n:ENNReal)) rand := by
    intro n rand x' best fbest fx'
    simp only [algorithm1_step]
    rcases fbest.decidableLT fx' with hd | hd
    · simp [if_neg hd]
    · simp [if_pos hd]
  have objB_eval_opt : ∀ (n : PNat) (σ : Equiv.Perm (Fin n)),
      objB_eval n σ (objB_opt n σ) = 3*(objB_half n:ℝ) := by
    intro n σ
    unfold objB_eval
    rw [if_pos (objB_guard_opt n σ), objB_count_opt n σ]
    push_cast; ring
  intro s hreach u hu
  obtain ⟨x', best, fbest⟩ := s
  dsimp only [Jump1] at hu
  have hquery_eq : ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest)))).1
      = objB_opt n z.val := by
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z (algorithm1_query n (x',best,fbest)))).1 = objB_opt n z.val
    show (algorithm1_step n (u, (x',best,fbest), (problemClass n).F z x')).1 = objB_opt n z.val
    rw [algorithm1_step_eq2 n u x' best fbest ((problemClass n).F z x')]
    exact hu
  show potential1_fun n z ((algorithm1 n).step (u, (x',best,fbest), (problemClass n).F z ((algorithm1 n).query (x',best,fbest)))) = 0
  unfold potential1_fun
  rw [hquery_eq]
  show (3 * (objB_half n:ℝ) - (problemClass n).F z (objB_opt n z.val)) / (3 * (objB_half n:ℝ)) = 0
  have : (problemClass n).F z (objB_opt n z.val) = 3*(objB_half n:ℝ) := objB_eval_opt n z.val
  rw [this]
  simp
