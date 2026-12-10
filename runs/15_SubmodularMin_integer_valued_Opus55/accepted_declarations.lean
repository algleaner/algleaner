-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- ==================== Stage 0 ====================

-- @design_rationale_start
-- ```lean4
-- /- design_rationale — LSW-Q WITH A QUIETER SAMPLER ("LSW-Q4")
-- 
-- PRE-FORM (redesign of algorithm4)
--   4's step rule, in one sentence:
--      after caching F(V), walk the level sets S_0..S_{n−1} of lam with a per-bit sampler (rate 1−q
--      on the set, q off it, q = 1/(n+1)³), accepting only exact draws; at S_{n−1} fill the last
--      greedy coordinate from the cache and move lam ← clamp(lam − g/‖g‖²).
--   WHERE 4 LOSES ε·p: 4's certificate is ε4 = 1/(2B²(n+1)²) and pGood4 = 15/16. The ε side is tight
--      for this potential and round structure: ε·(n+1) must equal the certified drop a/(2B²) with
--      the largest admissible weight a = 1/(n+1). The remaining slack is the acceptance
--      probability at every mid-round state, (1−q)ⁿ ≥ 1 − n/(n+1)³, certified as 15/16.
--   THE CHANGE (a RETUNING, stated as such): the noise rate becomes q = 1/(n+1)⁴, so
--      (1−q)ⁿ ≥ 1 − n/(n+1)⁴ ≥ 63/64 for n ≥ 3. Everything else, the state, branches and potential
--      weight, is 4's. The gain is only 63/60 = 1.05. As 4's successor notes said, any
--      improvement in ORDER needs fewer measurements per lam update. That in turn needs the new level
--      sets to be formed inside the step, which the measurability tactic has not handled in any
--      generation. So this generation is a deliberate constant-factor step.
--      Structural alternatives rejected (as in 4): caching f(∅) (rank of lam' inside the step, gain
--      (n+1)/n); a Polyak step (same worst case).
--   EXPECTED EFFECT on ε·p: ε5 = ε4, pGood5 = 63/64, ratio 63/60.
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple: (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) — exactly 3's; meanings as in 3:
--      x' query; isInitialised [LEARNED] (false during calibration); lam [LEARNED] fractional point;
--      k [LEARNED] level-set index; gacc [LEARNED] chain differences; prevF previous accepted
--      fitness; tgt [LEARNED] found optimum; found [LEARNED]; fV [LEARNED] cached F(V).
-- 
--   query / init / step expressions (Lean, term mode):
--      -- state_layout: (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV)
--      --   isInitialised = false : calibration phase (drawing the full set V to cache f(V))
--      abbrev Alg5State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)
-- 
--      noncomputable def algorithm5_query (n : PNat) (state : Alg5State n) : Bitstring n := state.1
-- 
--      noncomputable def algorithm5_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg5State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- calibration: the first query is the full set V, each bit flipped w.p. q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)
-- 
--      noncomputable def algorithm5_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg5State n × ℝ) : Alg5State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- rank of coordinate i in lam (descending, ties broken by index)
--        let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
--          ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
--                        else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
--        -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
--        let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
--          if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
--        let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
--          if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- number of coordinates where x differs from level set k of lam
--        let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
--          ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
--                        else (if lswRank lam i < k then (1:ℝ) else 0))
--        -- number of coordinates where x differs from the full set V
--        let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
--        let lswClamp : ℝ → ℝ := fun r => max 0 (min 1 r)
--        if found then
--          (rand_bits_of_rand2_vec n (refBias tgt) rand, isInitialised, lam, k, gacc, prevF, tgt, true, fV)
--        else if fx' ≥ 0 then
--          (rand_bits_of_rand2_vec n (refBias x') rand, isInitialised, lam, k, gacc, prevF, x', true, fV)
--        else if isInitialised then
--          if lswMis x' lam k = 0 then
--            let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
--            if k + 1 < (n:ℝ) then
--              (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx', tgt,
--               false, fV)
--            else
--              -- round end at S_{n-1}: the last greedy coordinate comes from the cached f(V)
--              let gfin : Fin n → ℝ := fun i => if lswRank lam i = k then fx' - fV else gacc' i
--              let gsq : ℝ := ∑ i : Fin n, gfin i * gfin i
--              let lswEta : ℝ := 1 / gsq
--              let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gfin i)
--              (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
--               (fun _ => (0 : ℝ)), 0, tgt, false, fV)
--          else
--            (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false, fV)
--        else
--          if vMis x' = 0 then
--            -- calibration done: cache f(V) and start the first round at S_0 = ∅
--            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
--             (fun _ => (0 : ℝ)), 0, tgt, false, fx')
--          else
--            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false, lam, 0,
--             (fun _ => (0 : ℝ)), 0, tgt, false, fV)
-- 
--   P1 non-injective query: the two states (0…0, false, 1/2, 0, 0, 0, 0…0, false, 0) and the same with
--      isInitialised = true (distinct flag, same query).
--   P2 not-random-search: every rate is ofReal q or ofReal (1−q), with q ≤ 1/256 ≠ 1/2. From the init
--      state with f < 0 and a non-V query, the next draw has constant rate 1−q ≠ 1/2
--      (rand_bits_of_rand2_vec_const, rand_bits_of_rand2_neq).
--   P3 completeness1: every branch draws rand_bits_of_rand2_vec n ps rand with ps independent of
--      rand and entries < 1. Seed x: rand_inverse_vec n ps hps x.
--   P4 non-absorbing: the seeds for all_zeros / all_ones give distinct next queries.
--   P5 adaptive: fx' ≥ 0 (found-lock), the accept and calibration tests, and fx' entering gacc',
--      gfin, fV and lam'.
--   P6 search-not-decoding: as in 3. lam is a projected-subgradient iterate sampled through noisy
--      level sets; gacc is one subgradient; fV is one observed fitness used as a baseline.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the squared distance of lam from a minimiser indicator
--         (weight 1/(n+1)), plus ε·(measurements still owed) + ε·[stale query]. It is 0 exactly when
--         the query is optimal.
--      which STATE COMPONENT it reads: lam, k, isInitialised, found and the query.
--      update statement: as 3.
--      drift story: at a round end the distance falls by ≥ 1/(2B²) (base-polytope bound), so the
--         weighted drop is 1/(2B²(n+1)) = ε5(n+1). That pays for the owed-measurement term rising
--         by n−1 and the stale-query term rising by ≤ 1. Mid-round, every accepted measurement pays
--         ε5. It is accepted with probability ≥ 63/64.
--      what could make it FAIL (READ THIS, SUCCESSOR):
--         (1) The B² dependence remains. The worst state is a round end with L_f(lam) = 1 and
--             ‖g‖² ≈ 2(B−1)².
--         (2) The round overhead: n measurements per lam update, one of them the constant set ∅.
--             ε pays a factor n+1 for it. Only a design that forms the NEW level sets without a
--             rank computation inside the step (or a stronger measurability toolkit) can remove it.
--         (3) With this potential, the only remaining slack is constant factors. A real improvement
--             needs a different progress measure: fewer measurements per update, or a larger
--             guaranteed drop than 1/‖g‖².
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================

abbrev Alg5State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)

noncomputable def algorithm5_query (n : PNat) (state : Alg5State n) : Bitstring n := state.1

noncomputable def algorithm5_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg5State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- calibration: the first query is the full set V, each bit flipped w.p. q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)

noncomputable def algorithm5_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg5State n × ℝ) : Alg5State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
  let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
  let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- number of coordinates where x differs from level set k of lam
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  -- number of coordinates where x differs from the full set V
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let lswClamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  if found then
    (rand_bits_of_rand2_vec n (refBias tgt) rand, isInitialised, lam, k, gacc, prevF, tgt, true, fV)
  else if fx' ≥ 0 then
    (rand_bits_of_rand2_vec n (refBias x') rand, isInitialised, lam, k, gacc, prevF, x', true, fV)
  else if isInitialised then
    if lswMis x' lam k = 0 then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k + 1 < (n:ℝ) then
        (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx', tgt,
         false, fV)
      else
        -- round end at S_{n-1}: the last greedy coordinate comes from the cached f(V)
        let gfin : Fin n → ℝ := fun i => if lswRank lam i = k then fx' - fV else gacc' i
        let gsq : ℝ := ∑ i : Fin n, gfin i * gfin i
        let lswEta : ℝ := 1 / gsq
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gfin i)
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
         (fun _ => (0 : ℝ)), 0, tgt, false, fV)
    else
      (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false, fV)
  else
    if vMis x' = 0 then
      -- calibration done: cache f(V) and start the first round at S_0 = ∅
      (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
       (fun _ => (0 : ℝ)), 0, tgt, false, fx')
    else
      (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false, lam, 0,
       (fun _ => (0 : ℝ)), 0, tgt, false, fV)

-- ==================== Stage 2 ====================

lemma algorithm5_step_meas (n : PNat) : Measurable (algorithm5_step n) := by
  unfold algorithm5_step
  dsimp only
  measurable_tuple
  -- 1. the state-dependent per-bit sampler; index-split its bias lambda
  try any_goals (with_reducible refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
    measurable_tuple)
  -- 2. the normalised step size (1/gsq is displayed as gsq⁻¹)
  try any_goals (with_reducible refine Measurable.inv ?_; measurable_tuple)
  -- cheap leaf helpers, introduced only after every measurable_tuple call
  all_goals
    have hgb : ∀ {x : (ℕ → Set.Icc (0:ℝ) 1) × Alg5State n × ℝ → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg5State n × ℝ → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- 3. getBit reads of stored bitstrings (tgt, x')
  try any_goals (with_reducible refine hgb ?_ _)
  -- 4. lam / gacc reads at an index
  try any_goals (with_reducible refine hpi ?_ _)
  -- 5. identity leaves left by projection composition, and their instance metavariables
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  -- 6. plain projections
  all_goals measurable_proj

-- ==================== Stage 3 ====================

lemma algorithm5_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg5State n)
    (hreach : ReachableState (algorithm5_init n) (algorithm5_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm5_query n (algorithm5_step n (rand, state, f)) = x := by
  -- CASE A: every bias entry is ofReal q or ofReal (1 - q) with 0 < q < 1 (q = 1/(n+1)²)
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    have hsq1 : (1:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    nlinarith [mul_lt_mul' hsq1.le hsq1 zero_le_one (by linarith)]
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found, fV⟩ := state
  refine ⟨rand_of_bitstring n x, 0, ?_⟩
  unfold algorithm5_query algorithm5_step
  dsimp only
  -- f = 0 makes the `fx' ≥ 0` branch fire whenever not found: only the found flag matters
  cases found <;>
    (simp only [↓reduceIte, Bool.false_eq_true, ge_iff_le, le_refl, if_true, if_false]
     apply rand_inverse_vec
     intro i
     try dsimp only
     (try split_ifs) <;> exact ENNReal.ofReal_lt_one.mpr (by linarith))

-- ==================== Stage 4 ====================

lemma algorithm5_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg5State n,
    ReachableState (algorithm5_init n) (algorithm5_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm5_query n (algorithm5_step n (rand1, state, f)) ≠
    algorithm5_query n (algorithm5_step n (rand2, state, f)) := by
  intro state _hreach f
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    have hsq1 : (1:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    nlinarith [mul_lt_mul' hsq1.le hsq1 zero_le_one (by linarith)]
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found, fV⟩ := state
  -- inversion (as in Stage 2), for an arbitrary fitness f: seed y drives the next query to y.
  -- Push `.1` through the if-chain, invert every sampler call, collapse `if c then y else y`.
  have key : ∀ y : Bitstring n,
      algorithm5_query n (algorithm5_step n
        (rand_of_bitstring n y, (q0, isInit, lam, k, gacc, prevF, tgt, found, fV), f)) = y := by
    intro y
    unfold algorithm5_query algorithm5_step
    dsimp only
    simp only [apply_ite Prod.fst, rand_inverse_vec, hA, hB, hC, implies_true, ite_self]
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  rw [key, key]
  exact (all_ones_ne_all_zeros n).symm

-- ==================== Stage 5 ====================

lemma algorithm5_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg5State n, ∃ f : ℝ,
  ReachableState (algorithm5_init n) (algorithm5_step n) state ∧
  algorithm5_query n (algorithm5_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  -- from the init state (calibration, query ≠ V) with f < 0 the next draw has constant rate 1-q
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hne : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) ≠ 1 / 2 := by
    intro h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by linarith),
      show ((1:ENNReal) / 2).toReal = 1 / 2 by rw [ENNReal.toReal_div]; norm_num] at h2
    linarith
  have hhalf : (1 / 2 : ENNReal) ≤ 1 := by
    first
      | (rw [one_div]; exact my_half_le_one)
      | norm_num
  obtain ⟨rand, hrand⟩ := rand_bits_of_rand2_neq n
    (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) (1 / 2) hne (le_of_lt hB) hhalf
  refine ⟨rand, algorithm5_init n (rand_of_bitstring n (all_zeros_bitstring n)), -1,
    ReachableState.base _, ?_⟩
  have hv : (∑ i : Fin n, (if getBit (all_zeros_bitstring n) i then (0:ℝ) else 1)) ≠ 0 := by
    simp only [getBit_all_zeros, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (PNat.ne_zero n)
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  have hq : algorithm5_query n (algorithm5_step n
      (rand, algorithm5_init n (rand_of_bitstring n (all_zeros_bitstring n)), -1))
      = rand_bits_of_rand2 n (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) rand := by
    unfold algorithm5_query algorithm5_step algorithm5_init
    dsimp only
    rw [rand_inverse_vec n _ (fun _ => hB) (all_zeros_bitstring n)]
    simp only [Bool.false_eq_true, if_false, hneg, hv, ↓reduceIte]
    exact rand_bits_of_rand2_vec_const n _ rand
  rw [hq]
  exact hrand

-- ==================== Stage 6 ====================

lemma algorithm5_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg5State n,
    ReachableState (algorithm5_init n) (algorithm5_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm5_query n (algorithm5_step n (rand', algorithm5_step n (rand, state, f1), f))
      ≠ algorithm5_query n (algorithm5_step n (rand', algorithm5_step n (rand, state, f2), f))
    := by
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    have hsq1 : (1:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    nlinarith [mul_lt_mul' hsq1.le hsq1 zero_le_one (by linarith)]
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  -- witnesses
  let rand0 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_ones_bitstring n)
  let rand1 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_zeros_bitstring n)
  let rhalf : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, by norm_num, by norm_num⟩
  have hv0 : (∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1)) = 0 := by
    simp [getBit_all_ones]
  refine ⟨algorithm5_init n rand0, ReachableState.base rand0, rand1, rhalf, 0, -1, 0, ?_⟩
  -- path f1 = 0: the init query V = all_ones is optimal-looking (F ≥ 0): found-lock on all_ones
  have e1 : algorithm5_query n (algorithm5_step n (rhalf, algorithm5_step n
      (rand1, algorithm5_init n rand0, 0), 0))
      = rand_bits_of_rand2_vec n (fun i =>
            if getBit (all_ones_bitstring n) i = true
            then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    unfold algorithm5_query algorithm5_step algorithm5_init
    dsimp only
    simp only [rand0, rand_inverse_vec, hA, hB, hC, implies_true, ge_iff_le, le_refl,
      Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  -- path f2 = -1: calibration succeeds (query = V), next query is ∅ = all_zeros, then locked
  have e2 : algorithm5_query n (algorithm5_step n (rhalf, algorithm5_step n
      (rand1, algorithm5_init n rand0, -1), 0))
      = rand_bits_of_rand2_vec n (fun i =>
            if getBit (all_zeros_bitstring n) i = true
            then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    unfold algorithm5_query algorithm5_step algorithm5_init
    dsimp only
    simp only [rand0, rand1, rand_inverse_vec, hA, hB, hC, implies_true, hneg, hv0, ge_iff_le,
      le_refl, Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  rw [e1, e2]
  -- the constant-1/2 seed samples bias 1-q as 1 and bias q as 0 (bit 0 differs)
  intro h
  have hbit := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  have hr1 : ENNReal.toReal (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal (by linarith)
  have hr2 : ENNReal.toReal (ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal hq0.le
  have hle1 : (1/2 : ℝ) ≤ 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by linarith
  have hle2 : ¬ ((1/2 : ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) := by linarith
  simp only [rand_bits_of_rand2_vec, getBit_ofFn, getBit_all_ones, getBit_all_zeros, rhalf,
    if_true, if_false, Bool.false_eq_true, ↓reduceIte, hr1, hr2, hle1, hle2] at hbit

-- ==================== Stage 7 ====================

lemma algorithm5_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg5State n,
  algorithm5_query n s1 = algorithm5_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, false, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false, 0),
          (all_zeros_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false, 0), rfl, ?_⟩
  exact ne_of_apply_ne (fun s : Alg5State n => s.2.1) (by simp)

-- ==================== Stage 8 ====================

def Alg5State_ms    (n : PNat) : MeasurableSpace (Alg5State n) := by infer_instance

def Alg5State_ts    (n : PNat) : TopologicalSpace (Alg5State n) := by infer_instance

def Alg5State_pms   (n : PNat) : PseudoMetrizableSpace (Alg5State n) := by infer_instance

def Alg5State_borel (n : PNat) : BorelSpace (Alg5State n) := by infer_instance

def Alg5State_sct   (n : PNat) : SecondCountableTopology (Alg5State n) := by infer_instance

-- ==================== Stage 9 ====================

lemma algorithm5_init_meas (n : PNat) : Measurable (algorithm5_init n) := by
  unfold algorithm5_init
  dsimp only
  measurable_tuple
  all_goals first
    | exact measurable_rand_bits_of_rand2_vec n _
    | exact measurable_const
    | measurable_proj

-- ==================== Stage 10 ====================

lemma algorithm5_query_meas (n : PNat) : Measurable (algorithm5_query n) := by
  unfold algorithm5_query
  exact measurable_fst

-- ==================== Stage 11 ====================

noncomputable abbrev algorithm5 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg5State n
  instMState   := Alg5State_ms n
  instTState   := Alg5State_ts n
  instPMState  := Alg5State_pms n
  instBState   := Alg5State_borel n
  instSCTState := Alg5State_sct n
  query        := algorithm5_query n
  ms_query     := algorithm5_query_meas n
  init         := algorithm5_init n
  ms_init      := algorithm5_init_meas n
  step         := algorithm5_step n
  ms_step      := algorithm5_step_meas n

theorem algorithm5_type (n : PNat) :
    ((algorithm5 n : BlackBoxAlgorithm (Bitstring n)) = algorithm5 n) ∧
    ((algorithm5 n).State = Alg5State n) ∧
    ((algorithm5 n).query = algorithm5_query n) ∧
    ((algorithm5 n).step  = algorithm5_step n) := ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================

-- @design_rationale_start
-- ```lean4
-- POTENTIAL PROPOSALS for algorithm5 (LSW-Q4)
-- 
-- Notation: F := (problemClass n).F z, B := rangeBound n, q := 1/((n+1)(n+1)(n+1)(n+1)),
-- y* := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => F x = 0), χ_i := [y*_i].
-- State s = (x', isInit, lam, k, gacc, prevF, tgt, found, fV). rank and lswMis are the step's own
-- helpers, and vMis x = ∑ i, [¬ getBit x i] (the mismatch against V).
-- 
-- CANDIDATE 1 — distance + owed measurements + stale query
--   g z s = if F(s.1) ≥ 0 then 0
--           else if found then ε
--           else ε + a·min n (max 0 D) + ε·(R + M),
--     D = ∑ i (lam i − χ_i)²,
--     R = if isInit then max 0 (min n (n − k)) else n + 1    (measurements still owed)
--     M = if isInit then [lswMis x' lam k ≠ 0] else [vMis x' ≠ 0]   (the query is not the set it should be)
--     a = 1/(n+1),  ε = ε5 = 1/(2·B²·(n+1)²).
--   reads: s.1, isInit, lam [LEARNED], k [LEARNED], found [LEARNED].
--   R1 OPT-IFF: the only 0-branch is F(s.1) ≥ 0. Every other branch is ≥ ε > 0, since all added terms
--      are ≥ 0. F ≤ 0 everywhere and a zero exists, so g ≤ 0 iff the query is optimal. This holds for
--      every state of the type and every n.
--   R2 BOUNDS: g ≥ 0 termwise. g ≤ ε + a·n + ε(n+2) = n/(n+1) + ε(n+3), and ε(n+3) ≤ 1/(n+1) because n+3 ≤ 2B²(n+1). So g ≤ 1.
--      The clamps (min n, max 0 / min n) make this hold for arbitrary lam, k.
--   R3 MEASURABILITY: projections, Finset sums, atomic guards (ℝ ≥, =, <, Bool), min/max. The leaves
--      are F z s.1, getBit reads of s.1, lam reads, and projections.
--   R4 DRIFT (reachable s, g > 0, so F(query) < 0):
--      • found: draws reproducing tgt (optimal) give g = 0; others leave g = ε.
--      • calibration, M = 1: retry with R unchanged; a draw equal to V gives M⁺ = 0 (−ε).
--      • calibration, M = 0 (the query is V, fV := F(V)): R n+1 → n, and M⁺ ≤ 1. A draw equal to
--        S_0 = ∅ gives −ε, and no draw increases g.
--      • walk, M = 1: retry; a draw equal to S_k gives −ε.
--      • walk accept, k+1 < n: R falls by 1, M⁺ ≤ 1. A draw equal to S_{k+1} gives −ε.
--      • walk end, k = n−1: lam ← clamp(lam − g/‖g‖²). All of S_0..S_{n−1} were accepted with F < 0,
--        and F(V) = fV < 0, so every level-set value is in [1,B]. Lovász gives ⟨g, lam − χ⟩ ≥ 1. The
--        base polytope gives g(P) ≤ f(P) − f(∅) for the positive support P, and g(V) = f(V) − f(∅),
--        so ‖g‖₁ ≤ 2(B−1) and ‖g‖² ≤ (B−1)·‖g‖₁ ≤ 2B². The distance falls by ≥ 1/‖g‖² ≥ 1/(2B²).
--        R rises 1 → n and M by ≤ 1: net ≤ −a/(2B²) + ε·n = −ε(n+1) + ε·n = −ε, for EVERY draw (a/(2B²) = ε5(n+1)).
--      So Worsen = BigWorsen = ∅, Good = draws reproducing the noise-free reference (mass
--      (1−q)ⁿ ≥ 63/64 for n ≥ 3), and Jump = {next query = y*} with mass ≥ qⁿ.
--   R5 FINE-GRAINED: the state (flipBit 0…0 at 0, true, fun _ => 1/2, 0, fun _ => 0, 0, 0…0, true, 0)
--      for problemWitness n (F = −1) is in the found branch, with g = ε ∈ (0,1).
-- 
-- CRITIQUE → CANDIDATE 2 (no M term): the accept and calibration decisions read the CURRENT query. At
--   a state whose query is a rejected noisy draw, every draw retries, so a potential without M has no
--   improving draw (Good mass ≈ qⁿ). Fails R4.
-- 
-- CRITIQUE → CANDIDATE 3 (Lovász value instead of distance): a subgradient step is not a descent step
--   for L_f, so there is no pointwise drop at the walk end. Fails R4.
-- 
-- RANKED SHORTLIST: 1. CANDIDATE 1 (passes R1–R5; Worsen = BigWorsen = ∅; ε5 = 1/(2B²(n+1)²),
--   pGood5 = 63/64, pj5 = qⁿ).
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================

noncomputable def potential5_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm5 n).State) : ℝ :=
  let ystar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => (problemClass n).F z x = 0)
  let B : ℝ := (rangeBound n : ℝ)
  let eps : ℝ := 1 / (2 * (B * B) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let a : ℝ := 1 / ((n:ℝ) + 1)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let dist : ℝ := ∑ i : Fin n,
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0)) *
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0))
  let R : ℝ := if state.2.1 then max 0 (min (n:ℝ) ((n:ℝ) - state.2.2.2.1)) else (n:ℝ) + 1
  let M : ℝ := if state.2.1 then (if lswMis state.1 state.2.2.1 state.2.2.2.1 = 0 then 0 else 1)
    else (if vMis state.1 = 0 then 0 else 1)
  if (problemClass n).F z state.1 ≥ 0 then 0
  else if state.2.2.2.2.2.2.2.1 then eps
  else eps + a * min (n:ℝ) (max 0 dist) + eps * (R + M)

lemma potential5_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm5 n).State,
    potential5_fun n z s ≥ 0 := by
  intro z s
  unfold potential5_fun
  dsimp only
  split_ifs <;> positivity

lemma potential5_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm5 n).State,
    potential5_fun n z s ≤ 1 := by
  intro z s
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBB : (1:ℝ) ≤ (rangeBound n : ℝ) * (rangeBound n : ℝ) := one_le_mul_of_one_le_of_one_le hB hB
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  have hDpos : (0:ℝ) < 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
    have : (0:ℝ) < (rangeBound n : ℝ) * (rangeBound n : ℝ) := by linarith
    positivity
  have hED : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 :=
    one_div_mul_cancel (ne_of_gt hDpos)
  have hE0 : (0:ℝ) ≤ 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hDbig : ((n:ℝ) + 3) * ((n:ℝ) + 1) ≤ 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hBB (by positivity : (0:ℝ) ≤ 2 * (((n:ℝ) + 1) * ((n:ℝ) + 1)))
    nlinarith only [h, hn1]
  have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
  have hsum1 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * ((n:ℝ) + 3) + 1 / ((n:ℝ) + 1) * (n:ℝ) ≤ 1 := by
    have h := mul_nonneg hE0 (sub_nonneg.mpr hDbig)
    have hn1' : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hA : 1 / ((n:ℝ) + 1) * (n:ℝ) = 1 - 1 / ((n:ℝ) + 1) := by field_simp <;> ring
    have gen : ∀ X : ℝ, X * ((n:ℝ) + 1) ≤ 1 → X ≤ 1 / ((n:ℝ) + 1) := by
      intro X hX
      have hw0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      have h2 := mul_le_mul_of_nonneg_right hX hw0
      have e : X * ((n:ℝ) + 1) * (1 / ((n:ℝ) + 1)) = X := by field_simp
      rw [e, one_mul] at h2
      exact h2
    have hX1 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * ((n:ℝ) + 3) * ((n:ℝ) + 1) ≤ 1 := by nlinarith only [h, hED]
    have hB1 := gen _ hX1
    linarith
  have key : ∀ (E a d R m : ℝ), 0 ≤ E → 0 ≤ a → E * ((n:ℝ) + 3) + a * (n:ℝ) ≤ 1 →
      R ≤ (n:ℝ) + 1 → m ≤ 1 →
      E + a * min (n:ℝ) (max 0 d) + E * (R + m) ≤ 1 := by
    intro E a d R m hE ha hs hR hm
    have h1 : a * min (n:ℝ) (max 0 d) ≤ a * (n:ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h3 : E * (R + m) ≤ E * ((n:ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) hE
    nlinarith only [h1, h3, hs]
  have hE1 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 := by
    have han0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) * (n:ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ (n:ℝ) + 3) hE0
    rw [mul_one] at h1
    linarith
  have hRb : ∀ t : ℝ, max 0 (min (n:ℝ) ((n:ℝ) - t)) ≤ (n:ℝ) + 1 :=
    fun t => max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))
  unfold potential5_fun
  dsimp only
  split_ifs
  all_goals first
    | exact hE1
    | exact key _ _ _ _ _ hE0 ha0 hsum1 (hRb _) (by norm_num)
    | exact key _ _ _ _ _ hE0 ha0 hsum1 (by linarith) (by norm_num)
    | norm_num

-- ==================== Stage 14 ====================

lemma potential5_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm5 n).State,
    (potential5_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm5 n).query s)) := by
  intro z s
  show potential5_fun n z s ≤ 0 ↔
    ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  -- optimality of the query ⇔ its objective value is ≥ 0 (the objective is ≤ 0 everywhere)
  have hopt : (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) ↔
      (problemClass n).F z s.1 ≥ 0 := by
    constructor
    · intro h
      rw [submod_optimality] at h
      have hdef : (problemClass n).F z s.1 = -(z.val s.1) := rfl
      rw [hdef, h]
      norm_num
    · intro h y
      exact le_trans (submod_F_ub n z y) h
  rw [hopt]
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hEps : (0:ℝ) < 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hBpos hBpos)) (by linarith)) (by linarith)
  unfold potential5_fun
  dsimp only
  constructor
  · intro hg
    by_contra hneg
    rw [if_neg hneg] at hg
    split_ifs at hg
    all_goals first
      | exact absurd hg (not_le.mpr hEps)
      | exact absurd hg (not_le.mpr (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg hEps (by positivity)) (by positivity)))
  · intro h
    rw [if_pos h]

-- ==================== Stage 15 ====================

lemma potential5_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm5 n).State,
    0 < potential5_fun n z s ∧ potential5_fun n z s < 1 := by
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, (fun _ => (1/2 : ℝ)), 0,
      (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, true, 0), ?_⟩
  have hF := submod_witness_intermediate n
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  have hnB : (1:ℝ) ≤ ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hn1)
      (one_le_mul_of_one_le_of_one_le hB hB)
  have hDpos : (0:ℝ) < 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hBpos hBpos)) (by linarith)) (by linarith)
  have hBB : (1:ℝ) ≤ (rangeBound n : ℝ) * (rangeBound n : ℝ) := one_le_mul_of_one_le_of_one_le hB hB
  have hD1 : (1:ℝ) < 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hBB (by positivity : (0:ℝ) ≤ 2 * (((n:ℝ) + 1) * ((n:ℝ) + 1)))
    nlinarith
  -- the query is flipBit 0…0 at bit 0 (F = -1, not optimal); `found` gives g = ε
  have hF' : -((problemWitness n).val (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) = -1 := hF
  unfold potential5_fun
  dsimp only
  first
    | rw [if_neg (by rw [hF']; norm_num), if_pos rfl]
    | rw [if_neg (by rw [hF]; norm_num), if_pos rfl]
  exact ⟨div_pos one_pos hDpos, (div_lt_one hDpos).mpr hD1⟩

-- ==================== Stage 16 ====================

lemma potential5_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential5_fun n z) := by
  intro z
  unfold potential5_fun
  dsimp only
  measurable_tuple
  -- cheap leaf helpers, introduced only after measurable_tuple
  all_goals
    have hzv : Measurable (fun x : Bitstring n => z.val x) := by
      have h := ((problemClass n).measurable z).neg
      have e : (fun x : Bitstring n => z.val x) = fun x => -((problemClass n).F z x) := by
        funext x
        show z.val x = -(-(z.val x))
        ring
      rw [e]
      exact h
    have hF1 : Measurable (fun s : (algorithm5 n).State => (problemClass n).F z s.1) :=
      ((problemClass n).measurable z).comp measurable_fst
    have hF2 : Measurable (fun s : (algorithm5 n).State => z.val s.1) :=
      hzv.comp measurable_fst
    have hgb : ∀ {x : (algorithm5 n).State → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (algorithm5 n).State → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- objective reads of the query
  try any_goals (with_reducible exact hF1)
  try any_goals (with_reducible exact hF2)
  -- getBit reads of the query, lam reads at an index
  try any_goals (with_reducible refine hgb ?_ _)
  try any_goals (with_reducible refine hpi ?_ _)
  -- identity / instance / constant leftovers
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  try any_goals (with_reducible exact measurable_const)
  -- plain projections
  all_goals measurable_proj

-- ==================== Stage 17 ====================

noncomputable def potential5 (n : PNat) : Potential (problemClass n) (algorithm5 n) where
  g          := potential5_fun n
  measurable := potential5_measurable n
  nonneg     := potential5_nonneg n
  ub         := potential5_ub n
  opt        := potential5_fun_opt n

theorem potential5_type (n : PNat) (n_gt_two : 2 < n) :
    (potential5 n : Potential (problemClass n) (algorithm5 n)) = potential5 n := rfl

-- ==================== Stage 18 ====================

-- @design_rationale_start
-- ```lean4
-- DRIFT DESIGN for algorithm5 (LSW-Q4) with potential5_fun
-- 
-- Notation: q := 1/((n+1)(n+1)(n+1)(n+1)), B := rangeBound n, F := (problemClass n).F z, y* the potential's
-- fixed zero, fq s := F (algorithm3_query n s), u½ := (fun _ => ⟨1/2, _, _⟩) (the constant-1/2 seed).
-- 
-- 1. RECALL
--    g = 0 if F(s.1) ≥ 0; ε5 if found; otherwise ε5 + a·min n (max 0 D) + ε5·(R + M), with
--    R = (isInit ? max 0 (min n (n−k)) : n+1), M = (isInit ? [lswMis x' lam k ≠ 0] : [vMis x' ≠ 0]),
--    a = 1/(n+1), ε5 = 1/(2·B²·(n+1)²).
--    [LEARNED]: lam, k, found, isInit (calibration), fV.
--    Sampler: the per-bit rand_bits_of_rand2_vec n P u. Every entry of P is ofReal q or ofReal (1−q),
--    and P depends on (s, fq s) only.
-- 
-- 2. GOOD SET AND ε5
--    u enters only the first component, and u½ samples each bit to its reference value
--    (rate 1−q ≥ 1/2 ↦ true, rate q < 1/2 ↦ false).
--      Good5 n z s = { u | algorithm5_query n (algorithm5_step n (u, s, fq s))
--                           = algorithm5_query n (algorithm5_step n (u½, s, fq s)) }
--      ε5 n = 1 / (2 * (B*B) * (n+1) * (n+1))
--    A Good draw yields exactly the u½ successor s⁺. Cases at a reachable s with g s > 0 (fq s < 0):
--    (a) found: ref = tgt, optimal by the invariant, so g s⁺ = 0 = g s − ε5.
--    (b) calibration, M = 1: ref = V, so M⁺ = 0 and R is unchanged: −ε5.
--    (c) calibration, M = 0 (query = V; fV := F(V)): s⁺ is a walk state with k = 0, R = n,
--        and ref = ∅ = S_0, so M⁺ = 0. R: n+1 → n: −ε5.
--    (d) walk, M = 1 (retry): ref = S_k, so M⁺ = 0: −ε5.
--    (e) walk accept, k+1 < n: R: n−k → n−k−1, M⁺ = 0: −ε5.
--    (f) walk end, k = n−1 (THE WORST CASE): lam⁺ = clamp(lam − g/‖g‖²) (max/min form), k⁺ = 0,
--        and R: 1 → n. Invariants: lam ∈ [0,1]ⁿ; S_0..S_{n−1} were accepted with F < 0, and
--        fV = F(V) < 0, so every f(S_j) ∈ [1,B]; gfin is the greedy vector. Lovász gives
--        ⟨g, lam − χ⟩ ≥ 1. The base polytope (applied to the positive support P) gives
--        g(P) ≤ f(P) − f(∅), and g(V) = f(V) − f(∅), so ‖g‖₁ ≤ 2(B−1) and ‖g‖² ≤ (B−1)‖g‖₁ ≤ 2B².
--        So D⁺ ≤ D − 1/(2B²), and net ≤ −a/(2B²) + ε5(n−1) + ε5·M⁺ ≤ −ε5(n+1) + ε5·n = −ε5,
--        for EVERY u.
-- 
-- 3. pGood5 n = 63/64. P[Good] = (1−q)ⁿ (every factor is 1−q) ≥ 1 − n/(n+1)⁴ ≥ 63/64 for n ≥ 3.
-- 
-- 4. NEGATIVE SETS: g never increases at reachable non-optimal states (M⁺ ≤ 1 in every branch;
--    calibration → walk trades R: n+1 → n against M⁺ ≤ 1; the walk end drops by ≥ ε5).
--    Worsen5 = BigWorsen5 = ∅.
-- 
-- 5. JUMP: Jump5 n z s = { u | algorithm5_query n (algorithm5_step n (u, s, fq s)) = y* },
--    pj5 n = (1/((n+1)(n+1)(n+1)(n+1)))^n. Every factor of the probability is ≥ q.
-- 
-- 6. CERTIFICATE: ε5 = ε4, and pGood5/pGood4 = 63/60. With δ = 1/25, n0 = 2: (26/25)(15/16) = 0.975 < 63/64 = 0.984.
-- 
-- 7. LEAN: 10e as generation 2 (idiom (iii) for Good, (i) for the empty sets, a preimage of {y*} for
--    Jump). 10f needs the ReachableWith invariant (lam ∈ [0,1]ⁿ, the chain facts, fV = F(V) when
--    calibrated, found ⇒ F tgt = 0), the Lovász lemma, and the NEW ℓ1 lemma
--    ∑ g² ≤ 2B². The ℓ1 lemma follows from the generation-2 base-polytope argument applied to
--    A := the positive support of g, plus telescoping. 10h/10i: prob_rand_bits_vec_of_unif3_toReal.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================

noncomputable def ε5  (n : PNat) : ℝ :=
  1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))

noncomputable def pGood5  (n : PNat) : ℝ := 63 / 64

noncomputable def pj5 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)

-- ==================== Stage 20 ====================

lemma eps5_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε5 n  := by
  unfold ε5
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  apply div_pos one_pos
  exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hB hB)) (by linarith)) (by linarith)

lemma pGood5_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood5 n  := by
  unfold pGood5
  norm_num

lemma pj5_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj5 n := by
  unfold pj5
  positivity

lemma pj5_lt_one (n : PNat) (n_gt_two : 2 < n) : pj5 n < 1 := by
  unfold pj5
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hq0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    rw [div_lt_one (by positivity)]
    have hsq1 : (1:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    nlinarith [mul_lt_mul' hsq1.le hsq1 zero_le_one (by linarith)]
  have hn0 : (n:ℕ) ≠ 0 := PNat.ne_zero n
  first
    | exact pow_lt_one₀ hq0 hq1 hn0
    | exact pow_lt_one hq0 hq1 hn0

lemma drift5_beats_drift4 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε4 n * pGood4 n) < ε5 n * pGood5 n := by
  refine ⟨1/25, by norm_num, 2, ?_⟩
  intro n _
  unfold ε4 pGood4 ε5 pGood5
  -- ε5 = ε4 (same potential weight); only the acceptance bound improves, 15/16 → 63/64
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hE : (0:ℝ) < 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hB hB)) (by linarith)) (by linarith)
  have hc : (1 + 1/25 : ℝ) * (15 / 16) < 63 / 64 := by norm_num
  nlinarith [mul_lt_mul_of_pos_left hc hE]

-- ==================== Stage 21 ====================

noncomputable def Good5 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm5 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm5_query n (algorithm5_step n (u, s, (problemClass n).F z (algorithm5_query n s)))
        = algorithm5_query n (algorithm5_step n
            ((fun _ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), s,
              (problemClass n).F z (algorithm5_query n s))) }

noncomputable def Worsen5 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm5 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen5 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm5 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump5 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm5 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm5_query n (algorithm5_step n (u, s, (problemClass n).F z (algorithm5_query n s)))
        = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x => (problemClass n).F z x = 0) }

-- ==================== Stage 22 ====================

lemma ms_Good5 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good5 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm5_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm5_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm5_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm5_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm5_query n q.1))) measurable_fst hFq)
  have hin2 : Measurable (fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
        (problemClass n).F z (algorithm5_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
          (problemClass n).F z (algorithm5_query n q.1)))
      measurable_const
      (Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm5_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm5_query_meas n).comp ((algorithm5_step_meas n).comp hin1)
  have h2 := (algorithm5_query_meas n).comp ((algorithm5_step_meas n).comp hin2)
  simp only [Good5, Set.mem_setOf_eq]
  exact measurableSet_eq_fun_of_countable h1 h2

lemma ms_Worsen5 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen5 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen5]

lemma ms_BigWorsen5 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen5 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen5]

lemma ms_Jump5 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump5 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm5_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm5_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm5_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm5_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm5 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm5_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm5_query_meas n).comp ((algorithm5_step_meas n).comp hin1)
  simp only [Jump5, Set.mem_setOf_eq]
  exact h1 (measurableSet_singleton _)

-- ==================== Stage 23 ====================

lemma Good5_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      ∀ u ∈ Good5 n z s,
        (potential5 n).g z
            ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s)))
          ≤ (potential5 n).g z s - ε5 n := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm5_step / potential5_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let a : ℝ := 1 / ((n:ℝ) + 1)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool) (fV : ℝ),
      potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * ((if b then max 0 (min (n:ℝ) ((n:ℝ) - k)) else (n:ℝ) + 1)
                 + (if b then (if mis q lam k = 0 then 0 else 1) else (if vMis q = 0 then 0 else 1))) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε5 : ε5 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hBpos hBpos)) (by linarith)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / ((n:ℝ) + 1); positivity
  have hεa : a * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) + 1) * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * ((n:ℝ) + 1)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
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
  -- rank facts (as in generation 1)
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
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg5State n) (f : ℝ),
      (algorithm5_step n (u, S, f)).2 = (algorithm5_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd, fV⟩ f
    cases fd
    · rw [hs_nf, hs_nf]
      split_ifs <;> rfl
    · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show (max 0 (min 1 x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases le_or_lt x 1 with h1 | h1 <;> rcases le_or_lt 0 x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2.le]
      rcases hy with rfl | rfl <;> nlinarith
    · rw [min_eq_left h1.le, max_eq_right zero_le_one]
      rcases hy with rfl | rfl <;> nlinarith
    · exfalso; linarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconstV : samp (fun _ => ENNReal.ofReal (1 - q0)) uh = all_ones_bitstring n := by
    apply bext
    intro i
    rw [hbits, getBit_all_ones]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal (1 - q0)).toReal) = true
    rw [htq1]
    simp only [decide_eq_true_eq]
    linarith
  have hvmis0 : vMis (all_ones_bitstring n) = 0 := by
    show ∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1) = 0
    simp [getBit_all_ones]
  have hvmiseq : ∀ x : Bitstring n, vMis x = 0 → x = all_ones_bitstring n := by
    intro x h
    have h2 : ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [getBit_all_ones]
    cases hb : getBit x i
    · simp [hb] at hi
    · rfl
  have hlevn : ∀ lam : Fin n → ℝ, level lam ((n:ℕ):ℝ) = all_ones_bitstring n := by
    intro lam
    apply bext
    intro i
    rw [hlevbit, getBit_all_ones]
    simp [hR1 lam i]
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP with the base-polytope ℓ1 bound: ‖g‖² ≤ 2B², drop ≥ 1/(2B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx fV : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ Φ lam - 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx fV hlam hlow hgac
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
    have hL2gen : ∀ Y : Bitstring n,
        (∑ i : Fin n, G i * (if getBit Y i then (1:ℝ) else 0))
          ≤ z.val Y - z.val (level lam ((0:ℕ):ℝ)) := by
      intro Y
      let yb : Fin n → ℝ := fun i => if getBit Y i then (1:ℝ) else 0
      show (∑ i : Fin n, G i * yb i) ≤ _
      have hsum : (∑ i : Fin n, G i * yb i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * yb i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then yb j else 0)
        rw [hsel lam yb i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0)
            ≤ z.val (andBitstring Y (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring Y (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam yb i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit Y i0 = true
        · have hyb : yb i0 = 1 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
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
        · have hyb : yb i0 = 0 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
      have htot := htel _ (fun k => z.val (andBitstring Y (level lam (k:ℝ)))) hy
      have hend_n : andBitstring Y (level lam ((n:ℕ):ℝ)) = Y := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring Y (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0] at htot
      linarith
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have h := hL2gen ystar
      have e : (∑ i : Fin n, G i * ybit i)
          = ∑ i : Fin n, G i * (if getBit ystar i then (1:ℝ) else 0) := rfl
      rw [e]
      rw [hY0] at h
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

    have hgG : ∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i = G i := fun i => by rw [hgac i, hGdef i]
    -- ℓ1 / base-polytope bound on ‖G‖²
    have hGb : ∀ i, -(rangeBound n : ℝ) ≤ G i ∧ G i ≤ (rangeBound n : ℝ) := by
      intro i
      rw [hGdef i]
      have h1 := hlow (rk lam i) (le_of_lt (hR1 lam i))
      have h2 := hlow (rk lam i + 1) (hR1 lam i)
      have h3 := submod_F_lb n z (level lam (rk lam i : ℝ))
      have h4 := submod_F_lb n z (level lam ((rk lam i + 1 : ℕ) : ℝ))
      constructor <;> linarith
    let Apos : Bitstring n := bitstring_ofFn (fun i => decide (0 < G i))
    have hApos : ∀ i, getBit Apos i = decide (0 < G i) := fun i => by
      show getBit (bitstring_ofFn (fun i => decide (0 < G i))) i = _
      rw [getBit_ofFn]
    have hA := hL2gen Apos
    have hsumG : (∑ i : Fin n, G i)
        = z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)) := by
      have e1 : (∑ i : Fin n, G i) = ∑ i : Fin n,
          (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))) (rk lam i) :=
        Finset.sum_congr rfl (fun i _ => hGdef i)
      rw [e1, hreidx lam (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))),
        Finset.sum_range_sub' (fun k : ℕ => F (level lam (k:ℝ)))]
      rw [hFval, hFval]
      ring
    have hpt : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) *
        (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) := by
      intro i
      rw [hApos i]
      have hb := hGb i
      by_cases hg : 0 < G i
      · rw [if_pos (by simp [hg])]
        nlinarith [hb.2, hg]
      · rw [if_neg (by simp [hg])]
        push_neg at hg
        nlinarith [hb.1, hg]
    have hzA : z.val Apos ≤ (rangeBound n : ℝ) := by
      have : -(rangeBound n : ℝ) ≤ F Apos := submod_F_lb n z Apos
      rw [hFval] at this
      linarith
    have hz0 : 1 ≤ z.val (level lam ((0:ℕ):ℝ)) := by
      have := hlow 0 (Nat.zero_le _)
      rw [hFval] at this
      linarith
    have hzn : 1 ≤ z.val (level lam ((n:ℕ):ℝ)) := by
      have := hlow (n:ℕ) le_rfl
      rw [hFval] at this
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      have h1 : ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      have h2 : ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i)
          = (rangeBound n : ℝ) * (2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
              - ∑ i : Fin n, G i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, hsumG] at h1
      have h3 : 2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
          - (z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)))
          ≤ 2 * (rangeBound n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hBpos.le
      nlinarith
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
          * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm5 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2.1 = false →
          ∃ m : ℕ, m + 1 ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ)))
            ∧ s.2.2.2.2.2.2.2.2 = F (all_ones_bitstring n)
            ∧ F (all_ones_bitstring n) ≤ -1)
      ∧ (s.2.2.2.2.2.2.2.1 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s0
      obtain ⟨ih0, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm5 n).step (rand, (q, b, lam, k, g, pf, t, fd, fV),
          F ((algorithm5 n).query (q, b, lam, k, g, pf, t, fd, fV)))
          = algorithm5_step n (rand, (q, b, lam, k, g, pf, t, fd, fV), F q) := rfl
      rw [e]
      cases fd
      · rw [hs_nf]
        by_cases hf : F q ≥ 0
        · rw [if_pos hf]
          refine ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ?_⟩
          show F q = 0
          exact le_antisymm (submod_F_ub n z q) hf
        · rw [if_neg hf]
          have hFq1 : F q ≤ -1 := hFnonopt q hf
          cases b
          · -- calibration
            simp only [Bool.false_eq_true, if_false]
            by_cases hv : vMis q = 0
            · rw [if_pos hv]
              have hqV : q = all_ones_bitstring n := hvmiseq q hv
              refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
              refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), ?_, ?_⟩
              · show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
              · show F q = F (all_ones_bitstring n)
                rw [hqV]
              · rw [← hqV]
                exact hFq1
            · rw [if_neg hv]
              exact ⟨fun i => ih0' i, fun h => (by cases h), fun h => (by cases h)⟩
          · -- walk
            rw [if_pos rfl]
            obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := ih2 rfl rfl
            have hk' : k = (m:ℝ) := hk
            have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
            have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
            have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
                g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
            have hfV' : fV = F (all_ones_bitstring n) := hfV
            clear hk hlow hpf hg hfV
            subst hk'
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m + 1 < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, hfV', hV1⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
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
                refine ⟨fun i => hclamp01 _, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                  fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), hfV', hV1⟩
                show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg', hfV', hV1⟩,
                fun h => (by cases h)⟩
      · rw [hs_found]
        exact ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT
  ------------------------------------------------------------------
  intro s hreach hpos u hu
  obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s
  obtain ⟨hI0, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  show potential5_fun n z (algorithm5_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q))
      ≤ potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV) - ε5 n
  -- a Good draw produces exactly the reference successor (the constant-1/2 seed's)
  have hu' : (algorithm5_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q)).1
      = (algorithm5_step n (uh, (q, b, lam, k, g, pf, t, fd, fV), F q)).1 := hu
  have hsucc : algorithm5_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q)
      = algorithm5_step n (uh, (q, b, lam, k, g, pf, t, fd, fV), F q) :=
    Prod.ext hu' (hsplit u uh _ _)
  rw [hsucc, hε5]
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hR0 : max 0 (min (n:ℝ) ((n:ℝ) - 0)) = (n:ℝ) := by
    rw [sub_zero, min_self, max_eq_right hn.le]
  cases fd
  · rw [hs_nf, if_neg hFq]
    cases b
    · -- calibration
      simp only [Bool.false_eq_true, if_false]
      by_cases hv : vMis q = 0
      · rw [if_pos hv, hconst lam, hpot, hpot, if_neg hFq, hmis0, if_pos hv]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        rw [hR0]
        split_ifs <;> nlinarith only [hX lam, hεpos, hn]
      · rw [if_neg hv, hconstV, hpot, hpot, if_neg hFq, hvmis0, if_neg hv]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        split_ifs <;> nlinarith only [hX lam, hεpos, hn]
    · -- walk
      rw [if_pos rfl]
      obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      have hfV' : fV = F (all_ones_bitstring n) := hfV
      clear hk hlow hpf hg hfV
      subst hk'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      have hmR : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hm
      have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      have hRm : max 0 (min (n:ℝ) ((n:ℝ) - (m:ℝ))) = (n:ℝ) - (m:ℝ) := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      by_cases hmis : mis q lam (m:ℝ) = 0
      · rw [if_pos hmis]
        have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
        by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hbiasref lam ((m:ℝ) + 1), hpot, hpot, if_neg hFq, hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hRm1 : max 0 (min (n:ℝ) ((n:ℝ) - ((m:ℝ) + 1))) = (n:ℝ) - ((m:ℝ) + 1) := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hRm, hRm1]
          split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
            mul_nonneg hεpos.le (sub_nonneg.mpr hmR)]
        · -- walk complete at S_{n-1}: the Lovász step with the cached f(V)
          have hmn : m = (n:ℕ) - 1 := by
            have h2 : ¬ m + 1 < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hconst (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV), hpot, hpot, if_neg hFq,
            hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hn1N : ((((n:ℕ) - 1 : ℕ)):ℝ) = (n:ℝ) - 1 := by
            rw [Nat.cast_sub hnN]
            push_cast
            ring
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgfin : ∀ i, gfn lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i = ((((n:ℕ) - 1 : ℕ)):ℝ) then F q - fV
              else (if rank lam i + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) then pf - F q else g i)) = _
            rw [hrank_nat lam i]
            by_cases hr0 : rk lam i = (n:ℕ) - 1
            · rw [if_pos (show (rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr0)]
              have e2 : rk lam i + 1 = (n:ℕ) := by omega
              rw [hfV', e2, hlevn lam, hqt, hr0]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr0)]
              by_cases hr : rk lam i + 1 = (n:ℕ) - 1
              · rw [if_pos (show (rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr)]
                rw [hpf' (by omega)]
                have e1 : (n:ℕ) - 1 - 1 = rk lam i := by omega
                rw [e1, hqt, hr]
              · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr)]
                exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j ((n:ℕ) - 1) with h | h
            · exact hlow' j h
            · rcases Nat.eq_or_lt_of_le hj with h2 | h2
              · rw [h2, hlevn lam]
                exact hV1
              · have hjn : j = (n:ℕ) - 1 := by omega
                rw [hjn, ← hqt]
                exact hFq1
          have hL := hlov lam g pf (F q) fV hI0' hlowall hgfin
          have hRn1 : max 0 (min (n:ℝ) ((n:ℝ) - ((((n:ℕ) - 1 : ℕ)):ℝ))) = 1 := by
            rw [hn1N, show (n:ℝ) - ((n:ℝ) - 1) = 1 by ring]
            rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
          rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
          have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)))
              ≤ Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV) := by
            rw [max_eq_right (hΦpos _)]
            exact min_le_right _ _
          have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
          have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
          split_ifs <;> nlinarith only [hΦpos lam, hεpos, hapos, hεa, hA1, hA2,
            hX (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)]
      · -- noisy retry
        rw [if_neg hmis, hbiasref lam (m:ℝ), hpot, hpot, if_neg hFq, hmis0, if_neg hmis]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        rw [hRm]
        split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
          mul_nonneg hεpos.le (sub_nonneg.mpr (by linarith : (m:ℝ) ≤ (n:ℝ)))]
  · -- found phase
    have hFt : F t = 0 := hI3' rfl
    have hFt' : F t ≥ 0 := le_of_eq hFt.symm
    rw [hs_found, hrefB t, hpot, hpot, if_pos hFt', if_neg hFq]
    simp only [eq_self_iff_true, if_true]
    linarith

-- ==================== Stage 24 ====================

lemma Worsen5_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      ∀ u, (potential5 n).g z s
             < (potential5 n).g z
                 ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s))) →
        u ∈ Worsen5 n z s := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm5_step / potential5_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let a : ℝ := 1 / ((n:ℝ) + 1)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool) (fV : ℝ),
      potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * ((if b then max 0 (min (n:ℝ) ((n:ℝ) - k)) else (n:ℝ) + 1)
                 + (if b then (if mis q lam k = 0 then 0 else 1) else (if vMis q = 0 then 0 else 1))) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε5 : ε5 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hBpos hBpos)) (by linarith)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / ((n:ℝ) + 1); positivity
  have hεa : a * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) + 1) * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * ((n:ℝ) + 1)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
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
  -- rank facts (as in generation 1)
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
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg5State n) (f : ℝ),
      (algorithm5_step n (u, S, f)).2 = (algorithm5_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd, fV⟩ f
    cases fd
    · rw [hs_nf, hs_nf]
      split_ifs <;> rfl
    · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show (max 0 (min 1 x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases le_or_lt x 1 with h1 | h1 <;> rcases le_or_lt 0 x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2.le]
      rcases hy with rfl | rfl <;> nlinarith
    · rw [min_eq_left h1.le, max_eq_right zero_le_one]
      rcases hy with rfl | rfl <;> nlinarith
    · exfalso; linarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconstV : samp (fun _ => ENNReal.ofReal (1 - q0)) uh = all_ones_bitstring n := by
    apply bext
    intro i
    rw [hbits, getBit_all_ones]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal (1 - q0)).toReal) = true
    rw [htq1]
    simp only [decide_eq_true_eq]
    linarith
  have hvmis0 : vMis (all_ones_bitstring n) = 0 := by
    show ∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1) = 0
    simp [getBit_all_ones]
  have hvmiseq : ∀ x : Bitstring n, vMis x = 0 → x = all_ones_bitstring n := by
    intro x h
    have h2 : ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [getBit_all_ones]
    cases hb : getBit x i
    · simp [hb] at hi
    · rfl
  have hlevn : ∀ lam : Fin n → ℝ, level lam ((n:ℕ):ℝ) = all_ones_bitstring n := by
    intro lam
    apply bext
    intro i
    rw [hlevbit, getBit_all_ones]
    simp [hR1 lam i]
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP with the base-polytope ℓ1 bound: ‖g‖² ≤ 2B², drop ≥ 1/(2B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx fV : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ Φ lam - 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx fV hlam hlow hgac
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
    have hL2gen : ∀ Y : Bitstring n,
        (∑ i : Fin n, G i * (if getBit Y i then (1:ℝ) else 0))
          ≤ z.val Y - z.val (level lam ((0:ℕ):ℝ)) := by
      intro Y
      let yb : Fin n → ℝ := fun i => if getBit Y i then (1:ℝ) else 0
      show (∑ i : Fin n, G i * yb i) ≤ _
      have hsum : (∑ i : Fin n, G i * yb i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * yb i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then yb j else 0)
        rw [hsel lam yb i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0)
            ≤ z.val (andBitstring Y (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring Y (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam yb i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit Y i0 = true
        · have hyb : yb i0 = 1 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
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
        · have hyb : yb i0 = 0 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
      have htot := htel _ (fun k => z.val (andBitstring Y (level lam (k:ℝ)))) hy
      have hend_n : andBitstring Y (level lam ((n:ℕ):ℝ)) = Y := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring Y (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0] at htot
      linarith
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have h := hL2gen ystar
      have e : (∑ i : Fin n, G i * ybit i)
          = ∑ i : Fin n, G i * (if getBit ystar i then (1:ℝ) else 0) := rfl
      rw [e]
      rw [hY0] at h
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

    have hgG : ∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i = G i := fun i => by rw [hgac i, hGdef i]
    -- ℓ1 / base-polytope bound on ‖G‖²
    have hGb : ∀ i, -(rangeBound n : ℝ) ≤ G i ∧ G i ≤ (rangeBound n : ℝ) := by
      intro i
      rw [hGdef i]
      have h1 := hlow (rk lam i) (le_of_lt (hR1 lam i))
      have h2 := hlow (rk lam i + 1) (hR1 lam i)
      have h3 := submod_F_lb n z (level lam (rk lam i : ℝ))
      have h4 := submod_F_lb n z (level lam ((rk lam i + 1 : ℕ) : ℝ))
      constructor <;> linarith
    let Apos : Bitstring n := bitstring_ofFn (fun i => decide (0 < G i))
    have hApos : ∀ i, getBit Apos i = decide (0 < G i) := fun i => by
      show getBit (bitstring_ofFn (fun i => decide (0 < G i))) i = _
      rw [getBit_ofFn]
    have hA := hL2gen Apos
    have hsumG : (∑ i : Fin n, G i)
        = z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)) := by
      have e1 : (∑ i : Fin n, G i) = ∑ i : Fin n,
          (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))) (rk lam i) :=
        Finset.sum_congr rfl (fun i _ => hGdef i)
      rw [e1, hreidx lam (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))),
        Finset.sum_range_sub' (fun k : ℕ => F (level lam (k:ℝ)))]
      rw [hFval, hFval]
      ring
    have hpt : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) *
        (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) := by
      intro i
      rw [hApos i]
      have hb := hGb i
      by_cases hg : 0 < G i
      · rw [if_pos (by simp [hg])]
        nlinarith [hb.2, hg]
      · rw [if_neg (by simp [hg])]
        push_neg at hg
        nlinarith [hb.1, hg]
    have hzA : z.val Apos ≤ (rangeBound n : ℝ) := by
      have : -(rangeBound n : ℝ) ≤ F Apos := submod_F_lb n z Apos
      rw [hFval] at this
      linarith
    have hz0 : 1 ≤ z.val (level lam ((0:ℕ):ℝ)) := by
      have := hlow 0 (Nat.zero_le _)
      rw [hFval] at this
      linarith
    have hzn : 1 ≤ z.val (level lam ((n:ℕ):ℝ)) := by
      have := hlow (n:ℕ) le_rfl
      rw [hFval] at this
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      have h1 : ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      have h2 : ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i)
          = (rangeBound n : ℝ) * (2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
              - ∑ i : Fin n, G i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, hsumG] at h1
      have h3 : 2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
          - (z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)))
          ≤ 2 * (rangeBound n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hBpos.le
      nlinarith
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
          * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm5 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2.1 = false →
          ∃ m : ℕ, m + 1 ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ)))
            ∧ s.2.2.2.2.2.2.2.2 = F (all_ones_bitstring n)
            ∧ F (all_ones_bitstring n) ≤ -1)
      ∧ (s.2.2.2.2.2.2.2.1 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s0
      obtain ⟨ih0, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm5 n).step (rand, (q, b, lam, k, g, pf, t, fd, fV),
          F ((algorithm5 n).query (q, b, lam, k, g, pf, t, fd, fV)))
          = algorithm5_step n (rand, (q, b, lam, k, g, pf, t, fd, fV), F q) := rfl
      rw [e]
      cases fd
      · rw [hs_nf]
        by_cases hf : F q ≥ 0
        · rw [if_pos hf]
          refine ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ?_⟩
          show F q = 0
          exact le_antisymm (submod_F_ub n z q) hf
        · rw [if_neg hf]
          have hFq1 : F q ≤ -1 := hFnonopt q hf
          cases b
          · -- calibration
            simp only [Bool.false_eq_true, if_false]
            by_cases hv : vMis q = 0
            · rw [if_pos hv]
              have hqV : q = all_ones_bitstring n := hvmiseq q hv
              refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
              refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), ?_, ?_⟩
              · show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
              · show F q = F (all_ones_bitstring n)
                rw [hqV]
              · rw [← hqV]
                exact hFq1
            · rw [if_neg hv]
              exact ⟨fun i => ih0' i, fun h => (by cases h), fun h => (by cases h)⟩
          · -- walk
            rw [if_pos rfl]
            obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := ih2 rfl rfl
            have hk' : k = (m:ℝ) := hk
            have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
            have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
            have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
                g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
            have hfV' : fV = F (all_ones_bitstring n) := hfV
            clear hk hlow hpf hg hfV
            subst hk'
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m + 1 < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, hfV', hV1⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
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
                refine ⟨fun i => hclamp01 _, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                  fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), hfV', hV1⟩
                show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg', hfV', hV1⟩,
                fun h => (by cases h)⟩
      · rw [hs_found]
        exact ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT: no draw increases the potential
  ------------------------------------------------------------------
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s
  obtain ⟨hI0, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hpos' : 0 < potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hR0 : max 0 (min (n:ℝ) ((n:ℝ) - 0)) = (n:ℝ) := by
    rw [sub_zero, min_self, max_eq_right hn.le]
  have key : potential5_fun n z (algorithm5_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q))
      ≤ potential5_fun n z (q, b, lam, k, g, pf, t, fd, fV) := by
    cases fd
    · rw [hs_nf, if_neg hFq]
      cases b
      · -- calibration
        simp only [Bool.false_eq_true, if_false]
        by_cases hv : vMis q = 0
        · rw [if_pos hv, hpot, hpot, if_neg hFq, if_pos hv]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          rw [hR0]
          split_ifs <;> nlinarith only [hX lam, hεpos, hn]
        · rw [if_neg hv, hpot, hpot, if_neg hFq, if_neg hv]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          split_ifs <;> nlinarith only [hX lam, hεpos, hn]
      · -- walk
        rw [if_pos rfl]
        obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := hI2 rfl rfl
        have hk' : k = (m:ℝ) := hk
        have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
        have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
        have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
            g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
        have hfV' : fV = F (all_ones_bitstring n) := hfV
        clear hk hlow hpf hg hfV
        subst hk'
        have hFq1 : F q ≤ -1 := hFnonopt q hFq
        have hmR : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hm
        have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        have hRm : max 0 (min (n:ℝ) ((n:ℝ) - (m:ℝ))) = (n:ℝ) - (m:ℝ) := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        by_cases hmis : mis q lam (m:ℝ) = 0
        · rw [if_pos hmis]
          have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
          by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
          · rw [if_pos hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hRm1 : max 0 (min (n:ℝ) ((n:ℝ) - ((m:ℝ) + 1))) = (n:ℝ) - ((m:ℝ) + 1) := by
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hRm, hRm1]
            split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
              mul_nonneg hεpos.le (sub_nonneg.mpr hmR)]
          · have hmn : m = (n:ℕ) - 1 := by
              have h2 : ¬ m + 1 < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
              omega
            subst hmn
            rw [if_neg hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hn1N : ((((n:ℕ) - 1 : ℕ)):ℝ) = (n:ℝ) - 1 := by
              rw [Nat.cast_sub hnN]
              push_cast
              ring
            have hΦn : Φ lam ≤ n := by
              show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
              calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                    apply Finset.sum_le_sum
                    intro i _
                    have h01 := hI0' i
                    rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
                _ = n := by simp
            have hgfin : ∀ i, gfn lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV i
                = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
              intro i
              show (if rank lam i = ((((n:ℕ) - 1 : ℕ)):ℝ) then F q - fV
                else (if rank lam i + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) then pf - F q else g i)) = _
              rw [hrank_nat lam i]
              by_cases hr0 : rk lam i = (n:ℕ) - 1
              · rw [if_pos (show (rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr0)]
                have e2 : rk lam i + 1 = (n:ℕ) := by omega
                rw [hfV', e2, hlevn lam, hqt, hr0]
              · rw [if_neg (show ¬ ((rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr0)]
                by_cases hr : rk lam i + 1 = (n:ℕ) - 1
                · rw [if_pos (show (rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr)]
                  rw [hpf' (by omega)]
                  have e1 : (n:ℕ) - 1 - 1 = rk lam i := by omega
                  rw [e1, hqt, hr]
                · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr)]
                  exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
            have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
              intro j hj
              rcases Nat.lt_or_ge j ((n:ℕ) - 1) with h | h
              · exact hlow' j h
              · rcases Nat.eq_or_lt_of_le hj with h2 | h2
                · rw [h2, hlevn lam]
                  exact hV1
                · have hjn : j = (n:ℕ) - 1 := by omega
                  rw [hjn, ← hqt]
                  exact hFq1
            have hL := hlov lam g pf (F q) fV hI0' hlowall hgfin
            have hRn1 : max 0 (min (n:ℝ) ((n:ℝ) - ((((n:ℕ) - 1 : ℕ)):ℝ))) = 1 := by
              rw [hn1N, show (n:ℝ) - ((n:ℝ) - 1) = 1 by ring]
              rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
            rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
            have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)))
                ≤ Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV) := by
              rw [max_eq_right (hΦpos _)]
              exact min_le_right _ _
            have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
            have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
            split_ifs <;> nlinarith only [hΦpos lam, hεpos, hapos, hεa, hA1, hA2,
              hX (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)]
        · rw [if_neg hmis, hpot, hpot, if_neg hFq, if_neg hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          rw [hRm]
          split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
            mul_nonneg hεpos.le (sub_nonneg.mpr (by linarith : (m:ℝ) ≤ (n:ℝ)))]
    · rw [hs_found, hpot, hpot, if_neg hFq]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> linarith only [hεpos]
  exact absurd hlt (not_lt.mpr key)

lemma BigWorsen5_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      ∀ u, (potential5 n).g z s + ε5 n
             < (potential5 n).g z
                 ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s))) →
        u ∈ BigWorsen5 n z s := by
  intro s hreach hpos u hlt
  have h := Worsen5_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps5_pos n n_gt_two)) hlt)
  exact absurd h (by simp [Worsen5])

lemma Jump5_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      ∀ u ∈ Jump5 n z s,
        (potential5 n).g z
            ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s))) = 0 := by
  have hFval : ∀ x, (problemClass n).F z x = -(z.val x) := fun x => rfl
  have hex : ∃ x, (problemClass n).F z x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : (problemClass n).F z (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x : Bitstring n => (problemClass n).F z x = 0)) = 0 := Classical.epsilon_spec hex
  intro s hreach u hu
  have hq : (algorithm5 n).query
      ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s)))
      = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0) := hu
  have hle : (potential5 n).g z
      ((algorithm5 n).step (u, s, (problemClass n).F z ((algorithm5 n).query s))) ≤ 0 := by
    apply (potential5_fun_opt n z _).mpr
    intro y
    rw [hq, hystar]
    exact submod_F_ub n z y
  exact le_antisymm hle (potential5_nonneg n z _)

-- ==================== Stage 25 ====================

lemma Good5_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      pGood5 n ≤ (μ {ω | rand (t+1) ω ∈ Good5 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let a : ℝ := 1 / ((n:ℝ) + 1)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg5State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm5_query n (algorithm5_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := S
    cases fd
    · by_cases h1 : f ≥ 0
      · exact ⟨refB q, hPref q, fun u => by rw [hs_nf, if_pos h1]; rfl⟩
      · cases b
        · by_cases h2 : vMis q = 0
          · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_pos h2]; rfl⟩
          · exact ⟨fun _ => ENNReal.ofReal (1 - q0), fun i => Or.inr rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_neg h2]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k + 1 < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k,
              fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_neg h2]; rfl⟩
    · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _ _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm5_query n s))
  have hset : {ω | rand (t+1) ω ∈ Good5 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = rand_bits_of_rand2_vec n P uh} := by
    ext ω
    show algorithm5_query n (algorithm5_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm5_query n s)))
      = algorithm5_query n (algorithm5_step n (uh, s, (problemClass n).F z (algorithm5_query n s)))
      ↔ _
    rw [hq, hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) _]
  have hfac : ∀ i : Fin n, (if getBit (rand_bits_of_rand2_vec n P uh) i then (P i).toReal
      else 1 - (P i).toReal) = 1 - q0 := by
    intro i
    have hb := hbits P i
    have hb' : getBit (rand_bits_of_rand2_vec n P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := hb
    rw [hb']
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]
      have : ¬ (1/2:ℝ) ≤ q0 := by linarith
      rw [if_neg (by simp only [decide_eq_true_eq]; exact this)]
    · rw [htq1]
      have : (1/2:ℝ) ≤ 1 - q0 := by linarith
      rw [if_pos (by simp only [decide_eq_true_eq]; exact this)]
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold pGood5
  have hbern : 1 + ((n:ℕ):ℝ) * (-q0) ≤ (1 + -q0) ^ (n:ℕ) :=
    one_add_mul_le_pow (by linarith) _
  have hnq : ((n:ℕ):ℝ) * q0 ≤ 1 / 64 := by
    have hn3N : (3:ℕ) ≤ (n:ℕ) := by
      have : (2:ℕ) < (n:ℕ) := n_gt_two
      omega
    have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3N
    have hsq : (16:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    have hpoly : (0:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) - 64 * (n:ℝ) := by nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    have h := mul_nonneg hq0pos.le hpoly
    have hc : ((n:ℕ):ℝ) = (n:ℝ) := rfl
    rw [hc]
    nlinarith [hq0mul]
  have e : (1:ℝ) - q0 = 1 + -q0 := by ring
  rw [e]
  nlinarith [hbern, hnq]

lemma Worsen5_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen5 n z s}).toReal ≤ pGood5 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen5 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact div_nonneg (le_of_lt (pGood5_pos n n_gt_two)) zero_le_two

lemma BigWorsen5_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      0 < (potential5 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen5 n z s}).toReal ≤ ε5 n * (pGood5 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen5 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact mul_nonneg (le_of_lt (eps5_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood5_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================

lemma Jump5_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm5 n) s →
      pj5 n ≤ (μ {ω | rand (t+1) ω ∈ Jump5 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  let a : ℝ := 1 / ((n:ℝ) + 1)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm5_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) := by
      have hn1x : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
      have hsq : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
      nlinarith [mul_le_mul hsq hsq (by norm_num) (by positivity)]
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg5State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm5_query n (algorithm5_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := S
    cases fd
    · by_cases h1 : f ≥ 0
      · exact ⟨refB q, hPref q, fun u => by rw [hs_nf, if_pos h1]; rfl⟩
      · cases b
        · by_cases h2 : vMis q = 0
          · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_pos h2]; rfl⟩
          · exact ⟨fun _ => ENNReal.ofReal (1 - q0), fun i => Or.inr rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_neg h2]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k + 1 < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k,
              fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_neg h2]; rfl⟩
    · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm5_query n s))
  have hset : {ω | rand (t+1) ω ∈ Jump5 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = ystar} := by
    ext ω
    show algorithm5_query n (algorithm5_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm5_query n s))) = ystar ↔ _
    rw [hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) ystar]
  unfold pj5
  rw [show (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)
      = ∏ i : Fin n, (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) by simp]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    have hq0' : q0 = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1)) := rfl
    rw [← hq0']
    rcases hP i with h | h <;> rw [h] <;> split_ifs
    · rw [htq0]
    · rw [htq0]; linarith
    · rw [htq1]; linarith
    · rw [htq1]; linarith

-- ==================== Stage 27 ====================

theorem algorithm5_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm5 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε5 n) * (pGood5 n)) := by
  apply runtime_bbalg_of_combinatorial_natural
      fm prob_meas rand
      h_rand.1
      h_rand.2.1
      (problemClass n) z (algorithm5 n) (potential5 n)
      (ε5 n) (pGood5 n)
      (eps5_pos n n_gt_two) (pGood5_pos n n_gt_two)
      (Good5 n z) (Worsen5 n z) (BigWorsen5 n z) (Jump5 n z)
      (ms_Good5 n z) (ms_Worsen5 n z) (ms_BigWorsen5 n z) (ms_Jump5 n z)
  apply Good5_improves n n_gt_two
  apply Worsen5_worsens n n_gt_two
  apply BigWorsen5_bigworsens n n_gt_two
  apply Jump5_jumps n n_gt_two
  apply pj5_pos n n_gt_two
  apply pj5_lt_one n n_gt_two
  apply Good5_mass n n_gt_two z rand h_rand
  apply Worsen5_mass n n_gt_two z rand h_rand
  apply BigWorsen5_mass n n_gt_two z rand h_rand
  apply Jump5_mass n n_gt_two z rand h_rand