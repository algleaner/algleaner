-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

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

-- @from_generation_5: Alg5State,algorithm5_query,algorithm5_init,algorithm5_step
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

-- @from_generation_5: ε5,pGood5,pj5
noncomputable def ε5  (n : PNat) : ℝ :=
  1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))

noncomputable def pGood5  (n : PNat) : ℝ := 63 / 64

noncomputable def pj5 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)