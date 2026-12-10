-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- @design_rationale_start
-- ```lean4
-- /- design_rationale — LEVEL-SET WALK WITH A CALIBRATED TOP LEVEL SET ("LSW-C")
-- 
-- PRE-FORM (redesign of algorithm2)
--   2's step rule, in one sentence:
--      walk the n+1 level sets S_0 = ∅ ⊂ … ⊂ S_n = V of a fractional point lam, drawing each with a
--      per-bit sampler (rate 1−q on the set, q off it, q = 1/(n+1)²) and accepting a draw only when it
--      equals the level set. Record consecutive fitness differences as the greedy
--      (Lovász-subgradient) vector g, and at the walk's end move lam ← clamp(lam − g/‖g‖²).
--   WHERE 2 LOSES ε·p (from 2's own "what could make it FAIL" list):
--      (a) ROUND OVERHEAD at every mid-round state. ε2 = a·δ/(n+2) is spread over the n+1 accepted
--          measurements of a round, and one of them, S_n = V, is THE SAME set in every round (every
--          coordinate has rank < n). Its value f(V) never changes, so re-measuring it buys nothing.
--      (b) THE GRADIENT-NORM BOUND at the round-end state. 2's certificate uses ‖g‖² ≤ n·B², so
--          δ = 1/(nB²). For submodular f whose level sets all have values in [1,B], the greedy
--          vector is a vertex of the base polytope of f − f(∅). With P the positive coordinates,
--          g(P) ≤ f(P) − f(∅) and g(V) = f(V) − f(∅), so ‖g‖₁ = 2g(P) − g(V) ≤ 2f(P) − f(∅) − f(V)
--          ≤ 2(B−1). Hence ‖g‖² ≤ ‖g‖∞·‖g‖₁ ≤ 2B². The normalised step already realises the drop
--          1/‖g‖² ≥ 1/(2B²); 2's certificate did not use it.
--   THE CHANGE:
--      (STATE LAYOUT) one new component fV : ℝ, the cached fitness of V. The flag isInitialised now
--        means "calibrated".
--      (QUERY SCHEDULE) a calibration phase: the initial query is V with each bit flipped with
--        probability q (rate 1−q on every bit), repeated until V itself is drawn. Its fitness is
--        cached as fV, and the first round then starts at S_0 = ∅. Every round walks only
--        S_0, …, S_{n−1}: n accepted measurements instead of n+1.
--      (UPDATE RULE) when S_{n−1} is accepted the walk ends. The coordinate of rank n−1 gets
--        g = F(S_{n−1}) − fV from the cache, and lam ← clamp(lam − g/‖g‖²) fires immediately.
--        The clamp is written max 0 (min 1 r).
--      (ANALYSIS) the certificate uses the base-polytope bound ‖g‖² ≤ 2B².
--   WHAT IS KEPT / REDESIGNED:
--      KEPT: the per-bit reference sampler, the mismatch-count acceptance guard, the found-lock,
--        the normalised step, the restart at S_0 = ∅ with the constant rate q (no rank of the
--        updated lam' inside the step), and 2's first 8 components. Inherited: O1 (every rate is
--        ofReal q or ofReal (1−q); seed x via rand_inverse_vec), O2, O3, O4.
--      REDESIGNED: state (+fV), query schedule (calibration phase; V never re-measured), and the
--        round-end rule (at S_{n−1}, with the cached last coordinate).
--      ALTERNATIVES SKETCHED AND REJECTED:
--        (i) caching f(∅): the restart would have to draw S_1 of the NEW lam', which needs the rank
--            of lam' inside the step (the n³-sized term of generation 2).
--        (ii) a separate calibration flag plus two round-end branches (calibrated / not): with
--            stored ranks, this form of the design never got through measurable_tuple within the
--            heartbeat budget.
--        (iii) a Polyak step: the same worst case (L = 1).
--   EXPECTED EFFECT on ε·p: ε3 = a·δ3/(n+1) with a = 1/(3n) and δ3 = 1/(2B²), i.e.
--      ε3 = 1/(6·n·B²·(n+1)), versus ε2 = 1/(3·n²·B²·(n+2)). The ratio is n(n+2)/(2(n+1)), about
--      n/2 (15/8 at n = 3). pGood3 = 3/4 and pj3 = qⁿ as before.
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple + meaning of each component:
--      (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV)
--        x'    : the query just issued (nextQuery)
--        isInitialised : [LEARNED] false during calibration (drawing V); true once fV is cached
--        lam   : [LEARNED] fractional point in [0,1]ⁿ; its level sets are the reference points
--        k     : [LEARNED] index of the level set currently being measured (0..n−1)
--        gacc  : [LEARNED] fitness differences along the current chain (the round's subgradient)
--        prevF : fitness of the previous accepted level set (F = −f)
--        tgt   : [LEARNED] the found optimum (all_zeros until found)
--        found : [LEARNED] true once a query returned F ≥ 0
--        fV    : [LEARNED] cached fitness F(V) of the full set (valid once isInitialised)
-- 
--   query / init / step expressions (Lean, term mode):
--      -- state_layout: (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV)
--      --   isInitialised = false : calibration phase (drawing the full set V to cache f(V))
--      abbrev Alg3State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)
-- 
--      noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1
-- 
--      noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- calibration: the first query is the full set V, each bit flipped w.p. q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)
-- 
--      noncomputable def algorithm3_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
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
--      Sign check: F = −f. prevF − fx' = f(S_k) − f(S_{k−1}) and fx' − fV = f(V) − f(S_{n−1}) are greedy
--      coordinates, and lam − g/‖g‖² is a descent step on the Lovász extension.
-- 
--   P1 non-injective query — witnessing pair: (all_zeros_bitstring n, false, fun _ => 1/2, 0,
--      fun _ => 0, 0, all_zeros_bitstring n, false, 0) and the same state with isInitialised = true
--      (distinct by the Bool flag, C4; same query).
--   P2 not-random-search: every rate entry is ofReal q or ofReal (1−q), and q ≤ 1/4 ≠ 1/2. From the
--      init state with f < 0 and a non-V query, the next draw has constant rate 1−q, i.e.
--      rand_bits_of_rand2 n (ofReal (1−q)) (rand_bits_of_rand2_vec_const), which differs from the
--      1/2 draw on some seed (rand_bits_of_rand2_neq).
--   P3 completeness1 (O1): in every branch nextQuery = rand_bits_of_rand2_vec n ps rand with ps
--      independent of rand and every entry < 1. Seed x: rand_inverse_vec n ps hps x.
--   P4 non-absorbing: the seeds rand_of_bitstring n all_zeros / all_ones give next queries
--      all_zeros / all_ones.
--   P5 adaptive: fx' ≥ 0 (found-lock), the accept test, the calibration test vMis x' = 0, and fx'
--      entering gacc', gfin (via fx' − fV), fV and lam'.
--   P6 search-not-decoding: lam is the iterate of a projected normalised subgradient descent on
--      the run's own query differences, and every query is a noisy level set of it (a SAMPLE). gacc
--      holds one subgradient. fV is ONE observed fitness value, of a point the run queried, used as
--      a comparison baseline. tgt/found is a best-so-far lock. Nothing solves for an optimum.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the squared distance of lam from a minimiser indicator
--         (normalised by n), plus ε·(measurements still owed: n+1 during calibration, n−k in a
--         round) + ε·[the current query is not the set it should be]. It is 0 exactly when the query
--         is optimal.
--      which STATE COMPONENT it reads: lam, k, isInitialised, found and the query.
--      update statement: as 2, except that rounds end at S_{n−1} with the cached last coordinate,
--         and the first round is preceded by calibration.
--      drift story: at a non-optimal round end every level set has f ≥ 1 (V through the cache), so
--         ⟨g, lam − χ⟩ ≥ 1, and the step cuts the distance by 1/‖g‖² ≥ 1/(2B²), by the base-polytope
--         bound. The owed-measurement term rises by n−1 and the staleness term by at most 1, so
--         ε3 = a/(2B²(n+1)) pays for it. So ε·p ≈ 1/(8nB²(n+1)) versus 2's 1/(4n²B²(n+2)).
--      what could make it FAIL (READ THIS, SUCCESSOR):
--         (1) The B² dependence is still there. The worst state is a round end with L_f(lam) = 1 and
--             ‖g‖² ≈ 2(B−1)². Pseudo-polynomial.
--         (2) The round overhead is n measurements per lam update. The progress term costs a factor
--             n+1 in ε. Early-stopping rounds are unexploited.
--         (3) S_0 = ∅ is still re-measured every round (see alternative (i)).
--         (4) The certificate depends on the base-polytope ℓ1 lemma.
-- -/
-- ```
-- @design_rationale_end

-- @from_generation_3: Alg3State,algorithm3_query,algorithm3_init,algorithm3_step
abbrev Alg3State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)

noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1

noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- calibration: the first query is the full set V, each bit flipped w.p. q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)

noncomputable def algorithm3_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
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

-- @from_generation_3: ε3,pGood3,pj3
noncomputable def ε3  (n : PNat) : ℝ :=
  1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))

noncomputable def pGood3  (n : PNat) : ℝ := 3 / 4

noncomputable def pj3 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)