-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- @design_rationale_start
-- ```lean4
-- /- design_rationale — LSW-C WITH A QUIET PER-BIT SAMPLER ("LSW-Q")
-- 
-- PRE-FORM (redesign of algorithm3)
--   3's step rule, in one sentence:
--      after a calibration phase that caches F(V), walk the level sets S_0 = ∅ ⊂ … ⊂ S_{n−1} of lam,
--      drawing each with a per-bit sampler (rate 1−q on the set, q off it, q = 1/(n+1)²) and
--      accepting a draw only when it equals the level set; at S_{n−1} fill the last greedy
--      coordinate from the cache and move lam ← clamp(lam − g/‖g‖²).
--   WHERE 3 LOSES ε·p (worst reachable states, with 3's certified constants
--   ε3 = 1/(6nB²(n+1)) and pGood3 = 3/4):
--      (a) THE ACCEPTANCE PROBABILITY at every mid-round state. A measurement counts only when all n
--          bits land on their reference value, with probability (1−q)ⁿ. With q = 1/(n+1)² this is
--          ≥ 1 − n/(n+1)², certified only as 3/4. A quarter of all steps at the worst state is
--          spent on retries. Full support needs only q > 0, and the jump mass (qⁿ) does not enter
--          the bound 4/(εp).
--      (b) THE DISTANCE WEIGHT at the round-end state. 3's potential weights the squared distance by
--          a = 1/(3n), and ε3 = a·δ/(n+1) is directly proportional to a. The weight only has to keep
--          g ≤ 1. With D ≤ n and the progress terms of size ε(n+3) ≤ 1/(n+1), the weight
--          a = 1/(n+1) is admissible: a·n + ε(n+3) ≤ n/(n+1) + 1/(n+1) = 1. So 3 wastes a factor
--          3n/(n+1) of the drop it certifies at the worst state.
--   THE CHANGE:
--      (QUERY DISTRIBUTION) the per-bit noise rate becomes q = 1/(n+1)³. The acceptance probability
--        is (1−q)ⁿ ≥ 1 − n/(n+1)³ ≥ 15/16 for n ≥ 3, so pGood4 = 15/16. Every rate entry is still
--        ofReal q or ofReal (1−q), so O1–O3 are inherited unchanged.
--      (DRIFT CERTIFICATE) the potential weight a = 1/(n+1) and ε4 = a/(2B²(n+1)) = 1/(2B²(n+1)²).
--      This generation is a RETUNING. The step function's structure (state layout, branches,
--      calibration, update rule) is 3's. I considered two structural changes and rejected both:
--        (i) caching f(∅) as well: the restart would have to draw S_1 of the NEW lam', i.e. form the
--            rank of lam' inside the step. Generations 2 and 3 showed that this kind of term
--            defeats the measurability tactic, and the gain would be only (n+1)/n.
--        (ii) a Polyak step η = L/‖g‖² (L computed from the walk): the worst case L = 1 is unchanged,
--            and it adds a sum to the step.
--   EXPECTED EFFECT on ε·p: ε4·pGood4 = 15/(32·B²·(n+1)²) versus ε3·pGood3 = 1/(8·n·B²·(n+1)). The
--      ratio is 15n/(4(n+1)) ≥ 45/16 for n ≥ 3. The order O(n^{2+2c}) is unchanged.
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
--      abbrev Alg4State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)
-- 
--      noncomputable def algorithm4_query (n : PNat) (state : Alg4State n) : Bitstring n := state.1
-- 
--      noncomputable def algorithm4_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg4State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- calibration: the first query is the full set V, each bit flipped w.p. q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)
-- 
--      noncomputable def algorithm4_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg4State n × ℝ) : Alg4State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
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
--   P2 not-random-search: every rate is ofReal q or ofReal (1−q), with q ≤ 1/64 ≠ 1/2. From the init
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
--         weighted drop is 1/(2B²(n+1)) = ε4(n+1). That pays for the owed-measurement term rising
--         by n−1 and the stale-query term rising by ≤ 1. Mid-round, every accepted measurement pays
--         ε4. It is accepted with probability ≥ 15/16.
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

-- @from_generation_4: Alg4State,algorithm4_query,algorithm4_init,algorithm4_step
abbrev Alg4State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)

noncomputable def algorithm4_query (n : PNat) (state : Alg4State n) : Bitstring n := state.1

noncomputable def algorithm4_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg4State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- calibration: the first query is the full set V, each bit flipped w.p. q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)

noncomputable def algorithm4_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg4State n × ℝ) : Alg4State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))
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

-- @from_generation_4: ε4,pGood4,pj4
noncomputable def ε4  (n : PNat) : ℝ :=
  1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) * ((n:ℝ) + 1))

noncomputable def pGood4  (n : PNat) : ℝ := 15 / 16

noncomputable def pj4 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)