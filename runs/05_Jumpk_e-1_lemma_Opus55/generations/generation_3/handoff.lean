-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- @design_rationale_start
-- ```lean4
-- /- design_rationale
-- 
-- ALTERNATIVES CONSIDERED:
--   (A) Fixed burst rate 2/(n+2) at every step (drop the success/burst switch and the half-level
--       potential). Certifies exactly a factor 2 over algorithm2, but it is a RETUNING (a (1+1) EA with rate
--       2/n) that removes structure rather than adding it — rejected on the novelty requirement; recorded
--       honestly below as the benchmark this design is measured against.
--   (B) Longer stagnation schedules of burst rates behind MORE sub-levels of the potential. Rejected by
--       computation: only the last sub-level's rate enters the worst case, and each extra sub-level divides
--       ε; for k = 2 no schedule beats algorithm2 (h^2 e^(−h) is maximal at h = 2).
--   (C) CHOSEN. RATE CYCLING WITH A LEARNED PHASE BIT, FULL-LEVEL POTENTIAL. A Bool phase component is
--       added to the state; after a strict improvement the phase is reset (next rate 2/(n+2)); after every
--       non-improving step the phase is TOGGLED, so a stagnating run alternates rates 3/(n+2), 2/(n+2),
--       3/(n+2), … . Every reachable state now draws at a rate in {2/(n+2), 3/(n+2)}, both good for the k-jump,
--       so NO state needs a potential discount: the half-level split of algorithm2 is removed and ε returns
--       to a whole level.
-- 
--   2's step rule, in one sentence: query = best' XOR mask, best' strictly elitist, mask rate 1/(n+2) right
--      after a strict improvement and 2/(n+2) (burst) after a non-improving step.
--   WHERE 2 LOSES ε·p: two places, both at the stagnated LOCAL OPTIMUM. (i) ε2 = 1/(2(n+k+1)) is HALF a
--      fitness level, because the potential needs a discounted sub-level to certify failures from
--      post-success states (which draw at the low rate 1/(n+2)); (ii) the burst rate is fixed at 2/(n+2),
--      so the k-jump costs (2/(n+2))^k e^(−2) regardless of k.
--   THE CHANGE that raises ε·p at exactly that state: never draw at the low rate 1/(n+2) — every state
--      draws at 2/(n+2) or 3/(n+2) — so every non-optimal state can pay for its own improvement and the
--      potential needs no sub-level: ε doubles. The second rate 3/(n+2) is reached by toggling on each
--      failure; it costs a little at k = 2 (3^2 e^(−3) < 2^2 e^(−2)) and gains for k ≥ 3.
--   WHAT YOU KEEP FROM 2, AND WHAT YOU REDESIGN:
--      kept: XOR composition with the strictly elitist best (O1 via seed best'⊕x, O2 via 0 / 1 masks —
--        inherited), per-bit sampler with a constant-across-bits rate < 1 (for n > 2), selection rule.
--      redesigned: state gains a [LEARNED] phase bit; the rate is a function of (comparison, phase) with
--        values {2/(n+2), 3/(n+2)}; the potential drops the burst sub-level (full-level ε).
--   EXPECTED EFFECT on ε·p: constant factor 2·min(1, (3/2)^k e^(2−3n/(n−1))) over algorithm2: ≥ ≈1.65 as
--      n → ∞ (worst at k = 2), ≥ 1.4 for n > 31; order n^(−(k+1)) unchanged.
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg3State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ × Bool)
--      -- (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar [LEARNED], phase [LEARNED])
--      phase [LEARNED]: toggled on every non-improving step, reset to false on strict improvement; the next
--        draw uses rate 3/(n+2) iff the NEW phase is true.
--   query expression:
--      noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1
--   init expression:
--      noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
--        (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, false)
--   step expression for nextQuery (and the selection/update rule):
--      noncomputable def algorithm3_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, x, fx, ph) := state
--        let best : Bitstring n :=
--          if isInitialised then (if fx' > fx then x' else x) else x'
--        let bestFit : ℝ :=
--          if isInitialised then (if fx' > fx then fx' else fx) else fx'
--        let ph' : Bool :=
--          if isInitialised then (if fx' > fx then false else (if ph then false else true)) else false
--        let c : ℝ :=
--          if isInitialised then
--            (if fx' > fx then 2 / ((n:ℝ) + 2) else (if ph then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2)))
--          else 2 / ((n:ℝ) + 2)
--        let mask := rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) rand
--        (xorBitstring best mask, true, best, bestFit, ph')
--      (Positive guards only; c = 3/(n+2) exactly when ph' = true. c ≤ 3/(n+2) < 1 for n > 2.)
--   P1 non-injective query: (all_zeros, true, all_ones, 0, false) vs (all_zeros, false, all_ones, 0, false).
--   P2 not-random-search: from the init state seeded by rand_of_bitstring n all_ones (best' = all_ones), the
--      seed rand_of_bitstring n all_zeros gives nextQuery = all_ones ≠ all_zeros = the 1/2-sampler's output.
--   P3 completeness1: nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n (fun _ => ofReal c) rand);
--      seed S := xorBitstring best' x; rand_inverse_vec (c < 1 for n > 2) then xor_bitstring_xxy gives x.
--   P4 non-absorbing: masks all_zeros / all_ones give best' and best' ⊕ all_ones, distinct.
--   P5 adaptive: fx' > fx decides best/bestFit, the phase reset, and the next rate.
--   P6 search-not-decoding: best = best query so far (trajectory statistic, centre of the sample); bestFit =
--      its fitness (comparison only); phase = parity of the current failure streak (a run statistic that
--      selects the mutation rate). nextQuery is always a SAMPLE best' XOR mask; no reconstruction of z.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the fitness shortfall of the held point (max of query and best
--         fitness, true F) from the optimum, normalised by n+k+1; 0 exactly when the query is the optimum
--         (algorithm1's potential — no sub-level needed).
--      which STATE COMPONENT the potential should read: bestSoFar [LEARNED] (through F), with the query.
--      update statement: best ← query when fx' > bestFit; phase reset on improvement, toggled otherwise;
--         rate of the next draw 3/(n+2) iff the new phase is true, else 2/(n+2).
--      drift story: strict elitism + the invariant bestFit = F best make the held value non-decreasing;
--         from any non-optimal reachable state an improving target at Hamming distance w ≤ k (w = 1 on the
--         slope, the optimum otherwise) is hit with probability ≥ c^w (1−c)^(n−w) with c ∈ {2,3}/(n+2), i.e.
--         ≥ min((2/(n+2))^k e^(−2), (3/(n+2))^k e^(−3n/(n−1))), and lowers the potential by a whole level
--         1/(n+k+1).
--      what could make it FAIL (for the successor, honestly):
--         (1) For k = 2 the worst state is now the stagnated local optimum in the 3/(n+2) PHASE:
--             3^2 e^(−3) < 2^2 e^(−2), so the second rate costs ≈17% at k = 2; the certified gain over
--             algorithm2 is 2·min(1, (3/2)^k e^(2−3n/(n−1))) ≈ 1.65 asymptotically, not 2.
--         (2) A plain fixed rate 2/(n+2) would certify exactly 2 in this framework; this design trades part
--             of that for a rate that adapts upwards on stagnation (useful for k ≥ 3, invisible at k = 2).
--         (3) The kept-bit estimate at rate 3/(n+2) is e^(−3n/(n−1)), so the speed-up certificate needs a
--             threshold n0 (≈ 31 with δ = 2/5); the order n^(k+1) and the single-ε loss of a factor n remain.
-- -/
-- ```
-- @design_rationale_end

-- @from_generation_3: Alg3State,algorithm3_query,algorithm3_init,algorithm3_step
abbrev Alg3State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × Bool)

noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1

noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, false)

noncomputable def algorithm3_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, ph) := state
  let best : Bitstring n :=
    if isInitialised then (if fx' > fx then x' else x) else x'
  let bestFit : ℝ :=
    if isInitialised then (if fx' > fx then fx' else fx) else fx'
  let ph' : Bool :=
    if isInitialised then (if fx' > fx then false else (if ph then false else true)) else false
  let c : ℝ :=
    if isInitialised then
      (if fx' > fx then 2 / ((n:ℝ) + 2) else (if ph then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2)))
    else 2 / ((n:ℝ) + 2)
  let mask := rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) rand
  (xorBitstring best mask, true, best, bestFit, ph')

-- @from_generation_3: ε3,pGood3,pj3
noncomputable def ε3  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood3  (n : PNat) : ℝ :=
  min ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
      ((3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))))

noncomputable def pj3 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)