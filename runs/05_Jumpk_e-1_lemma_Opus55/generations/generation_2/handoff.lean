-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- @design_rationale_start
-- ```lean4
-- /- design_rationale
-- 
-- ALTERNATIVES CONSIDERED (structurally different from each other and from algorithm1):
--   (A) Per-bit learned bias vector (PBIL/UMDA-like) centred on the best-so-far. Rejected again: the
--       worst reachable bias vector can point away from the best point, so the worst-case mass is the
--       clamp floor to the power n, and the Stage-10 bookkeeping is heavy.
--   (B) Random (heavy-tailed) mutation strength drawn from an extra coordinate of the seed. Rejected: the
--       API's inversion rand_of_bitstring only controls coordinates < n, so completeness1 would need an
--       unknown value of rand_of_bitstring at coordinate n, and the draw lemmas cover only the bit sampler.
--   (C) CHOSEN. SUCCESS-TRIGGERED BURST MUTATION with NO stored rate: the per-bit rate of the next mask
--       is a function of the LATEST comparison only — 1/(n+2) right after a strict improvement,
--       2/(n+2) (a "burst") after any non-improving step. The rate state component of algorithm1 is
--       removed; instead the POTENTIAL reads the burst condition (a half-unit discount on stagnated
--       states), which turns a failure at low rate into a certified potential drop. This changes the
--       state layout (5-tuple → 4-tuple), the update rule (immediate two-level switch instead of gradual
--       multiplicative growth with a reset), and — decisively — WHICH states must pay for the jump.
-- 
--   1's step rule, in one sentence: query = best' XOR mask, with best' the strictly-elitist best-so-far and
--      per-bit mask rate clamp(rate') ∈ [1/(n+2), 2/(n+4)], where rate' is reset to 1/(n+2) on strict
--      improvement and multiplied by (1+1/n) otherwise.
--   WHERE 1 LOSES ε·p: at the LOCAL OPTIMUM (onemax(best'⊕z) = n−k, or best'⊕z = 0 when n < k) in the
--      state reached right after an improvement, where the rate has just been RESET to the floor
--      1/(n+2). There the only improving point is the optimum, k specific flips away, so the certified
--      pGood1 is (1/(n+2))^k·e^(−2). The stagnation adaptation never helps the certificate because the
--      framework takes the minimum over reachable states and the reset state is reachable at the local
--      optimum.
--   THE CHANGE that raises ε·p at exactly that state: make the reset state NOT have to pay for the jump.
--      After an improvement the next draw uses the low rate, and EVERY draw from that state lowers the
--      potential (either a further improvement, or a failure that moves the state into the discounted
--      burst sub-level). Only burst states must produce a genuine improvement, and they draw at
--      2/(n+2), so the worst-case improvement mass becomes (2/(n+2))^k·e^(−2) — a factor 2^k — at the
--      cost of halving ε (two sub-levels per fitness level): net factor 2^(k−1) ≥ 2.
--   WHAT YOU KEEP FROM 1, AND WHAT YOU REDESIGN:
--      kept: query = state.1; the XOR composition with the best-so-far (O1 via seed best'⊕x, inherited);
--        strict elitist selection on (best, bestFit) with the positive guard; per-bit sampler with a
--        constant-across-bits rate < 1 (O2 via all-zeros / all-ones masks, inherited); init.
--      redesigned: the rate component is REMOVED from the state; the rate is recomputed each step from
--        the comparison fx' > fx (two levels 1/(n+2), 2/(n+2)); the potential reads the burst condition.
--        O3 re-argued (rate ≠ 1/2); O4 unchanged in kind (best and the comparison drive the draw).
--   EXPECTED EFFECT on ε·p: exactly a constant factor 2^(k−1) (≥ 2) over algorithm1 at the worst state,
--      for EVERY n (no crossover): order n^(−(k+1)) stays, the constant improves.
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg2State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
--      -- (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar [LEARNED])
--      nextQuery        : the point queried now (its fitness arrives at the next step as fx').
--      isInitialised    : false only in the init state.
--      bestSoFar        [LEARNED] : strict-elitist best query seen so far; XOR reference point of the draw.
--      bestFitnessSoFar [LEARNED] : its fitness; compared with fx' to decide selection AND the rate of
--                                   the next draw (burst after a non-improving step).
--   query expression:
--      noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1
--   init expression:
--      noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
--        (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
--   step expression for nextQuery (and the selection/update rule):
--      noncomputable def algorithm2_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, x, fx) := state
--        let best : Bitstring n :=
--          if isInitialised then (if fx' > fx then x' else x) else x'
--        let bestFit : ℝ :=
--          if isInitialised then (if fx' > fx then fx' else fx) else fx'
--        let c : ℝ :=
--          if isInitialised then (if fx' > fx then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2))
--          else 1 / ((n:ℝ) + 2)
--        let mask := rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) rand
--        (xorBitstring best mask, true, best, bestFit)
--      (Positive guards, atomic `fx' > fx`, scalar ifs only. c ∈ {1/(n+2), 2/(n+2)} ⊂ (0,1) for every
--       n ≥ 1, so `bias < 1` holds at the point of use for EVERY state — Stage 2 CASE A.)
--   P1 non-injective query: (all_zeros_bitstring n, true, all_ones_bitstring n, 0) and
--      (all_zeros_bitstring n, false, all_ones_bitstring n, 0): distinct flags, same query all_zeros.
--   P2 not-random-search: nextQuery = xorBitstring best' (mask with rate c ≠ 1/2): from the init state
--      seeded by rand_of_bitstring n all_ones (query all_ones, isInit = false ⇒ best' = all_ones), the
--      seed rand_of_bitstring n all_zeros gives nextQuery = all_ones, while the 1/2-sampler on the same
--      seed gives all_zeros.
--   P3 completeness1 (O1): nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n (fun _ => ofReal c) rand)
--      with best', c functions of (state, f) only. Seed S := xorBitstring best' x:
--        nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n ps (rand_of_bitstring n S))
--                  = xorBitstring best' S                    -- rand_inverse_vec (c ≤ 2/(n+2) < 1)
--                  = xorBitstring best' (xorBitstring best' x) = x   -- xor_bitstring_xxy
--      (choose f := fx when isInit so that best' = stored best, or any f when not initialised).
--   P4 non-absorbing: seeds rand_of_bitstring n all_zeros / all_ones give best' and best' ⊕ all_ones,
--      which differ, for every state and f.
--   P5 adaptive: the comparison fx' > fx decides the new best/bestFit AND the rate of the next draw.
--   P6 search-not-decoding: bestSoFar = best query of the run (a trajectory statistic), used as the centre
--      of the next sample; bestFitnessSoFar = its observed fitness, used only for comparison. nextQuery is
--      always a SAMPLE best' XOR mask; no stored reconstruction of z, no probe phase, no solver.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the fitness shortfall of the held point (max of query and best
--         fitness, true F) from the optimum, in HALF units, minus one half-unit when the current state is
--         "stagnated" (initialised and the current query is NOT strictly better than the stored fitness,
--         i.e. the next draw is a burst); 0 exactly when the query is the optimum. Normalised by
--         2(n+k+1) into [0,1].
--      which STATE COMPONENT the potential should read: bestSoFar and bestFitnessSoFar [LEARNED] (and the
--         query and flag), through the true F.
--      update statement: best ← query and bestFit ← fx' when fx' > bestFit; the next mask rate is
--         1/(n+2) after such an improvement and 2/(n+2) otherwise.
--      drift story: with the reachable invariant bestFit = F best, the held value never decreases. From a
--         non-stagnated state every draw lowers the potential by ≥ one half-unit (a further improvement
--         by ≥ 1 fitness unit = 2 half-units, possibly regaining the discount; or a failure = entering the
--         discounted stagnated sub-level). From a stagnated state an improving draw lowers it by ≥ one
--         half-unit; such draws have probability ≥ (2/(n+2))^w (n/(n+2))^(n−w) for an improving target
--         at Hamming distance w ≤ k (w = 1 on the slope/gap, w = n − |best'⊕z| ≤ k at or beyond the local
--         optimum), i.e. ≥ (2/(n+2))^k e^(−2). ε·p ≈ (2/n)^k e^(−2)/(2(n+k)) vs 2⁻ⁿ originally and
--         vs (1/n)^k e^(−2)/(n+k) for algorithm1: a factor 2^(k−1).
--      what could make it FAIL (for the successor, honestly):
--         (1) The worst reachable non-optimal state is now the STAGNATED LOCAL OPTIMUM: the burst rate
--             2/(n+2) is fixed, so the k-bit jump costs (2/(n+2))^k e^(−2). The best rate for a k-jump is
--             about k/n; a rate schedule that reaches ≈ k/n (without knowing k) at stagnated states would
--             gain a further (k/2)^k — but only the LAST burst level counts in the worst case.
--         (2) The half-unit sub-level halves ε: the certified order is still n^(k+1) (single ε over n+k+1
--             fitness levels), a factor n above the true Θ(n^k); the low rate after success plays no role
--             in the certificate.
--         (3) Worsen = ∅ relies on F being integer-valued (a strict fitness increase is ≥ 1) and on the
--             invariant bestFit = F best; both are true here but are problem-specific proof facts.
-- -/
-- ```
-- @design_rationale_end

-- @from_generation_2: Alg2State,algorithm2_query,algorithm2_init,algorithm2_step
abbrev Alg2State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ)

noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1

noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

noncomputable def algorithm2_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx) := state
  let best : Bitstring n :=
    if isInitialised then (if fx' > fx then x' else x) else x'
  let bestFit : ℝ :=
    if isInitialised then (if fx' > fx then fx' else fx) else fx'
  let c : ℝ :=
    if isInitialised then (if fx' > fx then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2))
    else 1 / ((n:ℝ) + 2)
  let mask := rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) rand
  (xorBitstring best mask, true, best, bestFit)

-- @from_generation_2: ε2,pGood2,pj2
noncomputable def ε2  (n : PNat) : ℝ := 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1))

noncomputable def pGood2  (n : PNat) : ℝ := (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)

noncomputable def pj2 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)