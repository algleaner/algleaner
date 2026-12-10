-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- @design_rationale_start
-- ```lean4
-- /- design_rationale
-- 
-- ALTERNATIVES CONSIDERED (two structurally different ideas):
--   (A) Per-bit learned bias vector ps : Fin n → ℝ (PBIL/UMDA-like): draw x ~ rand_bits_of_rand2_vec n ps,
--       move ps toward the bits of the best-so-far. Changes the QUERY SHAPE (product distribution with a
--       learned mean). Rejected: the drift constants are worst case over ALL reachable ps inside the
--       clamp, and a reachable ps can point AWAY from the best point, so the worst-case p is no better than
--       the clamp floor to the power n — no provable gain, plus a heavy Stage-10 bookkeeping burden.
--   (B) CHOSEN. Reference point + XOR composition (query = best XOR mask) where the mask is drawn with a
--       [LEARNED] STAGNATION-DRIVEN RATE r: r is reset to a floor on every strict improvement and grows
--       multiplicatively (×(1+1/n)) on every non-improving step, clamped to a ceiling ≈ 2/n. This changes
--       TWO structural elements of 0: the query shape (perturbation of a reference point instead of an
--       independent uniform draw) and the state layout/update rule (new learned rate component updated from
--       the fitness comparison). It is neither the (1+1) EA (fixed rate) nor RLS (one-bit flips): the rate is
--       a state variable driven by the success/failure history, which on jump-type landscapes raises the
--       probability of the multi-bit jump the longer the search is stuck at a local optimum.
-- 
--   0's step rule, in one sentence: nextQuery is a fresh uniform draw rand_bits_of_rand2 n (1/2) rand,
--      independent of the state; the state only records the best (query, fitness) seen so far.
--   WHERE 0 LOSES ε·p: EVERYWHERE — the draw never reads the state, so at every non-optimal state
--      (including one Hamming-1 step from an improvement) the probability of an improving draw is
--      Θ(2⁻ⁿ); on this problem the worst states are the local optima of value_v (onemax(x⊕z) = n-k,
--      fitness n) from which only the global optimum is better, but for 0 even easy states cost 2⁻ⁿ.
--   THE CHANGE that raises ε·p at exactly that state: sample the next query as a SMALL perturbation of the
--      best-so-far (XOR with a mask of per-bit rate r ∈ [1/(n+2), 2/(n+4)]) so that an improving point at
--      Hamming distance d from best is hit with probability ≥ r^d (1-r)^(n-d) instead of 2⁻ⁿ; at the local
--      optimum d = k, giving Θ(n⁻ᵏ) instead of 2⁻ⁿ. The stagnation-driven rate additionally pushes r to the
--      ceiling ≈ 2/n while stuck, multiplying the jump probability by ≈ 2ᵏ/e² in the typical case.
--   WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--      kept: isInitialised flag with POSITIVE guard, bestSoFar / bestFitnessSoFar components, query = state.1,
--        init query = uniform draw (inherit O1-style inversion at init via rand_inverse').
--      redesigned: nextQuery = xorBitstring best mask (query shape); new component rate r (state layout);
--        selection is strict (fx' > fx) and drives the rate reset/growth (update rule).
--      O1 is re-argued (XOR composition, seed = best ⊕ x); O2 re-argued (all-zeros vs all-ones seeds);
--      O3 new (rate < 1/2 always); O4 new (best and rate are updated from f and read by the draw).
--   EXPECTED EFFECT on ε·p: 2⁻ⁿ → Θ(n⁻ᵏ)·Θ(1/(n+k)) at the worst reachable state (local optimum,
--      rate freshly reset to the floor). Honest caveat: this beats 2⁻ⁿ only once n is large compared with k
--      (see FAIL field).
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ × ℝ)
--      -- (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar, rate [LEARNED])
--      nextQuery        : the point queried now (its fitness is fed to the next step as fx').
--      isInitialised    : false only in the init state.
--      bestSoFar        [LEARNED] : best query seen so far (replaced when fx' > fx) — the XOR reference point
--                                   the draw is centred on.
--      bestFitnessSoFar : fitness of bestSoFar (value fed back by the oracle).
--      rate             [LEARNED] : stagnation-driven mutation rate (real, stored clamped above); reset to
--                                   1/(n+2) on strict improvement, multiplied by (1+1/n) otherwise; the draw
--                                   uses its clamp to [1/(n+2), 2/(n+4)].
--   query expression:
--      def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
--   init expression:
--      def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--        (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, 1 / ((n:ℝ) + 2))
--   step expression for nextQuery (and the selection/update rule):
--      def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, x, fx, r) := state
--        let (best, bestFit, r') :=
--          if isInitialised then
--            (if fx' > fx then (x', fx', 1 / ((n:ℝ) + 2))
--             else (x, fx, min (2 / ((n:ℝ) + 4)) (r * (1 + 1 / (n:ℝ)))))
--          else
--            (x', fx', 1 / ((n:ℝ) + 2))
--        let mask := rand_bits_of_rand2_vec n
--          (fun _ => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) r'))) rand
--        (xorBitstring best mask, true, best, bestFit, r')
--      (Positive guard `if isInitialised`; all guards atomic (`fx' > fx`); bias clamped AT THE POINT OF USE,
--       so `bias < 1` needs no reachability argument: min(2/(n+4), …) ≤ 2/(n+4) < 1 — Stage 2 CASE A.)
--   P1 non-injective query — witnessing pair of states:
--      (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, 0) and
--      (all_zeros_bitstring n, true,  all_ones_bitstring n,  1, 0): distinct (Bool component differs, C4)
--      but algorithm1_query gives all_zeros_bitstring n for both.
--   P2 not-random-search: the mask bias is ENNReal.ofReal c with c ∈ [1/(n+2), 2/(n+4)] ⊂ (0, 1/2), never 1/2,
--      and nextQuery = xorBitstring best mask is a function of (best, mask), not a relabelling of a
--      1/2-draw: e.g. P(nextQuery = best) = (1-c)ⁿ > 2⁻ⁿ. Concretely, with rand := rand_of_bitstring n x
--      vs the 1/2 sampler they differ whenever best ≠ all_zeros (rand_inverse' gives x for 0's sampler,
--      xorBitstring best x for ours).
--   P3 completeness1 (O1): nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n ps' rand), where
--      best' and ps' = (fun _ => ENNReal.ofReal (min (2/(n+4)) (max (1/(n+2)) r'))) depend only on
--      (state, f), not on rand. Seed: S := xorBitstring best' x, rand := rand_of_bitstring n S. Chain:
--        nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n ps' (rand_of_bitstring n S))
--                  = xorBitstring best' S                         -- rand_inverse_vec n ps' hps S
--                  = xorBitstring best' (xorBitstring best' x)
--                  = x                                            -- xor_bitstring_xxy
--      with hps : ∀ i, ps' i < 1 from ENNReal.ofReal_lt_one.mpr (min_le_left … |>.trans_lt (2/(n+4) < 1)).
--      Holds for EVERY state and every f (no reachability needed).
--   P4 non-absorbing: for every state and f, rand₀ := rand_of_bitstring n (all_zeros_bitstring n) and
--      rand₁ := rand_of_bitstring n (all_ones_bitstring n) give nextQuery = xorBitstring best'
--      all_zeros = best' and nextQuery = xorBitstring best' all_ones = bitstringCompl best', which differ
--      (they differ in every bit; getBit_xorBitstring + getBit_all_ones/zeros, or via P3 with x := best'
--      and x := invBitstring best', ne_invBitstring).
--   P5 adaptive: the comparison `fx' > fx` (observed fitness of the current query vs stored best
--      fitness) decides (i) whether bestSoFar/bestFitnessSoFar are replaced and (ii) whether rate is reset
--      to 1/(n+2) or grown to min(2/(n+4), r·(1+1/n)); both change the distribution of the next query.
--   P6 search-not-decoding:
--      bestSoFar [LEARNED]: a statistic of the run's OWN trajectory — the best query seen so far, used as
--        the centre of the next sample; it is never used to reconstruct z.
--      rate [LEARNED]: a statistic of the run's success history — how long since the last strict
--        improvement — used only as the per-bit flip probability of the next sample.
--      nextQuery is always a SAMPLE (best XOR random mask); there is no probe phase, no stored
--      reconstruction of the instance, and no solver/enumeration inside step.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the fitness shortfall of the best point the algorithm currently
--         holds from the optimum: roughly (Fmax − max(F z (query s), F z (best s) if isInitialised)) normalised
--         into [0,1], set to exactly 0 iff the current query is optimal (so a state whose stored best is
--         optimal but whose query is not gets a small positive value, from which the draw mask = 0,
--         probability (1-c)ⁿ ≥ const, drops it to 0). The best-part must be gated on isInitialised: in the
--         init state the stored all-zeros best is NOT kept by the first step, so it must not count.
--      which STATE COMPONENT the potential should read: bestSoFar [LEARNED] (together with nextQuery,
--         through the true fitness F z, not through the stored bestFitnessSoFar).
--      update statement: bestSoFar ← nextQuery whenever the observed fx' > fx (strict improvement), else
--         unchanged; rate ← 1/(n+2) on improvement, else min(2/(n+4), rate·(1+1/n)).
--      drift story: strict elitism makes max(F(query), F(best)) non-decreasing along the run, so the
--         potential never increases from a reachable non-optimal state (Worsen = BigWorsen = ∅ expected).
--         At a non-optimal state with current best point y, any strictly better point at Hamming distance d
--         from the NEW best is hit by the next mask with probability ≥ c^d (1-c)^(n-d), c ≥ 1/(n+2). On
--         value_v: in the slope region (onemax(y⊕z) < n-k) and in the gap region a better point is at
--         distance 1 (flip a suitable bit), probability ≥ Θ(1/n)·e⁻² — polynomial, vs 2⁻ⁿ; at the local
--         optimum onemax(y⊕z) = n-k the only better point is the optimum at distance k, probability
--         ≥ (n+2)⁻ᵏ(1-2/(n+4))^(n-k) = Θ(n⁻ᵏ). Each improvement lowers the fitness shortfall by ≥ 1 (fitness
--         values are integers), i.e. by ≥ 1/(normaliser) ≈ 1/(n+k) in the normalised potential. Jump set:
--         the mask equal to (best ⊕ optimum) hits g = 0 in one step with probability ≥ (1/(n+2))ⁿ > 0 from
--         every reachable state (full support; pj only needs to be positive).
--         Order of magnitude: improvement probability Θ(n⁻ᵏ) at the worst state (and Θ(1/n) elsewhere)
--         instead of 2⁻ⁿ everywhere; ε·p ≈ n⁻ᵏ/(n+k) vs 2⁻ⁿ.
--      what could make it FAIL (for the successor, honestly):
--         (1) The worst reachable non-optimal state is the LOCAL OPTIMUM onemax(best⊕z) = n-k with the rate
--             just RESET to the floor 1/(n+2): the only improving point is the optimum, k specific bit flips
--             away, so p = Θ((1/(n+2))ᵏ·e⁻¹) — the stagnation-driven rate increase does NOT help the
--             worst-case constants at all (the framework takes the minimum over reachable rates, and the
--             reset rate is reachable at the local optimum). The rate gain (≈2ᵏ/e²) is typical-case only.
--         (2) SMALL n RELATIVE TO k: the bound Θ(n⁻ᵏ) beats 2⁻ⁿ only when n is large compared with k. When
--             n ≤ k the truncation (n - param_k : ℕ) = 0 makes the only local optimum best⊕z = all-zeros,
--             whose only improvement is the COMPLEMENT (distance n), hit with probability ≈ (n+2)⁻ⁿ < 2⁻ⁿ;
--             for n moderately above k the comparison n⁻ᵏ/(n+k) > 2⁻ⁿ may also fail. Stage 10c therefore
--             needs an explicit n ≥ N(k) hypothesis, or a successor design whose draw can also reach FAR
--             points (e.g. near the complement of best) with non-negligible probability.
--         (3) The mask rate is capped ≈ 2/n, so multi-bit jumps of size k cost Θ(n⁻ᵏ) regardless of history:
--             a heavier-tailed choice of the number of flipped bits is the natural next improvement.
-- -/
-- ```
-- @design_rationale_end

-- @from_generation_1: Alg1State,algorithm1_query,algorithm1_init,algorithm1_step
abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, 1 / ((n:ℝ) + 2))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, r) := state
  let best : Bitstring n :=
    if isInitialised then (if fx' > fx then x' else x) else x'
  let bestFit : ℝ :=
    if isInitialised then (if fx' > fx then fx' else fx) else fx'
  let r' : ℝ :=
    if isInitialised then
      (if fx' > fx then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (r * (1 + 1 / (n:ℝ))))
    else 1 / ((n:ℝ) + 2)
  let mask := rand_bits_of_rand2_vec n
    (fun _ => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) r'))) rand
  (xorBitstring best mask, true, best, bestFit, r')

-- @from_generation_1: ε1,pGood1,pj1
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)