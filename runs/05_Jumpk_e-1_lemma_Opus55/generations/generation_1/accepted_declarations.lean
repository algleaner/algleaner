-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- ==================== Stage 0 ====================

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

-- ==================== Stage 1 ====================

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

-- ==================== Stage 2 ====================

lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → β}
      {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hxor : Measurable (fun p : Bitstring n × Bitstring n => xorBitstring p.1 p.2) := by
    first
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  have hxor2 : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    exact hxor.comp (pm hf hg)
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hr : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hf' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hrand : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.1) :=
    measurable_fst
  have hS1 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hS2 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ |
      p.2.2 > p.2.1.2.2.2.1} :=
    measurableSet_lt hfx hf'
  have hbest : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.1.1 else p.2.1.2.2.1)
      else p.2.1.1) :=
    Measurable.ite hS1 (Measurable.ite hS2 hq hx) hq
  have hfit : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.2 else p.2.1.2.2.2.1)
      else p.2.2) :=
    Measurable.ite hS1 (Measurable.ite hS2 hf' hfx) hf'
  have hmul : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ)))) :=
    measurable_const.min (hr.mul measurable_const)
  have hrate : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
         else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
      else 1 / ((n:ℝ) + 2)) :=
    Measurable.ite hS1 (Measurable.ite hS2 measurable_const hmul) measurable_const
  have hclamp : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2))
        (if p.2.1.2.1 = true then
          (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
           else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
        else 1 / ((n:ℝ) + 2))))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.max hrate))
  have hbias : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      (fun _ : Fin n => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2))
        (if p.2.1.2.1 = true then
          (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
           else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
        else 1 / ((n:ℝ) + 2)))))) :=
    measurable_pi_lambda _ (fun _ => hclamp)
  have hmask := measurable_rand_bits_of_rand2_vec_joint n hbias hrand
  have hquery := hxor2 hbest hmask
  unfold algorithm1_step
  dsimp only
  exact pm hquery (pm measurable_const (pm hbest (pm hfit hrate)))

-- ==================== Stage 3 ====================

lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, b, xb, fx, r⟩ := state
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  cases b
  · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      exact hlt _
  · refine ⟨rand_of_bitstring n (xorBitstring xb x), fx, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      exact hlt _

-- ==================== Stage 4 ====================

lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, b, xb, fx, r⟩ := state
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  have key : ∀ B : Bitstring n,
      xorBitstring B (all_zeros_bitstring n) ≠ xorBitstring B (all_ones_bitstring n) := by
    intro B h
    have h2 := congrArg (fun y => xorBitstring B y) h
    simp only [xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i; exact hlt _)

-- ==================== Stage 5 ====================

lemma algorithm1_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse' n (all_zeros_bitstring n)]
  unfold algorithm1_query algorithm1_step algorithm1_init
  dsimp only
  rw [rand_inverse_vec]
  · rw [rand_inverse' n (all_ones_bitstring n)]
    first
      | simp [xor_bitstring_all_zeros, all_ones_ne_all_zeros]
      | (simp [xor_bitstring_all_zeros]; exact all_ones_ne_all_zeros n)
  · intro i
    exact hlt _

-- ==================== Stage 6 ====================

lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  -- generic one-step facts
  have hinit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.1 = true := by
    intro rand s f; rfl
  have hbest : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro rand s f; rfl
  have hfit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then f else s.2.2.2.1) else f) := by
    intro rand s f; rfl
  have hR0 : ∀ (s : Alg1State n) (f : ℝ),
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f))
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro s f
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · first
        | exact xor_bitstring_all_zeros _
        | simp [xor_bitstring_all_zeros]
    · intro i
      exact hlt _
  -- the witness state: one step after init
  have e1 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).1
        = all_zeros_bitstring n := by
    unfold algorithm1_step algorithm1_init
    dsimp only
    rw [rand_inverse_vec]
    · simp only [rand_inverse']
      simp [xor_bitstring_self]
    · intro i
      exact hlt _
  have e2 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.1 = true :=
    hinit _ _ _
  have e3 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.1
        = all_ones_bitstring n := by
    rw [hbest]
    unfold algorithm1_init
    simp only [rand_inverse']
    simp
  have e4 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.2.1 = 0 := by
    rw [hfit]
    unfold algorithm1_init
    simp
  have hreach : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) :=
    ReachableState.next _ _ (ReachableState.base _)
  generalize hs : algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0) = s1
    at e1 e2 e3 e4 hreach
  refine ⟨s1, hreach, rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_zeros_bitstring n), 1, 0, -1, ?_⟩
  rw [hR0, hR0]
  simp only [hinit, hbest, hfit, e1, e2, e3, e4]
  norm_num
  first
    | exact (all_ones_ne_all_zeros n).symm
    | exact fun h => all_ones_ne_all_zeros n h.symm
    | simp [all_ones_ne_all_zeros]

-- ==================== Stage 7 ====================

lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0, 0), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  simp at h2

-- ==================== Stage 8 ====================

def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd

-- ==================== Stage 9 ====================

lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) → β} {g : (ℕ → Set.Icc (0:ℝ) 1) → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  unfold algorithm1_init
  exact pm (measurable_rand_bits_of_rand2 n (1/2))
    (pm measurable_const (pm measurable_const (pm measurable_const measurable_const)))

-- ==================== Stage 10 ====================

lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  exact measurable_fst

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
-- Notation. F := (problemClass n).F z (so F x = value_v n (xorBitstring x z.val), obj_F_eq).
-- M := (n:ℝ) + (param_k:ℝ)  — the optimal value: F (bitstringCompl z.val) = k + n.
-- State s = (q, isInit, best, fbest, r)  (s.1 = q = query, s.2.1 = isInit, s.2.2.1 = best [LEARNED],
-- s.2.2.2.1 = fbest, s.2.2.2.2 = rate [LEARNED]).
-- "Held value"  V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1.
-- Range facts (to be proved from the definition of value_v; TRUE BUT NOT GIVEN, easy):
--   (F-lo) 0 ≤ F x      (branch 1: k + onemax ≥ 0; branch 2: n - onemax ≥ 0 by onemax_ub)
--   (F-hi) F x ≤ M      (branch 1: k + onemax ≤ k + n by onemax_ub; branch 2: n - onemax ≤ n ≤ n + k)
--   (F-int) F takes values in ℕ-casts (k + onemax or n - onemax), so a strict increase is ≥ 1.
-- Hence 0 ≤ V z s ≤ M for EVERY state s of the type.
-- 
-- ──────────────── CANDIDATE 1 ────────────────
--   g z s = if s.1 = bitstringCompl z.val then 0 else (M + 1 - V z s) / (M + 1)
--   state components read: q = s.1, isInit = s.2.1, best = s.2.2.1 [LEARNED]
--      (through the TRUE fitness F, not the stored fbest, so no invariant is needed for R1/R2).
--   R1 OPT-IFF (zero-set claim: g z s ≤ 0 exactly when the query is fitness-maximal):
--      (→) if s.1 = bitstringCompl z.val the query is optimal by obj_optimality (←-direction of the
--          iff, x := s.1); otherwise g = (M+1-V)/(M+1) ≥ 1/(M+1) > 0 because V ≤ M (F-hi) and
--          M + 1 ≥ 1 > 0, contradicting g ≤ 0.
--      (←) if the query is optimal then s.1 = bitstringCompl z.val by obj_optimality (→), so the
--          `if` takes the 0 branch and g = 0.
--      No `2 < n` needed anywhere; valid for every s of the type and every n : ℕ+ (M+1 ≥ 1 because
--      n, k ≥ 0 as casts).
--   R2 BOUNDS: 0 branch trivial. Else numerator M + 1 - V ≥ 1 > 0 (F-hi) and M + 1 - V ≤ M + 1 since
--      V ≥ 0 (F-lo), denominator M + 1 > 0 ⇒ 0 ≤ g ≤ 1 (in fact 1/(M+1) ≤ g ≤ 1 off the optimum).
--   R3 MEASURABILITY STYLE: for fixed z, one atomic countable-equality guard `s.1 = c`
--      (Measurable.ite_eq_countable), one Bool guard `s.2.1 = true`, `max`, real arithmetic with
--      constants, and leaves `F z s.1`, `F z s.2.2.1` = (measurable F z) ∘ projection — F z is
--      measurable (FunctionClass.measurable, or measurable_from_top since Bitstring n carries ⊤).
--      Leaf shapes: `(P.measurable z).comp (by measurable_proj)`, constants, projections.
--   R4 DRIFT COMPATIBILITY: strict elitism on the [LEARNED] best gives the pointwise identity
--      V(step(u,s,F q)) = max(F q', V(s)) along ReachableWith (using the reachable invariant
--      `isInit = true → fbest = F best`: if F q > fbest the best becomes q, else best stays and
--      F q ≤ F best; if isInit = false the best becomes q, V(s) = F q). Hence from a reachable s with
--      g s > 0: g never increases (q' optimal gives 0; otherwise (M+1-V')/(M+1) ≤ (M+1-V)/(M+1)), so
--      Worsen = BigWorsen = ∅. g drops by ≥ ε1 := 1/(M+1) whenever the new query is strictly better
--      than V(s) (F-int) or is optimal. The query q' = best' ⊕ mask with per-bit rate
--      c ∈ [1/(n+2), 2/(n+4)] hits any fixed point at Hamming distance d from best' with probability
--      ≥ (1/(n+2))^d ((n+2)/(n+4))^(n-d). Improving points exist at distance 1 in the slope/gap
--      regions, distance k at the local optimum onemax(best'⊕z) = n-k, distance n at the truncated
--      local optimum best'⊕z = 0 when n < k, distance 0 when best' is already optimal but q is not.
--      So pGood1 ≥ (1/(n+2))^k · ((n+2)/(n+4))^n (uniform in the n<k case since then n ≤ k), i.e.
--      Θ(n⁻ᵏ)·e⁻² at the worst state, ε1 ≈ 1/(n+k): ε1·pGood1 ≈ n⁻ᵏ/(n+k) vs 2⁻ⁿ for algorithm0.
--      Jump set: {u | q'(u) = bitstringCompl z.val}, mass ≥ (1/(n+2))^n > 0 from every reachable
--      state (per-bit probabilities are both ≥ 1/(n+2)), and g = 0 there.
--   R5 FINE-GRAINED: on problemWitness n (z = 0), the state s = (all_zeros_bitstring n, false,
--      all_zeros_bitstring n, 0, 0) has q = all_zeros ≠ all_ones = bitstringCompl z.val, V = F 0 = k
--      (obj_witness_F_zeros), so g = (n + k + 1 - k)/(n + k + 1) = (n+1)/(n+k+1) ∈ (0,1) because
--      k ≥ 2 (two_le_param_k). Search point for 9d: all_zeros_bitstring n (fitness exactly k).
-- 
-- ──────────────── CANDIDATE 2 ────────────────
--   Critique of #1: it evaluates F at the stored best, which is fine, but the step itself compares
--   against the STORED fbest; the drift proof must therefore carry the invariant fbest = F best. A
--   variant reading only fbest avoids evaluating F twice but must be clamped for unreachable states.
--   Also #1's guard names the unique optimum (problem-specific), although obj_optimality makes it cheap.
--   g z s = if s.1 = bitstringCompl z.val then 0
--           else (M + 1 - W z s) / (M + 1),  W z s := if s.2.1 = true
--                then max (F s.1) (max 0 (min M s.2.2.2.1)) else F s.1
--   state components read: q, isInit, fbest (stored fitness of the [LEARNED] best).
--   R1: identical argument to #1 (W ≤ M by the clamp and F-hi).  R2: W ∈ [0, M] by the clamp and F-lo.
--   R3: adds a min/max clamp of a projection — measurable_tuple compatible.
--   R4: same drift as #1 on reachable states (where fbest = F best ∈ [0,M], so the clamp is inactive);
--      the invariant is still needed, now to show the clamp is inactive and that F q' > fbest is an
--      improvement — no simpler than #1. ε1, pGood1 as in #1.
--   R5: same witness state: W = F 0 = k, g = (n+1)/(n+k+1).
-- 
-- ──────────────── CANDIDATE 3 ────────────────
--   Critique of #1/#2: both ignore the rate [LEARNED] component, which the Stage-0 story says raises
--   the jump probability during stagnation. A potential that rewards a high rate at a stuck state
--   could in principle certify the typical-case gain.
--   g z s = if s.1 = bitstringCompl z.val then 0
--           else (M + 1 - V z s) / (M + 2) + (1 - clampRate(s.2.2.2.2)·(n+4)/2) / (M + 2)^2 · …
--   (a gap term plus a small bonus that shrinks as the rate approaches its ceiling).
--   R1/R2: provable (the bonus is ≥ 0 and small).  R3: fine.
--   R4: FAILS the worsens obligation cheaply: every strict improvement RESETS the rate to the floor,
--      which INCREASES the bonus term; the net drop must then beat the bonus increase, and any
--      non-improving step that is not at the ceiling DECREASES g only by the rate term, making ε1
--      depend on the multiplicative rate growth (≈ c/n per step) — the worst-case ε1·pGood1 is no
--      better than #1 and Worsen becomes non-empty. Rejected on drift/complexity grounds.
--   R5: same witness.
-- 
-- RANKED SHORTLIST (emit to ledger):
--   1. Candidate 1 — cleanest opt-iff (one guard + obj_optimality), no clamp, Worsen = BigWorsen = ∅,
--      ε1 = 1/(n+k+1), pGood1 ≥ (1/(n+2))^k ((n+2)/(n+4))^n, pj1 = (1/(n+2))^n.
--   2. Candidate 2 — same drift, reads stored fbest; needs an extra clamp, no gain.
--   (Candidate 3 fails R4: non-monotone under rate resets.)
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================

noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  if state.1 = bitstringCompl z.val then 0
  else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if state.2.1 = true
           then max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
           else (problemClass n).F z state.1)) / ((n:ℝ) + (param_k:ℝ) + 1)

lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm1 := max_le a1 b1
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_trans a0 (le_max_left _ _)
  unfold potential1_fun
  split_ifs
  · norm_num
  · apply div_nonneg <;> linarith
  · apply div_nonneg <;> linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_trans a0 (le_max_left _ _)
  unfold potential1_fun
  split_ifs
  · norm_num
  · rw [div_le_one (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

-- ==================== Stage 14 ====================

lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq, obj_optimality]
  constructor
  · intro h
    by_contra hne
    unfold potential1_fun at h
    rw [if_neg hne] at h
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true
        then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
        else (problemClass n).F z s.1) ≤ (n:ℝ) + (param_k:ℝ) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hpos : 0 < ((n:ℝ) + (param_k:ℝ) + 1 -
        (if s.2.1 = true
         then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
         else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1) := by
      apply div_pos <;> linarith
    linarith
  · intro h
    unfold potential1_fun
    rw [if_pos h]

-- ==================== Stage 15 ====================

lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n, (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, 0), ?_⟩
  have hk2 : (2:ℝ) ≤ (param_k:ℝ) := by exact_mod_cast two_le_param_k
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF0 := obj_witness_F_zeros n
  have hne : ¬ (all_zeros_bitstring n = bitstringCompl (problemWitness n).val) := by
    intro h
    have hopt := (obj_optimality n (problemWitness n) (all_zeros_bitstring n)).mpr h
    have h1 := hopt (all_ones_bitstring n)
    rw [hF0, obj_witness_F] at h1
    unfold value_v at h1
    rw [onemax_all_ones] at h1
    rw [if_pos (Or.inr rfl)] at h1
    linarith
  unfold potential1_fun
  dsimp only
  rw [if_neg hne, if_neg Bool.false_ne_true]
  first
    | rw [hF0]
    | (rw [obj_F_eq] at hF0; rw [hF0])
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith

-- ==================== Stage 16 ====================

lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hFm : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have h1 : Measurable (fun s : Alg1State n => s.1) := measurable_fst
  have hb : Measurable (fun s : Alg1State n => s.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun s : Alg1State n => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hS1 : MeasurableSet {s : Alg1State n | s.1 = bitstringCompl z.val} :=
    h1 (measurableSet_singleton _)
  have hS2 : MeasurableSet {s : Alg1State n | s.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hV : Measurable (fun s : Alg1State n =>
      if s.2.1 = true
      then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
      else (problemClass n).F z s.1) :=
    Measurable.ite hS2 ((hFm.comp h1).max (hFm.comp hx)) (hFm.comp h1)
  have hg : Measurable (fun s : Alg1State n =>
      if s.1 = bitstringCompl z.val then (0:ℝ)
      else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if s.2.1 = true
           then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
           else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1)) :=
    Measurable.ite hS1 measurable_const ((measurable_const.sub hV).div_const _)
  exact hg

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
-- Notation (fixed z : (problemClass n).Instances; F := (problemClass n).F z; k := (param_k:ℝ);
-- M := (n:ℝ) + k; opt := bitstringCompl z.val).
--   V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1        ("held value")
--   next s u := algorithm1_step n (u, s, F (algorithm1_query n s))           (the ReachableWith step)
--   q' s u := algorithm1_query n (next s u)  = xorBitstring (best' s) (mask s u)
--   best' s := if s.2.1 = true then (if F s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1
--   rate' s := if s.2.1 = true then (if F s.1 > s.2.2.2.1 then 1/(n+2)
--              else min (2/(n+4)) (s.2.2.2.2 * (1 + 1/n))) else 1/(n+2)
--   ps s := fun _ : Fin n => ENNReal.ofReal (min (2/(n+4)) (max (1/(n+2)) (rate' s)))
--   mask s u := rand_bits_of_rand2_vec n (ps s) u
--   c s := (ps s i).toReal = min (2/(n+4)) (max (1/(n+2)) (rate' s)) ∈ [1/(n+2), 2/(n+4)]  (all i).
-- 
-- 1. RECALL.
--    g z s = potential1_fun n z s
--          = if s.1 = opt then 0 else (M + 1 - V z s) / (M + 1).
--    [LEARNED] component read by g: bestSoFar s.2.2.1 (through F), together with the query s.1.
--    Sampler: per-bit rand_bits_of_rand2_vec n (ps s) with a CONSTANT-across-bits clamped rate,
--    composed as xorBitstring (best' s) (mask s u).
-- 
--    KEY REACHABLE INVARIANT (proved once by induction on ReachableWith, used in 10f/10g/10h/10i):
--      (INV) ReachableWith F (algorithm1 n) s → (s.2.1 = true → s.2.2.2.1 = F s.2.2.1).
--      base: init has s.2.1 = false. next: s' = next s u has s'.2.1 = true and
--      s'.2.2.2.1 = (if s.2.1 then (if F s.1 > fx then F s.1 else fx) else F s.1) while
--      s'.2.2.1 = best' s in the same branch pattern; the middle branch uses IH (fx = F best).
--    Consequence (HELD): for reachable s, F (best' s) = V z s.
--      (isInit ∧ F q > fbest: best' = q and F q > F best so V = F q; isInit ∧ ¬: best' = best,
--       F q ≤ F best, V = F best; ¬isInit: best' = q, V = F q.)
--    Range facts (F-lo) 0 ≤ F x, (F-hi) F x ≤ M (already proved inside 9b/9c; re-prove as `have`).
-- 
-- 2. GOOD SET AND ε1.
--    Good1 n z s = {u | V z s + 1 ≤ F (q' s u) ∨ q' s u = opt}
--      (written with next/algorithm1_query exactly as above, so it is literally a condition on
--       algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))).)
--    ε1 n = 1 / ((n:ℝ) + (param_k:ℝ) + 1)
--    WHY (pointwise, for every s with 0 < g z s — reachability NOT even needed here):
--      0 < g z s forces s.1 ≠ opt (else g = 0), so g z s = (M+1-V z s)/(M+1).
--      Let s' = next s u. If q' = opt then g z s' = 0 (if_pos) and g z s − ε1 = (M − V z s)/(M+1) ≥ 0
--      by (F-hi) on both entries of V. Otherwise g z s' = (M+1-V z s')/(M+1) and, since s'.2.1 = true,
--      V z s' = max (F q') (F s'.2.2.1) ≥ F q' ≥ V z s + 1, so
--      g z s' ≤ (M − V z s)/(M+1) = g z s − ε1.
--    Worst case: every non-optimal state needs a strict increase of the held value by a whole unit;
--    ε1 is uniform, there is no worse case.
-- 
-- 3. pGood1.
--    pGood1 n = (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
--    Computation, for every REACHABLE s with 0 < g z s (so s.1 ≠ opt):
--      Let b = best' s, y = xorBitstring b z.val, j = onemax y. By (HELD), F b = V z s.
--      We exhibit ONE target mask t with {ω | mask s (rand (t+1) ω) = t} ⊆ Good1 and weight(t) ≤ k:
--      CASE A (j < ((n - param_k : ℕ):ℝ), slope region). Since j < n, y ≠ all_ones
--        (onemax_eq_n_iff), so ∃ i, getBit y i = false (bitstring_ext_iff). Target point
--        b₁ := flipBit b i, mask t := xorBitstring b b₁ (getBit t m = decide (m = i), weight 1).
--        xor_flipBit gives xorBitstring b₁ z.val = flipBit y i, whose onemax is j + 1
--        (onemax counts true bits; the flipped bit goes false→true — a TRUE-BUT-NOT-GIVEN fact to prove
--        from the definition of onemax). Both j and j+1 are ≤ (n-k:ℕ), so both are in the first
--        value_v branch: F b₁ = k + j + 1 = F b + 1 = V z s + 1 → left disjunct.
--      CASE B (j ≥ ((n - param_k : ℕ):ℝ): local optimum, gap region, or already-optimal best —
--        including the truncated case n < k where (n-k:ℕ) = 0). Target point opt, mask
--        t := xorBitstring b opt; getBit t m = ! getBit y m, so weight(t) = n − j ≤ n − (n−k:ℕ) ≤ k.
--        q' = xorBitstring b t = opt (xor_bitstring_xxy) → right disjunct.
--      Probability (prob_rand_bits_vec_of_unif3_toReal with hps from the clamp):
--        μ{mask = t}.toReal = ∏ m, (if getBit t m then c else 1 − c)
--          ≥ (1/(n+2))^w · (1 − 2/(n+4))^(n−w)       (c ≥ 1/(n+2), 1−c ≥ 1 − 2/(n+4) = (n+2)/(n+4))
--          ≥ (1/(n+2))^k · (1 − 2/(n+4))^n            (w ≤ k, both bases in (0,1])
--          ≥ (1/(n+2))^k · exp(−2)                    (exp_neg_le_pow_one_sub_inv with r = (n+4)/2,
--                                                      m = n: exp(−2n/(n+2)) ≤ (1−2/(n+4))^n, and
--                                                      exp(−2) ≤ exp(−2n/(n+2)) by monotonicity)
--        then measure_mono (subset) transfers it to Good1 (finite measure, toReal monotone).
--      The minimum is attained at the LOCAL OPTIMUM j = n−k (w = k) — the only improvement is the
--      k-bit jump — and, when n < k, at best'⊕z = 0 (w = n ≤ k). Rate increase does not help the worst
--      case (the reset rate is reachable there); the bound uses only the clamp floor/ceiling.
-- 
-- 4. NEGATIVE SETS.
--    Can g increase from a reachable non-optimal s? NO.
--      Worsen1 n z s = ∅, BigWorsen1 n z s = ∅.
--    One-line fact for 10g: "a draw that increases g would contradict V z (next s u) ≥ V z s", which
--    holds because s'.2.1 = true and V z s' = max (F q') (F (best' s)) ≥ F (best' s) = V z s (HELD, needs
--    INV via reachableState? NO — INV is proved directly on ReachableWith), and g z s' is either 0 or
--    (M+1−V z s')/(M+1) ≤ (M+1−V z s)/(M+1) = g z s.
-- 
-- 5. JUMP SET AND pj1.
--    Jump1 n z s = {u | q' s u = opt}   (i.e. algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))) = bitstringCompl z.val)
--    pj1 n = (1 / ((n:ℝ) + 2)) ^ (n:ℕ)        0 < pj1 < 1 since 0 < 1/(n+2) ≤ 1/3 and n ≥ 1.
--    Every u ∈ Jump1: g z (next s u) = 0 by the `if_pos` branch of potential1_fun (the new state's
--      query component IS q'). No reachability needed.
--    Mass ≥ pj1 at EVERY reachable s (no g>0 guard needed, F2 respected): Jump1 ⊇ {ω | mask = t} with
--      t := xorBitstring (best' s) opt, and every per-bit factor is ≥ 1/(n+2): true bits give c ≥ 1/(n+2),
--      false bits give 1−c ≥ (n+2)/(n+4) ≥ 1/(n+2). So ∏ ≥ (1/(n+2))^n. Uniform over ALL states in fact
--      (the clamp is at the point of use), so no invariant is needed.
-- 
-- 6. SPEEDUP CERTIFICATE (vs algorithm0: ε0 n = 1, pGood0 n = (1/2)^n).
--    ε1 n * pGood1 n = exp(−2) / (((n:ℝ) + k + 1) * ((n:ℝ) + 2)^param_k).
--    δ = 1. Need 2 · (1/2)^n < exp(−2) / ((n+k+1)(n+2)^k), i.e.
--        2·e²·(n+k+1)·(n+2)^k < 2^n.
--    Symbolic argument: for n ≥ k + 2, n+k+1 ≤ 2n and n+2 ≤ 2n, so LHS ≤ e²·2^(k+2)·n^(k+1). Since
--    n^(k+1) / 2^n → 0 (Mathlib `tendsto_pow_const_div_const_pow_of_one_lt (k+1) one_lt_two`), there is
--    N with e²·2^(k+2)·n^(k+1) < 2^n for all n ≥ N; take n0 := max N (k+2). This IS "polynomial beats
--    exponential": do it with the Filter.Tendsto / eventually_atTop route (no explicit induction),
--    giving n0 existentially (it depends on the opaque constant k). For orientation: k = 2 needs
--    2e²(n+3)(n+2)² < 2^n, true from n = 20 on (n=20: 2·7.39·23·484 ≈ 1.65e5 < 1.05e6; n=17 fails:
--    ≈ 1.1e5 > 1.3e5? 2·7.39·20·361 ≈ 1.07e5 < 1.31e5 holds; n=15: 2·7.39·18·289 ≈ 7.7e4 > 3.3e4
--    fails) — crossover ≈ 16–17 for k = 2, growing like (k+1)·log₂ n in general. ∀n is FALSE (small n).
--    HONESTY: the certificate needs n > n0(k); at small n (in particular n ≤ k) algorithm1 is worse than
--    random search in this worst-case framework.
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good1 and Jump1 — preimages under the measurable map q ↦ (algorithm1_query n
--      (algorithm1_step n (q.2, q.1, F (algorithm1_query n q.1)))) (algorithm1_step_meas ∘ measurable
--      prod of snd, fst, (F-measurable ∘ query_meas ∘ fst)); Jump1 is idiom (ii)-like (preimage of the
--      singleton {opt}); Good1 is `measurableSet_le` of two measurable real maps ∪ that singleton
--      preimage (MeasurableSet.union). Worsen1/BigWorsen1: idiom (i) `MeasurableSet.const False` /
--      MeasurableSet.empty.
--    10f (improves): NO invariant needed (argument in 2 is pointwise and uses only F-hi).
--    10g (worsens/bigworsens with ∅, jumps): worsens needs INV (induction on ReachableWith directly,
--      not via reachableState_of_reachableWith); jumps is pointwise.
--    10h (Good1 mass): prob_rand_bits_vec_of_unif3_toReal with hps i = ⟨ENNReal.toReal_nonneg,
--      toReal of ofReal(min (2/(n+4)) _) ≤ 2/(n+4) ≤ 1⟩; plus INV/HELD, the CASE A/B split, a
--      onemax-of-flipBit lemma and a weight count, then exp_neg_le_pow_one_sub_inv.
--    10i (Jump1 mass): same probability lemma; each factor ≥ 1/(n+2) via the clamp; Finset.prod_le_prod
--      against the constant 1/(n+2); no invariant (uniform over all states).
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================

noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)

-- ==================== Stage 20 ====================

lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hA : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have h0 : (0:ℝ) ≤ 1 / (((n:ℕ):ℝ) + 2) := by positivity
  have h1 : 1 / (((n:ℕ):ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hne : (n:ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp n.pos
  first
    | exact pow_lt_one h0 h1 hne
    | exact pow_lt_one₀ h0 h1 hne
    | exact lt_of_le_of_lt (pow_le_of_le_one h0 h1.le hne) h1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * pGood0 n) < ε1 n * pGood1 n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (param_k + 1) (by norm_num : (1:ℝ) < 2)
  have hc : (0:ℝ) < 1 / (4 * Real.exp 2 * 2 ^ param_k) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hc)
  refine ⟨1, by norm_num, ⟨N + param_k + 2, by omega⟩, ?_⟩
  intro n hn
  have hm : N + param_k + 2 < (n:ℕ) := by
    first
      | exact hn
      | exact PNat.coe_lt_coe.mpr hn
      | exact_mod_cast hn
  have hkey : ε0 n * pGood0 n = (1/2:ℝ) ^ (n:ℕ) := by
    unfold ε0 pGood0
    try simp only [one_mul, mul_one]
    try unfold p0
    try unfold punif_n
    first
      | simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow, one_div]
      | (simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv]; ring)
      | (rw [ENNReal.toReal_pow]; norm_num)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_pow]; norm_num)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_pow]; simp [one_div_pow])
      | norm_num [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow]
      | (simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow, one_div,
          Fintype.card_vector])
      | rfl
  rw [hkey]
  unfold ε1 pGood1
  set A : ℝ := ((n:ℕ):ℝ) with hAdef
  set K : ℝ := ((param_k:ℕ):ℝ) with hKdef
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hAge : K + 3 ≤ A := by
    have : param_k + 3 ≤ (n:ℕ) := by omega
    have h' : ((param_k + 3 : ℕ) : ℝ) ≤ ((n:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hA0 : 0 < A := by linarith
  have hA2 : A + 2 ≤ 2 * A := by linarith
  have hAK : A + K + 1 ≤ 2 * A := by linarith
  -- polynomial beats exponential, from the limit
  have h1 := hN (n:ℕ) (by omega)
  have h2m : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  have h1' : A ^ (param_k + 1) < 1 / (4 * Real.exp 2 * 2 ^ param_k) * 2 ^ (n:ℕ) :=
    (div_lt_iff h2m).mp h1
  have hX : (0:ℝ) < 4 * Real.exp 2 * 2 ^ param_k := by positivity
  have h2 : A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) < 2 ^ (n:ℕ) := by
    calc A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k)
        < 1 / (4 * Real.exp 2 * 2 ^ param_k) * 2 ^ (n:ℕ) * (4 * Real.exp 2 * 2 ^ param_k) :=
          mul_lt_mul_of_pos_right h1' hX
      _ = 2 ^ (n:ℕ) := by field_simp
  have hle : (A + K + 1) * (A + 2) ^ param_k ≤ (2 * A) * ((2:ℝ) ^ param_k * A ^ param_k) := by
    rw [← mul_pow]
    exact mul_le_mul hAK (pow_le_pow_left (by linarith) hA2 param_k) (by positivity) (by positivity)
  have heq : 2 * Real.exp 2 * ((2 * A) * ((2:ℝ) ^ param_k * A ^ param_k))
      = A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) := by ring
  have hP : 0 < (A + K + 1) * (A + 2) ^ param_k := by positivity
  have main : 2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k) < 2 ^ (n:ℕ) := by
    have he : 0 < 2 * Real.exp 2 := by positivity
    calc 2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k)
        ≤ 2 * Real.exp 2 * ((2 * A) * ((2:ℝ) ^ param_k * A ^ param_k)) :=
          mul_le_mul_of_nonneg_left hle he.le
      _ = A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) := heq
      _ < 2 ^ (n:ℕ) := h2
  have hE : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hL : (1 + 1) * (1/2:ℝ) ^ (n:ℕ) = 2 / 2 ^ (n:ℕ) := by
    rw [one_div_pow]; ring
  have hR : 1 / (A + K + 1) * ((1 / (A + 2)) ^ param_k * Real.exp (-2))
      = Real.exp (-2) / ((A + K + 1) * (A + 2) ^ param_k) := by
    rw [one_div_pow]
    field_simp
  rw [hL, hR, div_lt_div_iff h2m hP]
  have h3 : Real.exp (-2) * (2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k))
      = 2 * ((A + K + 1) * (A + 2) ^ param_k) := by
    calc Real.exp (-2) * (2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k))
        = 2 * ((A + K + 1) * (A + 2) ^ param_k) * (Real.exp (-2) * Real.exp 2) := by ring
      _ = 2 * ((A + K + 1) * (A + 2) ^ param_k) := by rw [hE, mul_one]
  have h4 := mul_lt_mul_of_pos_left main (Real.exp_pos (-2))
  linarith

-- ==================== Stage 21 ====================

noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ((if s.2.1 = true
          then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
          else (problemClass n).F z s.1) + 1
        ≤ (problemClass n).F z
            ((algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))))
      ∨ (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = bitstringCompl z.val }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = bitstringCompl z.val }

-- ==================== Stage 22 ====================

lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have pm : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      {f : α → β} {g : α → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro α β γ _ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hF : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm1_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) :=
    (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp hΦ)
  have h1 : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.1.2.1 = true} := hb (measurableSet_singleton true)
  have hV : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (if q.1.2.1 = true
       then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1)
       else (problemClass n).F z q.1.1) + 1) :=
    (Measurable.ite hS ((hF.comp h1).max (hF.comp hx)) (hF.comp h1)).add measurable_const
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} =
      {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (if q.1.2.1 = true
          then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1)
          else (problemClass n).F z q.1.1) + 1
        ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step
            (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))))} ∪
      {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (algorithm1 n).query ((algorithm1 n).step
            (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) = bitstringCompl z.val} := by
    ext q
    rfl
  rw [hset]
  exact MeasurableSet.union (measurableSet_le hV (hF.comp hnext)) (hnext (measurableSet_singleton _))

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
  have pm : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      {f : α → β} {g : α → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro α β γ _ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hF : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm1_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) :=
    (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp hΦ)
  exact hnext (measurableSet_singleton _)

-- ==================== Stage 23 ====================

lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s _ hpos u hu
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  rw [hg] at hpos
  rw [hg, hg]
  have hu' : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) ∨ (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val := hu
  clear hu
  have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
  generalize hs' : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) = s' at hu' hinit ⊢
  have hsne : ¬ s.1 = bitstringCompl z.val := by
    intro h
    unfold potential1_fun at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact max_le a1 b1
    · exact a1
  have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
    unfold potential1_fun
    rw [if_neg hsne]
  rw [hgs]
  unfold ε1
  by_cases hq : s'.1 = bitstringCompl z.val
  · have h0 : potential1_fun n z s' = 0 := by
      unfold potential1_fun
      rw [if_pos hq]
    rw [h0]
    have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        = (((n:ℝ) + (param_k:ℝ)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
    rw [he]
    exact div_nonneg (by linarith) hD.le
  · have hup : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z s'.1 := by
      rcases hu' with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨c0, c1⟩ := hF s'.1
    obtain ⟨d0, d1⟩ := hF s'.2.2.1
    have hgs' : potential1_fun n z s' = (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hq, if_pos hinit]
    rw [hgs']
    have hm : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
    have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        - (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) = ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
    have hnn : 0 ≤ ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := div_nonneg (by linarith) hD.le
    linarith

-- ==================== Stage 24 ====================

lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  -- reachable invariant: once initialised, the stored fitness is the true fitness of the stored best
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- monotonicity: from a reachable non-optimal state the potential never increases
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → 0 < potential1_fun n z s →
      ∀ u, potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ potential1_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential1_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hsne]
    have e2 : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc]
          exact max_le (le_refl _) (by rw [← hi]; exact le_of_lt hc)
        · rw [if_neg hc]
          exact max_le (by rw [← hi]; exact not_lt.mp hc) (le_refl _)
      · rw [if_neg hb, if_neg hb]
    have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
        unfold potential1_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential1_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  exact absurd hlt (not_lt.mpr (mono s hr hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  -- reachable invariant: once initialised, the stored fitness is the true fitness of the stored best
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- monotonicity: from a reachable non-optimal state the potential never increases
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → 0 < potential1_fun n z s →
      ∀ u, potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ potential1_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential1_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hsne]
    have e2 : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc]
          exact max_le (le_refl _) (by rw [← hi]; exact le_of_lt hc)
        · rw [if_neg hc]
          exact max_le (by rw [← hi]; exact not_lt.mp hc) (le_refl _)
      · rw [if_neg hb, if_neg hb]
    have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
        unfold potential1_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential1_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  have heps : 0 < ε1 n := by
    unfold ε1
    positivity
  have hm := mono s hr hpos u
  exfalso
  linarith

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s _ u hu
  have hu' : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val := hu
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  rw [hg]
  unfold potential1_fun
  rw [if_pos hu']

-- ==================== Stage 25 ====================

lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s hr hpos
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hk2 : 2 ≤ param_k := two_le_param_k
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  -- onemax counts the true bits
  have O1 : ∀ x : Bitstring n,
      onemax x = ((Finset.univ.filter (fun m => getBit x m = true)).card : ℝ) := by
    intro x
    unfold onemax
    first
      | rw [Finset.natCast_card_filter]
      | (rw [Finset.card_filter]; push_cast)
    apply Finset.sum_congr rfl
    intro i _
    rcases Bool.eq_false_or_eq_true (getBit x i) with h | h <;> simp [h, bool_to_real]
  -- reachable invariant
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- the parent B and the clamped rate c used by this step (independent of the draw)
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (s.2.2.2.2 * (1 + 1 / (n:ℝ)))) else 1 / ((n:ℝ) + 2))) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    refine le_min ?_ (le_max_left _ _)
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 4) := by
    rw [hc]
    exact min_le_left _ _
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h24 : 2 / ((n:ℝ) + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    linarith
  -- held value equals the fitness of the parent
  have held : (problemClass n).F z B = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
    rw [hB]
    by_cases hb : s.2.1 = true
    · have hi := inv s hr hb
      rw [if_pos hb, if_pos hb]
      by_cases hcc : (problemClass n).F z s.1 > s.2.2.2.1
      · rw [if_pos hcc]
        exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
      · rw [if_neg hcc]
        exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
    · rw [if_neg hb, if_neg hb]
  -- the measure is finite (total mass 1)
  have hbox : {ω | rand 0 ω ∈ randBox ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)}
      = Set.univ := by
    ext ω
    simp [randBox]
  have huniv : μ Set.univ = 1 := by
    have h1 := h_rand.2.2 0 ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)
    rw [hbox] at h1
    rw [h1]
    simp
  have hfin : ∀ S : Set Ω, μ S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  -- product lower bound for any mask of weight ≤ k
  have prodbound : ∀ T : Bitstring n,
      (Finset.univ.filter (fun m => getBit T m = true)).card ≤ param_k →
      pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro T hw
    have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
    have ha1 : 1 / ((n:ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hb0 : (0:ℝ) ≤ 1 - 2 / ((n:ℝ) + 4) := by linarith
    have hb1 : 1 - 2 / ((n:ℝ) + 4) ≤ 1 := by
      have : (0:ℝ) ≤ 2 / ((n:ℝ) + 4) := by positivity
      linarith
    have h1 : ∏ m : Fin n, (if getBit T m = true then 1 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 4))
        ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
      apply Finset.prod_le_prod
      · intro m _
        split_ifs
        · exact ha0
        · exact hb0
      · intro m _
        split_ifs
        · exact hca
        · linarith
    have h2 : ∏ m : Fin n, (if getBit T m = true then 1 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 4))
        = (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h3 : (1 / ((n:ℝ) + 2)) ^ param_k
        ≤ (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card :=
      pow_le_pow_of_le_one ha0 ha1 hw
    have hw' : (Finset.univ.filter (fun m => ¬ getBit T m = true)).card ≤ (n:ℕ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun m => ¬ getBit T m = true)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have h4 : (1 - 2 / ((n:ℝ) + 4)) ^ (n:ℕ)
        ≤ (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
      pow_le_pow_of_le_one hb0 hb1 hw'
    have hr1 : (1:ℝ) < ((n:ℝ) + 4) / 2 := by linarith
    have hx := exp_neg_le_pow_one_sub_inv (((n:ℝ) + 4) / 2) hr1 (n:ℕ)
    rw [one_div_div] at hx
    have hle2 : ((n:ℕ):ℝ) / (((n:ℝ) + 4) / 2 - 1) ≤ 2 := by
      rw [div_le_iff (by linarith)]
      linarith
    have h5 : Real.exp (-2) ≤ (1 - 2 / ((n:ℝ) + 4)) ^ (n:ℕ) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hx
    unfold pGood1
    calc (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
        ≤ (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
          mul_le_mul h3 (le_trans h5 h4) (Real.exp_pos _).le (pow_nonneg ha0 _)
      _ = _ := h2.symm
      _ ≤ _ := h1
  -- complement bits
  have hcb_bit : ∀ m, getBit (bitstringCompl z.val) m = !getBit z.val m := by
    intro m
    have h := congrArg (fun w => getBit w m) (xor_complement z.val)
    simp only [getBit_xorBitstring, all_ones_bitstring_i] at h
    revert h
    generalize getBit (bitstringCompl z.val) m = p
    generalize getBit z.val m = q
    cases p <;> cases q <;> simp
  -- the combinatorial core: an improving (or optimal) target of weight ≤ k
  have hex : ∃ T : Bitstring n,
      ((if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z (xorBitstring B T) ∨ xorBitstring B T = bitstringCompl z.val) ∧
      pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin n))) (fun m => getBit (xorBitstring B z.val) m = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    by_cases hj : onemax (xorBitstring B z.val) < (((n:ℕ) - param_k : ℕ) : ℝ)
    · -- CASE A: slope region, flip one wrong bit
      have hjc : (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
          < (n:ℕ) - param_k := by
        rw [O1] at hj
        exact_mod_cast hj
      obtain ⟨i, hi⟩ : ∃ i, getBit (xorBitstring B z.val) i = false := by
        by_contra hne
        push_neg at hne
        have hall : Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)
            = Finset.univ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases h : getBit (xorBitstring B z.val) m
          · exact absurd h (hne m)
          · rfl
        rw [hall, Finset.card_univ, Fintype.card_fin] at hjc
        omega
      refine ⟨xorBitstring B (flipBit B i), ?_, ?_⟩
      · left
        rw [xor_bitstring_xxy, held.symm, obj_F_eq, obj_F_eq, xor_flipBit]
        have hfl : Finset.univ.filter (fun m => getBit (flipBit (xorBitstring B z.val) i) m = true)
            = insert i (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hm : m = i
          · subst hm
            rw [getBit_flipBit_same, hi]
            simp
          · rw [getBit_flipBit_ne _ i m (Ne.symm hm)]
            simp [hm]
        have hnotin : i ∉ Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true) := by
          intro hmem
          rw [Finset.mem_filter, hi] at hmem
          exact Bool.false_ne_true hmem.2
        have hcard : (Finset.univ.filter
            (fun m => getBit (flipBit (xorBitstring B z.val) i) m = true)).card
            = (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card + 1 := by
          rw [hfl]
          first
            | exact Finset.card_insert_of_not_mem hnotin
            | exact Finset.card_insert_of_notMem hnotin
        unfold value_v
        rw [O1, O1, hcard]
        have hle1 : (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
            + 1 : ℕ) : ℝ) ≤ (((n:ℕ) - param_k : ℕ) : ℝ) := by
          exact_mod_cast hjc
        have hle0 : (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
            : ℕ) : ℝ) ≤ (((n:ℕ) - param_k : ℕ) : ℝ) := by
          have : (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
              ≤ (n:ℕ) - param_k := le_of_lt hjc
          exact_mod_cast this
        rw [if_pos (Or.inl hle1), if_pos (Or.inl hle0)]
        push_cast
        linarith
      · apply prodbound
        have hfilt : Finset.univ.filter (fun m => getBit (xorBitstring B (flipBit B i)) m = true)
            = {i} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [getBit_xorBitstring]
          by_cases hm : m = i
          · subst hm
            rw [getBit_flipBit_same]
            simp
          · rw [getBit_flipBit_ne B i m (Ne.symm hm)]
            simp [hm]
        rw [hfilt, Finset.card_singleton]
        omega
    · -- CASE B: jump straight to the optimum (weight n - onemax ≤ k)
      refine ⟨xorBitstring B (bitstringCompl z.val), Or.inr (xor_bitstring_xxy _ _), ?_⟩
      apply prodbound
      have hfilt : Finset.univ.filter
          (fun m => getBit (xorBitstring B (bitstringCompl z.val)) m = true)
          = Finset.univ.filter (fun m => ¬ getBit (xorBitstring B z.val) m = true) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [getBit_xorBitstring, getBit_xorBitstring, hcb_bit]
        generalize getBit B m = p
        generalize getBit z.val m = q
        cases p <;> cases q <;> simp
      rw [hfilt]
      have hj' : (((n:ℕ) - param_k : ℕ) : ℝ)
          ≤ (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card : ℕ) : ℝ) := by
        rw [← O1]
        exact not_lt.mp hj
      have hj'' : (n:ℕ) - param_k
          ≤ (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card := by
        exact_mod_cast hj'
      omega
  obtain ⟨T, hT1, hT2⟩ := hex
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Good1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s)))) ∨ (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val
    rw [hq, hω']
    exact hT1
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  calc pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hT2
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ pGood1 n := by
    unfold pGood1
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; linarith)
    | (simp only [measure_empty, ENNReal.toReal_zero]; linarith)
    | (simp; linarith)
    | simp

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ ε1 n * (pGood1 n / 4) := by
    unfold ε1 pGood1
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; exact hp)
    | (simp only [measure_empty, ENNReal.toReal_zero]; exact hp)
    | (simp; unfold ε1 pGood1; positivity)
    | simp

-- ==================== Stage 26 ====================

lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (s.2.2.2.2 * (1 + 1 / (n:ℝ)))) else 1 / ((n:ℝ) + 2))) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    refine le_min ?_ (le_max_left _ _)
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 4) := by
    rw [hc]
    exact min_le_left _ _
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h24 : 2 / ((n:ℝ) + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    linarith
  have hbox : {ω | rand 0 ω ∈ randBox ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)}
      = Set.univ := by
    ext ω
    simp [randBox]
  have huniv : μ Set.univ = 1 := by
    have h1 := h_rand.2.2 0 ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)
    rw [hbox] at h1
    rw [h1]
    simp
  have hfin : ∀ S : Set Ω, μ S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  -- every per-bit factor is at least 1/(n+2)
  have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
  have hsmall1 : 1 / ((n:ℝ) + 2) ≤ 1 / 3 := by
    rw [div_le_div_iff (by positivity) (by norm_num)]
    linarith
  have hsmall2 : 2 / ((n:ℝ) + 4) ≤ 2 / 5 := by
    rw [div_le_div_iff (by positivity) (by norm_num)]
    linarith
  have hfac : ∀ T : Bitstring n,
      (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro T
    have h1 : ∏ _m : Fin n, (1 / ((n:ℝ) + 2))
        ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
      apply Finset.prod_le_prod
      · intro m _
        exact ha0
      · intro m _
        split_ifs
        · exact hca
        · linarith
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  set T : Bitstring n := xorBitstring B (bitstringCompl z.val) with hT
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Jump1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val
    rw [hq, hω', hT, xor_bitstring_xxy]
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  unfold pj1
  calc (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hfac T
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

-- ==================== Stage 27 ====================

theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  exact runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1
    h_rand.2.1
    (problemClass n) z (algorithm1 n) (potential1 n)
    (ε1 n) (pGood1 n)
    (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
    (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
    (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
    (Good1_improves n n_gt_two z)
    (Worsen1_worsens n n_gt_two z)
    (BigWorsen1_bigworsens n n_gt_two z)
    (Jump1_jumps n n_gt_two z)
    (pj1 n) (pj1_pos n n_gt_two) (pj1_lt_one n n_gt_two)
    (Good1_mass n n_gt_two z rand h_rand)
    (Worsen1_mass n n_gt_two z rand h_rand)
    (BigWorsen1_mass n n_gt_two z rand h_rand)
    (Jump1_mass n n_gt_two z rand h_rand)