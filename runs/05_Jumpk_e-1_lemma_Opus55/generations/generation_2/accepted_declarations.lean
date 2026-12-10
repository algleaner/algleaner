-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- ==================== Stage 0 ====================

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

-- ==================== Stage 1 ====================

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

-- ==================== Stage 2 ====================

lemma algorithm2_step_meas (n : PNat) : Measurable (algorithm2_step n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ → β}
      {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hxor : Measurable (fun p : Bitstring n × Bitstring n => xorBitstring p.1 p.2) := by
    first
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.2.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.2.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hf' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hrand : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ => p.1) :=
    measurable_fst
  have hS1 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ | p.2.1.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hS2 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ |
      p.2.2 > p.2.1.2.2.2} :=
    measurableSet_lt hfx hf'
  have hbest : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2 then p.2.1.1 else p.2.1.2.2.1)
      else p.2.1.1) :=
    Measurable.ite hS1 (Measurable.ite hS2 hq hx) hq
  have hfit : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2 then p.2.2 else p.2.1.2.2.2)
      else p.2.2) :=
    Measurable.ite hS1 (Measurable.ite hS2 hf' hfx) hf'
  have hrate : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ =>
      if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2 then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2))
      else 1 / ((n:ℝ) + 2)) :=
    Measurable.ite hS1 (Measurable.ite hS2 measurable_const measurable_const) measurable_const
  have hclamp : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ =>
      ENNReal.ofReal (if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2 then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2))
      else 1 / ((n:ℝ) + 2))) :=
    ENNReal.measurable_ofReal.comp hrate
  have hbias : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ =>
      (fun _ : Fin n => ENNReal.ofReal (if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2 then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2))
      else 1 / ((n:ℝ) + 2)))) :=
    measurable_pi_lambda _ (fun _ => hclamp)
  have hmask := measurable_rand_bits_of_rand2_vec_joint n hbias hrand
  have hquery := hxor.comp (pm hbest hmask)
  unfold algorithm2_step
  dsimp only
  exact pm hquery (pm measurable_const (pm hbest hfit))

-- ==================== Stage 3 ====================

lemma algorithm2_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg2State n)
    (hreach : ReachableState (algorithm2_init n) (algorithm2_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm2_query n (algorithm2_step n (rand, state, f)) = x := by
  obtain ⟨q, b, xb, fx⟩ := state
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  cases b
  · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
    unfold algorithm2_query algorithm2_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  · refine ⟨rand_of_bitstring n (xorBitstring xb x), fx, ?_⟩
    unfold algorithm2_query algorithm2_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)

-- ==================== Stage 4 ====================

lemma algorithm2_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg2State n,
    ReachableState (algorithm2_init n) (algorithm2_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm2_query n (algorithm2_step n (rand1, state, f)) ≠
    algorithm2_query n (algorithm2_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, b, xb, fx⟩ := state
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ B : Bitstring n,
      xorBitstring B (all_zeros_bitstring n) ≠ xorBitstring B (all_ones_bitstring n) := by
    intro B h
    have h2 := congrArg (fun y => xorBitstring B y) h
    simp only [xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm2_query algorithm2_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i
       dsimp only
       apply ENNReal.ofReal_lt_one.mpr
       split_ifs <;> (rw [div_lt_one (by positivity)]; linarith))

-- ==================== Stage 5 ====================

lemma algorithm2_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg2State n, ∃ f : ℝ,
  ReachableState (algorithm2_init n) (algorithm2_step n) state ∧
  algorithm2_query n (algorithm2_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse' n (all_zeros_bitstring n)]
  unfold algorithm2_query algorithm2_step algorithm2_init
  dsimp only
  rw [rand_inverse_vec]
  · rw [rand_inverse' n (all_ones_bitstring n)]
    first
      | simp [xor_bitstring_all_zeros, all_ones_ne_all_zeros]
      | (simp [xor_bitstring_all_zeros]; exact all_ones_ne_all_zeros n)
  · intro i
    dsimp only
    apply ENNReal.ofReal_lt_one.mpr
    split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)

-- ==================== Stage 6 ====================

lemma algorithm2_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg2State n,
    ReachableState (algorithm2_init n) (algorithm2_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm2_query n (algorithm2_step n (rand', algorithm2_step n (rand, state, f1), f))
      ≠ algorithm2_query n (algorithm2_step n (rand', algorithm2_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hinit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg2State n) (f : ℝ),
      (algorithm2_step n (rand, s, f)).2.1 = true := by
    intro rand s f; rfl
  have hbest : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg2State n) (f : ℝ),
      (algorithm2_step n (rand, s, f)).2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
    intro rand s f; rfl
  have hfit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg2State n) (f : ℝ),
      (algorithm2_step n (rand, s, f)).2.2.2
        = (if s.2.1 = true then (if f > s.2.2.2 then f else s.2.2.2) else f) := by
    intro rand s f; rfl
  have hR0 : ∀ (s : Alg2State n) (f : ℝ),
      algorithm2_query n (algorithm2_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f))
        = (if s.2.1 = true then (if f > s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
    intro s f
    unfold algorithm2_query algorithm2_step
    dsimp only
    rw [rand_inverse_vec]
    · first
        | exact xor_bitstring_all_zeros _
        | simp [xor_bitstring_all_zeros]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  have e1 : (algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).1
        = all_zeros_bitstring n := by
    unfold algorithm2_step algorithm2_init
    dsimp only
    rw [rand_inverse_vec]
    · simp only [rand_inverse']
      simp [xor_bitstring_self]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  have e2 : (algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.1 = true :=
    hinit _ _ _
  have e3 : (algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.1
        = all_ones_bitstring n := by
    rw [hbest]
    unfold algorithm2_init
    simp only [rand_inverse']
    simp
  have e4 : (algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.2 = 0 := by
    rw [hfit]
    unfold algorithm2_init
    simp
  have hreach : ReachableState (algorithm2_init n) (algorithm2_step n)
      (algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) :=
    ReachableState.next _ _ (ReachableState.base _)
  generalize hs : algorithm2_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm2_init n (rand_of_bitstring n (all_ones_bitstring n)), 0) = s1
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

lemma algorithm2_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg2State n,
  algorithm2_query n s1 = algorithm2_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg2State n => s.2.1) h
  simp at h2

-- ==================== Stage 8 ====================

def Alg2State_ms    (n : PNat) : MeasurableSpace (Alg2State n) := Prod.instMeasurableSpace

def Alg2State_ts    (n : PNat) : TopologicalSpace (Alg2State n) := instTopologicalSpaceProd

def Alg2State_pms   (n : PNat) : PseudoMetrizableSpace (Alg2State n) := pseudoMetrizableSpace_prod

def Alg2State_borel (n : PNat) : BorelSpace (Alg2State n) := Prod.borelSpace

def Alg2State_sct   (n : PNat) : SecondCountableTopology (Alg2State n) := instSecondCountableTopologyProd

-- ==================== Stage 9 ====================

lemma algorithm2_init_meas (n : PNat) : Measurable (algorithm2_init n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) → β} {g : (ℕ → Set.Icc (0:ℝ) 1) → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  unfold algorithm2_init
  exact pm (measurable_rand_bits_of_rand2 n (1/2))
    (pm measurable_const (pm measurable_const measurable_const))

-- ==================== Stage 10 ====================

lemma algorithm2_query_meas (n : PNat) : Measurable (algorithm2_query n) := by
  unfold algorithm2_query
  exact measurable_fst

-- ==================== Stage 11 ====================

noncomputable abbrev algorithm2 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg2State n
  instMState   := Alg2State_ms n
  instTState   := Alg2State_ts n
  instPMState  := Alg2State_pms n
  instBState   := Alg2State_borel n
  instSCTState := Alg2State_sct n
  query        := algorithm2_query n
  ms_query     := algorithm2_query_meas n
  init         := algorithm2_init n
  ms_init      := algorithm2_init_meas n
  step         := algorithm2_step n
  ms_step      := algorithm2_step_meas n

theorem algorithm2_type (n : PNat) :
    ((algorithm2 n : BlackBoxAlgorithm (Bitstring n)) = algorithm2 n) ∧
    ((algorithm2 n).State = Alg2State n) ∧
    ((algorithm2 n).query = algorithm2_query n) ∧
    ((algorithm2 n).step  = algorithm2_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================

-- @design_rationale_start
-- ```lean4
-- /- potential_proposals
-- 
-- Notation. F := (problemClass n).F z (F x = value_v n (xorBitstring x z.val), obj_F_eq);
-- M := (n:ℝ) + (param_k:ℝ) (optimal value, F (bitstringCompl z.val) = k + n); opt := bitstringCompl z.val.
-- State s = (q, isInit, best, fbest): s.1 = q (query), s.2.1 = isInit, s.2.2.1 = best [LEARNED],
-- s.2.2.2 = fbest [LEARNED].
-- Held value  V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1.
-- Burst flag  B s   := if s.2.1 = true then (if F s.1 > s.2.2.2 then 0 else 1) else 0
--    (B s = 1 exactly when the NEXT draw of the step is a burst, i.e. the current query did not
--     strictly beat the stored fitness).
-- Range facts (true but not given; derived from value_v as in generation 1): 0 ≤ F x ≤ M, and
-- F x ∈ ℤ (it is k + #ones or n − #ones), so a strict increase of F is ≥ 1.
-- 
-- ──────────────── CANDIDATE 1 ────────────────
--   g z s = if s.1 = opt then 0 else (2 * (M + 1) - 2 * V z s - B s) / (2 * (M + 1))
--   state components read: q, isInit, best [LEARNED] (through F), fbest [LEARNED] (in the burst flag).
--   R1 OPT-IFF: (→) if s.1 = opt, the query is optimal by obj_optimality; otherwise the numerator is
--      ≥ 2(M+1) − 2M − 1 = 1 > 0 (V ≤ M, B ≤ 1), so g > 0, contradicting g ≤ 0.
--      (←) optimal query ⇒ s.1 = opt (obj_optimality) ⇒ g = 0 (if_pos). Valid for every s and n.
--   R2 BOUNDS: numerator ∈ [1, 2(M+1)] off the optimum (V ≥ 0, B ≥ 0), denominator 2(M+1) > 0.
--   R3 MEASURABILITY: guards s.1 = c (countable), s.2.1 = true (Bool), F s.1 > s.2.2.2 (ℝ comparison);
--      leaves F z ∘ projection, max, constants.
--   R4 DRIFT: with the reachable invariant fbest = F best: for s' = step(u, s, F q), V(s') = max(F q', V s)
--      and B(s') = 0 iff F q' > V s. Hence from a non-optimal reachable s:
--        · F q' ≥ V s + 1 (improvement): numerator of s' ≤ 2(M+1) − 2V − 2 ≤ num(s) − 1;
--        · F q' ≤ V s: V' = V, B' = 1, numerator 2(M+1) − 2V − 1 = num(s) − (1 − B s):
--          a drop of one half-unit if B s = 0, no change if B s = 1;
--        · q' = opt: g' = 0.
--      So g never increases (Worsen = ∅, using integrality for the band V < F q' < V+1), and drops by
--      ε2 = 1/(2(M+1)) on: every draw from B = 0 states; improving draws from B = 1 states, which use
--      rate 2/(n+2): mass ≥ (2/(n+2))^k e^(−2). Order: ε2·pGood2 = 2^(k−1)·ε1·pGood1.
--   R5 FINE-GRAINED: on problemWitness n, s = (all_zeros, false, all_zeros, 0): q ≠ all_ones = opt,
--      V = F 0 = k, B = 0, g = (2(n+k+1) − 2k)/(2(n+k+1)) = (n+1)/(n+k+1) ∈ (0,1). Point: all_zeros.
-- 
-- ──────────────── CANDIDATE 2 ────────────────
--   Critique of #1: the burst discount reads the STORED fbest, so the invariant fbest = F best is needed
--   both for monotonicity and for the burst flag of the successor state; also it needs integrality.
--   Variant: g z s = if s.1 = opt then 0 else (2(M+1) − 2 V z s − B' s)/(2(M+1)) with
--   B' s := if s.2.1 = true then (if F s.1 > F s.2.2.1 then 0 else 1) else 0 (true fitness in the flag).
--   R1/R2/R3/R5: as #1. R4: on reachable states B' = B (invariant), same constants; on unreachable
--   states it no longer matches the step's actual rate, which is harmless but makes the step/potential
--   link less direct; no proof is saved (the invariant is still needed for V(s') ≥ V(s)). Kept as #2.
-- 
-- ──────────────── CANDIDATE 3 ────────────────
--   Critique of #1/#2: the half-unit discount halves ε. A finer weighting (discount β ∈ (0,1) instead of
--   1/2 of a level) gives ε = β/(M+1) at B=0 states but the improvement drop from B=1 states is
--   (1 − β)/(M+1) + … ≥ … ; the minimum is maximised at β = 1/2, so no gain. Alternatively counting
--   consecutive failures (unbounded) would need a stored counter the algorithm does not have.
--   g = if s.1 = opt then 0 else ((M+1) − V − β B)/(M+1): R1–R3, R5 fine; R4 gives ε = min(β, 1−β)/(M+1)
--   ≤ #1's. Rejected as dominated.
-- 
-- RANKED SHORTLIST (emit to ledger):
--   1. Candidate 1 — ε2 = 1/(2(n+k+1)), pGood2 = (2/(n+2))^k e^(−2), pj2 = (1/(n+2))^n; Worsen = ∅.
--   2. Candidate 2 — same constants, flag through true fitness; no gain.
--   (Candidate 3 dominated.)
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================

noncomputable def potential2_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm2 n).State) : ℝ :=
  if state.1 = bitstringCompl z.val then 0
  else (2 * ((n:ℝ) + (param_k:ℝ) + 1)
          - 2 * (if state.2.1 = true
                 then max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
                 else (problemClass n).F z state.1)
          - (if state.2.1 = true
             then (if (problemClass n).F z state.1 > state.2.2.2 then (0:ℝ) else 1)
             else 0))
        / (2 * ((n:ℝ) + (param_k:ℝ) + 1))

lemma potential2_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    potential2_fun n z s ≥ 0 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : 0 ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ∧ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact ⟨le_trans a0 (le_max_left _ _), max_le a1 b1⟩
    · exact ⟨a0, a1⟩
  have hB : 0 ≤ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ∧ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  obtain ⟨v0, v1⟩ := hV
  obtain ⟨c0, c1⟩ := hB
  unfold potential2_fun
  by_cases h : s.1 = bitstringCompl z.val
  · rw [if_pos h]
    all_goals norm_num
  · rw [if_neg h]
    apply div_nonneg <;> linarith

lemma potential2_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    potential2_fun n z s ≤ 1 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : 0 ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ∧ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact ⟨le_trans a0 (le_max_left _ _), max_le a1 b1⟩
    · exact ⟨a0, a1⟩
  have hB : 0 ≤ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ∧ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  obtain ⟨v0, v1⟩ := hV
  obtain ⟨c0, c1⟩ := hB
  unfold potential2_fun
  by_cases h : s.1 = bitstringCompl z.val
  · rw [if_pos h]
    all_goals norm_num
  · rw [if_neg h]
    rw [div_le_one (by linarith)]
    linarith

-- ==================== Stage 14 ====================

lemma potential2_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    (potential2_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm2 n).query s)) := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hq : (algorithm2 n).query s = s.1 := rfl
  rw [hq, obj_optimality]
  constructor
  · intro h
    by_contra hne
    unfold potential2_fun at h
    rw [if_neg hne] at h
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hB : (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hpos : 0 < (2 * ((n:ℝ) + (param_k:ℝ) + 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0))
        / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
      apply div_pos <;> linarith
    linarith
  · intro h
    unfold potential2_fun
    rw [if_pos h]

-- ==================== Stage 15 ====================

lemma potential2_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm2 n).State,
    0 < potential2_fun n z s ∧ potential2_fun n z s < 1 := by
  refine ⟨problemWitness n, (all_zeros_bitstring n, false, all_zeros_bitstring n, 0), ?_⟩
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
  unfold potential2_fun
  dsimp only
  rw [if_neg hne, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
  first
    | rw [hF0]
    | (rw [obj_F_eq] at hF0; rw [hF0])
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith

-- ==================== Stage 16 ====================

lemma potential2_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential2_fun n z) := by
  intro z
  have hFm : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have h1 : Measurable (fun s : Alg2State n => s.1) := measurable_fst
  have hb : Measurable (fun s : Alg2State n => s.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun s : Alg2State n => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hfb : Measurable (fun s : Alg2State n => s.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hS1 : MeasurableSet {s : Alg2State n | s.1 = bitstringCompl z.val} :=
    h1 (measurableSet_singleton _)
  have hS2 : MeasurableSet {s : Alg2State n | s.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hS3 : MeasurableSet {s : Alg2State n | (problemClass n).F z s.1 > s.2.2.2} :=
    measurableSet_lt hfb (hFm.comp h1)
  have hV : Measurable (fun s : Alg2State n =>
      if s.2.1 = true
      then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
      else (problemClass n).F z s.1) :=
    Measurable.ite hS2 ((hFm.comp h1).max (hFm.comp hx)) (hFm.comp h1)
  have hB : Measurable (fun s : Alg2State n =>
      if s.2.1 = true
      then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1)
      else 0) :=
    Measurable.ite hS2 (Measurable.ite hS3 measurable_const measurable_const) measurable_const
  have hg : Measurable (fun s : Alg2State n =>
      if s.1 = bitstringCompl z.val then (0:ℝ)
      else (2 * ((n:ℝ) + (param_k:ℝ) + 1)
          - 2 * (if s.2.1 = true
                 then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
                 else (problemClass n).F z s.1)
          - (if s.2.1 = true
             then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1)
             else 0))
        / (2 * ((n:ℝ) + (param_k:ℝ) + 1))) :=
    Measurable.ite hS1 measurable_const
      (((measurable_const.sub (measurable_const.mul hV)).sub hB).div_const _)
  exact hg

-- ==================== Stage 17 ====================

noncomputable def potential2 (n : PNat) : Potential (problemClass n) (algorithm2 n) where
  g          := potential2_fun n
  measurable := potential2_measurable n
  nonneg     := potential2_nonneg n
  ub         := potential2_ub n
  opt        := potential2_fun_opt n

theorem potential2_type (n : PNat) (n_gt_two : 2 < n) :
    (potential2 n : Potential (problemClass n) (algorithm2 n)) = potential2 n := by
  rfl

-- ==================== Stage 18 ====================

-- @design_rationale_start
-- ```lean4
-- /- drift_design
-- 
-- Notation (fixed z; F := (problemClass n).F z; k := (param_k:ℝ); M := (n:ℝ) + k; opt := bitstringCompl z.val).
--   V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1                       (held value)
--   B z s := if s.2.1 = true then (if F s.1 > s.2.2.2 then 0 else 1) else 0                   (burst flag)
--   next s u := (algorithm2 n).step (u, s, F ((algorithm2 n).query s));  q' s u := (algorithm2 n).query (next s u)
--   best' s := if s.2.1 = true then (if F s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1
--   c s     := if s.2.1 = true then (if F s.1 > s.2.2.2 then 1/(n+2) else 2/(n+2)) else 1/(n+2)
--   q' s u = xorBitstring (best' s) (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (c s)) u).
--   NOTE c s = 2/(n+2) iff B z s = 1, and c s = 1/(n+2) iff B z s = 0.
-- 
-- 1. RECALL.
--    g z s = potential2_fun n z s = if s.1 = opt then 0 else (2(M+1) − 2 V z s − B z s) / (2(M+1)).
--    [LEARNED] components read: bestSoFar (through F) and bestFitnessSoFar (in B).
--    Sampler: per-bit rand_bits_of_rand2_vec with a constant-across-bits rate c s ∈ {1/(n+2), 2/(n+2)},
--    composed as xorBitstring (best' s) mask.
--    (INV) ReachableWith F (algorithm2 n) s → s.2.1 = true → s.2.2.2 = F s.2.2.1   (induction, as in gen 1)
--    (HELD) for reachable s: F (best' s) = V z s, and the next state's stored fitness (next s u).2.2.2 = V z s.
--    (INT) F is integer-valued: F x = k + #ones(x⊕z) or n − #ones(x⊕z) (onemax x = #true bits, proved
--          from onemax = ∑ bool_to_real); hence F x > F y → F x ≥ F y + 1.
--    Consequences for s' = next s u (s reachable): s'.2.1 = true, V z s' = max (F q') (V z s),
--    B z s' = if F q' > V z s then 0 else 1.
-- 
-- 2. GOOD SET AND ε2.
--    Good2 n z s = {u | V z s + 1 ≤ F (q' s u) ∨ q' s u = opt ∨ (B z s = 0 ∧ F (q' s u) ≤ V z s)}
--    ε2 n = 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1))
--    WHY (reachable s with g z s > 0, so s.1 ≠ opt and g z s = N(s)/(2(M+1)), N(s) = 2(M+1) − 2V − B ≥ 1):
--      • q' = opt: g z s' = 0 ≤ g z s − ε2 because N(s) ≥ 1.
--      • V + 1 ≤ F q' (q' ≠ opt): V' ≥ F q' ≥ V + 1, B' ≥ 0, so N(s') ≤ 2(M+1) − 2V − 2 ≤ N(s) − 1.
--      • B z s = 0 and F q' ≤ V (q' ≠ opt): by HELD V' = V and B' = 1 (F q' ≤ V = stored fitness of s'),
--        so N(s') = 2(M+1) − 2V − 1 = N(s) − 1.
--      In every case g drops by ≥ 1/(2(M+1)) = ε2. Needs INV/HELD (third case), no integrality.
--    Worst case: uniform ε2; the worst-case mass is at burst states (below).
-- 
-- 3. pGood2.
--    pGood2 n = (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
--    For reachable s with g z s > 0, let b = best' s, y = b ⊕ z, j = onemax y (= #ones y), c = c s.
--    Kept bits: 1 − c ≥ 1 − 2/(n+2) = n/(n+2); (1 − 2/(n+2))^n ≥ exp(−2) by exp_neg_le_pow_one_sub_inv with
--    r = (n+2)/2 (r − 1 = n/2, n/(r−1) = 2).
--      CASE B z s = 0: the ZERO mask gives q' = b, F q' = F b = V (HELD) ≤ V → third disjunct. Its mass is
--        ∏ (1 − c) ≥ (1 − 2/(n+2))^n ≥ e^(−2) ≥ pGood2 (as (2/(n+2))^k ≤ 1).
--      CASE B z s = 1 (burst, c = 2/(n+2)): exactly generation 1's combinatorial core with a target mask of
--        weight w ≤ k: slope j < (n ∸ k): flip one zero bit of y (w = 1), F q' = k + j + 1 = V + 1 (first
--        disjunct); otherwise mask b ⊕ opt (w = n − j ≤ k), q' = opt (second disjunct). Mass
--        ∏ ≥ (2/(n+2))^w (n/(n+2))^(n−w) ≥ (2/(n+2))^k (1 − 2/(n+2))^n ≥ (2/(n+2))^k e^(−2).
--    Transfer to Good2 by measure_mono + ENNReal.toReal_mono (μ univ = 1 from the empty randBox).
--    Worst case: the burst state at the LOCAL OPTIMUM (w = k), or best'⊕z = 0 when n < k (w = n ≤ k).
-- 
-- 4. NEGATIVE SETS. Can g increase from a reachable non-optimal s? NO.
--    Worsen2 n z s = ∅, BigWorsen2 n z s = ∅.
--    Fact for 10g: for s' = next s u, either q' = opt (g' = 0), or F q' ≤ V (then V' = V, B' = 1 ≥ B, so
--    N(s') ≤ N(s)), or F q' > V, whence F q' ≥ V + 1 by INT (V = F b is an F value) and
--    N(s') ≤ 2(M+1) − 2V − 2 < N(s). So "a draw that increases g would contradict INT + HELD".
-- 
-- 5. JUMP SET AND pj2.
--    Jump2 n z s = {u | q' s u = opt}
--    pj2 n = (1 / ((n:ℝ) + 2)) ^ (n:ℕ)        (0 < pj2 < 1 since 1/(n+2) ≤ 1/3)
--    Every u ∈ Jump2: g z (next s u) = 0 by if_pos. Mass at EVERY state: mask b ⊕ opt; each factor ≥ 1/(n+2)
--    (c ≥ 1/(n+2); 1 − c ≥ n/(n+2) ≥ 1/(n+2)), so ≥ (1/(n+2))^n. No invariant needed.
-- 
-- 6. SPEEDUP CERTIFICATE (vs algorithm1: ε1 = 1/(n+k+1), pGood1 = (1/(n+2))^k e^(−2)).
--    ε2 n * pGood2 n = 2^k (1/(n+2))^k e^(−2) / (2(n+k+1)) = 2^(k−1) · ε1 n · pGood1 n.
--    δ = 1/2, n0 = 1: (1 + 1/2)·ε1·pGood1 < 2·ε1·pGood1 ≤ 2^(k−1)·ε1·pGood1 since k ≥ 2 and ε1·pGood1 > 0.
--    Holds for EVERY n — no crossover, no induction: (2/(n+2))^k = 2^k·(1/(n+2))^k (div_pow / mul_pow),
--    2^(k−1) ≥ 2 from two_le_param_k (pow_le_pow_right).
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good2/Jump2 as preimages under the measurable map q ↦ q' (step_meas ∘ (q.2, q.1, F(query q.1)))
--      combined with the measurable state functions V, B (Measurable.ite); unions/intersections of
--      measurableSet_le / singleton preimages; Worsen2/BigWorsen2 idiom (i).
--    10f: INV/HELD via induction on ReachableWith (needed for the B = 0 case).
--    10g: INV/HELD + INT (onemax = #true bits, value_v branches are integer casts).
--    10h: prob_rand_bits_vec_of_unif3_toReal; hps from c ∈ {1/(n+2), 2/(n+2)} ⊂ [0,1]; case on B;
--      generation-1 combinatorial core in the burst case; exp_neg_le_pow_one_sub_inv.
--    10i: same lemma, every factor ≥ 1/(n+2); no invariant.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================

noncomputable def ε2  (n : PNat) : ℝ := 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1))

noncomputable def pGood2  (n : PNat) : ℝ := (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)

noncomputable def pj2 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)

-- ==================== Stage 20 ====================

lemma eps2_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε2 n  := by
  unfold ε2
  positivity

lemma pGood2_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood2 n  := by
  unfold pGood2
  positivity

lemma pj2_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj2 n := by
  unfold pj2
  positivity

lemma pj2_lt_one (n : PNat) (n_gt_two : 2 < n) : pj2 n < 1 := by
  unfold pj2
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

lemma drift2_beats_drift1 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε1 n * pGood1 n) < ε2 n * pGood2 n := by
  refine ⟨1/2, by norm_num, 1, ?_⟩
  intro n _
  unfold ε1 pGood1 ε2 pGood2
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hP : 0 < 1 / ((n:ℝ) + (param_k:ℝ) + 1) * ((1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)) := by
    positivity
  have h2 : (2 / ((n:ℝ) + 2)) ^ param_k = (2:ℝ) ^ param_k * (1 / ((n:ℝ) + 2)) ^ param_k := by
    rw [← mul_pow]
    congr 1
    ring
  have hR : 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
      = (2:ℝ) ^ param_k / 2
        * (1 / ((n:ℝ) + (param_k:ℝ) + 1) * ((1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))) := by
    rw [h2]
    field_simp
    ring
  have hK : (4:ℝ) ≤ (2:ℝ) ^ param_k := by
    have h22 : (2:ℝ) ^ 2 ≤ (2:ℝ) ^ param_k := by
      first
        | exact pow_le_pow_right (by norm_num) two_le_param_k
        | exact pow_le_pow_right₀ (by norm_num) two_le_param_k
        | exact pow_right_mono₀ (by norm_num) two_le_param_k
    norm_num at h22
    linarith
  rw [hR]
  have h32 : (1 + 1/2 : ℝ) < (2:ℝ) ^ param_k / 2 := by linarith
  exact mul_lt_mul_of_pos_right h32 hP

-- ==================== Stage 21 ====================

noncomputable def Good2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))))
      ∨ (algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = bitstringCompl z.val
      ∨ ((if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) = 0 ∧ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))) ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) }

noncomputable def Worsen2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = bitstringCompl z.val }

-- ==================== Stage 22 ====================

lemma ms_Good2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good2 n z q.1} := by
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
  have hΦ : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm2_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (algorithm2 n).query ((algorithm2 n).step (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1)))) :=
    (algorithm2_query_meas n).comp ((algorithm2_step_meas n).comp hΦ)
  have h1 : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hfb : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.1.2.1 = true} := hb (measurableSet_singleton true)
  have hS3 : MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (problemClass n).F z q.1.1 > q.1.2.2.2} :=
    measurableSet_lt hfb (hF.comp h1)
  have hV : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (if q.1.2.1 = true then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1) else (problemClass n).F z q.1.1)) :=
    Measurable.ite hS ((hF.comp h1).max (hF.comp hx)) (hF.comp h1)
  have hB : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (if q.1.2.1 = true then (if (problemClass n).F z q.1.1 > q.1.2.2.2 then (0:ℝ) else 1) else 0)) :=
    Measurable.ite hS (Measurable.ite hS3 measurable_const measurable_const) measurable_const
  have hset : {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good2 n z q.1} =
      {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (if q.1.2.1 = true then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1) else (problemClass n).F z q.1.1) + 1 ≤ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1))))} ∪
      ({q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (algorithm2 n).query ((algorithm2 n).step (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1))) = bitstringCompl z.val} ∪
       ({q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (if q.1.2.1 = true then (if (problemClass n).F z q.1.1 > q.1.2.2.2 then (0:ℝ) else 1) else 0) = 0} ∩ {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1)))) ≤ (if q.1.2.1 = true then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1) else (problemClass n).F z q.1.1)})) := by
    ext q
    rfl
  rw [hset]
  exact MeasurableSet.union (measurableSet_le (hV.add measurable_const) (hF.comp hnext))
    (MeasurableSet.union (hnext (measurableSet_singleton _))
      (MeasurableSet.inter (hB (measurableSet_singleton 0)) (measurableSet_le (hF.comp hnext) hV)))

lemma ms_Worsen2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen2 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen2]

lemma ms_BigWorsen2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen2 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen2]

lemma ms_Jump2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump2 n z q.1} := by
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
  have hΦ : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm2_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (algorithm2 n).query ((algorithm2 n).step (q.2, q.1, (problemClass n).F z ((algorithm2 n).query q.1)))) :=
    (algorithm2_query_meas n).comp ((algorithm2_step_meas n).comp hΦ)
  exact hnext (measurableSet_singleton _)

-- ==================== Stage 23 ====================

lemma Good2_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u ∈ Good2 n z s,
        (potential2 n).g z
            ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))
          ≤ (potential2 n).g z s - ε2 n := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by linarith
  have hg : ∀ t, (potential2 n).g z t = potential2_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm2 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  intro s hr hpos u hu
  rw [hg] at hpos
  rw [hg, hg]
  have hu' : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))) ∨ (algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = bitstringCompl z.val
      ∨ ((if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) = 0 ∧ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))) ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) := hu
  clear hu
  -- facts about the post-step state (held value carried over)
  have hinit : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.1 = true := rfl
  have e1 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
      = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) := rfl
  have e2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
      = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
  have held1 : (problemClass n).F z ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
    rw [e2]
    by_cases hb : s.2.1 = true
    · have hi := inv s hr hb
      rw [if_pos hb, if_pos hb]
      by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
      · rw [if_pos hcc]
        exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
      · rw [if_neg hcc]
        exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
    · rw [if_neg hb, if_neg hb]
  have held2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
    rw [e1]
    by_cases hb : s.2.1 = true
    · have hi := inv s hr hb
      rw [if_pos hb, if_pos hb]
      by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
      · rw [if_pos hcc]
        exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
      · rw [if_neg hcc, hi]
        exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
    · rw [if_neg hb, if_neg hb]
  generalize hs' : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = s' at hu' hinit held1 held2 ⊢
  have hsne : ¬ s.1 = bitstringCompl z.val := by
    intro h
    unfold potential2_fun at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact max_le a1 b1
    · exact a1
  have hB : 0 ≤ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ∧ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  obtain ⟨c0, c1⟩ := hB
  have hgs : potential2_fun n z s = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
    unfold potential2_fun
    rw [if_neg hsne]
  rw [hgs]
  unfold ε2
  by_cases hq : s'.1 = bitstringCompl z.val
  · have h0 : potential2_fun n z s' = 0 := by
      unfold potential2_fun
      rw [if_pos hq]
    rw [h0]
    have he : ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) - 1) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by ring
    rw [he]
    exact div_nonneg (by linarith) hD.le
  · obtain ⟨d0, d1⟩ := hF s'.1
    obtain ⟨e0, e1'⟩ := hF s'.2.2.1
    have hgs' : potential2_fun n z s' = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
      unfold potential2_fun
      rw [if_neg hq, if_pos hinit, if_pos hinit]
    rw [hgs']
    have hBp : 0 ≤ (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) := by split_ifs <;> norm_num
    have hm1 : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
    have hm2 : (problemClass n).F z s'.2.2.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_right _ _
    have he : ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) - ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1))
        = (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) - 1) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by ring
    rcases hu' with h | h | ⟨hB0, hle0⟩
    · have h' : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z s'.1 := h
      have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) - 1) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) :=
        div_nonneg (by linarith) hD.le
      linarith
    · exact absurd h hq
    · have hle : (problemClass n).F z s'.1 ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := hle0
      have hmx : (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
        rw [held1]
        exact max_eq_right hle
      have hB1 : (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) = 1 := by
        rw [if_neg (not_lt.mpr (by rw [held2]; exact hle))]
      have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) - 1) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
        rw [hmx, hB1, hB0]
        apply le_of_eq
        ring
      linarith

-- ==================== Stage 24 ====================

lemma Worsen2_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u, (potential2 n).g z s
             < (potential2 n).g z
                 ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) →
        u ∈ Worsen2 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by linarith
  have hg : ∀ t, (potential2 n).g z t = potential2_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm2 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- F is integer-valued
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
  have hint : ∀ x : Bitstring n, ∃ m : ℤ, (problemClass n).F z x = (m : ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    rw [O1 (xorBitstring x z.val)]
    split_ifs
    · exact ⟨(param_k : ℤ) + (((Finset.univ.filter (fun m => getBit (xorBitstring x z.val) m = true)).card) : ℤ), by push_cast; ring⟩
    · exact ⟨((n:ℕ) : ℤ) - (((Finset.univ.filter (fun m => getBit (xorBitstring x z.val) m = true)).card) : ℤ), by push_cast; ring⟩
  have INT : ∀ x y : Bitstring n, (problemClass n).F z y < (problemClass n).F z x → (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hint x
    obtain ⟨b, hb⟩ := hint y
    rw [ha, hb] at hxy ⊢
    have h1 : b < a := by exact_mod_cast hxy
    have h2 : b + 1 ≤ a := by omega
    have h3 : ((b + 1 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s → 0 < potential2_fun n z s →
      ∀ u, potential2_fun n z ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) ≤ potential2_fun n z s := by
    intro s hr hpos u
    -- facts about the post-step state (held value carried over)
    have hinit : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.1 = true := rfl
    have e1 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) := rfl
    have e2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
    have held1 : (problemClass n).F z ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hcc]
          exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
        · rw [if_neg hcc]
          exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
      · rw [if_neg hb, if_neg hb]
    have held2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
      rw [e1]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hcc]
          exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
        · rw [if_neg hcc, hi]
          exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
      · rw [if_neg hb, if_neg hb]

    generalize hs' : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = s' at hinit held1 held2 ⊢
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential2_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hB : 0 ≤ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ∧ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    obtain ⟨c0, c1⟩ := hB
    have hgs : potential2_fun n z s = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
      unfold potential2_fun
      rw [if_neg hsne]

    rw [hgs]
    by_cases hq : s'.1 = bitstringCompl z.val
    · have h0 : potential2_fun n z s' = 0 := by
        unfold potential2_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · obtain ⟨d0, d1⟩ := hF s'.1
      obtain ⟨e0, e1'⟩ := hF s'.2.2.1
      have hgs' : potential2_fun n z s' = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
        unfold potential2_fun
        rw [if_neg hq, if_pos hinit, if_pos hinit]
      rw [hgs']
      have he : ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) - ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1))
          = (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by ring
      have hm1 : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
      have hm2 : (problemClass n).F z s'.2.2.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_right _ _
      by_cases hc : (problemClass n).F z s'.1 > s'.2.2.2
      · have hB0 : (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) = 0 := by rw [if_pos hc]
        have hgt : (problemClass n).F z s'.2.2.1 < (problemClass n).F z s'.1 := by
          rw [held1]
          rw [held2] at hc
          exact hc
        have hup := INT s'.1 s'.2.2.1 hgt
        rw [held1] at hup
        have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
          rw [hB0]
          exact div_nonneg (by linarith) hD.le
        linarith
      · have hB1 : (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) = 1 := by rw [if_neg hc]
        have hle : (problemClass n).F z s'.1 ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
          rw [← held2]
          exact not_lt.mp hc
        have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
          rw [hB1]
          exact div_nonneg (by linarith) hD.le
        linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  exact absurd hlt (not_lt.mpr (mono s hr hpos u))

lemma BigWorsen2_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u, (potential2 n).g z s + ε2 n
             < (potential2 n).g z
                 ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) →
        u ∈ BigWorsen2 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by linarith
  have hg : ∀ t, (potential2 n).g z t = potential2_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm2 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- F is integer-valued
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
  have hint : ∀ x : Bitstring n, ∃ m : ℤ, (problemClass n).F z x = (m : ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    rw [O1 (xorBitstring x z.val)]
    split_ifs
    · exact ⟨(param_k : ℤ) + (((Finset.univ.filter (fun m => getBit (xorBitstring x z.val) m = true)).card) : ℤ), by push_cast; ring⟩
    · exact ⟨((n:ℕ) : ℤ) - (((Finset.univ.filter (fun m => getBit (xorBitstring x z.val) m = true)).card) : ℤ), by push_cast; ring⟩
  have INT : ∀ x y : Bitstring n, (problemClass n).F z y < (problemClass n).F z x → (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hint x
    obtain ⟨b, hb⟩ := hint y
    rw [ha, hb] at hxy ⊢
    have h1 : b < a := by exact_mod_cast hxy
    have h2 : b + 1 ≤ a := by omega
    have h3 : ((b + 1 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s → 0 < potential2_fun n z s →
      ∀ u, potential2_fun n z ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) ≤ potential2_fun n z s := by
    intro s hr hpos u
    -- facts about the post-step state (held value carried over)
    have hinit : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.1 = true := rfl
    have e1 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) := rfl
    have e2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
    have held1 : (problemClass n).F z ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hcc]
          exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
        · rw [if_neg hcc]
          exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
      · rw [if_neg hb, if_neg hb]
    have held2 : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2 = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
      rw [e1]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hcc]
          exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
        · rw [if_neg hcc, hi]
          exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
      · rw [if_neg hb, if_neg hb]

    generalize hs' : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = s' at hinit held1 held2 ⊢
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential2_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hB : 0 ≤ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ∧ (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    obtain ⟨c0, c1⟩ := hB
    have hgs : potential2_fun n z s = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
      unfold potential2_fun
      rw [if_neg hsne]

    rw [hgs]
    by_cases hq : s'.1 = bitstringCompl z.val
    · have h0 : potential2_fun n z s' = 0 := by
        unfold potential2_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · obtain ⟨d0, d1⟩ := hF s'.1
      obtain ⟨e0, e1'⟩ := hF s'.2.2.1
      have hgs' : potential2_fun n z s' = ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
        unfold potential2_fun
        rw [if_neg hq, if_pos hinit, if_pos hinit]
      rw [hgs']
      have he : ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) - ((2 * ((n:ℝ) + (param_k:ℝ) + 1)) - 2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1))
          = (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by ring
      have hm1 : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
      have hm2 : (problemClass n).F z s'.2.2.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_right _ _
      by_cases hc : (problemClass n).F z s'.1 > s'.2.2.2
      · have hB0 : (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) = 0 := by rw [if_pos hc]
        have hgt : (problemClass n).F z s'.2.2.1 < (problemClass n).F z s'.1 := by
          rw [held1]
          rw [held2] at hc
          exact hc
        have hup := INT s'.1 s'.2.2.1 hgt
        rw [held1] at hup
        have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
          rw [hB0]
          exact div_nonneg (by linarith) hD.le
        linarith
      · have hB1 : (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) = 1 := by rw [if_neg hc]
        have hle : (problemClass n).F z s'.1 ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
          rw [← held2]
          exact not_lt.mp hc
        have : 0 ≤ (2 * (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) + (if (problemClass n).F z s'.1 > s'.2.2.2 then (0:ℝ) else 1) - 2 * (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0)) / (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by
          rw [hB1]
          exact div_nonneg (by linarith) hD.le
        linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  have heps : 0 < ε2 n := by
    unfold ε2
    positivity
  have hm := mono s hr hpos u
  exfalso
  linarith

lemma Jump2_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      ∀ u ∈ Jump2 n z s,
        (potential2 n).g z
            ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = 0 := by
  intro s _ u hu
  have hu' : ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))).1 = bitstringCompl z.val := hu
  have hg : ∀ t, (potential2 n).g z t = potential2_fun n z t := fun t => rfl
  rw [hg]
  unfold potential2_fun
  rw [if_pos hu']

-- ==================== Stage 25 ====================

lemma Good2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      pGood2 n ≤ (μ {ω | rand (t+1) ω ∈ Good2 n z s}).toReal := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < (2 * ((n:ℝ) + (param_k:ℝ) + 1)) := by linarith
  have hg : ∀ t, (potential2 n).g z t = potential2_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm2 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.2
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm2 n).step (rand, s, (problemClass n).F z ((algorithm2 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  intro t s hr hpos
  have hk2 : 2 ≤ param_k := two_le_param_k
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
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2)) else 1 / ((n:ℝ) + 2)) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have h12 : 1 / ((n:ℝ) + 2) ≤ 2 / ((n:ℝ) + 2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    split_ifs <;> linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 2) := by
    rw [hc]
    split_ifs <;> linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h2le : 2 / ((n:ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    linarith
  have held : (problemClass n).F z B = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
    rw [hB]
    by_cases hb : s.2.1 = true
    · have hi := inv s hr hb
      rw [if_pos hb, if_pos hb]
      by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
      · rw [if_pos hcc]
        exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
      · rw [if_neg hcc]
        exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
    · rw [if_neg hb, if_neg hb]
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
  -- kept bits: (1 - 2/(n+2))^n ≥ exp(-2)
  have hb0 : (0:ℝ) ≤ 1 - 2 / ((n:ℝ) + 2) := by linarith
  have hb1 : 1 - 2 / ((n:ℝ) + 2) ≤ 1 := by
    have : (0:ℝ) ≤ 2 / ((n:ℝ) + 2) := by positivity
    linarith
  have h5 : Real.exp (-2) ≤ (1 - 2 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
    have hr1 : (1:ℝ) < ((n:ℝ) + 2) / 2 := by linarith
    have hx := exp_neg_le_pow_one_sub_inv (((n:ℝ) + 2) / 2) hr1 (n:ℕ)
    rw [one_div_div] at hx
    have hle2 : ((n:ℕ):ℝ) / (((n:ℝ) + 2) / 2 - 1) ≤ 2 := by
      rw [div_le_iff (by linarith)]
      linarith
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hx
  have ha0 : (0:ℝ) ≤ 2 / ((n:ℝ) + 2) := by positivity
  have hpk : (2 / ((n:ℝ) + 2)) ^ param_k ≤ 1 := by
    first
      | exact pow_le_one₀ ha0 h2le
      | exact pow_le_one _ ha0 h2le
      | exact pow_le_one' h2le _
  -- product lower bound for a burst draw (flip prob ≥ 2/(n+2)) and a mask of weight ≤ k
  have prodbound : 2 / ((n:ℝ) + 2) ≤ c → ∀ T : Bitstring n,
      (Finset.univ.filter (fun m => getBit T m = true)).card ≤ param_k →
      pGood2 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro hac T hw
    have h1 : ∏ m : Fin n, (if getBit T m = true then 2 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 2))
        ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
      apply Finset.prod_le_prod
      · intro m _
        split_ifs
        · exact ha0
        · exact hb0
      · intro m _
        split_ifs
        · exact hac
        · linarith
    have h2 : ∏ m : Fin n, (if getBit T m = true then 2 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 2))
        = (2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h3 : (2 / ((n:ℝ) + 2)) ^ param_k
        ≤ (2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card :=
      pow_le_pow_of_le_one ha0 h2le hw
    have hw' : (Finset.univ.filter (fun m => ¬ getBit T m = true)).card ≤ (n:ℕ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun m => ¬ getBit T m = true)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have h4 : (1 - 2 / ((n:ℝ) + 2)) ^ (n:ℕ)
        ≤ (1 - 2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
      pow_le_pow_of_le_one hb0 hb1 hw'
    unfold pGood2
    calc (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
        ≤ (2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
          mul_le_mul h3 (le_trans h5 h4) (Real.exp_pos _).le (pow_nonneg ha0 _)
      _ = _ := h2.symm
      _ ≤ _ := h1
  have hcb_bit : ∀ m, getBit (bitstringCompl z.val) m = !getBit z.val m := by
    intro m
    have h := congrArg (fun w => getBit w m) (xor_complement z.val)
    simp only [getBit_xorBitstring, all_ones_bitstring_i] at h
    revert h
    generalize getBit (bitstringCompl z.val) m = p
    generalize getBit z.val m = q
    cases p <;> cases q <;> simp
  have hex : ∃ T : Bitstring n,
      ((if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z (xorBitstring B T) ∨ xorBitstring B T = bitstringCompl z.val
        ∨ ((if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) = 0 ∧ (problemClass n).F z (xorBitstring B T) ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1))) ∧
      pGood2 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    by_cases hB0 : (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) = 0
    · -- non-burst state: the zero mask keeps the parent, a failure (third disjunct)
      refine ⟨all_zeros_bitstring n, Or.inr (Or.inr ⟨hB0, ?_⟩), ?_⟩
      · exact le_of_eq (by rw [xor_bitstring_all_zeros, held])
      · have hprod : ∏ m : Fin n, (if getBit (all_zeros_bitstring n) m = true then c else 1 - c)
            = (1 - c) ^ (n:ℕ) := by
          first
            | (simp only [getBit_all_zeros, Bool.false_eq_true, if_false]
               rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
            | (simp only [getBit_all_zeros, Bool.false_eq_true, ite_false]
               rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
            | simp [getBit_all_zeros]
            | simp [getBit_all_zeros, Finset.prod_const]
        rw [hprod]
        have hkc : (1 - 2 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ (1 - c) ^ (n:ℕ) :=
          pow_le_pow_left hb0 (by linarith) _
        unfold pGood2
        have : (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2) ≤ Real.exp (-2) := by
          have he := Real.exp_pos (-2)
          nlinarith
        linarith
    · -- burst state: the rate is 2/(n+2)
      have hac : 2 / ((n:ℝ) + 2) ≤ c := by
        by_cases hb : s.2.1 = true
        · by_cases hcc : (problemClass n).F z s.1 > s.2.2.2
          · rw [if_pos hb, if_pos hcc] at hB0
            exact absurd rfl hB0
          · rw [hc, if_pos hb, if_neg hcc]
        · rw [if_neg hb] at hB0
          exact absurd rfl hB0
      have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin n))) (fun m => getBit (xorBitstring B z.val) m = true)
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      by_cases hj : onemax (xorBitstring B z.val) < (((n:ℕ) - param_k : ℕ) : ℝ)
      · have hjc : (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
            < (n:ℕ) - param_k := by
          rw [O1] at hj
          exact_mod_cast hj
        obtain ⟨i, hi⟩ : ∃ i, getBit (xorBitstring B z.val) i = false := by
          by_contra hne
          push_neg at hne
          have hall : Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true) = Finset.univ := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases h : getBit (xorBitstring B z.val) m
            · exact absurd h (hne m)
            · rfl
          rw [hall, Finset.card_univ, Fintype.card_fin] at hjc
          omega
        refine ⟨xorBitstring B (flipBit B i), Or.inl ?_, ?_⟩
        · rw [xor_bitstring_xxy, held.symm, obj_F_eq, obj_F_eq, xor_flipBit]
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
          have hcard : (Finset.univ.filter (fun m => getBit (flipBit (xorBitstring B z.val) i) m = true)).card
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
        · apply prodbound hac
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
      · refine ⟨xorBitstring B (bitstringCompl z.val), Or.inr (Or.inl (xor_bitstring_xxy _ _)), ?_⟩
        apply prodbound hac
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
      ⊆ {ω | rand (t+1) ω ∈ Good2 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm2 n).query s)))) ∨ (algorithm2 n).query ((algorithm2 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm2 n).query s))) = bitstringCompl z.val ∨ ((if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then (0:ℝ) else 1) else 0) = 0 ∧ (problemClass n).F z ((algorithm2 n).query ((algorithm2 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm2 n).query s)))) ≤ (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1))
    rw [hq, hω']
    exact hT1
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  calc pGood2 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hT2
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Good2 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

lemma Worsen2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen2 n z s}).toReal ≤ pGood2 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen2 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ pGood2 n := by
    unfold pGood2
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; linarith)
    | (simp only [measure_empty, ENNReal.toReal_zero]; linarith)
    | (simp; linarith)
    | simp

lemma BigWorsen2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen2 n z s}).toReal ≤ ε2 n * (pGood2 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen2 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ ε2 n * (pGood2 n / 4) := by
    unfold ε2 pGood2
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; exact hp)
    | (simp only [measure_empty, ENNReal.toReal_zero]; exact hp)
    | (simp; unfold ε2 pGood2; positivity)
    | simp

-- ==================== Stage 26 ====================

lemma Jump2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      pj2 n ≤ (μ {ω | rand (t+1) ω ∈ Jump2 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2 then 1 / ((n:ℝ) + 2) else 2 / ((n:ℝ) + 2)) else 1 / ((n:ℝ) + 2)) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm2 n).query ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have h12 : 1 / ((n:ℝ) + 2) ≤ 2 / ((n:ℝ) + 2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    split_ifs <;> linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 2) := by
    rw [hc]
    split_ifs <;> linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h2le : 2 / ((n:ℝ) + 2) ≤ 1 := by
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
  have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
  -- 1 - c ≥ 1 - 2/(n+2) ≥ 1/(n+2)
  have hkeep : 1 / ((n:ℝ) + 2) ≤ 1 - c := by
    have h3 : 1 / ((n:ℝ) + 2) + 2 / ((n:ℝ) + 2) ≤ 1 := by
      rw [div_add_div_same, div_le_one (by positivity)]
      linarith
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
        · exact hkeep
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  set T : Bitstring n := xorBitstring B (bitstringCompl z.val) with hT
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Jump2 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (algorithm2 n).query ((algorithm2 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm2 n).query s))) = bitstringCompl z.val
    rw [hq, hω', hT, xor_bitstring_xxy]
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  unfold pj2
  calc (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hfac T
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Jump2 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

-- ==================== Stage 27 ====================

theorem algorithm2_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm2 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε2 n) * (pGood2 n)) := by
  exact runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1
    h_rand.2.1
    (problemClass n) z (algorithm2 n) (potential2 n)
    (ε2 n) (pGood2 n)
    (eps2_pos n n_gt_two) (pGood2_pos n n_gt_two)
    (Good2 n z) (Worsen2 n z) (BigWorsen2 n z) (Jump2 n z)
    (ms_Good2 n z) (ms_Worsen2 n z) (ms_BigWorsen2 n z) (ms_Jump2 n z)
    (Good2_improves n n_gt_two z)
    (Worsen2_worsens n n_gt_two z)
    (BigWorsen2_bigworsens n n_gt_two z)
    (Jump2_jumps n n_gt_two z)
    (pj2 n) (pj2_pos n n_gt_two) (pj2_lt_one n n_gt_two)
    (Good2_mass n n_gt_two z rand h_rand)
    (Worsen2_mass n n_gt_two z rand h_rand)
    (BigWorsen2_mass n n_gt_two z rand h_rand)
    (Jump2_mass n n_gt_two z rand h_rand)