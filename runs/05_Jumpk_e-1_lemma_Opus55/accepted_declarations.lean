-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- ==================== Stage 0 ====================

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

-- ==================== Stage 1 ====================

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

-- ==================== Stage 2 ====================

lemma algorithm3_step_meas (n : PNat) : Measurable (algorithm3_step n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ → β} {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hxor : Measurable (fun p : Bitstring n × Bitstring n => xorBitstring p.1 p.2) := by
    first
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.1.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hph : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.1.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hf' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.2.2) := measurable_snd.comp measurable_snd
  have hrand : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => p.1) := measurable_fst
  have hS1 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ | p.2.1.2.1 = true} := hb (measurableSet_singleton true)
  have hS2 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ | p.2.2 > p.2.1.2.2.2.1} := measurableSet_lt hfx hf'
  have hS3 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ | p.2.1.2.2.2.2 = true} := hph (measurableSet_singleton true)
  have hbest : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.1.1 else p.2.1.2.2.1)
      else p.2.1.1) :=
    Measurable.ite hS1 (Measurable.ite hS2 hq hx) hq
  have hfit : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.2 else p.2.1.2.2.2.1)
      else p.2.2) :=
    Measurable.ite hS1 (Measurable.ite hS2 hf' hfx) hf'
  have hph' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ =>
      if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then false else (if p.2.1.2.2.2.2 = true then false else true))
      else false) :=
    Measurable.ite hS1 (Measurable.ite hS2 measurable_const
      (Measurable.ite hS3 measurable_const measurable_const)) measurable_const
  have hrate : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then 2 / ((n:ℝ) + 2)
         else (if p.2.1.2.2.2.2 = true then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2)))
      else 2 / ((n:ℝ) + 2)) :=
    Measurable.ite hS1 (Measurable.ite hS2 measurable_const
      (Measurable.ite hS3 measurable_const measurable_const)) measurable_const
  have hclamp : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => ENNReal.ofReal (if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then 2 / ((n:ℝ) + 2)
         else (if p.2.1.2.2.2.2 = true then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2)))
      else 2 / ((n:ℝ) + 2))) :=
    ENNReal.measurable_ofReal.comp hrate
  have hbias : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ => (fun _ : Fin n => ENNReal.ofReal (if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then 2 / ((n:ℝ) + 2)
         else (if p.2.1.2.2.2.2 = true then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2)))
      else 2 / ((n:ℝ) + 2)))) :=
    measurable_pi_lambda _ (fun _ => hclamp)
  have hmask := measurable_rand_bits_of_rand2_vec_joint n hbias hrand
  have hquery := hxor.comp (pm hbest hmask)
  unfold algorithm3_step
  dsimp only
  exact pm hquery (pm measurable_const (pm hbest (pm hfit hph')))

-- ==================== Stage 3 ====================

lemma algorithm3_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg3State n)
    (hreach : ReachableState (algorithm3_init n) (algorithm3_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm3_query n (algorithm3_step n (rand, state, f)) = x := by
  obtain ⟨q, b, xb, fx, ph⟩ := state
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
  cases b
  · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
    unfold algorithm3_query algorithm3_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  · refine ⟨rand_of_bitstring n (xorBitstring xb x), fx, ?_⟩
    unfold algorithm3_query algorithm3_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)

-- ==================== Stage 4 ====================

lemma algorithm3_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg3State n,
    ReachableState (algorithm3_init n) (algorithm3_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm3_query n (algorithm3_step n (rand1, state, f)) ≠
    algorithm3_query n (algorithm3_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, b, xb, fx, ph⟩ := state
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
  have key : ∀ B : Bitstring n,
      xorBitstring B (all_zeros_bitstring n) ≠ xorBitstring B (all_ones_bitstring n) := by
    intro B h
    have h2 := congrArg (fun y => xorBitstring B y) h
    simp only [xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm3_query algorithm3_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i
       dsimp only
       apply ENNReal.ofReal_lt_one.mpr
       split_ifs <;> (rw [div_lt_one (by positivity)]; linarith))

-- ==================== Stage 5 ====================

lemma algorithm3_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg3State n, ∃ f : ℝ,
  ReachableState (algorithm3_init n) (algorithm3_step n) state ∧
  algorithm3_query n (algorithm3_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse' n (all_zeros_bitstring n)]
  unfold algorithm3_query algorithm3_step algorithm3_init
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

lemma algorithm3_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg3State n,
    ReachableState (algorithm3_init n) (algorithm3_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm3_query n (algorithm3_step n (rand', algorithm3_step n (rand, state, f1), f))
      ≠ algorithm3_query n (algorithm3_step n (rand', algorithm3_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
  have hinit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg3State n) (f : ℝ),
      (algorithm3_step n (rand, s, f)).2.1 = true := by
    intro rand s f; rfl
  have hbest : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg3State n) (f : ℝ),
      (algorithm3_step n (rand, s, f)).2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro rand s f; rfl
  have hfit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg3State n) (f : ℝ),
      (algorithm3_step n (rand, s, f)).2.2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then f else s.2.2.2.1) else f) := by
    intro rand s f; rfl
  have hR0 : ∀ (s : Alg3State n) (f : ℝ),
      algorithm3_query n (algorithm3_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f))
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro s f
    unfold algorithm3_query algorithm3_step
    dsimp only
    rw [rand_inverse_vec]
    · first
        | exact xor_bitstring_all_zeros _
        | simp [xor_bitstring_all_zeros]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  have e1 : (algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).1
        = all_zeros_bitstring n := by
    unfold algorithm3_step algorithm3_init
    dsimp only
    rw [rand_inverse_vec]
    · simp only [rand_inverse']
      simp [xor_bitstring_self]
    · intro i
      dsimp only
      apply ENNReal.ofReal_lt_one.mpr
      split_ifs <;> (rw [div_lt_one (by positivity)]; linarith)
  have e2 : (algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.1 = true :=
    hinit _ _ _
  have e3 : (algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.1
        = all_ones_bitstring n := by
    rw [hbest]
    unfold algorithm3_init
    simp only [rand_inverse']
    simp
  have e4 : (algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.2.1 = 0 := by
    rw [hfit]
    unfold algorithm3_init
    simp
  have hreach : ReachableState (algorithm3_init n) (algorithm3_step n)
      (algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) :=
    ReachableState.next _ _ (ReachableState.base _)
  generalize hs : algorithm3_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm3_init n (rand_of_bitstring n (all_ones_bitstring n)), 0) = s1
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

lemma algorithm3_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg3State n,
  algorithm3_query n s1 = algorithm3_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0, false),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0, false), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg3State n => s.2.1) h
  simp at h2

-- ==================== Stage 8 ====================

def Alg3State_ms    (n : PNat) : MeasurableSpace (Alg3State n) := Prod.instMeasurableSpace

def Alg3State_ts    (n : PNat) : TopologicalSpace (Alg3State n) := instTopologicalSpaceProd

def Alg3State_pms   (n : PNat) : PseudoMetrizableSpace (Alg3State n) := pseudoMetrizableSpace_prod

def Alg3State_borel (n : PNat) : BorelSpace (Alg3State n) := Prod.borelSpace

def Alg3State_sct   (n : PNat) : SecondCountableTopology (Alg3State n) := instSecondCountableTopologyProd

-- ==================== Stage 9 ====================

lemma algorithm3_init_meas (n : PNat) : Measurable (algorithm3_init n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) → β} {g : (ℕ → Set.Icc (0:ℝ) 1) → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  unfold algorithm3_init
  exact pm (measurable_rand_bits_of_rand2 n (1/2))
    (pm measurable_const (pm measurable_const (pm measurable_const measurable_const)))

-- ==================== Stage 10 ====================

lemma algorithm3_query_meas (n : PNat) : Measurable (algorithm3_query n) := by
  unfold algorithm3_query
  exact measurable_fst

-- ==================== Stage 11 ====================

noncomputable abbrev algorithm3 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg3State n
  instMState   := Alg3State_ms n
  instTState   := Alg3State_ts n
  instPMState  := Alg3State_pms n
  instBState   := Alg3State_borel n
  instSCTState := Alg3State_sct n
  query        := algorithm3_query n
  ms_query     := algorithm3_query_meas n
  init         := algorithm3_init n
  ms_init      := algorithm3_init_meas n
  step         := algorithm3_step n
  ms_step      := algorithm3_step_meas n

theorem algorithm3_type (n : PNat) :
    ((algorithm3 n : BlackBoxAlgorithm (Bitstring n)) = algorithm3 n) ∧
    ((algorithm3 n).State = Alg3State n) ∧
    ((algorithm3 n).query = algorithm3_query n) ∧
    ((algorithm3 n).step  = algorithm3_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================

-- @design_rationale_start
-- ```lean4
-- /- potential_proposals
-- 
-- Notation. F := (problemClass n).F z; M := (n:ℝ) + (param_k:ℝ); opt := bitstringCompl z.val.
-- State s = (q, isInit, best, fbest, phase): s.1 = q, s.2.1 = isInit, s.2.2.1 = best [LEARNED],
-- s.2.2.2.1 = fbest [LEARNED], s.2.2.2.2 = phase [LEARNED].
-- Held value V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1.
-- Range facts (derived from value_v, as in generations 1–2): 0 ≤ F x ≤ M.
-- 
-- ──────────────── CANDIDATE 1 ────────────────
--   g z s = if s.1 = opt then 0 else (M + 1 − V z s) / (M + 1)
--   components read: q, isInit, best [LEARNED] (through F).
--   R1 OPT-IFF: (→) s.1 = opt ⇒ optimal by obj_optimality; otherwise numerator ≥ 1 (V ≤ M) so g > 0.
--      (←) optimal ⇒ s.1 = opt (obj_optimality) ⇒ g = 0. Every s, every n.
--   R2 BOUNDS: numerator ∈ [1, M+1] off the optimum (0 ≤ V ≤ M).
--   R3 MEASURABILITY: guards s.1 = c and s.2.1 = true; F ∘ projections, max, constants.
--   R4 DRIFT: the phase makes EVERY reachable state draw at c ∈ {2/(n+2), 3/(n+2)}, so every non-optimal
--      state has an improving draw (target of weight ≤ k) of mass ≥ min((2/(n+2))^k e^(−2),
--      (3/(n+2))^k e^(−3n/(n−1))) that raises V by ≥ 1 or hits the optimum: ε3 = 1/(n+k+1), a whole level
--      (twice algorithm2's). With the invariant fbest = F best, V never decreases ⇒ Worsen = ∅ (no
--      integrality needed: g' is 0 or (M+1−V')/(M+1) with V' ≥ V).
--   R5 FINE-GRAINED: problemWitness n, s = (all_zeros, false, all_zeros, 0, false): g = (n+1)/(n+k+1).
-- 
-- ──────────────── CANDIDATE 2 ────────────────
--   Critique of #1: it ignores the phase; one could discount phase-true states (the 3/(n+2) rate) to make
--   their failures certified drops as in generation 2. g = (2(M+1) − 2V − [phase])/(2(M+1)).
--   R1/R2/R3/R5 fine. R4: halves ε again, and phase-false states would still have to pay for the jump —
--   dominated by #1 (the phase is not needed for the certificate).
-- 
-- ──────────────── CANDIDATE 3 ────────────────
--   Critique: #1 normalises by n+k+1 although the fitness values n+1 … n+k−1 are never attained; a rank
--   normalisation (n+2) would enlarge ε by (n+k+1)/(n+2), but that factor → 1, so it cannot contribute a
--   uniform δ, and the rank map complicates R1/R4. Rejected.
-- 
-- RANKED SHORTLIST (emit to ledger):
--   1. Candidate 1 — ε3 = 1/(n+k+1); pGood3 = min((2/(n+2))^k e^(−2), (3/(n+2))^k exp(−(n/((n+2)/3 − 1))));
--      pj3 = (1/(n+2))^n; Worsen = BigWorsen = ∅.
--   2. Candidate 2 — dominated (half-level ε).
--   (Candidate 3 rejected.)
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================

noncomputable def potential3_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm3 n).State) : ℝ :=
  if state.1 = bitstringCompl z.val then 0
  else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if state.2.1 = true
           then max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
           else (problemClass n).F z state.1)) / ((n:ℝ) + (param_k:ℝ) + 1)

lemma potential3_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    potential3_fun n z s ≥ 0 := by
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
  obtain ⟨v0, v1⟩ := hV
  unfold potential3_fun
  by_cases h : s.1 = bitstringCompl z.val
  · rw [if_pos h]
    all_goals norm_num
  · rw [if_neg h]
    apply div_nonneg <;> linarith

lemma potential3_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    potential3_fun n z s ≤ 1 := by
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
  obtain ⟨v0, v1⟩ := hV
  unfold potential3_fun
  by_cases h : s.1 = bitstringCompl z.val
  · rw [if_pos h]
    all_goals norm_num
  · rw [if_neg h]
    rw [div_le_one (by linarith)]
    linarith

-- ==================== Stage 14 ====================

lemma potential3_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    (potential3_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm3 n).query s)) := by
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
  have hq : (algorithm3 n).query s = s.1 := rfl
  rw [hq, obj_optimality]
  constructor
  · intro h
    by_contra hne
    unfold potential3_fun at h
    rw [if_neg hne] at h
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hpos : 0 < ((n:ℝ) + (param_k:ℝ) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1) := by
      apply div_pos <;> linarith
    linarith
  · intro h
    unfold potential3_fun
    rw [if_pos h]

-- ==================== Stage 15 ====================

lemma potential3_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm3 n).State,
    0 < potential3_fun n z s ∧ potential3_fun n z s < 1 := by
  refine ⟨problemWitness n, (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, false), ?_⟩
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
  unfold potential3_fun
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

lemma potential3_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential3_fun n z) := by
  intro z
  have hFm : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have h1 : Measurable (fun s : Alg3State n => s.1) := measurable_fst
  have hb : Measurable (fun s : Alg3State n => s.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun s : Alg3State n => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hS1 : MeasurableSet {s : Alg3State n | s.1 = bitstringCompl z.val} :=
    h1 (measurableSet_singleton _)
  have hS2 : MeasurableSet {s : Alg3State n | s.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hV : Measurable (fun s : Alg3State n =>
      if s.2.1 = true
      then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
      else (problemClass n).F z s.1) :=
    Measurable.ite hS2 ((hFm.comp h1).max (hFm.comp hx)) (hFm.comp h1)
  have hg : Measurable (fun s : Alg3State n =>
      if s.1 = bitstringCompl z.val then (0:ℝ)
      else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if s.2.1 = true
           then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
           else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1)) :=
    Measurable.ite hS1 measurable_const ((measurable_const.sub hV).div_const _)
  exact hg

-- ==================== Stage 17 ====================

noncomputable def potential3 (n : PNat) : Potential (problemClass n) (algorithm3 n) where
  g          := potential3_fun n
  measurable := potential3_measurable n
  nonneg     := potential3_nonneg n
  ub         := potential3_ub n
  opt        := potential3_fun_opt n

theorem potential3_type (n : PNat) (n_gt_two : 2 < n) :
    (potential3 n : Potential (problemClass n) (algorithm3 n)) = potential3 n := by
  rfl

-- ==================== Stage 18 ====================

-- @design_rationale_start
-- ```lean4
-- /- drift_design
-- 
-- Notation: F := (problemClass n).F z; k := param_k; M := n + k; opt := bitstringCompl z.val;
-- V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1;
-- next s u := (algorithm3 n).step (u, s, F ((algorithm3 n).query s)); q' := (algorithm3 n).query (next s u);
-- best' s := if s.2.1 then (if F s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1;
-- c s := if s.2.1 then (if F s.1 > s.2.2.2.1 then 2/(n+2) else (if s.2.2.2.2 then 2/(n+2) else 3/(n+2)))
--        else 2/(n+2)      ∈ {2/(n+2), 3/(n+2)};
-- q' = xorBitstring (best' s) (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (c s)) u).
-- 
-- 1. RECALL. g z s = potential3_fun n z s = if s.1 = opt then 0 else (M+1 − V z s)/(M+1).
--    [LEARNED] read: best (through F). Sampler: per-bit, constant rate c s, XOR with best'.
--    (INV) ReachableWith s → s.2.1 = true → s.2.2.2.1 = F s.2.2.1 (induction, as before).
--    (HELD) reachable s: F (best' s) = V z s.
-- 
-- 2. GOOD SET AND ε3.
--    Good3 n z s = {u | V z s + 1 ≤ F (q' s u) ∨ q' s u = opt}          (algorithm1's shape)
--    ε3 n = 1 / ((n:ℝ) + (param_k:ℝ) + 1)
--    WHY (pointwise, no invariant): g z s > 0 ⇒ s.1 ≠ opt ⇒ g z s = (M+1−V)/(M+1); q' = opt ⇒ g' = 0 ≤
--    (M−V)/(M+1); otherwise V' ≥ F q' ≥ V + 1 ⇒ g' ≤ g − 1/(M+1).
-- 
-- 3. pGood3.
--    pGood3 n = min ((2/((n:ℝ)+2)) ^ param_k * Real.exp (-2))
--                   ((3/((n:ℝ)+2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ)+2)/3 - 1))))
--    For reachable s with g > 0: target mask T of weight w ≤ k exactly as in generations 1–2 (slope:
--    flip one zero bit of best'⊕z, F rises by exactly 1 using HELD; otherwise mask best'⊕opt, q' = opt).
--    Mass ∏ (if T_m then c else 1−c) ≥ c^k (1−c)^n (c ≤ 1, w ≤ k):
--      c = 2/(n+2): (1 − 2/(n+2))^n ≥ e^(−2)  (exp_neg_le_pow_one_sub_inv, r = (n+2)/2) ⇒ ≥ first arg of min;
--      c = 3/(n+2): (1 − 3/(n+2))^n ≥ exp(−(n/((n+2)/3 − 1)))  (same lemma, r = (n+2)/3 > 1 as n > 2)
--                   ⇒ ≥ second arg of min.
--    Either way ≥ pGood3 (min_le_left / min_le_right). Worst case: stagnated local optimum; for k = 2 the
--    3/(n+2) phase.
-- 
-- 4. NEGATIVE SETS: Worsen3 = BigWorsen3 = ∅. g cannot increase from a reachable non-optimal s:
--    V(next) = max (F q') (F best') ≥ F best' = V (HELD); g' is 0 or (M+1−V')/(M+1) ≤ g. No integrality.
-- 
-- 5. JUMP SET AND pj3.
--    Jump3 n z s = {u | q' s u = opt};  pj3 n = (1 / ((n:ℝ) + 2)) ^ (n:ℕ)  (0 < pj3 < 1).
--    g(next) = 0 on Jump3 (if_pos). Mass: mask best'⊕opt; per-bit factors ≥ 1/(n+2): c ≥ 2/(n+2) ≥ 1/(n+2),
--    1 − c ≥ 1 − 3/(n+2) ≥ 1/(n+2) (needs n ≥ 2). No invariant.
-- 
-- 6. SPEEDUP CERTIFICATE vs algorithm2 (ε2·pGood2 = A/(2(n+k+1)), A := (2/(n+2))^k e^(−2)).
--    ε3·pGood3 = min(A, B)/(n+k+1), B := (3/(n+2))^k exp(−(n/((n+2)/3−1))).
--    δ = 2/5, n0 = 60. Need (7/10)·A < A (trivial) and (7/10)·A < B.
--    B/A = (3/2)^k · exp(2 − 3n/(n−1)) = (3/2)^k · e^(−1) · exp(−3/(n−1)).
--    (3/2)^k ≥ 9/4 (k ≥ 2); e^(−1) ≥ 1/2.7182818286 (Real.exp_one_lt_d9); exp(−3/(n−1)) ≥ 1 − 3/(n−1) ≥ 19/20
--    for n ≥ 61 (Real.add_one_le_exp). So B/A ≥ (9/4)(0.3678)(0.95) ≈ 0.786 > 0.7. Pure real arithmetic,
--    no limit argument.
--    HONESTY: the certified factor over algorithm2 is 2·min(1, B/A) ≈ 1.57–1.66 for large n (worst at k = 2);
--    a fixed rate 2/(n+2) would give exactly 2.
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good3/Jump3 as preimages under q ↦ q' (step_meas ∘ …), measurableSet_le ∪ singleton preimage;
--         Worsen3/BigWorsen3 idiom (i).
--    10f: pointwise, no invariant.   10g: INV/HELD (no integrality).
--    10h: prob_rand_bits_vec_of_unif3_toReal; case on c = 2/(n+2) vs 3/(n+2); generations-1/2 combinatorial
--         core; exp_neg_le_pow_one_sub_inv twice.   10i: every factor ≥ 1/(n+2).
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================

noncomputable def ε3  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood3  (n : PNat) : ℝ :=
  min ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
      ((3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))))

noncomputable def pj3 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)

-- ==================== Stage 20 ====================

lemma eps3_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε3 n  := by
  unfold ε3
  positivity

lemma pGood3_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood3 n  := by
  unfold pGood3
  apply lt_min <;> positivity

lemma pj3_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj3 n := by
  unfold pj3
  positivity

lemma pj3_lt_one (n : PNat) (n_gt_two : 2 < n) : pj3 n < 1 := by
  unfold pj3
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

lemma drift3_beats_drift2 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε2 n * pGood2 n) < ε3 n * pGood3 n := by
  refine ⟨2/5, by norm_num, ⟨60, by norm_num⟩, ?_⟩
  intro n hn
  have hm : 60 < (n:ℕ) := by
    first
      | exact hn
      | exact PNat.coe_lt_coe.mpr hn
      | exact_mod_cast hn
  have ht : (61:ℝ) ≤ (n:ℝ) := by
    have : (61:ℕ) ≤ (n:ℕ) := hm
    exact_mod_cast this
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  unfold ε2 pGood2 ε3 pGood3
  -- abbreviations
  have hP : 0 < (2 / ((n:ℝ) + 2)) ^ param_k := by positivity
  have hE2 : 0 < Real.exp (-2) := Real.exp_pos _
  have hA : 0 < (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2) := mul_pos hP hE2
  -- (3/2)^k ≥ 9/4
  have h32 : (9/4 : ℝ) ≤ (3/2 : ℝ) ^ param_k := by
    have h22 : (3/2 : ℝ) ^ 2 ≤ (3/2 : ℝ) ^ param_k := by
      first
        | exact pow_le_pow_right (by norm_num) two_le_param_k
        | exact pow_le_pow_right₀ (by norm_num) two_le_param_k
        | exact pow_right_mono₀ (by norm_num) two_le_param_k
    rw [show ((3:ℝ)/2) ^ 2 = 9/4 by norm_num] at h22
    exact h22
  -- exp(-1) ≥ (9/10)^10
  have he1 : (9/10 : ℝ) ^ 10 ≤ Real.exp (-1) := by
    have h1 : (9/10 : ℝ) ≤ Real.exp (-(1/10)) := by
      have := Real.add_one_le_exp (-(1/10 : ℝ))
      linarith
    have h2 : Real.exp (-1) = Real.exp (-(1/10)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    exact pow_le_pow_left (by norm_num) h1 10
  -- exp(-(3/(t-1))) ≥ 19/20
  have ht1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have h3 : 3 / ((n:ℝ) - 1) ≤ 1 / 20 := by
    rw [div_le_iff ht1]
    linarith
  have he3 : (19/20 : ℝ) ≤ Real.exp (-(3 / ((n:ℝ) - 1))) := by
    have := Real.add_one_le_exp (-(3 / ((n:ℝ) - 1)))
    linarith
  -- rewrite B
  have hne2 : (n:ℝ) - 1 ≠ 0 := ne_of_gt ht1
  have key2 : (n:ℝ) / (((n:ℝ) + 2) / 3 - 1) = 3 + 3 / ((n:ℝ) - 1) := by
    have e1 : ((n:ℝ) + 2) / 3 - 1 = ((n:ℝ) - 1) / 3 := by ring
    rw [e1, div_div_eq_mul_div, add_div' _ _ _ hne2]
    congr 1
    ring
  have heq : -((n:ℝ) / (((n:ℝ) + 2) / 3 - 1)) = -2 + (-1 + -(3 / ((n:ℝ) - 1))) := by
    rw [key2]
    ring
  have h3p : (3 / ((n:ℝ) + 2)) ^ param_k = (3/2 : ℝ) ^ param_k * (2 / ((n:ℝ) + 2)) ^ param_k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hB : (3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1)))
      = (3/2 : ℝ) ^ param_k * (2 / ((n:ℝ) + 2)) ^ param_k
        * (Real.exp (-2) * (Real.exp (-1) * Real.exp (-(3 / ((n:ℝ) - 1))))) := by
    rw [h3p, heq, Real.exp_add, Real.exp_add]
  have hBlow : (9/4 : ℝ) * (2 / ((n:ℝ) + 2)) ^ param_k
        * (Real.exp (-2) * ((9/10 : ℝ) ^ 10 * (19/20 : ℝ)))
      ≤ (3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))) := by
    rw [hB]
    gcongr
  have hnum : (7/10 : ℝ) < (9/4 : ℝ) * ((9/10 : ℝ) ^ 10 * (19/20 : ℝ)) := by norm_num
  have hBgt : (7/10 : ℝ) * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
      < (3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))) := by
    have hPE : 0 < (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2) := hA
    have : (7/10 : ℝ) * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
        < (9/4 : ℝ) * (2 / ((n:ℝ) + 2)) ^ param_k
          * (Real.exp (-2) * ((9/10 : ℝ) ^ 10 * (19/20 : ℝ))) := by
      have e : (9/4 : ℝ) * (2 / ((n:ℝ) + 2)) ^ param_k
          * (Real.exp (-2) * ((9/10 : ℝ) ^ 10 * (19/20 : ℝ)))
          = ((9/4 : ℝ) * ((9/10 : ℝ) ^ 10 * (19/20 : ℝ)))
            * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)) := by ring
      rw [e]
      exact mul_lt_mul_of_pos_right hnum hPE
    linarith
  have hmin : (7/10 : ℝ) * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
      < min ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
            ((3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1)))) :=
    lt_min (by linarith) hBgt
  have hX : 0 < 1 / ((n:ℝ) + (param_k:ℝ) + 1) := by positivity
  have hL : (1 + 2/5) * (1 / (2 * ((n:ℝ) + (param_k:ℝ) + 1))
        * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)))
      = 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        * ((7/10 : ℝ) * ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))) := by
    field_simp
    ring
  rw [hL]
  exact mul_lt_mul_of_pos_left hmin hX

-- ==================== Stage 21 ====================

noncomputable def Good3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))) ∨ (algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = bitstringCompl z.val }

noncomputable def Worsen3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = bitstringCompl z.val }

-- ==================== Stage 22 ====================

lemma ms_Good3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good3 n z q.1} := by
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
  have hΦ : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm3_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (algorithm3 n).query ((algorithm3 n).step (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1)))) :=
    (algorithm3_query_meas n).comp ((algorithm3_step_meas n).comp hΦ)
  have h1 : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.1.2.1 = true} := hb (measurableSet_singleton true)
  have hV : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (if q.1.2.1 = true then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1) else (problemClass n).F z q.1.1)) :=
    Measurable.ite hS ((hF.comp h1).max (hF.comp hx)) (hF.comp h1)
  have hset : {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good3 n z q.1} =
      {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (if q.1.2.1 = true then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1) else (problemClass n).F z q.1.1) + 1 ≤ (problemClass n).F z ((algorithm3 n).query ((algorithm3 n).step (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1))))} ∪
      {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (algorithm3 n).query ((algorithm3 n).step (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1))) = bitstringCompl z.val} := by
    ext q
    rfl
  rw [hset]
  exact MeasurableSet.union (measurableSet_le (hV.add measurable_const) (hF.comp hnext))
    (hnext (measurableSet_singleton _))

lemma ms_Worsen3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen3 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen3]

lemma ms_BigWorsen3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen3 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen3]

lemma ms_Jump3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump3 n z q.1} := by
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
  have hΦ : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm3_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (algorithm3 n).query ((algorithm3 n).step (q.2, q.1, (problemClass n).F z ((algorithm3 n).query q.1)))) :=
    (algorithm3_query_meas n).comp ((algorithm3_step_meas n).comp hΦ)
  exact hnext (measurableSet_singleton _)

-- ==================== Stage 23 ====================

lemma Good3_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u ∈ Good3 n z s,
        (potential3 n).g z
            ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
          ≤ (potential3 n).g z s - ε3 n := by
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
  have hg : ∀ t, (potential3 n).g z t = potential3_fun n z t := fun t => rfl
  rw [hg] at hpos
  rw [hg, hg]
  have hu' : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))) ∨ (algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = bitstringCompl z.val := hu
  clear hu
  have hinit : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.1 = true := rfl
  generalize hs' : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = s' at hu' hinit ⊢
  have hsne : ¬ s.1 = bitstringCompl z.val := by
    intro h
    unfold potential3_fun at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact max_le a1 b1
    · exact a1
  have hgs : potential3_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
    unfold potential3_fun
    rw [if_neg hsne]
  rw [hgs]
  unfold ε3
  by_cases hq : s'.1 = bitstringCompl z.val
  · have h0 : potential3_fun n z s' = 0 := by
      unfold potential3_fun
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
    have hgs' : potential3_fun n z s' = (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential3_fun
      rw [if_neg hq, if_pos hinit]
    rw [hgs']
    have hm : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
    have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        - (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) = ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
    have hnn : 0 ≤ ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := div_nonneg (by linarith) hD.le
    linarith

-- ==================== Stage 24 ====================

lemma Worsen3_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u, (potential3 n).g z s
             < (potential3 n).g z
                 ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) →
        u ∈ Worsen3 n z s := by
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
  have hg : ∀ t, (potential3 n).g z t = potential3_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm3 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s → 0 < potential3_fun n z s →
      ∀ u, potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) ≤ potential3_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential3_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential3_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential3_fun
      rw [if_neg hsne]
    have e2 : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1 := by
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
    have hinit : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = 0 := by
        unfold potential3_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential3_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  exact absurd hlt (not_lt.mpr (mono s hr hpos u))

lemma BigWorsen3_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u, (potential3 n).g z s + ε3 n
             < (potential3 n).g z
                 ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) →
        u ∈ BigWorsen3 n z s := by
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
  have hg : ∀ t, (potential3 n).g z t = potential3_fun n z t := fun t => rfl
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm3 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s → 0 < potential3_fun n z s →
      ∀ u, potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) ≤ potential3_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential3_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential3_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential3_fun
      rw [if_neg hsne]
    have e2 : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1 := by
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
    have hinit : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = 0 := by
        unfold potential3_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential3_fun n z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential3_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1) ((problemClass n).F z ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  have heps : 0 < ε3 n := by
    unfold ε3
    positivity
  have hm := mono s hr hpos u
  exfalso
  linarith

lemma Jump3_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      ∀ u ∈ Jump3 n z s,
        (potential3 n).g z
            ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = 0 := by
  intro s _ u hu
  have hu' : ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))).1 = bitstringCompl z.val := hu
  have hg : ∀ t, (potential3 n).g z t = potential3_fun n z t := fun t => rfl
  rw [hg]
  unfold potential3_fun
  rw [if_pos hu']

-- ==================== Stage 25 ====================

lemma Good3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      pGood3 n ≤ (μ {ω | rand (t+1) ω ∈ Good3 n z s}).toReal := by
  intro t s hr hpos
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hk2 : 2 ≤ param_k := two_le_param_k
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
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
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm3 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm3 n).step (rand, s, (problemClass n).F z ((algorithm3 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 2 / ((n:ℝ) + 2) else (if s.2.2.2.2 = true then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2))) else 2 / ((n:ℝ) + 2)) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have hc23 : c = 2 / ((n:ℝ) + 2) ∨ c = 3 / ((n:ℝ) + 2) := by
    rw [hc]
    split_ifs
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
  have h3le : 3 / ((n:ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2le : 2 / ((n:ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc0 : 0 ≤ c := by
    rcases hc23 with h | h <;> rw [h] <;> positivity
  have hc1 : c ≤ 1 := by
    rcases hc23 with h | h <;> rw [h] <;> assumption
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    exact hc1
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
  -- product bound for a mask of weight ≤ k at rate a
  have prodbound : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → c = a → ∀ T : Bitstring n,
      (Finset.univ.filter (fun m => getBit T m = true)).card ≤ param_k →
      a ^ param_k * (1 - a) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro a ha0 ha1 hca T hw
    rw [hca]
    have hb0 : 0 ≤ 1 - a := by linarith
    have hb1 : 1 - a ≤ 1 := by linarith
    have h2 : ∏ m : Fin n, (if getBit T m = true then a else 1 - a)
        = a ^ (Finset.univ.filter (fun m => getBit T m = true)).card * (1 - a) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    rw [h2]
    have h3 : a ^ param_k ≤ a ^ (Finset.univ.filter (fun m => getBit T m = true)).card := pow_le_pow_of_le_one ha0 ha1 hw
    have hw' : (Finset.univ.filter (fun m => ¬ getBit T m = true)).card ≤ (n:ℕ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun m => ¬ getBit T m = true)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have h4 : (1 - a) ^ (n:ℕ) ≤ (1 - a) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
      pow_le_pow_of_le_one hb0 hb1 hw'
    exact mul_le_mul h3 h4 (pow_nonneg hb0 _) (pow_nonneg ha0 _)
  -- the two exponential estimates (advertised lemma at r = (n+2)/2 and r = (n+2)/3)
  have E2 : Real.exp (-2) ≤ (1 - 2 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
    have hr1 : (1:ℝ) < ((n:ℝ) + 2) / 2 := by linarith
    have hx := exp_neg_le_pow_one_sub_inv (((n:ℝ) + 2) / 2) hr1 (n:ℕ)
    rw [one_div_div] at hx
    have hle2 : ((n:ℕ):ℝ) / (((n:ℝ) + 2) / 2 - 1) ≤ 2 := by
      rw [div_le_iff (by linarith)]
      linarith
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hx
  have E3 : Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))) ≤ (1 - 3 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
    have hr1 : (1:ℝ) < ((n:ℝ) + 2) / 3 := by linarith
    have hx := exp_neg_le_pow_one_sub_inv (((n:ℝ) + 2) / 3) hr1 (n:ℕ)
    rw [one_div_div] at hx
    exact hx
  have hcb_bit : ∀ m, getBit (bitstringCompl z.val) m = !getBit z.val m := by
    intro m
    have h := congrArg (fun w => getBit w m) (xor_complement z.val)
    simp only [getBit_xorBitstring, all_ones_bitstring_i] at h
    revert h
    generalize getBit (bitstringCompl z.val) m = p
    generalize getBit z.val m = q
    cases p <;> cases q <;> simp
  -- combinatorial core: an improving (or optimal) target of weight ≤ k
  have hex : ∃ T : Bitstring n,
      ((if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z (xorBitstring B T) ∨ xorBitstring B T = bitstringCompl z.val) ∧
      (Finset.univ.filter (fun m => getBit T m = true)).card ≤ param_k := by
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
      · have hfilt : Finset.univ.filter (fun m => getBit (xorBitstring B (flipBit B i)) m = true)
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
    · refine ⟨xorBitstring B (bitstringCompl z.val), Or.inr (xor_bitstring_xxy _ _), ?_⟩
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
  obtain ⟨T, hT1, hTw⟩ := hex
  have hT2 : pGood3 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    unfold pGood3
    rcases hc23 with h | h
    · calc min ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
              ((3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))))
          ≤ (2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2) := min_le_left _ _
        _ ≤ (2 / ((n:ℝ) + 2)) ^ param_k * (1 - 2 / ((n:ℝ) + 2)) ^ (n:ℕ) :=
            mul_le_mul_of_nonneg_left E2 (by positivity)
        _ ≤ _ := prodbound _ (by positivity) h2le h T hTw
    · calc min ((2 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2))
              ((3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))))
          ≤ (3 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-((n:ℝ) / (((n:ℝ) + 2) / 3 - 1))) :=
            min_le_right _ _
        _ ≤ (3 / ((n:ℝ) + 2)) ^ param_k * (1 - 3 / ((n:ℝ) + 2)) ^ (n:ℕ) :=
            mul_le_mul_of_nonneg_left E3 (by positivity)
        _ ≤ _ := prodbound _ (by positivity) h3le h T hTw
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Good3 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm3 n).query ((algorithm3 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm3 n).query s)))) ∨ (algorithm3 n).query ((algorithm3 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm3 n).query s))) = bitstringCompl z.val
    rw [hq, hω']
    exact hT1
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  calc pGood3 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hT2
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Good3 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

lemma Worsen3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen3 n z s}).toReal ≤ pGood3 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen3 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ pGood3 n := by
    unfold pGood3
    apply le_min <;> positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; linarith)
    | (simp only [measure_empty, ENNReal.toReal_zero]; linarith)
    | (simp; linarith)
    | simp

lemma BigWorsen3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen3 n z s}).toReal ≤ ε3 n * (pGood3 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen3 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ ε3 n * (pGood3 n / 4) := by
    have h1 : 0 ≤ pGood3 n := by
      unfold pGood3
      apply le_min <;> positivity
    have h2 : 0 ≤ ε3 n := by
      unfold ε3
      positivity
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; exact hp)
    | (simp only [measure_empty, ENNReal.toReal_zero]; exact hp)
    | (simp; exact hp)
    | simp

-- ==================== Stage 26 ====================

lemma Jump3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      pj3 n ≤ (μ {ω | rand (t+1) ω ∈ Jump3 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 2 / ((n:ℝ) + 2) else (if s.2.2.2.2 = true then 2 / ((n:ℝ) + 2) else 3 / ((n:ℝ) + 2))) else 2 / ((n:ℝ) + 2)) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm3 n).query ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have h2n : (2:ℕ) < (n:ℕ) := by
    first
      | exact n_gt_two
      | exact PNat.coe_lt_coe.mpr n_gt_two
      | exact_mod_cast n_gt_two
  have hn2 : (2:ℝ) < (n:ℝ) := by exact_mod_cast h2n
  have h12 : 1 / ((n:ℝ) + 2) ≤ 2 / ((n:ℝ) + 2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have h13 : 1 / ((n:ℝ) + 2) ≤ 3 / ((n:ℝ) + 2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have h23 : 2 / ((n:ℝ) + 2) ≤ 3 / ((n:ℝ) + 2) := by
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    split_ifs <;> linarith
  have hcb : c ≤ 3 / ((n:ℝ) + 2) := by
    rw [hc]
    split_ifs <;> linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h2le : 3 / ((n:ℝ) + 2) ≤ 1 := by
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
    have h3 : 1 / ((n:ℝ) + 2) + 3 / ((n:ℝ) + 2) ≤ 1 := by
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
      ⊆ {ω | rand (t+1) ω ∈ Jump3 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (algorithm3 n).query ((algorithm3 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm3 n).query s))) = bitstringCompl z.val
    rw [hq, hω', hT, xor_bitstring_xxy]
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  unfold pj3
  calc (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hfac T
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Jump3 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

-- ==================== Stage 27 ====================

theorem algorithm3_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm3 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε3 n) * (pGood3 n)) := by
  exact runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1
    h_rand.2.1
    (problemClass n) z (algorithm3 n) (potential3 n)
    (ε3 n) (pGood3 n)
    (eps3_pos n n_gt_two) (pGood3_pos n n_gt_two)
    (Good3 n z) (Worsen3 n z) (BigWorsen3 n z) (Jump3 n z)
    (ms_Good3 n z) (ms_Worsen3 n z) (ms_BigWorsen3 n z) (ms_Jump3 n z)
    (Good3_improves n n_gt_two z)
    (Worsen3_worsens n n_gt_two z)
    (BigWorsen3_bigworsens n n_gt_two z)
    (Jump3_jumps n n_gt_two z)
    (pj3 n) (pj3_pos n n_gt_two) (pj3_lt_one n n_gt_two)
    (Good3_mass n n_gt_two z rand h_rand)
    (Worsen3_mass n n_gt_two z rand h_rand)
    (BigWorsen3_mass n n_gt_two z rand h_rand)
    (Jump3_mass n n_gt_two z rand h_rand)