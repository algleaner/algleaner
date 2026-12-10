-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

abbrev Alg1State (n : PNat) : Type := Bitstring n × Bool × Bitstring n × ℝ

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

-- Randomness enters via the flip mask drawn from `rand` at every step; 1/n < 1 so every point,
-- in particular every optimum, is reachable from every state in one step.
noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let rand := p.1
  let x' := p.2.1.1
  let isInitialised := p.2.1.2.1
  let x := p.2.1.2.2.1
  let fx := p.2.1.2.2.2
  let fx' := p.2.2
  let current_best : Bitstring n :=
    if isInitialised = true then (if fx ≤ fx' then x' else x) else x'
  let current_best_fitness : ℝ :=
    if isInitialised = true then (if fx ≤ fx' then fx' else fx) else fx'
  let mask := rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ rand
  (xorBitstring current_best mask, true, current_best, current_best_fitness)

lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  exact measurable_fst

lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk
    (measurable_const.prod_mk (measurable_const.prod_mk measurable_const))

lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hx' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.1) :=
    measurable_snd.fst.fst
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.1) :=
    measurable_snd.fst.snd.fst
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.1) :=
    measurable_snd.fst.snd.snd.fst
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2) :=
    measurable_snd.fst.snd.snd.snd
  have hfx' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.2) :=
    measurable_snd.snd
  have hB : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.1 = true} := by
    first
    | exact hb (measurableSet_singleton true)
    | exact measurableSet_eq_fun hb measurable_const
  have hLe : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.2.2 ≤ p.2.2} :=
    measurableSet_le hfx hfx'
  have hcb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1) :=
    Measurable.ite hB (Measurable.ite hLe hx' hx) hx'
  have hcf : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.2 else p.2.1.2.2.2) else p.2.2) :=
    Measurable.ite hB (Measurable.ite hLe hfx' hfx) hfx'
  have hmask : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ p.1) :=
    (measurable_rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹).comp measurable_fst
  have hxor : Measurable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2) := by
    first
    | exact Measurable.of_discrete
    | exact measurable_of_countable _
    | exact measurable_of_finite _
    | exact measurable_from_top
    | exact (continuous_of_discreteTopology).measurable
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      xorBitstring
        (if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1)
        (rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ p.1)) :=
    hxor.comp (hcb.prod_mk hmask)
  unfold algorithm1_step
  dsimp only
  exact hq.prod_mk (measurable_const.prod_mk (hcb.prod_mk hcf))

noncomputable abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg1State n
  instMState   := inferInstance
  instTState   := inferInstance
  instPMState  := inferInstance
  instBState   := inferInstance
  instSCTState := inferInstance
  query        := algorithm1_query n
  ms_query     := algorithm1_query_meas n
  init         := algorithm1_init n
  ms_init      := algorithm1_init_meas n
  step         := algorithm1_step n
  ms_step      := algorithm1_step_meas n

noncomputable def runtimeBound1 (n : PNat) : ℝ := (2 : ℝ) ^ (n : ℕ) / ((n : ℕ) : ℝ)

theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBound1 n := by
  -- Intended: fitness levels over the ≤ bandwidthBound·n uncovered-edge levels (improving 1-bit
  -- flip with probability ≥ 1/(e n) from every non-cover), then escape among covers. Broke down at
  -- the bridge from clause 2 of rand_unif2 to a per-step conditional success probability and from
  -- there to the expectation of the sInf-defined runtime.
  sorry

theorem runtimeBound1_beats_random_search :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBound1 n < (2 : ℝ) ^ (n : ℕ) := by
  refine ⟨1, fun n hn => ?_⟩
  unfold runtimeBound1
  have hpos : (0:ℝ) < (2:ℝ) ^ (n:ℕ) := by positivity
  have hn1 : (1:ℝ) < ((n:ℕ):ℝ) := by
    have h1 : (1:ℕ) < (n:ℕ) := by
      first
      | exact_mod_cast hn
      | simpa using (PNat.coe_lt_coe 1 n).mpr hn
    exact_mod_cast h1
  exact div_lt_self hpos hn1

-- PINNED GUARDS (not in names_to_replace, so they compile against whatever the sample provides).
-- They pin both statements to the exact shapes this run is scored on, so a response that proves a
-- weaker or differently-quantified claim fails here rather than being counted as a pass.
private def _zeroshot_runtime_tc
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (h : 2 < n) (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (hr : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBound1 n :=
  algorithm1_runtime fm prob_meas n h z hm filt rand hr

private def _zeroshot_beats_tc :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBound1 n < (2 : ℝ) ^ (n : ℕ) :=
  runtimeBound1_beats_random_search