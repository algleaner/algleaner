-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

import Leanec4.CombinatorialDrift
import Mathlib.Probability.BorelCantelli
import Leanec4.OnePlusOne

/-!
# Combinatorial runtime bounds for black-box algorithms

`runtime_generic_bbalg` (in `Leanec4.Common`) turns two probabilistic conditions —
`has_drift_general` and `pos_jump_to_opt` — into a bound on the expected runtime of a
`BlackBoxAlgorithm`.  Both conditions are stated with conditional expectations, so proving
them for a freshly synthesised algorithm means redoing a measure-theoretic argument each
time.

This file discharges both from *combinatorial* facts about a single application of
`bbalg.step`, using the machinery in `Leanec4.CombinatorialDrift`.  The enabling
observation is the one `runtime_generic_bbalg`'s setting already suggests: the random
stream `rand` feeds the algorithm one fresh draw per iteration, so `rand (t+1)` may be
assumed independent of the past `G t`.  That single assumption (`indep`) replaces every
`fresh`/conditional-expectation hypothesis downstream.

`run_black_box_algorithm` is already in exactly the required Markov form:

    x (t+1) ω = bbalg.step (rand (t+1) ω, x t ω, F i (bbalg.query (x t ω)))

so the obligations below quantify over a *state* `s` and a *draw* `u`, never over `ω`:
they are statements about the algorithm's code, not about the probability space.  They
need only hold for states the algorithm can actually reach (`ReachableState`).

## The natural filtration

`G` is taken to be the natural filtration of `rand` in the `*_natural` variants.  That is
the canonical choice for a black-box algorithm, and it is what makes `indep` a theorem
rather than a hypothesis: `rand_unif2` only states `σ(rand ≤ t) ⊆ G t`, which is the wrong
direction, so for an arbitrary `G` nothing rules out the filtration peeking at
`rand (t+1)`.  Fixing `G` also discharges `hm` and `filt`.

The end product is `runtime_bbalg_of_combinatorial_natural`: no independence hypothesis, no
filtration bookkeeping, no classification to invent.  The general-`G` versions
(`has_drift_general_of_bbalg`, `runtime_bbalg_of_combinatorial`, ...) remain available.
-/

set_option maxHeartbeats 1600000

open MeasureTheory ProbabilityTheory MeasurableSpace BigOperators ENNReal Filter Nat

noncomputable section

variable {Ω : Type u_1}
variable {m0 : MeasurableSpace Ω}
variable {μ : MeasureTheory.Measure Ω}
variable {G : MeasureTheory.Filtration ℕ m0}

/-- **With `G` the natural filtration of the random stream, the black-box process is
adapted** — with no measure-theoretic hypotheses at all: no measure, no `rand_unif2`.
`adap_bbalg` needs `rand_unif2` only for its first clause, `StronglyMeasurable[G t] (rand t)`,
and that clause holds by construction for the natural filtration.  (`adap_bbalg`'s `fm`,
`prob_meas` and `hm` arguments are unused even there.) -/
theorem adap_bbalg_natural
    {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (hf : ∀ t, StronglyMeasurable (rand t))
    (f : X → ℝ) (f_meas : Measurable f)
    (bbalg : BlackBoxAlgorithm X) :
    Adapted (Filtration.natural rand hf) (run_black_box_algorithm f rand bbalg) := by
  have hrand : Adapted (Filtration.natural rand hf) rand := Filtration.adapted_natural hf
  intro t
  induction t with
  | zero =>
    dsimp [run_black_box_algorithm]
    exact (Measurable.comp bbalg.ms_init (hrand 0).measurable).stronglyMeasurable
  | succ t ih =>
    dsimp [run_black_box_algorithm]
    apply Measurable.stronglyMeasurable
    have hprev : Measurable[Filtration.natural rand hf (t+1)]
        (run_black_box_algorithm f rand bbalg t) :=
      Measurable.mono ih.measurable ((Filtration.natural rand hf).mono (Nat.le_succ t)) le_rfl
    exact Measurable.comp bbalg.ms_step
      ((hrand (t+1)).measurable.prod_mk
        (hprev.prod_mk ((f_meas.comp bbalg.ms_query).comp hprev)))

/-- Fitness-aware reachability: like `ReachableState`, but the observed fitness fed to
`step` is the *actual* fitness `f (A.query s)` rather than an arbitrary real.  This is what
the algorithm really sees, and it is what lets a design establish invariants tying a stored
fitness to the stored search point — invariants no comparison-based EA can do without. -/
inductive ReachableWith {X : Type} [MeasurableSpace X]
    (f : X → ℝ) (A : BlackBoxAlgorithm X) : A.State → Prop
  | base (rand : ℕ → Set.Icc (0:ℝ) 1) : ReachableWith f A (A.init rand)
  | next {s : A.State} (rand : ℕ → Set.Icc (0:ℝ) 1) :
      ReachableWith f A s → ReachableWith f A (A.step (rand, s, f (A.query s)))

theorem reachableWith_run_black_box_algorithm
  {X : Type} [MeasurableSpace X]
  (f : X → ℝ) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (bbalg : BlackBoxAlgorithm X)
  : ∀ t ω, ReachableWith f bbalg (run_black_box_algorithm f rand bbalg t ω) := by
  intro t ω
  induction t with
  | zero => exact ReachableWith.base _
  | succ t ih => exact ReachableWith.next _ ih

/-- Every state the algorithm can be in at time `t` is reachable. -/
theorem reachable_run_black_box_algorithm
  {X : Type} [MeasurableSpace X]
  (f : X → ℝ) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (bbalg : BlackBoxAlgorithm X)
  : ∀ t ω, ReachableState bbalg.init bbalg.step (run_black_box_algorithm f rand bbalg t ω) := by
  intro t ω
  induction t with
  | zero => exact ReachableState.base _
  | succ t ih => exact ReachableState.next _ _ ih

/-- **`has_drift_general` from combinatorial facts about one step of a black-box algorithm.** -/
theorem has_drift_general_of_bbalg
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {ι : Type*} [MeasurableSpace ι]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hrandm : ∀ t, Measurable (rand t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance) (G t) μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg))
  (ε p : ℝ) (eps_pos : 0 < ε) (p_nonneg : 0 ≤ p)
  (clsOf : bbalg.State → ι) (hclsOf : Measurable clsOf)
  (Good Worsen BigWorsen : ι → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      ∀ u ∈ Good (clsOf s),
        potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ Worsen (clsOf s))
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ BigWorsen (clsOf s))
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      p ≤ (μ {ω | rand (t+1) ω ∈ Good (clsOf s)}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ Worsen (clsOf s)}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen (clsOf s)}).toReal ≤ ε*(p/4))
  : ∀ N, has_drift_general fm prob_meas N hm filt
      (run_black_box_algorithm (P.F i) rand bbalg) (potential.g i) (ε*(p/4)) := by
  intro N
  haveI := fm
  set x : ℕ → Ω → bbalg.State := run_black_box_algorithm (P.F i) rand bbalg
  have adap_x : Adapted G x := hadap
  have hrand : ∀ t, Measurable (rand t) := hrandm
  have reach : ∀ t ω, ReachableWith (P.F i) bbalg (x t ω) :=
    reachableWith_run_black_box_algorithm (P.F i) rand bbalg
  show ∀ t, (0 : Ω → ℝ) ≤ᵐ[μ] _
  refine additive_drift_combinatorial (𝒢 := G) (N := N)
    (g := fun t ω => potential.g i (x t ω)) fm ?_ ?_ ?_ ?_ ?_
    (fun t ω => clsOf (x t ω)) (fun t => hclsOf.comp (adap_x t).measurable)
    rand hrand indep
    Good Worsen BigWorsen hGood hWorsen hBigWorsen ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun t => (potential.measurable i).comp (adap_x t).measurable |>.stronglyMeasurable
  · intro t
    refine Integrable.mono' (integrable_const 1)
      (((potential.measurable i).comp (adap_x t).measurable).mono (hm t) le_rfl).aestronglyMeasurable
      (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (potential.nonneg i (x t ω))]
    exact potential.ub i (x t ω)
  · exact fun t ω => ⟨potential.nonneg i (x t ω), potential.ub i (x t ω)⟩
  · exact eps_pos
  · exact p_nonneg
  · exact fun t ω hpos hu => improves (x t ω) (reach t ω) hpos _ hu
  · exact fun t ω hpos hlt => worsens (x t ω) (reach t ω) hpos _ hlt
  · exact fun t ω hpos hlt => bigworsens (x t ω) (reach t ω) hpos _ hlt
  · exact fun t ω hpos => p_mass t (x t ω) (reach t ω) hpos
  · exact fun t ω hpos => q_mass t (x t ω) (reach t ω) hpos
  · exact fun t ω hpos => r_mass t (x t ω) (reach t ω) hpos

/-- **`has_drift_general` with the algorithm's own state as the classification.**
Specialisation of `has_drift_general_of_bbalg` to `clsOf := id`, now that no finiteness is
required of the classification type.  The caller supplies `Good`/`Worsen`/`BigWorsen`
indexed directly by `bbalg.State` — no classification has to be invented, and the state may
carry real-valued memory. -/
theorem has_drift_general_of_bbalg_state
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hrandm : ∀ t, Measurable (rand t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance) (G t) μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg))
  (ε p : ℝ) (eps_pos : 0 < ε) (p_nonneg : 0 ≤ p)
  (Good Worsen BigWorsen : bbalg.State → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      ∀ u ∈ Good s,
        potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ Worsen s)
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ BigWorsen s)
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
  : ∀ N, has_drift_general fm prob_meas N hm filt
      (run_black_box_algorithm (P.F i) rand bbalg) (potential.g i) (ε*(p/4)) :=
  has_drift_general_of_bbalg fm prob_meas hm filt rand hrandm indep P i bbalg potential hadap
    ε p eps_pos p_nonneg id measurable_id Good Worsen BigWorsen hGood hWorsen hBigWorsen
    improves worsens bigworsens p_mass q_mass r_mass

/-- The "positive probability of jumping to the optimum" condition, from combinatorics. -/
theorem pos_jump_to_opt_of_bbalg
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {ι : Type*} [MeasurableSpace ι]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hrandm : ∀ t, Measurable (rand t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance) (G t) μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg))
  (clsOf : bbalg.State → ι) (hclsOf : Measurable clsOf)
  (pj : ℝ)
  (Jump : ι → Set (ℕ → Set.Icc (0:ℝ) 1)) (hJump : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump q.1})
  (jumps : ∀ s, ReachableWith (P.F i) bbalg s → ∀ u ∈ Jump (clsOf s),
      potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) = 0)
  (jump_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → pj ≤ (μ {ω | rand (t+1) ω ∈ Jump (clsOf s)}).toReal)
  : ∀ t : ℕ, (fun _ => pj) ≤ᵐ[μ]
      condexp (G t) μ ({ω | (potential.g i)
        (run_black_box_algorithm (P.F i) rand bbalg (t + 1) ω) = 0}.indicator 1) := by
  haveI := fm
  set x : ℕ → Ω → bbalg.State := run_black_box_algorithm (P.F i) rand bbalg
  have adap_x : Adapted G x := hadap
  have hrand : ∀ t, Measurable (rand t) := hrandm
  have reach : ∀ t ω, ReachableWith (P.F i) bbalg (x t ω) :=
    reachableWith_run_black_box_algorithm (P.F i) rand bbalg
  intro t
  have hcls : Measurable[G t] (fun ω => clsOf (x t ω)) := hclsOf.comp (adap_x t).measurable
  have hA : MeasurableSet {ω | rand (t+1) ω ∈ Jump (clsOf (x t ω))} :=
    measurableSet_class_event (𝒢 := G) (fun ω => clsOf (x t ω)) hcls
      (rand (t+1)) (hrand (t+1)) Jump hJump
  have hE : MeasurableSet {ω | potential.g i (x (t+1) ω) = 0} :=
    (((potential.measurable i).comp (adap_x (t+1)).measurable).mono (hm (t+1)) le_rfl)
      (measurableSet_singleton 0)
  have hsub : ∀ ω, ({ω | rand (t+1) ω ∈ Jump (clsOf (x t ω))}).indicator (1 : Ω → ℝ) ω
      ≤ ({ω | potential.g i (x (t+1) ω) = 0}).indicator (1 : Ω → ℝ) ω := by
    intro ω
    by_cases h : rand (t+1) ω ∈ Jump (clsOf (x t ω))
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | rand (t+1) ω' ∈ Jump (clsOf (x t ω'))} from h),
        Set.indicator_of_mem
          (show ω ∈ {ω' | potential.g i (x (t+1) ω') = 0} from jumps (x t ω) (reach t ω) _ h)]
    · rw [Set.indicator_of_not_mem (show ω ∉ {ω' | rand (t+1) ω' ∈ Jump (clsOf (x t ω'))} from h)]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  calc (fun _ => pj)
      ≤ᵐ[μ] μ[({ω | rand (t+1) ω ∈ Jump (clsOf (x t ω))}).indicator (1 : Ω → ℝ) | G t] := by
        filter_upwards [condexp_class_event (𝒢 := G) fm (fun ω => clsOf (x t ω)) hcls
          (rand (t+1)) (hrand (t+1)) (indep t) Jump hJump] with ω hω
        rw [hω]
        exact jump_mass t (x t ω) (reach t ω)
    _ ≤ᵐ[μ] μ[({ω | potential.g i (x (t+1) ω) = 0}).indicator (1 : Ω → ℝ) | G t] :=
        condexp_mono (Integrable.indicator (integrable_const 1) hA)
          (Integrable.indicator (integrable_const 1) hE) (eventually_of_forall hsub)

/-- **Runtime bound for a black-box algorithm from combinatorial obligations only.** -/
theorem runtime_bbalg_of_combinatorial
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  {ι : Type*} [MeasurableSpace ι]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hrandm : ∀ t, Measurable (rand t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance) (G t) μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg))
  (ε p : ℝ) (eps_pos : 0 < ε) (p_pos : 0 < p)
  (clsOf : bbalg.State → ι) (hclsOf : Measurable clsOf)
  (Good Worsen BigWorsen Jump : ι → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (hJump : MeasurableSet {q : ι × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump q.1})
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      ∀ u ∈ Good (clsOf s),
        potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ Worsen (clsOf s))
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ BigWorsen (clsOf s))
  (jumps : ∀ s, ReachableWith (P.F i) bbalg s → ∀ u ∈ Jump (clsOf s),
      potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) = 0)
  (pj : ℝ) (pj_pos : 0 < pj) (pj_lt_one : pj < 1)
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      p ≤ (μ {ω | rand (t+1) ω ∈ Good (clsOf s)}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ Worsen (clsOf s)}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen (clsOf s)}).toReal ≤ ε*(p/4))
  (jump_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → pj ≤ (μ {ω | rand (t+1) ω ∈ Jump (clsOf s)}).toReal)
  :
  ∫ ω, ((runtime_bbalg_fun (P.F i) rand bbalg ω : ENNReal).toReal) ∂μ ≤ 1 / (ε*(p/4)) := by
  refine runtime_generic_bbalg_adapted fm prob_meas hm filt rand P i bbalg hadap potential
    (ε*(p/4)) (by positivity) ⟨ENNReal.ofReal pj, ?_, ?_, ?_⟩ ?_
  · rw [ENNReal.toReal_ofReal pj_pos.le]; exact pj_pos
  · rw [ENNReal.toReal_ofReal pj_pos.le]; exact pj_lt_one
  · rw [ENNReal.toReal_ofReal pj_pos.le]
    exact pos_jump_to_opt_of_bbalg fm prob_meas hm filt rand hrandm indep P i bbalg potential
      hadap clsOf hclsOf pj Jump hJump jumps jump_mass
  · exact has_drift_general_of_bbalg fm prob_meas hm filt rand hrandm indep P i bbalg potential
      hadap ε p eps_pos p_pos.le clsOf hclsOf Good Worsen BigWorsen hGood hWorsen hBigWorsen
      improves worsens bigworsens p_mass q_mass r_mass

/-! ## Discharging the independence assumption

`indep` is not a new axiom: it is a theorem as soon as `G` is the natural filtration of the
random stream, which is the canonical choice for a black-box algorithm.  The `iIndepFun`
clause of `rand_unif2` is exactly what is needed. -/

/-- If the random stream is independent across time and `G` is its natural filtration, the
draw consumed at step `t+1` is independent of the past `G t`.  (Mathlib's
`iIndepFun.indep_comap_natural_of_lt` carries spurious `NormedAddCommGroup` / `BorelSpace`
side conditions inherited from its section variables; this restates it without them.) -/
theorem indep_comap_natural_succ
  {β : Type*} [TopologicalSpace β] [TopologicalSpace.MetrizableSpace β]
  [mβ : MeasurableSpace β] [BorelSpace β]
  [IsProbabilityMeasure μ]
  (f : ℕ → Ω → β) (hf : ∀ t, StronglyMeasurable (f t))
  (hindep : iIndepFun (fun _ => mβ) f μ)
  : ∀ t : ℕ, Indep (MeasurableSpace.comap (f (t+1)) mβ)
      (MeasureTheory.Filtration.natural f hf t) μ := by
  intro t
  suffices h : Indep (⨆ k ∈ ({t+1} : Set ℕ), MeasurableSpace.comap (f k) mβ)
      (⨆ k ∈ {k | k ≤ t}, MeasurableSpace.comap (f k) mβ) μ by
    rwa [iSup_singleton] at h
  refine indep_iSup_of_disjoint (fun k => (hf k).measurable.comap_le) hindep ?_
  simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_setOf_eq]
  omega

/-- The `indep` hypothesis, from independence of the stream across time alone. -/
theorem indep_of_iIndepFun_natural
  [IsProbabilityMeasure μ]
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hf : ∀ t, StronglyMeasurable (rand t))
  (hindep : iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)
  : ∀ t : ℕ, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance)
      (MeasureTheory.Filtration.natural rand hf t) μ :=
  indep_comap_natural_succ rand hf (by
    have hb : (inferInstance : MeasurableSpace (ℕ → Set.Icc (0:ℝ) 1))
        = borel (ℕ → Set.Icc (0:ℝ) 1) := BorelSpace.measurable_eq
    simpa [hb] using hindep)

/-- The same, packaged from `rand_unif2` (whose third clause is exactly `iIndepFun`). -/
theorem indep_of_rand_unif2_natural
  {G : MeasureTheory.Filtration ℕ m0}
  [IsProbabilityMeasure μ]
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  (hf : ∀ t, StronglyMeasurable (rand t))
  : ∀ t : ℕ, Indep (MeasurableSpace.comap (rand (t+1)) inferInstance)
      (MeasureTheory.Filtration.natural rand hf t) μ :=
  indep_of_iIndepFun_natural rand hf rand_h.2.2

/-- **`has_drift_general` from combinatorics alone, with no independence hypothesis.**
Taking `G` to be the natural filtration of the random stream discharges `indep` (and `hm`,
`filt`) internally, via `indep_of_rand_unif2_natural`. -/
theorem has_drift_general_of_bbalg_state_natural
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hf : ∀ t, StronglyMeasurable (rand t))
  (hindep : iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (ε p : ℝ) (eps_pos : 0 < ε) (p_nonneg : 0 ≤ p)
  (Good Worsen BigWorsen : bbalg.State → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      ∀ u ∈ Good s,
        potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ Worsen s)
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ BigWorsen s)
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
  : ∀ N, has_drift_general fm prob_meas N
      (Filtration.natural rand hf).le
      (fun t => (Filtration.natural rand hf).mono (Nat.le_succ t))
      (run_black_box_algorithm (P.F i) rand bbalg) (potential.g i) (ε*(p/4)) := by
  haveI := prob_meas
  exact has_drift_general_of_bbalg_state fm prob_meas
    (Filtration.natural rand hf).le
    (fun t => (Filtration.natural rand hf).mono (Nat.le_succ t))
    rand (fun t => (hf t).measurable) (indep_of_iIndepFun_natural rand hf hindep)
    P i bbalg potential
    (adap_bbalg_natural rand hf (P.F i) (P.measurable i) bbalg)
    ε p eps_pos p_nonneg
    Good Worsen BigWorsen hGood hWorsen hBigWorsen
    improves worsens bigworsens p_mass q_mass r_mass

/-- **Harness entry point: runtime bound from combinatorial obligations alone.**
`G` is the natural filtration of the random stream, so `indep`, `hm` and `filt` are all
discharged internally; the classification is the algorithm's own state, so none has to be
invented.  What remains are statements about a single application of `bbalg.step` (for
reachable states and arbitrary draws) and the probabilities of explicitly described sets of
draws — no conditional expectations, no filtration bookkeeping. -/
theorem runtime_bbalg_of_combinatorial_natural
  {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hf : ∀ t, StronglyMeasurable (rand t))
  (hindep : iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (ε p : ℝ) (eps_pos : 0 < ε) (p_pos : 0 < p)
  (Good Worsen BigWorsen Jump : bbalg.State → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (hJump : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump q.1})
  -- POINTWISE OBLIGATIONS: one application of `bbalg.step`
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      ∀ u ∈ Good s,
        potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) → u ∈ Worsen s)
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) →
        u ∈ BigWorsen s)
  (jumps : ∀ s, ReachableWith (P.F i) bbalg s → ∀ u ∈ Jump s,
      potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) = 0)
  (pj : ℝ) (pj_pos : 0 < pj) (pj_lt_one : pj < 1)
  -- COUNTING OBLIGATIONS
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
  (jump_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → pj ≤ (μ {ω | rand (t+1) ω ∈ Jump s}).toReal)
  :
  ∫ ω, ((runtime_bbalg_fun (P.F i) rand bbalg ω : ENNReal).toReal) ∂μ ≤ 4 / (ε*p) := by
  have rw_expr :  4 / (ε*p) = 1 / (ε*(p/4)) := by ring_nf
  rw[rw_expr]
  haveI := prob_meas
  exact runtime_bbalg_of_combinatorial fm prob_meas
    (Filtration.natural rand hf).le
    (fun t => (Filtration.natural rand hf).mono (Nat.le_succ t))
    rand (fun t => (hf t).measurable) (indep_of_iIndepFun_natural rand hf hindep)
    P i bbalg potential
    (adap_bbalg_natural rand hf (P.F i) (P.measurable i) bbalg)
    ε p eps_pos p_pos id measurable_id
    Good Worsen BigWorsen Jump hGood hWorsen hBigWorsen hJump
    improves worsens bigworsens jumps pj pj_pos pj_lt_one
    p_mass q_mass r_mass jump_mass

/-! ## A filtration-free specification of the random stream

`rand_unif2` bundles three things, and its middle clause is a *conditional* statement only
because the filtration there is arbitrary.  Once `G` is the natural filtration of `rand`,
the conditioning is derivable rather than assumed, and the specification separates into
three independent facts with no filtration mentioned at all.

`rand_unif2_natural_of_rand_unif3` shows nothing is lost: `rand_unif3` implies `rand_unif2`
for the natural filtration, so every existing lemma keeps working.  Clauses (1) and (2) are
exactly what `runtime_bbalg_of_combinatorial_natural` asks for, and clause (3) is what an
instantiation needs to compute the probabilities of its own draw sets. -/

/-- A coordinate box in the sample space of one draw. -/
def randBox (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool) :
    Set (ℕ → Set.Icc (0:ℝ) 1) :=
  ⋂ i ∈ I, if b i then {u | u i ≤ p i} else {u | p i < u i}

lemma measurableSet_randBox (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool) :
    MeasurableSet (randBox I p b) := by
  refine MeasurableSet.biInter I.countable_toSet (fun i _ => ?_)
  by_cases h : b i
  · simp only [h, if_true]
    exact (measurable_pi_apply i) measurableSet_Iic
  · simp only [h, if_false, Bool.false_eq_true]
    exact (measurable_pi_apply i) measurableSet_Ioi

/-- **`rand_unif3`**: what the random stream provides, stated without any filtration.
Three separate facts instead of `rand_unif2`'s entangled bundle. -/
def rand_unif3 (μ : Measure Ω) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=
  -- (1) each draw is measurable
  (∀ t, StronglyMeasurable (rand t)) ∧
  -- (2) the draws at different times are independent
  (iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ) ∧
  -- (3) within a draw, the coordinates are independent and uniform on `[0,1]`
  (∀ (t : ℕ) (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool),
      μ {ω | rand t ω ∈ randBox I p b}
        = ENNReal.ofReal (∏ i ∈ I, if b i then (p i : ℝ) else 1 - (p i : ℝ)))

lemma prod_box_nonneg (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool) :
    (0:ℝ) ≤ ∏ i ∈ I, (if b i then (p i : ℝ) else 1 - (p i : ℝ)) := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  have h1 : (0:ℝ) ≤ (p i : ℝ) := (p i).2.1
  have h2 : ((p i : ℝ)) ≤ 1 := (p i).2.2
  by_cases hb : b i
  · simp only [hb, if_true]; exact h1
  · simp only [hb, if_false, Bool.false_eq_true]; linarith

/-- **`rand_unif3` is a complete replacement for `rand_unif2`.**  Under the natural
filtration the conditional clause of `rand_unif2` is a *consequence* of independence across
time plus the unconditional law of a single draw. -/
theorem rand_unif2_natural_of_rand_unif3
    [IsProbabilityMeasure μ]
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (hf : ∀ t, StronglyMeasurable (rand t))
    (h : rand_unif3 μ rand) :
    rand_unif2 μ (Filtration.natural rand hf) rand := by
  refine ⟨Filtration.adapted_natural hf, ?_, h.2.1⟩
  intro t I p b
  have hset : (⋂ i ∈ I, if b i then {ω | (rand (t+1) ω) i ≤ p i}
                        else {ω | p i < (rand (t+1) ω) i})
      = {ω | rand (t+1) ω ∈ randBox I p b} := by
    ext ω
    simp only [randBox, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro hh i hi
      have := hh i hi
      by_cases hb : b i <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at this ⊢ <;>
        exact this
    · intro hh i hi
      have := hh i hi
      by_cases hb : b i <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at this ⊢ <;>
        exact this
  rw [hset]
  refine Filter.EventuallyEq.symm
    ((fresh_of_indep inferInstance (rand (t+1)) (hf (t+1)).measurable
      (indep_of_iIndepFun_natural rand hf h.2.1 t) (randBox I p b)
      (measurableSet_randBox I p b)).trans
    (eventually_of_forall (fun _ => by
      rw [h.2.2 (t+1) I p b, ENNReal.toReal_ofReal (prod_box_nonneg I p b)])))

/-! ## Computing the probability of a mask event -/

/-- Probability that a draw induces exactly the bitstring `x`, at **any** time index `t`
(including `0`), for any bit-flip rate `p`.  Straight from clause (3) of `rand_unif3`. -/
lemma prob_rand_bits_of_unif3
    (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}
      = ENNReal.ofReal (∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal) := by
  classical
  set pm : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨p.toReal, hp⟩ with hpm
  set b : ℕ → Bool := fun j => if hj : j < n then getBit x ⟨j, hj⟩ else false with hb
  have hchar : ∀ (u : ℕ → Set.Icc (0:ℝ) 1),
      (rand_bits_of_rand2 n p u = x)
        ↔ ∀ i : Fin n, (if ((u i : ℝ)) ≤ p.toReal then true else false) = getBit x i := by
    intro u
    rw [← bitstring_ext_iff]
    constructor
    · intro hh i; rw [← hh i]; simp only [rand_bits_of_rand2, getBit_ofFn]
    · intro hh i; rw [← hh i]; simp only [rand_bits_of_rand2, getBit_ofFn]
  have hset : {ω | rand_bits_of_rand2 n p (rand t ω) = x}
      = {ω | rand t ω ∈ randBox (Finset.range n) pm b} := by
    ext ω
    simp only [Set.mem_setOf_eq, randBox, Set.mem_iInter, Finset.mem_range, hchar]
    constructor
    · intro hx j hj
      have hxj := hx ⟨j, hj⟩
      simp only [hb, dif_pos hj]
      by_cases hgb : getBit x ⟨j, hj⟩
      · simp only [hgb, if_true] at hxj ⊢
        simp only [Set.mem_setOf_eq, hpm, ← Subtype.coe_le_coe]
        by_contra hcon
        rw [if_neg hcon] at hxj
        exact Bool.noConfusion hxj
      · simp only [hgb, if_false, Bool.false_eq_true] at hxj ⊢
        simp only [Set.mem_setOf_eq, hpm, ← Subtype.coe_lt_coe]
        by_contra hcon
        push_neg at hcon
        rw [if_pos hcon] at hxj
        exact Bool.noConfusion hxj
    · intro hh i
      have hi := hh i.1 i.2
      simp only [hb, dif_pos i.2, Fin.eta] at hi
      by_cases hgb : getBit x i
      · rw [hgb] at hi ⊢
        simp only [if_true, Set.mem_setOf_eq, hpm, ← Subtype.coe_le_coe] at hi
        rw [if_pos hi]
      · simp only [Bool.not_eq_true] at hgb
        rw [hgb] at hi ⊢
        simp only [if_false, Bool.false_eq_true, Set.mem_setOf_eq, hpm,
          ← Subtype.coe_lt_coe] at hi
        rw [if_neg (not_le.mpr hi)]
  rw [hset, h.2.2 t (Finset.range n) pm b]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun j => if b j then ((pm j : ℝ)) else 1 - (pm j : ℝ)) n]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hb, hpm, dif_pos i.2, Fin.eta]

/-- Per-bit version of `prob_rand_bits_of_unif3`: the probability that a draw induces exactly
the bitstring `x` under a **per-coordinate** rate vector `ps`, at any time index `t`.  Same
proof as the scalar case, with the constant rate replaced by a `dite` on `j < n`. -/
lemma prob_rand_bits_vec_of_unif3
    (n : ℕ+) (ps : Fin n → ℝ≥0∞) (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}
      = ENNReal.ofReal (∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal) := by
  classical
  set pm : ℕ → Set.Icc (0:ℝ) 1 :=
    fun j => if hj : j < n then ⟨(ps ⟨j, hj⟩).toReal, hps ⟨j, hj⟩⟩ else ⟨0, by norm_num⟩ with hpm
  set b : ℕ → Bool := fun j => if hj : j < n then getBit x ⟨j, hj⟩ else false with hb
  have hchar : ∀ (u : ℕ → Set.Icc (0:ℝ) 1),
      (rand_bits_of_rand2_vec n ps u = x)
        ↔ ∀ i : Fin n, (if ((u i : ℝ)) ≤ (ps i).toReal then true else false) = getBit x i := by
    intro u
    rw [← bitstring_ext_iff]
    constructor
    · intro hh i; rw [← hh i]; simp only [rand_bits_of_rand2_vec, getBit_ofFn]
    · intro hh i; rw [← hh i]; simp only [rand_bits_of_rand2_vec, getBit_ofFn]
  have hset : {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}
      = {ω | rand t ω ∈ randBox (Finset.range n) pm b} := by
    ext ω
    simp only [Set.mem_setOf_eq, randBox, Set.mem_iInter, Finset.mem_range, hchar]
    constructor
    · intro hx j hj
      have hxj := hx ⟨j, hj⟩
      simp only [hb, dif_pos hj]
      by_cases hgb : getBit x ⟨j, hj⟩
      · simp only [hgb, if_true] at hxj ⊢
        simp only [Set.mem_setOf_eq, hpm, dif_pos hj, ← Subtype.coe_le_coe]
        by_contra hcon
        rw [if_neg hcon] at hxj
        exact Bool.noConfusion hxj
      · simp only [hgb, if_false, Bool.false_eq_true] at hxj ⊢
        simp only [Set.mem_setOf_eq, hpm, dif_pos hj, ← Subtype.coe_lt_coe]
        by_contra hcon
        push_neg at hcon
        rw [if_pos hcon] at hxj
        exact Bool.noConfusion hxj
    · intro hh i
      have hi := hh i.1 i.2
      simp only [hb, dif_pos i.2, Fin.eta] at hi
      by_cases hgb : getBit x i
      · rw [hgb] at hi ⊢
        simp only [if_true, Set.mem_setOf_eq, hpm, dif_pos i.2, Fin.eta,
          ← Subtype.coe_le_coe] at hi
        rw [if_pos hi]
      · simp only [Bool.not_eq_true] at hgb
        rw [hgb] at hi ⊢
        simp only [if_false, Bool.false_eq_true, Set.mem_setOf_eq, hpm, dif_pos i.2, Fin.eta,
          ← Subtype.coe_lt_coe] at hi
        rw [if_neg (not_le.mpr hi)]
  rw [hset, h.2.2 t (Finset.range n) pm b]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun j => if b j then ((pm j : ℝ)) else 1 - (pm j : ℝ)) n]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hb, hpm, dif_pos i.2, Fin.eta]


lemma toReal_half : ((1:ℝ≥0∞)/2).toReal = 1/2 := by
  rw [ENNReal.toReal_div]; simp

/-- Uniform sampling: every bitstring is equally likely, at any time index. -/
lemma prob_rand_bits_half_of_unif3
    (n : ℕ+) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x} = punif_n n := by
  have hp : ((1:ℝ≥0∞)/2).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [toReal_half]; constructor <;> norm_num
  rw [prob_rand_bits_of_unif3 n (1/2) hp rand h t x, toReal_half]
  have hprod : (∏ _i : Fin n, (if getBit x _i then (1:ℝ)/2 else 1 - 1/2))
      = (1/2 : ℝ) ^ (n:ℕ) := by
    rw [Finset.prod_congr rfl (fun i _ => by norm_num : ∀ i ∈ Finset.univ,
      (if getBit x i then (1:ℝ)/2 else 1 - 1/2) = 1/2)]
    simp
  rw [hprod, punif_n, ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [show (1:ℝ)/2 = ((2:ℝ))⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

lemma prob_rand_bits_of_vec_half_of_unif3
    (n : ℕ+) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2_vec n (fun _ => (1/2)) (rand t ω) = x} = punif_n n := by
  have hp : ∀ i : Fin n, ((1:ℝ≥0∞)/2).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rw [toReal_half]; constructor <;> norm_num

  rw [prob_rand_bits_vec_of_unif3 n (fun _ => (1/2)) hp rand h t x, toReal_half]

  simp
  dsimp[punif_n]
  have hprod : (∏ _i : Fin n, (if getBit x _i then 2⁻¹ else 1 - 2⁻¹))
      = (2⁻¹: ℝ ) ^ (n:ℕ) := by
    rw [Finset.prod_congr rfl (fun i _ => by norm_num : ∀ i ∈ Finset.univ,
      (if getBit x i then (2 : ℝ)⁻¹ else 1 - 2⁻¹) = 1/2)]
    simp
  --simp
  rw[hprod,ENNReal.ofReal_pow (by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num


lemma prod_rate_nonneg (n : ℕ+) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) (x : Bitstring n) :
    (0:ℝ) ≤ ∏ i : Fin n, (if getBit x i then c else 1 - c) := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  by_cases hb : getBit x i
  · simp only [hb, if_true]; exact hc.1
  · simp only [hb, if_false, Bool.false_eq_true]; linarith [hc.2]

/-- `.toReal` form, matching the shape of `prob_mut_mask`. -/
lemma prob_rand_bits_of_unif3_toReal
    (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}).toReal
      = ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal := by
  rw [prob_rand_bits_of_unif3 n p hp rand h t x,
      ENNReal.toReal_ofReal (prod_rate_nonneg n p.toReal hp x)]

/-- Per-bit version of `prod_rate_nonneg`. -/
lemma prod_rate_vec_nonneg (n : ℕ+) (cs : Fin n → ℝ) (hcs : ∀ i, cs i ∈ Set.Icc (0:ℝ) 1)
    (x : Bitstring n) :
    (0:ℝ) ≤ ∏ i : Fin n, (if getBit x i then cs i else 1 - cs i) := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  by_cases hb : getBit x i
  · simp only [hb, if_true]; exact (hcs i).1
  · simp only [hb, if_false, Bool.false_eq_true]; linarith [(hcs i).2]

/-- Per-bit sampler in `.toReal` form — the shape the combinatorial `p_mass` / `jump_mass`
obligations need for a state-dependent (learned) bias vector. -/
lemma prob_rand_bits_vec_of_unif3_toReal
    (n : ℕ+) (ps : Fin n → ℝ≥0∞) (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}).toReal
      = ∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal := by
  rw [prob_rand_bits_vec_of_unif3 n ps hps rand h t x,
      ENNReal.toReal_ofReal (prod_rate_vec_nonneg n (fun i => (ps i).toReal) hps x)]

/-- Uniform case in `.toReal` form. -/
lemma prob_rand_bits_half_of_unif3_toReal
    (n : ℕ+) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
    (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x}).toReal = (1/2:ℝ)^(n:ℕ) := by
  rw [prob_rand_bits_half_of_unif3 n rand h t x, punif_n,
    ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num
