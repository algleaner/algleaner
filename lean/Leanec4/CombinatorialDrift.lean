-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

import Leanec4.Common
import Mathlib.Probability.ConditionalExpectation

/-!
# Combinatorial additive drift conditions

`simple_additive_drift_cond` (in `Leanec4.DriftAnalysis`) asks the prover for three
conditional-expectation inequalities `p_cond`, `q_cond`, `r_cond`.  Each of them mixes the
real content — *which random draws make the algorithm move, and how likely they are* —
with a lot of measure-theoretic plumbing (indicators of the "not yet optimal" event,
conditional expectations, integrability).

This file strips the plumbing off.  Nothing here assumes elitism or any other structural
property of the search heuristic.  The only structural input is:

* the step from time `t` to `t+1` is driven by randomness `rnd (t+1)` that is independent
  of the past `𝒢 t` (`indep`), and
* the past influences that step only through a `𝒢 t`-measurable classification
  `cls t : Ω → ι` of the algorithm's state.

`ι` is an **arbitrary measurable space** — there is no finiteness or countability
requirement, so `cls t := x t` with `ι` the algorithm's whole state type is allowed, real-
valued internal memory (bias vectors, temperatures, fitness memos) included.  This rests on
`condexp_joint_event`, a freezing lemma proved here from `Measure.prod_eq`: independence
makes the joint law of `(state, draw)` a product measure on every `𝒢 t`-set, so
conditioning on the past reduces to freezing the state and integrating out the draw.

The price of that generality is that `Good`/`Worsen`/`BigWorsen` must be *jointly*
measurable — their graphs `{(i,u) | u ∈ Good i}` measurable in `ι × ρ`, not merely each
section `Good i` measurable in `ρ`.  For a countable discrete `ι` the two coincide;
`measurableSet_graph_of_countable` performs that conversion.

## What the model is left to prove

`additive_drift_combinatorial` reduces the three drift conditions to six obligations, none
of which mentions a conditional expectation:

*Pointwise (combinatorics of the step — "which bit flips are the correct ones"):*
* `improves`    — a draw in `Good i` from a non-optimal state drops `g` by `ε`;
* `worsens`     — any step that increases `g` at all used a draw in `Worsen i`;
* `bigworsens`  — any step that increases `g` by more than `ε` used a draw in `BigWorsen i`.

*Counting (probabilities of explicitly described sets of draws):*
* `p_mass` — `μ (Good i) ≥ p`;
* `q_mass` — `μ (Worsen i) ≤ p/2`;
* `r_mass` — `μ (BigWorsen i) ≤ ε·p/4`.

Note the directions: `Good` may be any *sub*set of the genuinely improving draws (so the
model can pick an easy-to-count subset, e.g. "flip exactly one 0-bit"), while `Worsen` and
`BigWorsen` must be *super*sets of the genuinely harmful draws (so the model can pick an
easy-to-count superset).  An elitist heuristic instantiates `Worsen := fun _ => ∅`, which
makes `worsens`, `bigworsens`, `q_mass` and `r_mass` trivial — elitism is a special case
here, not an assumption.
-/

set_option maxHeartbeats 1600000

open MeasureTheory ProbabilityTheory BigOperators ENNReal TopologicalSpace
open MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section

variable {Ω : Type u_1}
variable {m0 : MeasurableSpace Ω}
variable {μ : MeasureTheory.Measure Ω}
variable {𝒢 : MeasureTheory.Filtration ℕ m0}
variable {g : ℕ → Ω → ℝ}
variable {ε p c : ℝ}
variable {N : ℕ}

/-! ## Step 1: freezing the past — conditional probability becomes counting -/

/-- **Freezing, step 1.**  If `r` is independent of `𝒢 t` and `s` is `𝒢 t`-measurable, then
under `μ` restricted to any `A ∈ 𝒢 t` the joint law of `(s, r)` is a product measure. -/
theorem map_pair_eq_prod_of_indep
  {ι ρ : Type*} [MeasurableSpace ι] [MeasurableSpace ρ] {t : ℕ}
  (fm : IsFiniteMeasure μ)
  (s : Ω → ι) (hs : Measurable[𝒢 t] s)
  (r : Ω → ρ) (hr : Measurable r)
  (hindep : Indep (MeasurableSpace.comap r inferInstance) (𝒢 t) μ)
  (A : Set Ω) (hA : MeasurableSet[𝒢 t] A)
  : ((μ.restrict A).map s).prod (μ.map r)
      = (μ.restrict A).map (fun ω => (s ω, r ω)) := by
  haveI := fm
  have hs0 : Measurable s := hs.mono (𝒢.le t) le_rfl
  refine Measure.prod_eq (fun S R hS hR => ?_)
  have hpair : Measurable (fun ω => (s ω, r ω)) := hs0.prod_mk hr
  rw [Measure.map_apply hpair (hS.prod hR), Measure.map_apply hs0 hS,
    Measure.map_apply hr hR]
  have hpre : (fun ω => (s ω, r ω)) ⁻¹' (S ×ˢ R) = (s ⁻¹' S) ∩ (r ⁻¹' R) := rfl
  rw [hpre, Measure.restrict_apply ((hs0 hS).inter (hr hR)),
    Measure.restrict_apply (hs0 hS)]
  have h1 : MeasurableSet[MeasurableSpace.comap r inferInstance] (r ⁻¹' R) := ⟨R, hR, rfl⟩
  have h2 : MeasurableSet[𝒢 t] (s ⁻¹' S ∩ A) := (hs hS).inter hA
  have hmul := (Indep_iff _ _ μ).mp hindep (r ⁻¹' R) (s ⁻¹' S ∩ A) h1 h2
  have hset : s ⁻¹' S ∩ r ⁻¹' R ∩ A = r ⁻¹' R ∩ (s ⁻¹' S ∩ A) := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [hset, hmul, mul_comm]

/-- **Freezing lemma.**  With `r` independent of `𝒢 t` and `s` `𝒢 t`-measurable, the
conditional probability of a *jointly* measurable event in `(s, r)` is obtained by freezing
`s` at its current value and integrating out `r`.

No finiteness or countability of the state space `ι` is required — this is what lets the
classification below be the algorithm's whole state, real-valued internal memory included. -/
theorem condexp_joint_event
  {ι ρ : Type*} [MeasurableSpace ι] [MeasurableSpace ρ] {t : ℕ}
  (fm : IsFiniteMeasure μ)
  (s : Ω → ι) (hs : Measurable[𝒢 t] s)
  (r : Ω → ρ) (hr : Measurable r)
  (hindep : Indep (MeasurableSpace.comap r inferInstance) (𝒢 t) μ)
  (B : Set (ι × ρ)) (hB : MeasurableSet B)
  : μ[{ω | (s ω, r ω) ∈ B}.indicator (1 : Ω → ℝ) | 𝒢 t]
      =ᵐ[μ] fun ω => ((μ.map r) (Prod.mk (s ω) ⁻¹' B)).toReal := by
  haveI := fm
  set ν : Measure ρ := μ.map r with hν
  haveI : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.map_apply hr MeasurableSet.univ]; exact measure_lt_top μ _⟩
  have hs0 : Measurable s := hs.mono (𝒢.le t) le_rfl
  have hpair : Measurable (fun ω => (s ω, r ω)) := hs0.prod_mk hr
  have hEv : MeasurableSet {ω | (s ω, r ω) ∈ B} := hpair hB
  set frz : ι → ℝ := fun i => (ν (Prod.mk i ⁻¹' B)).toReal
  have hfrzm : Measurable frz := (measurable_measure_prod_mk_left hB).ennreal_toReal
  have hfrz_le : ∀ i, frz i ≤ (ν Set.univ).toReal := fun i =>
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Set.subset_univ _))
  have hfrz_nonneg : ∀ i, 0 ≤ frz i := fun i => ENNReal.toReal_nonneg
  have hg_int : Integrable (fun ω => frz (s ω)) μ := by
    refine Integrable.mono' (integrable_const ((ν Set.univ).toReal))
      (hfrzm.comp hs0).aestronglyMeasurable (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hfrz_nonneg (s ω))]
    exact hfrz_le (s ω)
  refine (ae_eq_condexp_of_forall_setIntegral_eq (𝒢.le t)
    (Integrable.indicator (integrable_const 1) hEv)
    (fun S _ _ => hg_int.integrableOn) (fun S hS _ => ?_) ?_).symm
  · have hmap := map_pair_eq_prod_of_indep fm s hs r hr hindep S hS
    have hlhs : ∫ ω in S, frz (s ω) ∂μ
        = (∫⁻ i, ν (Prod.mk i ⁻¹' B) ∂((μ.restrict S).map s)).toReal := by
      rw [← integral_map hs0.aemeasurable hfrzm.aestronglyMeasurable]
      exact integral_toReal (measurable_measure_prod_mk_left hB).aemeasurable
        (ae_of_all _ (fun i => measure_lt_top ν _))
    have hrhs : ∫ ω in S, ({ω | (s ω, r ω) ∈ B}).indicator (fun _ => (1:ℝ)) ω ∂μ
        = (∫⁻ i, ν (Prod.mk i ⁻¹' B) ∂((μ.restrict S).map s)).toReal := by
      rw [show ({ω : Ω | (s ω, r ω) ∈ B}).indicator (fun _ => (1:ℝ))
            = ({ω : Ω | (s ω, r ω) ∈ B}).indicator (1 : Ω → ℝ) from rfl,
        integral_indicator_one hEv, ← Measure.prod_apply hB, hmap,
        Measure.map_apply hpair hB]
      rfl
    rw [hlhs]
    exact hrhs.symm
  · exact (hfrzm.comp hs).stronglyMeasurable.aeStronglyMeasurable'

/-- Sectionwise measurability of `S` suffices to make its graph measurable when the
classification type is countable and discrete (e.g. `ι := Bitstring n`).  For a general
classification type the graph condition has to be checked directly. -/
theorem measurableSet_graph_of_countable
  {ι ρ : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace ρ]
  (S : ι → Set ρ) (hS : ∀ i, MeasurableSet (S i))
  : MeasurableSet {q : ι × ρ | q.2 ∈ S q.1} := by
  have hsplit : {q : ι × ρ | q.2 ∈ S q.1} = ⋃ i : ι, ({i} ×ˢ S i) := by
    ext ⟨i, u⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, hj, h⟩ => hj ▸ h⟩
  rw [hsplit]
  exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hS i))

/-- A classification-dependent event is measurable. -/
theorem measurableSet_class_event
  {ι ρ : Type*} [MeasurableSpace ι] [MeasurableSpace ρ] {t : ℕ}
  (cls : Ω → ι) (hcls : Measurable[𝒢 t] cls)
  (r : Ω → ρ) (hr : Measurable r)
  (S : ι → Set ρ) (hS : MeasurableSet {q : ι × ρ | q.2 ∈ S q.1})
  : MeasurableSet { ω | r ω ∈ S (cls ω) } :=
  ((hcls.mono (𝒢.le t) le_rfl).prod_mk hr) hS

/-- **Conditional probability of a classification-dependent event = unconditional counting.**
If the randomness `r` driving step `t+1` is independent of the past `𝒢 t` and the state
enters only through a `𝒢 t`-measurable classification `cls`, then the conditional
probability that "the draw lands in the set attached to the current class" is the
*unconditional* probability of that set.  Every conditioning has disappeared: what is left,
`μ {ω' | r ω' ∈ Good i}`, is a counting problem over the sample space.

`ι` is an arbitrary measurable space — no finiteness or countability. -/
theorem condexp_class_event
  {ι ρ : Type*} [MeasurableSpace ι] [MeasurableSpace ρ] {t : ℕ}
  (fm : IsFiniteMeasure μ)
  (cls : Ω → ι) (hcls : Measurable[𝒢 t] cls)
  (r : Ω → ρ) (hr : Measurable r)
  (hindep : Indep (MeasurableSpace.comap r inferInstance) (𝒢 t) μ)
  (Good : ι → Set ρ) (hGood : MeasurableSet {q : ι × ρ | q.2 ∈ Good q.1})
  : μ[{ω | r ω ∈ Good (cls ω)}.indicator (1 : Ω → ℝ) | 𝒢 t]
      =ᵐ[μ] fun ω => (μ {ω' | r ω' ∈ Good (cls ω)}).toReal := by
  have hsec : ∀ i : ι, MeasurableSet (Good i) := fun i => measurable_prod_mk_left hGood
  refine (condexp_joint_event fm cls hcls r hr hindep _ hGood).trans ?_
  refine eventually_of_forall (fun ω => ?_)
  show ((μ.map r) (Good (cls ω))).toReal = (μ {ω' | r ω' ∈ Good (cls ω)}).toReal
  rw [Measure.map_apply hr (hsec (cls ω))]
  rfl

/-! ## Step 2: the drift conditions from a good / bad event -/

/-- **Lower bound (`p_cond`) from a "good event".**
To establish `p_cond` at time `t` it suffices to exhibit *any* event `A` (the outcomes where
the algorithm made a correct move) such that

* `improves` : on `A`, as long as the optimum has not been found, `g` drops by `ε`
  — a purely pointwise obligation, no measure theory; and
* `hprob`    : conditionally on the past, `A` has probability at least `p`.

`A` may be a strict subset of the genuinely improving outcomes. -/
theorem p_cond_of_good_event
  {t : ℕ}
  (A : Set Ω) (hA : MeasurableSet A)
  (NF : Set Ω) (hNF : MeasurableSet[𝒢 t] NF)
  (adap : Adapted 𝒢 g)
  (fm : IsFiniteMeasure μ)
  (improves : ∀ ω, ω ∈ NF → ω ∈ A → g (t+1) ω ≤ g t ω - ε)
  (hprob : ∀ᵐ ω ∂μ, ω ∈ NF → p ≤ (μ[A.indicator (1 : Ω → ℝ) | 𝒢 t]) ω)
  : NF.indicator (fun _ => p)
      ≤ᵐ[μ] μ[NF.indicator ({ ω : Ω | g (t+1) ω ≤ g t ω - ε }.indicator (1 : Ω → ℝ)) | 𝒢 t] := by
  haveI := fm
  have gm : ∀ s, Measurable (g s) := fun s => ((adap s).mono (𝒢.le s)).measurable
  have hNF0 : MeasurableSet NF := 𝒢.le t NF hNF
  have hImpr : MeasurableSet { ω : Ω | g (t+1) ω ≤ g t ω - ε } :=
    measurableSet_le (gm (t+1)) ((gm t).sub_const ε)
  have intA : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    Integrable.indicator (integrable_const 1) hA
  have intImpr : Integrable (({ ω : Ω | g (t+1) ω ≤ g t ω - ε }).indicator (1 : Ω → ℝ)) μ :=
    Integrable.indicator (integrable_const 1) hImpr
  have int_nf_A : Integrable (NF.indicator (A.indicator (1 : Ω → ℝ))) μ :=
    Integrable.indicator intA hNF0
  have int_nf_impr :
      Integrable (NF.indicator (({ ω : Ω | g (t+1) ω ≤ g t ω - ε }).indicator (1 : Ω → ℝ))) μ :=
    Integrable.indicator intImpr hNF0
  calc NF.indicator (fun _ => p)
      ≤ᵐ[μ] NF.indicator (μ[A.indicator (1 : Ω → ℝ) | 𝒢 t]) := by
        filter_upwards [hprob] with ω hω
        by_cases h : ω ∈ NF
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact hω h
        · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h]
    _ =ᵐ[μ] μ[NF.indicator (A.indicator (1 : Ω → ℝ)) | 𝒢 t] :=
        (condexp_meas_smul _ intA hNF).symm
    _ ≤ᵐ[μ] μ[NF.indicator (({ ω : Ω | g (t+1) ω ≤ g t ω - ε }).indicator (1 : Ω → ℝ)) | 𝒢 t] := by
        refine condexp_mono int_nf_A int_nf_impr (eventually_of_forall ?_)
        intro ω
        by_cases h : ω ∈ NF
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          by_cases h2 : ω ∈ A
          · rw [Set.indicator_of_mem h2,
              Set.indicator_of_mem
                (show ω ∈ { ω : Ω | g (t+1) ω ≤ g t ω - ε } from improves ω h h2)]
          · rw [Set.indicator_of_not_mem h2]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
        · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h]

/-- **Upper bound (`q_cond` / `r_cond`) from a "bad event".**
Dual of `p_cond_of_good_event`: to bound the conditional probability of a bad event `E`
(e.g. "`g` increased") it suffices to exhibit a *super*set `A` of it — on `NF` — whose
conditional probability is at most `c`. -/
theorem ub_cond_of_bad_event
  {t : ℕ}
  (E : Set Ω) (hE : MeasurableSet E)
  (A : Set Ω) (hA : MeasurableSet A)
  (NF : Set Ω) (hNF : MeasurableSet[𝒢 t] NF)
  (fm : IsFiniteMeasure μ)
  (covers : ∀ ω, ω ∈ NF → ω ∈ E → ω ∈ A)
  (hprob : ∀ᵐ ω ∂μ, ω ∈ NF → (μ[A.indicator (1 : Ω → ℝ) | 𝒢 t]) ω ≤ c)
  : μ[NF.indicator (E.indicator (1 : Ω → ℝ)) | 𝒢 t] ≤ᵐ[μ] NF.indicator (fun _ => c) := by
  haveI := fm
  have hNF0 : MeasurableSet NF := 𝒢.le t NF hNF
  have intA : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    Integrable.indicator (integrable_const 1) hA
  have intE : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
    Integrable.indicator (integrable_const 1) hE
  have int_nf_A : Integrable (NF.indicator (A.indicator (1 : Ω → ℝ))) μ :=
    Integrable.indicator intA hNF0
  have int_nf_E : Integrable (NF.indicator (E.indicator (1 : Ω → ℝ))) μ :=
    Integrable.indicator intE hNF0
  calc μ[NF.indicator (E.indicator (1 : Ω → ℝ)) | 𝒢 t]
      ≤ᵐ[μ] μ[NF.indicator (A.indicator (1 : Ω → ℝ)) | 𝒢 t] := by
        refine condexp_mono int_nf_E int_nf_A (eventually_of_forall ?_)
        intro ω
        by_cases h : ω ∈ NF
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          by_cases h2 : ω ∈ E
          · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (covers ω h h2)]
          · rw [Set.indicator_of_not_mem h2]
            exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
        · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h]
    _ =ᵐ[μ] NF.indicator (μ[A.indicator (1 : Ω → ℝ) | 𝒢 t]) := condexp_meas_smul _ intA hNF
    _ ≤ᵐ[μ] NF.indicator (fun _ => c) := by
        filter_upwards [hprob] with ω hω
        by_cases h : ω ∈ NF
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact hω h
        · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h]

/-! ## Step 3: the combinatorial drift condition -/

/-- **Combinatorial additive drift condition.**
No structural assumption on the heuristic: it need not be elitist, and its state may be
anything — including real-valued internal memory — provided the influence of the past on
step `t+1` factors through a `𝒢 t`-measurable classification `cls t` into *any* measurable
space `ι`.  Taking `ι` to be the whole state type and `cls t := x t` is allowed.

The six hypotheses `improves`, `worsens`, `bigworsens` (pointwise) and `p_mass`, `q_mass`,
`r_mass` (counting) are the only ones with real content; see the module docstring. -/
theorem additive_drift_combinatorial
  {ι ρ : Type*} [MeasurableSpace ι] [MeasurableSpace ρ]
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 g) (int : ∀ t, Integrable (g t) μ)
  (g_mem : ∀ t, ∀ ω, g t ω ∈ Set.Icc (0:ℝ) 1)
  (eps_pos : 0 < ε) (p_nonneg : 0 ≤ p)
  (cls : ℕ → Ω → ι) (hcls : ∀ t, Measurable[𝒢 t] (cls t))
  (rnd : ℕ → Ω → ρ) (hr : ∀ t, Measurable (rnd t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rnd (t+1)) inferInstance) (𝒢 t) μ)
  (Good Worsen BigWorsen : ι → Set ρ)
  (hGood : MeasurableSet {q : ι × ρ | q.2 ∈ Good q.1})
  (hWorsen : MeasurableSet {q : ι × ρ | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : ι × ρ | q.2 ∈ BigWorsen q.1})
  -- POINTWISE OBLIGATIONS (combinatorics of the step)
  (improves : ∀ t ω, 0 < g t ω → rnd (t+1) ω ∈ Good (cls t ω) → g (t+1) ω ≤ g t ω - ε)
  (worsens : ∀ t ω, 0 < g t ω → g t ω < g (t+1) ω → rnd (t+1) ω ∈ Worsen (cls t ω))
  (bigworsens : ∀ t ω, 0 < g t ω → g t ω + ε < g (t+1) ω → rnd (t+1) ω ∈ BigWorsen (cls t ω))
  -- COUNTING OBLIGATIONS (probabilities of explicit sets of draws)
  (p_mass : ∀ t ω, 0 < g t ω → p ≤ (μ {ω' | rnd (t+1) ω' ∈ Good (cls t ω)}).toReal)
  (q_mass : ∀ t ω, 0 < g t ω → (μ {ω' | rnd (t+1) ω' ∈ Worsen (cls t ω)}).toReal ≤ p/2)
  (r_mass : ∀ t ω, 0 < g t ω → (μ {ω' | rnd (t+1) ω' ∈ BigWorsen (cls t ω)}).toReal ≤ ε*(p/4))
  :

  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1) - (fun _ => ε*(p/4)))| 𝒢 t] := by
  intro T not_found_opt
  haveI := fm
  have gm : ∀ t, Measurable (g t) := fun t => ((adap t).mono (𝒢.le t)).measurable
  have T_stop : IsStoppingTime 𝒢 T :=
    hitting_isStoppingTime adap (measurableSet_Iic : MeasurableSet {y : ℝ | y ≤ 0})
  have hNF : ∀ t, MeasurableSet[𝒢 t] { ω | T ω ≥ t+1 } := by
    intro t
    have set_eq : { ω : Ω | T ω ≥ t+1 } = {ω | T ω ≤ t}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, ge_iff_le, not_le, Nat.add_one_le_iff]
    rw [set_eq]
    exact (T_stop t).compl
  -- before the hitting time the potential is still positive
  have subs : ∀ t, { ω : Ω | T ω ≥ t+1} ⊆ { ω | 0 < g t ω } := by
    intro t ω hω
    have g_not_hit : g t ω ∉ non_positive := by
      apply not_mem_of_lt_hitting
      · exact lt_of_lt_of_le (Nat.lt_succ_self t) hω
      · exact Nat.zero_le t
    simpa [non_positive] using g_not_hit
  refine simple_additive_drift_cond fm adap int g_mem eps_pos p_nonneg ?_ ?_ ?_
  · -- p_cond
    intro t
    refine p_cond_of_good_event (μ := μ) (𝒢 := 𝒢) (ε := ε) (p := p) (g := g) (t := t)
      { ω | rnd (t+1) ω ∈ Good (cls t ω) }
      (measurableSet_class_event (cls t) (hcls t) (rnd (t+1)) (hr (t+1)) Good hGood)
      { ω | T ω ≥ t+1 } (hNF t) adap fm
      (fun ω hω hA => improves t ω (subs t hω) hA) ?_

    filter_upwards [condexp_class_event fm (cls t) (hcls t) (rnd (t+1)) (hr (t+1))
      (indep t) Good hGood] with ω hω hNFω
    rw [hω]
    exact p_mass t ω (subs t hNFω)
  · -- q_cond
    intro t
    refine ub_cond_of_bad_event (μ := μ) (𝒢 := 𝒢) (c := p/2) (t := t)
      { ω : Ω | g t ω < g (t+1) ω } (measurableSet_lt (gm t) (gm (t+1)))
      { ω | rnd (t+1) ω ∈ Worsen (cls t ω) }
      (measurableSet_class_event (cls t) (hcls t) (rnd (t+1)) (hr (t+1)) Worsen hWorsen)
      { ω | T ω ≥ t+1 } (hNF t) fm
      (fun ω hω hE => worsens t ω (subs t hω) hE) ?_
    filter_upwards [condexp_class_event fm (cls t) (hcls t) (rnd (t+1)) (hr (t+1))
      (indep t) Worsen hWorsen] with ω hω hNFω
    rw [hω]
    exact q_mass t ω (subs t hNFω)
  · -- r_cond
    intro t
    refine ub_cond_of_bad_event (μ := μ) (𝒢 := 𝒢) (c := ε*(p/4)) (t := t)
      { ω : Ω | g t ω + ε < g (t+1) ω }
      (measurableSet_lt ((gm t).add_const ε) (gm (t+1)))
      { ω | rnd (t+1) ω ∈ BigWorsen (cls t ω) }
      (measurableSet_class_event (cls t) (hcls t) (rnd (t+1)) (hr (t+1)) BigWorsen hBigWorsen)
      { ω | T ω ≥ t+1 } (hNF t) fm
      (fun ω hω hE => bigworsens t ω (subs t hω) hE) ?_
    filter_upwards [condexp_class_event fm (cls t) (hcls t) (rnd (t+1)) (hr (t+1))
      (indep t) BigWorsen hBigWorsen] with ω hω hNFω
    rw [hω]
    exact r_mass t ω (subs t hNFω)



/-! ## Specialisation: search space of bitstrings -/

/-- **Combinatorial additive drift for a bitstring search space.**
The search point `x t : Ω → Bitstring n` is the classification, and the potential is a
function `gval` of the search point.  Adaptedness, integrability and the `[0,1]` bound on
the potential process are derived automatically, so the caller supplies only the six
combinatorial obligations.  The randomness type `ρ` stays arbitrary: it may be a mutation
mask, a mask together with selection randomness, etc. -/
theorem additive_drift_bitstring
  {n : ℕ+} {ρ : Type*} [MeasurableSpace ρ]
  (fm : IsFiniteMeasure μ)
  (x : ℕ → Ω → Bitstring n) (hx : ∀ t, Measurable[𝒢 t] (x t))
  (gval : Bitstring n → ℝ) (gval_mem : ∀ y, gval y ∈ Set.Icc (0:ℝ) 1)
  (eps_pos : 0 < ε) (p_nonneg : 0 ≤ p)
  (rnd : ℕ → Ω → ρ) (hr : ∀ t, Measurable (rnd t))
  (indep : ∀ t, Indep (MeasurableSpace.comap (rnd (t+1)) inferInstance) (𝒢 t) μ)
  (Good Worsen BigWorsen : Bitstring n → Set ρ)
  (hGood : ∀ y, MeasurableSet (Good y))
  (hWorsen : ∀ y, MeasurableSet (Worsen y))
  (hBigWorsen : ∀ y, MeasurableSet (BigWorsen y))
  (improves : ∀ t ω, 0 < gval (x t ω) → rnd (t+1) ω ∈ Good (x t ω) →
      gval (x (t+1) ω) ≤ gval (x t ω) - ε)
  (worsens : ∀ t ω, 0 < gval (x t ω) → gval (x t ω) < gval (x (t+1) ω) →
      rnd (t+1) ω ∈ Worsen (x t ω))
  (bigworsens : ∀ t ω, 0 < gval (x t ω) → gval (x t ω) + ε < gval (x (t+1) ω) →
      rnd (t+1) ω ∈ BigWorsen (x t ω))
  (p_mass : ∀ t ω, 0 < gval (x t ω) → p ≤ (μ {ω' | rnd (t+1) ω' ∈ Good (x t ω)}).toReal)
  (q_mass : ∀ t ω, 0 < gval (x t ω) →
      (μ {ω' | rnd (t+1) ω' ∈ Worsen (x t ω)}).toReal ≤ p/2)
  (r_mass : ∀ t ω, 0 < gval (x t ω) →
      (μ {ω' | rnd (t+1) ω' ∈ BigWorsen (x t ω)}).toReal ≤ ε*(p/4))
  :
  let g : ℕ → Ω → ℝ := fun t ω => gval (x t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1) - (fun _ => ε*(p/4)))| 𝒢 t] := by
  intro g T not_found_opt
  haveI := fm
  have hgval : Measurable gval := measurable_from_top
  have adap : Adapted 𝒢 g := fun t => Measurable.stronglyMeasurable (hgval.comp (hx t))
  have gm : ∀ t, Measurable (g t) := fun t => ((adap t).mono (𝒢.le t)).measurable
  have int : ∀ t, Integrable (g t) μ := by
    intro t
    refine Integrable.mono' (integrable_const 1) (gm t).aestronglyMeasurable
      (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (gval_mem (x t ω)).1]
    exact (gval_mem (x t ω)).2
  -- over a bitstring classification, sectionwise measurability gives graph measurability
  exact additive_drift_combinatorial fm adap int (fun t ω => gval_mem (x t ω))
    eps_pos p_nonneg x hx rnd hr indep Good Worsen BigWorsen
    (measurableSet_graph_of_countable Good hGood)
    (measurableSet_graph_of_countable Worsen hWorsen)
    (measurableSet_graph_of_countable BigWorsen hBigWorsen)
    improves worsens bigworsens p_mass q_mass r_mass

/-! ## Bridges: discharging the `fresh` hypothesis -/

/-- **`fresh` follows from independence.**  This is the intended route: the randomness
consumed at step `t+1` is independent of the past `𝒢 t`, which is exactly what one expects
of the random stream fed to a black-box algorithm.  Everything the harness needs about the
randomness is then a consequence, via Mathlib's `condexp_indep_eq`. -/
theorem fresh_of_indep
  {ρ : Type*} [MeasurableSpace ρ] {t : ℕ}
  (fm : IsFiniteMeasure μ)
  (r : Ω → ρ) (hr : Measurable r)
  (hindep : Indep (MeasurableSpace.comap r inferInstance) (𝒢 t) μ)
  : ∀ (S : Set ρ), MeasurableSet S →
      μ[{ω | r ω ∈ S}.indicator (1 : Ω → ℝ) | 𝒢 t]
        =ᵐ[μ] fun _ => (μ {ω | r ω ∈ S}).toReal := by
  haveI := fm
  intro S hS
  have hpre : MeasurableSet[MeasurableSpace.comap r inferInstance] {ω | r ω ∈ S} := ⟨S, hS, rfl⟩
  refine (condexp_indep_eq hr.comap_le (𝒢.le t)
    (stronglyMeasurable_const.indicator hpre) hindep).trans ?_
  exact eventually_of_forall (fun _ => integral_indicator_one (hr hS))

/-- Alternative route when the randomness type is finite: independence of the fresh
randomness from the past only has to be checked on
*singleton* draws: over a finite randomness type it upgrades to arbitrary sets.
This is the form `mut_prob_generic` already supplies. -/
theorem fresh_of_fresh_singletons
  {ρ : Type*} [Fintype ρ] [MeasurableSpace ρ] [MeasurableSingletonClass ρ]
  {t : ℕ}
  (fm : IsFiniteMeasure μ)
  (r : Ω → ρ) (hr : Measurable r)
  (hsingle : ∀ m : ρ, μ[{ω | r ω = m}.indicator (1 : Ω → ℝ) | 𝒢 t]
      =ᵐ[μ] fun _ => (μ {ω | r ω = m}).toReal)
  : ∀ (S : Set ρ), MeasurableSet S →
      μ[{ω | r ω ∈ S}.indicator (1 : Ω → ℝ) | 𝒢 t] =ᵐ[μ] fun _ => (μ {ω | r ω ∈ S}).toReal := by
  classical
  haveI := fm
  intro S _
  set F : Finset ρ := Finset.univ.filter (fun m => m ∈ S) with hF
  have hmem : ∀ m : ρ, m ∈ F ↔ m ∈ S := by
    intro m; simp [hF]
  have hrm : ∀ m : ρ, MeasurableSet {ω | r ω = m} := fun m => hr (measurableSet_singleton m)
  have intm : ∀ m : ρ, Integrable ({ω | r ω = m}.indicator (1 : Ω → ℝ)) μ :=
    fun m => Integrable.indicator (integrable_const 1) (hrm m)
  have hdecomp : ({ω | r ω ∈ S}).indicator (1 : Ω → ℝ)
      = ∑ m ∈ F, ({ω | r ω = m}).indicator (1 : Ω → ℝ) := by
    funext ω
    rw [Finset.sum_apply]
    by_cases h : r ω ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | r ω' ∈ S} from h),
        Finset.sum_eq_single_of_mem (r ω) ((hmem (r ω)).mpr h)]
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | r ω' = r ω} from rfl)]
      · intro m _ hm
        exact Set.indicator_of_not_mem (fun hh => hm hh.symm) _
    · rw [Set.indicator_of_not_mem (show ω ∉ {ω' | r ω' ∈ S} from h)]
      refine (Finset.sum_eq_zero ?_).symm
      intro m hm
      refine Set.indicator_of_not_mem (fun hh => h ?_) _
      exact (show r ω = m from hh) ▸ (hmem m).mp hm
  have hmeasure : μ {ω | r ω ∈ S} = ∑ m ∈ F, μ {ω | r ω = m} := by
    have hunion : {ω | r ω ∈ S} = ⋃ m ∈ F, {ω | r ω = m} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨r ω, (hmem (r ω)).mpr h, rfl⟩,
             fun ⟨m, hm, hh⟩ => (show r ω = m from hh) ▸ (hmem m).mp hm⟩
    rw [hunion]
    refine measure_biUnion_finset ?_ (fun m _ => hrm m)
    intro a _ b _ hab
    refine Set.disjoint_left.mpr (fun ω ha hb => hab ?_)
    exact (show r ω = a from ha) ▸ (show r ω = b from hb) ▸ rfl
  have hsum := condexp_finset_sum (μ := μ) (m := (𝒢 t : MeasurableSpace Ω)) (s := F)
      (f := fun m => ({ω | r ω = m}).indicator (1 : Ω → ℝ)) (fun m _ => intm m)
  have hall : ∀ᵐ ω ∂μ, ∀ m : ρ,
      (μ[({ω | r ω = m}).indicator (1 : Ω → ℝ) | 𝒢 t]) ω = (μ {ω | r ω = m}).toReal :=
    ae_all_iff.mpr hsingle
  rw [hdecomp]
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.sum_congr rfl (fun m _ => h2 m), hmeasure]
  rw [ENNReal.toReal_sum (fun m _ => measure_ne_top μ _)]
