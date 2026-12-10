-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-

import Leanec4.OnePlusOne
import Leanec4.Common
--import Mathlib.Probability.Notation
--import Mathlib.Analysis.NormedSpace.PiLp
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real
--import Mathlib.Topology.Instances.Option


set_option maxHeartbeats 100000


open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

-/


import Leanec4.OnePlusOne
--import Mathlib.Probability.Notation
--import Mathlib.Analysis.NormedSpace.PiLp
import Mathlib.MeasureTheory.Integral.Bochner
--import Mathlib.MeasureTheory.Measure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
--import Mathlib.Probability.ProductMeasure

set_option maxHeartbeats 0


open MeasureTheory ProbabilityTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

/- Attempt at defining an explicit sample space suitable for evolutionary algorithms.
def UnitInterval : Type := Set.Icc (0 : ℝ) (1 : ℝ)

abbrev sampleSpace : Type := ℕ → ℕ → UnitInterval
instance : MeasurableSpace UnitInterval := by
  dsimp[UnitInterval]
  exact Subtype.instMeasurableSpace
instance : MeasurableSpace (ℕ → UnitInterval) := by exact MeasurableSpace.pi
instance : MeasurableSpace sampleSpace := by
  dsimp[sampleSpace]
  exact MeasurableSpace.pi


noncomputable def baseMeasure : Measure UnitInterval := (volume : Measure ℝ).comap Subtype.val
instance : IsProbabilityMeasure baseMeasure := by
  dsimp[baseMeasure]
  sorry

noncomputable def seqMeasure : Measure (ℕ → UnitInterval) := infinitePi (fun _ => baseMeasure)
noncomputable def seq2Measure : Measure sampleSpace := Measure.infinitePi (fun _ => seqMeasure)
variable { Ω : sampleSpace }
noncomputable def sampleMeasure : Measure sampleType :=

-/
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1}
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}

variable {μ : MeasureTheory.Measure Ω}
variable {fm : IsFiniteMeasure μ}

variable {G : MeasureTheory.Filtration ℕ m0}

variable {α F F' 𝕜 : Type*} {p : ENNReal} -- [IsROrC 𝕜]
  -- 𝕜 for ℝ or ℂ
  -- F for a Lp submodule
  [NormedAddCommGroup F]
  -- [NormedSpace 𝕜 F]
  -- F' for integrals on a Lp submodule
  [NormedAddCommGroup F']
  --[NormedSpace 𝕜 F']
  [NormedSpace ℝ F'] [CompleteSpace F']


structure BlackBoxAlgorithm (X : Type) [MeasurableSpace X] where

  -- At any point in time, the algorithm is in a given state. The state represents
  -- the information the algorithm wants to remember from previous iterations. We
  -- require that the state has certain measurability properties.

  State : Type
  instMState : MeasurableSpace State
  instTState : TopologicalSpace State
  instPMState : PseudoMetrizableSpace State
  instBState : BorelSpace State
  instSCTState : SecondCountableTopology State

  -- Given the state of the algorithm, we can obtain the next oracle query from the algorithm.
  -- The query represents the search point the algorithm wants to explore next.
  query : State → X

  -- Create an initial algorithm state given a random number generator.
  init : (ℕ → Set.Icc (0:ℝ) 1) → State

  /- step rand state fitness query Given a current state and the fitness of the current query, produce the next state.-/
  step : ((ℕ → Set.Icc (0:ℝ) 1) × State × ℝ) → State

  /- We require that query, init, and step are measurable functions. -/
  ms_query : Measurable query
  ms_init : Measurable init
  ms_step : Measurable step

-- 4. Register global instances for the fields of BlackBoxAlgorithm
instance {X} [MeasurableSpace X] (b : BlackBoxAlgorithm X) : MeasurableSpace b.State := b.instMState
instance {X} [MeasurableSpace X] (b : BlackBoxAlgorithm X) : TopologicalSpace b.State := b.instTState
instance {X} [MeasurableSpace X] (b : BlackBoxAlgorithm X) : PseudoMetrizableSpace b.State := b.instPMState
instance {X} [MeasurableSpace X] (b : BlackBoxAlgorithm X) : BorelSpace b.State := b.instBState
instance {X} [MeasurableSpace X] (b : BlackBoxAlgorithm X) : SecondCountableTopology b.State := b.instSCTState

/- `ReachableState init step state` holds iff `state` can be produced by starting from
`init rand₀` for some random seed `rand₀` and applying `step` finitely many times, each time
supplying a fresh random seed and an arbitrary fitness value. This is the generic, design-agnostic
notion of "a state the algorithm could actually be in": it is defined purely in terms of the
`init`/`step` functions, with no assumption about the shape of the state type `S` (no field names,
no tuple arity). It is the same idea as `run_black_box_algorithm` below, stated earlier and without
the probabilistic/measurable packaging — useful for the structural one-step property stages
(completeness, non-absorption, ...) that run before a design is packaged into a `BlackBoxAlgorithm`.

Per-design property lemmas that quantify over `∀ state : S` and need an invariant that only holds
for states the algorithm can actually reach (e.g. a per-step bias staying < 1) should instead
quantify over `∀ state, ReachableState init step state → ...` and discharge the invariant by
`induction` on the `ReachableState` hypothesis: the `init` case is a concrete fact about one value,
and the `step` case need only show the invariant is preserved by one application of `step` — both
typically one-liners, with no need to reason about unconstrained/adversarial values of `S`. -/
inductive ReachableState {S : Type*}
    (init : (ℕ → Set.Icc (0:ℝ) 1) → S)
    (step : (ℕ → Set.Icc (0:ℝ) 1) × S × ℝ → S) : S → Prop
  | base (rand : ℕ → Set.Icc (0:ℝ) 1) :
      ReachableState init step (init rand)
  | next {state : S} (rand : ℕ → Set.Icc (0:ℝ) 1) (f : ℝ) :
      ReachableState init step state →
      ReachableState init step (step (rand, state, f))

def run_black_box_algorithm
  {X : Type}
  (f : X → ℝ) [MeasurableSpace X]-- Fitness function
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm X)
  (num_steps : ℕ)
  (ω : Ω) : bbalg.State :=
  match num_steps with
  | 0 => bbalg.init (rand 0 ω)
  | t+1 =>
    let state := run_black_box_algorithm f rand bbalg t ω
    bbalg.step ((rand (t+1) ω),state,(f (bbalg.query state)))

theorem adap_bbalg
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (f : X → ℝ)
  (f_meas : Measurable f)
  (bbalg : BlackBoxAlgorithm X)

  :
  Adapted G (run_black_box_algorithm f rand bbalg) := by

  intro t
  induction t with
  | zero =>
    dsimp[run_black_box_algorithm]
    apply Measurable.stronglyMeasurable
    apply Measurable.comp bbalg.ms_init
    exact (rand_h.1 0).measurable

  | succ t ih =>
    dsimp[run_black_box_algorithm]
    apply Measurable.stronglyMeasurable
    let g := fun p : (ℕ → Set.Icc (0:ℝ) 1) × bbalg.State × ℝ => bbalg.step (p.1,p.2.1,p.2.2)
    let f_vec := fun ω => (rand (t+1) ω, run_black_box_algorithm f rand bbalg t ω, f (bbalg.query (run_black_box_algorithm f rand bbalg t ω)))
    have h_eq : (fun ω => bbalg.step ((rand (t+1) ω),(run_black_box_algorithm f rand bbalg t ω),(f (bbalg.query (run_black_box_algorithm f rand bbalg t ω))))) = g ∘ f_vec := by
      rfl
    rw[h_eq]
    apply Measurable.comp bbalg.ms_step
    apply Measurable.prod_mk
    · exact (rand_h.1 (t+1)).measurable
    · apply Measurable.prod_mk
      · apply Measurable.mono (StronglyMeasurable.measurable ih) (filt t) le_rfl
      · apply Measurable.comp f_meas
        apply Measurable.comp bbalg.ms_query
        apply Measurable.mono (StronglyMeasurable.measurable ih) (filt t) le_rfl


def bbalg_to_stochastic_process
  {X : Type}
  (f : X → ℝ) [MeasurableSpace X]-- Fitness function
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm X)
  (num_steps : ℕ)
  (ω : Ω) : X :=
  bbalg.query (run_black_box_algorithm f rand bbalg num_steps ω)

def is_optimal (x : X) (f : X → ℝ) :=
  ∀ y : X, f y ≤ f x

def runtime_bbalg_fun
  {X : Type}
  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (f : X → ℝ) -- Fitness function
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm X)
  (ω : Ω) : ENat :=
  let x t := bbalg_to_stochastic_process f rand bbalg t ω
  sInf (Set.image (fun (t : ℕ) => (t : ENat)) { t : ℕ | is_optimal (x t) f })

structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType : Type
  -- The set of problem instances
  Instances : Set indexType
  -- A proof that we have at least one problem instance
  nonempty : Instances.Nonempty
  -- Given a problem instance i, we can obtain an objective function F i : X → ℝ
  F : Instances → X → ℝ
  -- All the objective functions are measurable.
  measurable : ∀ i : Instances, Measurable (F i)



-- TODO: It is not reasonable to define this as a real value.
def runtime_bbalg_fun_class
  {X : Type}
  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (Problem : FunctionClass X) -- Class of fitness functions
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm X) : ℝ :=
  sSup (Set.range (fun (i : Problem.Instances) =>
    let T_i := runtime_bbalg_fun (Problem.F i) rand bbalg
    ∫ ω, ((T_i ω : ENNReal).toReal) ∂μ))

structure Potential [MeasurableSpace X] (P : FunctionClass X) (A : BlackBoxAlgorithm X)  [MeasurableSpace A.State] where
  -- For each problem instance i, we have a potential function which maps the state of the algorithm a real number called the potential.
  g : P.Instances → A.State → ℝ
  -- For all problem instances, the potential function should be measurable.
  measurable : ∀ i : P.Instances, Measurable (g i)
  -- The potential function is always non-negative.
  nonneg : ∀ i : P.Instances, ∀ s : A.State, g i s ≥ 0
  -- The potential function is upper bounded by 1.
  ub : ∀ i : P.Instances, ∀ s : A.State, g i s ≤ 1
  -- The value of the potential function is 0 if and only if the algorithm queries an optimal search point in the current state.
  opt : ∀ i : P.Instances, ∀ s : A.State, (g i s ≤ 0 ↔ ∀ y : X, P.F i y ≤ P.F i (A.query s))



/--

A potential function should satisfy the following properties:

1. The potential is non-negative.
2. The potential is bounded from above by 1.
3. The potential is 0 if and only if the search point is optimal.
4. The potential is positive if and only if there exists a search point with strictly better fitness.

-/

def valid_potential (n : ℕ+) (g : Bitstring n → ℝ) (fitness : Bitstring n → ℝ):=
  (∀ x, g x ≥ 0) ∧
  (∀ x, g x ≤ 1) ∧
  (∀ x, (g x = 0 ↔ ∀ y, fitness y ≤ fitness x)) ∧
  (∀ x, (0 < g x ↔ ∃ y, fitness x < fitness y))

def valid_potential_bbalg
  [MeasurableSpace X]
  (bbalg : BlackBoxAlgorithm X) (g : bbalg.State → ℝ) (fitness : X → ℝ) :=
  ((∀ s , g s ≥ 0) ∧
  (∀ s, g s ≤ 1) ∧
  (∀ s, (g s ≤ 0 ↔ ∀ y : X, fitness y ≤ fitness (bbalg.query s))) ∧
  (∀ s, (0 < g s ↔ ∃ y, fitness (bbalg.query s) < fitness y)))

theorem integrable_potential_bbalg
  (fm : IsFiniteMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (f : Bitstring n → ℝ)
  (bbalg : BlackBoxAlgorithm (Bitstring n))
  (potential : bbalg.State → ℝ)
  (valid_pot : valid_potential_bbalg bbalg potential f)
  (potential_adap : Adapted G (fun t ω => potential (run_black_box_algorithm f rand bbalg t ω)))

:
  let x t ω := run_black_box_algorithm f rand bbalg t ω
  let g t ω := potential (x t ω)
  ∀ t, Integrable (g t) μ := by

  intro x g
  intro t

  have int_const_one : Integrable (1: Ω → ℝ) μ := by
    exact integrable_const 1
  apply Integrable.mono int_const_one

  have smeas_g : StronglyMeasurable (g t) := by
    dsimp[g,x]
    exact StronglyMeasurable.mono (potential_adap t) (hm t)

  exact StronglyMeasurable.aestronglyMeasurable smeas_g
  refine ae_of_all μ ?h.a
  intro ω
  simp
  dsimp[g]

  apply abs_le.mpr
  constructor
  calc
    -1 ≤ 0 := by linarith
    _ ≤ potential (x t ω) := by apply valid_pot.1
  apply valid_pot.2.1

/-
We then prove some properties of onemax:

 def onemax : Bitstring n → ℝ :=
  (fun x => ∑ i : Fin n, bool_to_real (getBit x i))

We show that onemax is measurable and that the all-ones bitstring is the only optimal search point.

-/

lemma measurable_onemax (n : ℕ+) : Measurable (onemax : Bitstring n → ℝ) := by
  exact fun ⦃t⦄ _ => trivial

lemma onemax_all_ones_is_optimal (n: ℕ+) :
  ∀ x : Bitstring n, x ≠ all_ones_bitstring n → onemax (all_ones_bitstring n) > onemax x := by

    intro x h

    have h' : ∃ i, getBit x i = false := by
      by_contra h''
      have h2: ∀ i, getBit x i = true := by
        intro i
        simp_all
      have h3 : x = all_ones_bitstring n := by
        refine (bitstring_ext_iff x (all_ones_bitstring ↑n)).mp ?_
        simp_all

      exact h h3

    calc

      onemax (all_ones_bitstring n)

      _ = (n : ℝ) := by
        apply onemax_opt_cond
        exact fun i => all_ones_bitstring_i n i

      _ > ((n-1):ℝ) := by
        exact sub_one_lt (n : ℝ)

      _ ≥ (onemax x) := by
        apply onemax_non_opt_cond3 x h'



lemma onemax_all_ones (n : ℕ+) : onemax (all_ones_bitstring n) = n := by
  apply onemax_opt_cond
  exact fun i => all_ones_bitstring_i (↑n) i

lemma onemax_all_zeros (n : ℕ+) : onemax (all_zeros_bitstring n) = 0 := by
  dsimp[onemax]
  apply Finset.sum_eq_zero
  intro i _
  rw[getBit_all_zeros]
  exact rfl

lemma onemax_optimality0
  (n : ℕ+)
  (x : Bitstring n)
  (h : ∀ y : Bitstring n, onemax y ≤ onemax x) : (onemax x = n) := by
  have h_all_ones : onemax (all_ones_bitstring n) = n := by
    refine onemax_opt_cond (all_ones_bitstring ↑n) ?all_one
    exact fun i => all_ones_bitstring_i (↑n) i
  apply Eq.symm
  apply le_antisymm
  calc
    n = onemax (all_ones_bitstring n) := by exact id (Eq.symm h_all_ones)
    _ ≤ onemax x := by exact h (all_ones_bitstring n)
  exact onemax_ub x

lemma bool_to_real_nonneg  ( b : Bool) : 0 ≤ bool_to_real b := by
  cases b
  · simp [bool_to_real]
  · simp [bool_to_real]

lemma onemax_lb ( x : Bitstring n) : 0 ≤ onemax x := by
  apply Finset.sum_nonneg
  intro i _
  apply bool_to_real_nonneg

lemma onemax_optimality
  (n : ℕ+)
  (x : Bitstring n) :
  (∀ y : Bitstring n, onemax y ≤ onemax x) ↔ (x = all_ones_bitstring n) := by

  constructor
  · intro h
    have onemax_x_is_n : onemax x = n := by
      apply onemax_optimality0 n x h
    by_contra h_not_all_ones
    have x_has_zero_bit : ∃ i, getBit x i = false := by
      have h_neq : ¬ (∀ i, getBit x i = true) := by
        intro h_all_true
        have h_eq : x = all_ones_bitstring n := by
          refine (bitstring_ext_iff x (all_ones_bitstring ↑n)).mp ?_
          simp_all

        exact h_not_all_ones h_eq
      simpa [not_forall, not_true] using h_neq
    have h_lt : onemax x ≤ n -1 := by
      apply onemax_non_opt_cond3 x x_has_zero_bit
    linarith [onemax_x_is_n, h_lt]
  · intro h_all_ones y
    calc
      onemax y ≤ n := by exact onemax_ub y
      _ = onemax (all_ones_bitstring n) := by
        apply Eq.symm
        apply onemax_all_ones
      _ = onemax x := by
        rw[h_all_ones]


/- Some basic results -/


theorem integrable_generic_runtime
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (x : ℕ → Ω → Bitstring n)
  (x_adap : Adapted G x)
  (f : Bitstring n → ℝ)
  (potential : Bitstring n → ℝ) (valid_pot : valid_potential n potential f)
  (all_ones_optimal : ∀ x : Bitstring n, x ≠ all_ones_bitstring n → f (all_ones_bitstring n) > f x)
  (p : ENNReal) (p_pos : 0 < p.toReal) (p_lt_one : p.toReal < 1)
  (find_opt_prob : ∀ t, condexp (G t) μ ({ω | (fun t ω => x t ω) (t + 1) ω ≠ all_ones_bitstring ↑n}.indicator 1) ≤ᶠ[ae μ] fun a => 1 - p.toReal)

  :

  let g t ω := potential (x t ω)
  let T := hitting g non_positive 0 N
  Integrable ((fun (ω : Ω) =>  ↑(T ω)) : Ω → ℝ) μ := by
  intro g T

  have adap : Adapted G g := by
    intro t
    dsimp[g]
    refine
      my_strongly_meas_comp (x t) ?xm potential fun ⦃t⦄ _ =>
        trivial
    exact stronglyMeasurable_iff_measurable.mp (x_adap t)

  have T_meas : ∀t, MeasurableSet { ω | t ≤ T ω} := by
    apply hitting_meas1 g adap N

  have T_meas_fun : Measurable (fun ω => ↑(T ω)) := by
    exact measurable_of_Ici T_meas

  have T_cast_measurable_m0 : Measurable[m0] (fun ω => (T ω : ℝ)) := by
    exact Measurable.comp measurable_from_nat T_meas_fun

  have T_ae_meas : AEStronglyMeasurable (fun ω => ((T ω) : ℝ)) μ := by
    apply StronglyMeasurable.aestronglyMeasurable
    exact Measurable.stronglyMeasurable T_cast_measurable_m0

  have T_nonneg : 0 ≤ᶠ[ae μ] (fun ω => ((T ω):ℝ)) := by
    apply Filter.univ_mem'
    intro ω
    simp

  have non_pos_meas: MeasurableSet non_positive := by
    dsimp only[non_positive]
    refine IsClosed.measurableSet ?h_closed
    refine isClosed_le ?_ ?_
    exact continuous_id'
    exact continuous_const

  have meas_g : ∀ (t : ℕ), Measurable[G t] (g t) := by
    intro t
    dsimp[g]
    exact stronglyMeasurable_iff_measurable.mp (adap t)

  constructor
  exact T_ae_meas
  refine (hasFiniteIntegral_iff_ofReal ?h3).mpr ?_
  apply T_nonneg

  change ∫⁻ (a : Ω), ENNReal.ofReal (Nat.cast (hitting g non_positive 0 N a)) ∂μ < ⊤
  simp_rw [ENNReal.ofReal_natCast]
  change (∫⁻ (ω : Ω), (fun ω' => ↑(hitting g non_positive 0 N ω')) ω ∂μ < ⊤)


  apply integrable_hitting_time g N non_positive non_pos_meas prob_meas hm meas_g (ENNReal.toReal p) p_pos p_lt_one

  intro t
  have equiv_events : {ω | g (t + 1) ω ∉ non_positive}
                    = {ω | (fun t ω => x t ω) (t + 1) ω ≠ all_ones_bitstring ↑n} := by
    ext ω

    dsimp [g, non_positive]

    simp only [Set.mem_setOf_eq, not_le]
    constructor
    intro h_not_opt
    have exists_better: ∃ y, f (x (t + 1) ω) < f y := by
      refine (valid_pot.2.2.2 (x (t+1) ω)).mp ?_
      exact h_not_opt

    intro h_eq_opt
    rcases exists_better with ⟨y, h_y⟩
    have fx_not_n : f (x (t + 1) ω) < f  (x (t + 1) ω):= by
      calc
        f (x (t + 1) ω) < f y := h_y
        _ ≤ f (all_ones_bitstring n) := by
          by_cases y_all_ones : y = all_ones_bitstring n
          · simp[y_all_ones]
          · apply le_of_lt
            apply all_ones_optimal y
            exact y_all_ones
        _ = f (x (t + 1) ω) := by exact congrArg f (id (Eq.symm h_eq_opt))
    apply lt_irrefl (f (x (t + 1) ω))
    exact fx_not_n

    intro h_not_opt
    have h2: f (x (t + 1) ω) < f (all_ones_bitstring ↑n) := by

      apply (all_ones_optimal (x (t + 1) ω))
      exact h_not_opt

    apply (valid_pot.2.2.2 (x (t + 1) ω)).mpr
    use all_ones_bitstring n

  rw[equiv_events]
  apply find_opt_prob t
  exact fm

theorem integrable_time_to_potential0
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (State : Type)  [TopologicalSpace State] [PseudoMetrizableSpace State] [MeasurableSpace State] [BorelSpace State]
  (x : ℕ → Ω → State)
  (x_adap : Adapted G x)
  (potential : State → ℝ)
  (potential_ms : Measurable potential) --(valid_pot : valid_potential potential f)
  (potential_lb : ∀ s, 0 ≤ potential s)
  (p : ENNReal) (p_pos : 0 < p.toReal) (p_lt_one : p.toReal < 1)
  (find_opt_prob : ∀ t, condexp (G t) μ ({ω | potential (x (t + 1) ω) ≠ 0}.indicator 1) ≤ᶠ[ae μ] fun a => 1 - p.toReal)

  :

  let g t ω := potential (x t ω)
  let T := hitting g non_positive 0 N
  Integrable ((fun (ω : Ω) =>  ↑(T ω)) : Ω → ℝ) μ := by
  intro g T

  have adap : Adapted G g := by
    intro t
    dsimp[g]
    apply my_strongly_meas_comp_general State (x t) ?xm potential
    apply stronglyMeasurable_iff_measurable.mp
    exact meas_to_strongly_meas potential potential_ms
    exact StronglyMeasurable.measurable (x_adap t)

  have T_meas : ∀t, MeasurableSet { ω | t ≤ T ω} := by
    apply hitting_meas1 g adap N

  have T_meas_fun : Measurable (fun ω => ↑(T ω)) := by
    exact measurable_of_Ici T_meas

  have T_cast_measurable_m0 : Measurable[m0] (fun ω => (T ω : ℝ)) := by
    exact Measurable.comp measurable_from_nat T_meas_fun

  have T_ae_meas : AEStronglyMeasurable (fun ω => ((T ω) : ℝ)) μ := by
    apply StronglyMeasurable.aestronglyMeasurable
    exact Measurable.stronglyMeasurable T_cast_measurable_m0

  have T_nonneg : 0 ≤ᶠ[ae μ] (fun ω => ((T ω):ℝ)) := by
    apply Filter.univ_mem'
    intro ω
    simp

  have non_pos_meas: MeasurableSet non_positive := by
    dsimp only[non_positive]
    refine IsClosed.measurableSet ?h_closed
    refine isClosed_le ?_ ?_
    exact continuous_id'
    exact continuous_const

  have meas_g : ∀ (t : ℕ), Measurable[G t] (g t) := by
    intro t
    dsimp[g]
    exact stronglyMeasurable_iff_measurable.mp (adap t)

  constructor
  exact T_ae_meas
  refine (hasFiniteIntegral_iff_ofReal ?h3).mpr ?_
  apply T_nonneg

  change ∫⁻ (a : Ω), ENNReal.ofReal (Nat.cast (hitting g non_positive 0 N a)) ∂μ < ⊤
  simp_rw [ENNReal.ofReal_natCast]
  change (∫⁻ (ω : Ω), (fun ω' => ↑(hitting g non_positive 0 N ω')) ω ∂μ < ⊤)


  apply integrable_hitting_time g N non_positive non_pos_meas prob_meas hm meas_g (ENNReal.toReal p) p_pos p_lt_one

  intro t
  have equiv_events : {ω | g (t + 1) ω ∉ non_positive}
                    = {ω | potential (x (t + 1) ω) ≠ 0} := by
    ext ω

    dsimp [g, non_positive]
    simp
    constructor
    intro pos_potential
    apply @_root_.ne_of_gt
    exact pos_potential

    intro ne_zero_potential
    apply lt_of_le_of_ne
    apply potential_lb
    exact fun a => ne_zero_potential (id (Eq.symm a))




  rw[equiv_events]
  apply find_opt_prob t
  exact fm



/- We first prove some generic helper lemmas that will be used throughout. -/

lemma contradictory_inequalities (h1 : (a : ℝ) ≤ b) (h2 : b < a) : False := by linarith
lemma contradictory_inequalities_n (h1 : (a : ℕ) ≤ b) (h2 : b < a) : False := by linarith

lemma rw_inv_two : ((2⁻¹) : ENNReal).toReal =  (2⁻¹ : ℝ) := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]

lemma rewrite_exponents (n : ℕ+) : ((2⁻¹) : ENNReal).toReal ^ (n : ℕ)= ((2 : ℝ)^ (n : ℕ))⁻¹ := by
  rw[rw_inv_two]
  simp_all

lemma my_ind_subset_ineq (e e' : Set Ω) (h : e ⊆ e'): (fun x => e.indicator (1 : Ω → ℝ) x) ≤ (fun x => e'.indicator 1 x) := by
  refine Pi.le_def.mpr ?_
  intro ω
  refine Set.indicator_le_indicator_of_subset h ?hf ω
  intro _
  simp

/-
A utility lemma that moves out constant terms from a conditional expectation.
-/



lemma my_const_ae_le_const (a b : ℝ) (h : a ≤ b) :
  (fun _ : Ω => a) ≤ᵐ[μ] (fun _ => b) := by
    refine my_ae_le_of_le (fun _ => h) ?int_f ?int_g
    exact integrable_const a
    exact integrable_const b

lemma remove_ge_toReal (a b : ENNReal) (a_neq_top : a ≠ ⊤) (h : a ≥ b) : a.toReal ≥ b.toReal := by
  refine toReal_mono a_neq_top h

lemma my_ae_ind_mul (a b : Ω → ℝ) (h : a ≤ᵐ[μ] b) : Set.indicator e a ≤ᵐ[μ] Set.indicator e b := by
  apply Filter.Eventually.mono h

  -- New Goal: ⊢ ∀ (ω : Ω), a ω ≤ b ω → Set.indicator e a ω ≤ Set.indicator e b ω
  intro ω h_le_pointwise

  -- We can now prove the pointwise goal by cases on `ω ∈ e`
  simp only [Set.indicator_apply]
  split_ifs with h_mem_e

  · -- Case 1: `h_mem_e : ω ∈ e`.
    -- Goal: `a ω ≤ b ω`. This is exactly our hypothesis `h_le_pointwise`.
    exact h_le_pointwise

  · -- Case 2: `h_mem_e : ω ∉ e`.
    -- Goal: `0 ≤ 0`. This is true by reflexivity.
    rfl

lemma my_ae_ind_add (a b c : Ω → ℝ) (h : b =ᵐ[μ] c) : a+b =ᵐ[μ] a+c := by
  filter_upwards [h] with ω h_pointwise
  simp only [Pi.add_apply, h_pointwise]

lemma my_ae_ind_add_left (a b c : Ω → ℝ) (h : a =ᵐ[μ] c) : a+b =ᵐ[μ] c+b := by
  filter_upwards [h] with ω h_pointwise
  simp only [Pi.add_apply, h_pointwise]

lemma my_ae_linear_condexp (a b : Ω → ℝ) (int_a : Integrable a μ) (int_b : Integrable b μ) : (condexp m μ a)+(condexp m μ b) =ᵐ[μ] (condexp m μ (a+b)) := by
  exact EventuallyEq.symm (condexp_add int_a int_b)

lemma my_simp_indicator (e : Set Ω) (f : Ω→ℝ) (h : ω ∈ e) : e.indicator f ω = f ω := by
  exact Set.indicator_of_mem h f

lemma my_simp_add (a b c : ℝ) (h : b = c) : a+b=c+a := by linarith

theorem hitting_le_of_mem2 (i : ℕ) (his : u i ω ∈ s) :
    hitting u s 0 N ω ≤ i := by

    by_cases h : i ≤ N

    apply hitting_le_of_mem
    exact Nat.zero_le i
    exact h
    exact his

    calc
      hitting u s 0 N ω ≤ N := by exact hitting_le ω
      _ ≤ i := by
        apply le_of_lt
        linarith[h]


/- We are now proving a more general statement. If the potential is valid, then it is also integrable. -/
theorem integrable_potential
  (fm : IsFiniteMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (fitness : Bitstring n → ℝ)
  (potential : Bitstring n → ℝ)
  (valid_pot : valid_potential n potential fitness)
  (x : ℕ → Ω → Bitstring n)
  (x_adap : Adapted G x)
:
  let g t ω := potential (x t ω)
  ∀ t, Integrable (g t) μ := by
  intro g
  intro t

  have int_const_one : Integrable (1: Ω → ℝ) μ := by
    exact integrable_const 1
  apply Integrable.mono int_const_one
  have adap : Adapted G g := by
    intro t
    dsimp[g]
    refine
      my_strongly_meas_comp (x t) ?xm potential fun ⦃t⦄ _ =>
        trivial
    exact stronglyMeasurable_iff_measurable.mp (x_adap t)

  have smeas_g : StronglyMeasurable (g t) := by
    dsimp[g]
    exact StronglyMeasurable.mono (adap t) (hm t)
  exact StronglyMeasurable.aestronglyMeasurable smeas_g
  refine ae_of_all μ ?h.a
  intro ω
  simp
  dsimp[g]

  apply abs_le.mpr
  constructor
  calc
    -1 ≤ 0 := by linarith
    _ ≤ potential (x t ω) := by apply valid_pot.1
  apply valid_pot.2.1

theorem integrable_potential_general
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (State : Type)  [TopologicalSpace State] [PseudoMetrizableSpace State] [MeasurableSpace State] [BorelSpace State]
  (potential : State → ℝ)
  (potential_ms : Measurable potential)
  (potential_lb : ∀ s, 0 ≤ potential s)
  (potential_ub : ∀ s, potential s ≤ 1)
  (x : ℕ → Ω → State)
  (x_adap : Adapted G x)
:
  let g t ω := potential (x t ω)
  ∀ t, Integrable (g t) μ := by
  intro g
  intro t

  have int_const_one : Integrable (1: Ω → ℝ) μ := by
    exact integrable_const 1
  apply Integrable.mono int_const_one
  have adap : Adapted G g := by
    intro t
    dsimp[g]
    apply my_strongly_meas_comp_general State (x t) ?xm potential
    apply stronglyMeasurable_iff_measurable.mp
    exact meas_to_strongly_meas potential potential_ms
    apply (x_adap t).measurable


  have smeas_g : StronglyMeasurable (g t) := by
    dsimp[g]
    exact StronglyMeasurable.mono (adap t) (hm t)
  exact StronglyMeasurable.aestronglyMeasurable smeas_g
  refine ae_of_all μ ?h.a
  intro ω
  simp
  dsimp[g]

  apply abs_le.mpr
  constructor
  calc
    -1 ≤ 0 := by linarith
    _ ≤ potential (x t ω) := by
      apply potential_lb
  apply potential_ub



/- We would now like to prove that the runtime of the algorithm is integrable. We do this by proving that
if the potential is larger than 0, i.e., the probability that in the next iteration, the potential is 0
(i.e., we have reached the optimum) is at least p > 0.

We can then invoke the theorem integrable_hitting_time which says that if there is a non-zero probability
of reaching the optimum in every iteration, then the runtime is integrable.

-/

theorem integrable_hitting_time_restatement
  (g : ℕ → Ω → ℝ)
  (N : ℕ)
  (s : Set ℝ) (hs : MeasurableSet s)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (g_meas : ∀t, Measurable[G t] (g t))
  (p : ℝ) (p_pos : 0 < p) (p_lt_one : p < 1)
  (pos_prob : ∀ (t:ℕ), (condexp (G t) μ (Set.indicator {ω | g (t+1) ω ∉ s} (1 : Ω → ℝ))) ≤ᵐ[μ] (fun a => 1 - p))

  : ∫⁻ (ω : Ω), (fun ω =>  ↑(hitting g s 0 N ω)) ω ∂μ < (⊤ : ENNReal) := by

  apply integrable_hitting_time g N s hs prob_meas hm g_meas p p_pos p_lt_one pos_prob
  exact fm

def has_drift
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+) (N : ℕ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (x : ℕ → Ω → Bitstring n) (potential : Bitstring n → ℝ) (ε : ℕ → ℝ) : Prop :=
  let g t ω := potential (x t ω)

  ∀ (t : ℕ),
    (0 : Ω → ℝ) ≤ᶠ[ae μ] condexp (G t) μ ((fun t => {ω | hitting g non_positive 0 N ω ≥ t + 1}.indicator) t (g t - g (t + 1) - fun _ => ε n))


def has_drift_general
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (N : ℕ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (x : ℕ → Ω → State) (potential : State → ℝ) (ε : ℝ) : Prop :=
  let g t ω := potential (x t ω)

  ∀ (t : ℕ),
    (0 : Ω → ℝ) ≤ᶠ[ae μ] condexp (G t) μ ((fun t => {ω | hitting g non_positive 0 N ω ≥ t + 1}.indicator) t (g t - g (t + 1) - fun _ => ε))


lemma my_ineq
  {a a_ub b b_lb ε : ℝ}
  (hε : (0 : ℝ) < ε)
  (ha : a ≤ a_ub)
  (hb : b_lb ≤ b)
  (h : (a - b ≥ ε * d))
  : (d ≤ (a_ub-b_lb)/ε) := by
  rw [le_div_iff' hε]
  apply le_trans h
  apply sub_le_sub ha hb


theorem runtime_generic
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (fitness : Bitstring n → ℝ)
  (potential : Bitstring n → ℝ)
  (valid_pot : valid_potential n potential fitness)
  (x : ℕ → Ω → Bitstring n)
  (x_adapt : Adapted G x)
  (ε : ℕ → ℝ) (eps_pos : 0 < ε n)
  (x_drift : has_drift fm prob_meas n N hm filt x potential ε)
  (hitting_time_integrable :
    Integrable ((fun (a : Ω) =>  ↑(hitting (fun t ω => potential (x t ω)) non_positive 0 N a)) : Ω → ℝ) μ)

  :

  let g t ω := potential (x t ω)
  let T := hitting g non_positive 0 N
  (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) ≤ 1 / (ε n) := by


  let f : Bitstring n → ℝ := onemax

  have f_meas : Measurable f := by exact fun ⦃t⦄ _ => trivial

  have all_ones_optimal : (∀ x : Bitstring n, x ≠ all_ones_bitstring n → f (all_ones_bitstring n) > f x) := by
    exact fun x a => onemax_all_ones_is_optimal n x a

  intro g T

  have adap : Adapted G g := by
    intro t

    have xa : ∀ t, StronglyMeasurable[G t] (x t) := by
      exact fun t => x_adapt t

    dsimp[g]
    have rw_comp : (fun ω => potential (x t ω)) = potential ∘ (x t) := by
      exact rfl
    rw[rw_comp]
    apply StronglyMeasurable.comp_measurable
    exact meas_to_strongly_meas potential fun ⦃t⦄ _ => trivial
    exact stronglyMeasurable_iff_measurable.mp (xa t)

  have int : ∀ t, Integrable (g t) μ := by
    intro t
    dsimp[g]
    apply integrable_potential fm n hm fitness potential valid_pot x x_adapt


  have runtime_simple : ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T ω)) ω ∂μ ≥ (ε n) * (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by
    apply additive_drift2 fm adap int (le_of_lt eps_pos) hitting_time_integrable
    dsimp[has_drift] at x_drift
    apply x_drift

  have integral_one : (∫ (ω : Ω), (1 : Ω → ℝ) ω ∂μ) = 1 := by
    simp_all

  have integral_zero : (∫ (ω:Ω), (0 : Ω → ℝ) ω ∂μ) = 0 := by
    simp_all

  have integral_g0_ub : ∫ (ω : Ω), g 0 ω ∂μ ≤ 1 := by
    rw[integral_one.symm]
    apply integral_mono
    exact int 0
    apply integrable_const
    simp_all
    refine Pi.le_def.mpr ?h.a3
    intro ω
    apply valid_pot.2.1

  have int_at_hitting : Integrable (fun a => g (T a) a) μ := by
    -- A function bounded by an integrable function is integrable.
    -- The constant function `1` is integrable on a probability space, so we show our function is bounded by 1.
    apply Integrable.mono' (integrable_const 1)
    · -- We show `g (T ω) ω` is measurable.
      have measurable_g_T : Measurable (fun ω => g (T ω) ω) := by
        dsimp [g]
        -- `potential0` is measurable (any function on a finite type is).
        -- We need to show the inner function `fun ω => algorithm0 ...` is measurable. This is true
        -- because it is an adapted process evaluated at a stopping time.
        have h_inner_meas : StronglyMeasurable (fun ω => x (T ω) ω) := by
          have algo_adapted : Adapted G x := by exact x_adapt--algorithm0_adapted n onemax (fun ⦃t⦄ _ => trivial) filt rand h_rand
          have T_is_stopping_time : IsStoppingTime G T := my_runtime_is_stopping_time adap
          have hu_cont : ∀ ω, Continuous (fun i => x i ω) := fun _ => continuous_of_discreteTopology
          --have sm : StronglyMeasurable (MeasureTheory.stoppedProcess (algorithm0 n onemax rand) T N) :=
          --  Adapted.stronglyMeasurable_stoppedProcess algo_adapted hu_cont T_is_stopping_time N

          -- Convert stoppedProcess to T using T <= N
          have eq_process : MeasureTheory.stoppedProcess x T N = (fun ω => x (T ω) ω) := by
            funext ω
            simp [MeasureTheory.stoppedProcess]
            have : min (T ω) N = T ω := Nat.min_eq_left (hitting_le ω)
            rw[min_comm,this]

          rw [← eq_process]
          apply (MeasureTheory.Adapted.stronglyMeasurable_stoppedProcess algo_adapted ?ha3 T_is_stopping_time)
          exact hu_cont

        exact Measurable.comp' f_meas h_inner_meas.measurable

      exact measurable_g_T.aestronglyMeasurable
    · -- We show `g (T ω) ω` is bounded by 1.
      refine ae_of_all μ (fun ω => ?_)
      simp only [g]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg ((valid_pot).left _)]
      -- The goal is now `potential0 ... ≤ 1`, which is exactly `potential0_ub`.
      apply valid_pot.2.1

  have integral_gT_lb : 0 ≤ ∫ (ω : Ω), g (T ω) ω ∂μ := by
    rw[integral_zero.symm]
    apply integral_mono
    apply integrable_const
    exact int_at_hitting
    simp_all
    refine Pi.le_def.mpr ?h.a2
    intro ω
    dsimp[g]
    apply valid_pot.left

  calc

    (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ)

    _ ≤ (1-0)/(ε n) := by
      refine my_ineq eps_pos ?_ ?_ runtime_simple
      · exact integral_g0_ub
      · exact integral_gT_lb

    _ = 1 / (ε n) := by
      ring_nf

theorem runtime_generic_bbalg0
  (N : ℕ)
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)

  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (State : Type) [TopologicalSpace State] [PseudoMetrizableSpace State] [MeasurableSpace State] [BorelSpace State]
  (potential : State → ℝ)
  (potential_ms : Measurable potential)
  (potential_ub : ∀ s, potential s ≤ 1)
  (potential_lb : ∀ s, 0 ≤ potential s)
  (x : ℕ → Ω → State)
  (x_adapt : Adapted G x)
  (ε : ℝ) (eps_pos : 0 < ε)
  (x_drift : has_drift_general fm prob_meas N hm filt x potential ε)
  (hitting_time_integrable :
    Integrable ((fun (a : Ω) =>  ↑(hitting (fun t ω => potential (x t ω)) non_positive 0 N a)) : Ω → ℝ) μ)

  :

  let g t ω := potential (x t ω)
  let T := hitting g non_positive 0 N
  (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) ≤ 1 / ε := by


  --let f : Bitstring n → ℝ := onemax

  --have f_meas : Measurable f := by exact fun ⦃t⦄ _ => trivial

  --have all_ones_optimal : (∀ x : Bitstring n, x ≠ all_ones_bitstring n → f (all_ones_bitstring n) > f x) := by
  --  exact fun x a => onemax_all_ones_is_optimal n x a

  intro g T

  have adap : Adapted G g := by
    intro t

    --have xa : ∀ t, StronglyMeasurable[G t] (x t) := by
    --  exact fun t => x_adapt t

    dsimp[g]
    have rw_comp : (fun ω => potential (x t ω)) = potential ∘ (x t) := by
      exact rfl
    rw[rw_comp]
    apply StronglyMeasurable.comp_measurable
    apply meas_to_strongly_meas potential
    apply stronglyMeasurable_iff_measurable.mp
    exact meas_to_strongly_meas potential potential_ms
    exact (x_adapt t).measurable

  have int : ∀ t, Integrable (g t) μ := by
    intro t
    dsimp[g]
    apply integrable_potential_general fm hm State potential potential_ms potential_lb potential_ub
    apply x_adapt

  have runtime_simple : ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T ω)) ω ∂μ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by
    apply additive_drift2 fm adap int (le_of_lt eps_pos) hitting_time_integrable
    dsimp[has_drift_general] at x_drift
    apply x_drift

  have integral_one : (∫ (ω : Ω), (1 : Ω → ℝ) ω ∂μ) = 1 := by
    simp_all

  have integral_zero : (∫ (ω:Ω), (0 : Ω → ℝ) ω ∂μ) = 0 := by
    simp_all

  have integral_g0_ub : ∫ (ω : Ω), g 0 ω ∂μ ≤ 1 := by
    rw[integral_one.symm]
    apply integral_mono
    exact int 0
    apply integrable_const
    simp_all
    refine Pi.le_def.mpr ?h.a3
    intro ω
    apply potential_ub

  have int_at_hitting : Integrable (fun a => g (T a) a) μ := by
    -- A function bounded by an integrable function is integrable.
    -- The constant function `1` is integrable on a probability space, so we show our function is bounded by 1.
    apply Integrable.mono' (integrable_const 1)
    · -- We show `g (T ω) ω` is measurable.
      have measurable_g_T : Measurable (fun ω => g (T ω) ω) := by
        dsimp [g]
        -- `potential0` is measurable (any function on a finite type is).
        -- We need to show the inner function `fun ω => algorithm0 ...` is measurable. This is true
        -- because it is an adapted process evaluated at a stopping time.
        have h_inner_meas : StronglyMeasurable (fun ω => x (T ω) ω) := by
          have algo_adapted : Adapted G x := by exact x_adapt--algorithm0_adapted n onemax (fun ⦃t⦄ _ => trivial) filt rand h_rand
          have T_is_stopping_time : IsStoppingTime G T := my_runtime_is_stopping_time adap
          have hu_cont : ∀ ω, Continuous (fun i => x i ω) := fun _ => continuous_of_discreteTopology
          --have sm : StronglyMeasurable (MeasureTheory.stoppedProcess (algorithm0 n onemax rand) T N) :=
          --  Adapted.stronglyMeasurable_stoppedProcess algo_adapted hu_cont T_is_stopping_time N

          -- Convert stoppedProcess to T using T <= N
          have eq_process : MeasureTheory.stoppedProcess x T N = (fun ω => x (T ω) ω) := by
            funext ω
            simp [MeasureTheory.stoppedProcess]
            have : min (T ω) N = T ω := Nat.min_eq_left (hitting_le ω)
            rw[min_comm,this]

          rw [← eq_process]
          apply (MeasureTheory.Adapted.stronglyMeasurable_stoppedProcess algo_adapted ?ha3 T_is_stopping_time)
          exact hu_cont

        apply Measurable.comp' --f_meas h_inner_meas.measurable
        exact potential_ms
        exact StronglyMeasurable.measurable h_inner_meas

      exact measurable_g_T.aestronglyMeasurable
    · -- We show `g (T ω) ω` is bounded by 1.
      refine ae_of_all μ (fun ω => ?_)
      simp only [g]
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (potential_lb _)]
      -- The goal is now `potential0 ... ≤ 1`, which is exactly `potential0_ub`.
      apply potential_ub

  have integral_gT_lb : 0 ≤ ∫ (ω : Ω), g (T ω) ω ∂μ := by
    rw[integral_zero.symm]
    apply integral_mono
    apply integrable_const
    exact int_at_hitting
    simp_all
    refine Pi.le_def.mpr ?h.a2
    intro ω
    dsimp[g]
    apply potential_lb

  calc

    (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ)

    _ ≤ (1-0)/ ε  := by
      refine my_ineq eps_pos ?_ ?_ runtime_simple
      · exact integral_g0_ub
      · exact integral_gT_lb

    _ = 1 / ε  := by
      ring_nf


/-

  (n : ℕ+)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm Ω (Bitstring n))
  (fitness : Bitstring n → ℝ)
  (potential : bbalg.State → ℝ)
  (valid_pot : valid_potential_bbalg bbalg potential fitness)
  (N : ℕ) (ω : Ω) :
  (hitting (ι:= ℕ) (fun t ω => potential (run_black_box_algorithm fitness rand bbalg t ω)) non_positive 0 N ω : ENat) =
  min (runtime_bbalg_fun fitness rand bbalg ω) N := by

theorem runtime_onemax_algorithm0_unbounded
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand) :
  let T := runtime_bbalg_fun onemax rand (algorithm0_bb n)
  ∫ ω, ((T ω : ENNReal).toReal) ∂μ ≤ 1 / (ε0 n)

-/


lemma hitting_eq_min_runtime
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (bbalg : BlackBoxAlgorithm X)
  (fitness : X → ℝ)
  (potential : bbalg.State → ℝ)
  (potential_opt : ∀ s, potential s ≤ 0 ↔ ∀ (y : X), fitness y ≤ fitness (bbalg.query s))

  (N : ℕ) (ω : Ω) :
  (hitting (ι:= ℕ) (fun t ω => potential (run_black_box_algorithm fitness rand bbalg t ω)) non_positive 0 N ω : ENat) =
  min (runtime_bbalg_fun fitness rand bbalg ω) N := by

  let g t ω := potential (run_black_box_algorithm fitness rand bbalg t ω)
  let T_h (g : ℕ → Ω → ℝ) (s : Set ℝ) N ω := if ∃ t ∈ Set.Icc 0 N, (g t ω) ∈ s then sInf (Set.Icc 0 N ∩ {i | (g i ω) ∈ s}) else N
  let P t := is_optimal (bbalg.query (run_black_box_algorithm fitness rand bbalg t ω)) fitness

  have h_iff : ∀ t, g t ω ≤ 0 ↔ P t := by
    intro t
    dsimp [P, is_optimal, g]
    apply potential_opt

  dsimp [runtime_bbalg_fun, bbalg_to_stochastic_process, hitting, T_h, non_positive]
  dsimp [g] at h_iff
  split_ifs with h
  · rcases h with ⟨k, k_mem, h_k⟩

    rw [h_iff] at h_k
    let S_opt := {t | P t}
    let S_bounded := {t | t ∈ Set.Icc 0 N ∧ P t}
    have h_nonempty : S_opt.Nonempty := ⟨k, h_k⟩
    have h_bdd : BddBelow S_opt := ⟨0, fun _ _ => Nat.zero_le _⟩
    have h_sInf_bounded_eq_sInf_opt : sInf S_bounded = sInf S_opt := by
      apply le_antisymm
      · have : sInf S_opt ∈ S_bounded := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact Nat.zero_le _
          · exact le_trans (Nat.sInf_le h_k) k_mem.2
          · exact Nat.sInf_mem h_nonempty
        apply Nat.sInf_le this
      · apply csInf_le_csInf
        · exact h_bdd
        · exact ⟨k, ⟨k_mem, h_k⟩⟩
        · exact fun _ h => h.2

    have h_image : sInf (Set.image (fun (x : ℕ) => (x : ENat)) S_opt) = ↑(sInf S_opt) := by
      simp only [sInf_image]
      exact (WithTop.coe_sInf h_nonempty h_bdd).symm
    have h_set_eq : {i | potential (run_black_box_algorithm fitness rand bbalg i ω) ≤ 0} = {i | P i} := by
      ext i; exact h_iff i
    have h_inter_eq_bounded : Set.Icc 0 N ∩ {i | P i} = S_bounded := rfl
    simp_rw [h_set_eq, h_inter_eq_bounded, h_sInf_bounded_eq_sInf_opt, ← h_image]
    rw [min_eq_left]
    apply le_trans (sInf_le (Set.mem_image_of_mem (fun (x : ℕ) => (x : ENat)) (show k ∈ S_opt from h_k)))
    exact WithTop.coe_le_coe.mpr k_mem.2
  · simp_rw [h_iff] at h
    rw [min_eq_right]
    apply le_sInf
    intro r hr
    rcases hr with ⟨k, hk, rfl⟩
    have not_in_Icc : ¬(k ∈ Set.Icc 0 N) := by
      intro h_in_Icc; exact h ⟨k, h_in_Icc, hk⟩
    simp only [Set.Icc, Set.mem_setOf_eq, not_and, not_le] at not_in_Icc
    exact WithTop.coe_le_coe.mpr (le_of_lt (not_in_Icc (Nat.zero_le k)))

lemma runtime_bound_from_truncated
  (T : Ω → ENat)
  (hitting_N : ℕ → Ω → ℕ)
  (h_hitting_eq : ∀ N ω, hitting_N N ω = min (T ω) N)
  (h_meas : ∀ N, Measurable (hitting_N N))
  (B : ℝ) (h_B_nonneg : 0 ≤ B)
  (h_bound : ∀ N, ∫ ω, (hitting_N N ω : ℝ) ∂μ ≤ B)
  (h_integrable : ∀ N, Integrable (fun ω => (hitting_N N ω : ℝ)) μ) :
  ∫ ω, ((T ω : ENNReal).toReal) ∂μ ≤ B := by

  haveI : IsFiniteMeasure μ := fm

  have h_sup_eq : (fun ω => (T ω : ℝ≥0∞)) = (fun ω => ⨆ N : ℕ, (hitting_N N ω : ℝ≥0∞)) := by
    funext ω
    simp_rw [← ENat.toENNReal_coe, h_hitting_eq]
    apply le_antisymm
    · match _h : T ω with
      | ⊤ =>
        simp only [le_top, min_eq_right, ENat.toENNReal_coe, ENNReal.iSup_natCast]
      | some k =>
        refine le_iSup_of_le k ?_
        simp
        apply Preorder.le_refl
    · apply iSup_le
      intro N
      exact ENat.toENNReal_le.mpr (min_le_left _ _)

  have h_lintegral_bound : ∫⁻ ω, ↑(T ω) ∂μ ≤ ENNReal.ofReal B := by
    rw [h_sup_eq]
    rw [lintegral_iSup]
    · apply iSup_le
      intro N
      have h_lhs : ∫⁻ ω, ↑(hitting_N N ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (↑(hitting_N N ω)) ∂μ := by
        apply lintegral_congr
        intro ω
        rw [← ENNReal.ofReal_natCast]
      rw [h_lhs]
      rw [← ofReal_integral_eq_lintegral_ofReal (h_integrable N) ?_]
      · rw [ENNReal.ofReal_le_ofReal_iff h_B_nonneg]
        exact h_bound N
      · apply Filter.eventually_of_forall
        intro ω
        exact Nat.cast_nonneg _
    · intro N
      apply Measurable.comp (measurable_discrete _) (h_meas N)
    · intro a b hab ω
      simp_rw [← ENat.toENNReal_coe, h_hitting_eq]
      apply ENat.toENNReal_le.mpr
      apply min_le_min
      · exact le_refl _
      · exact WithTop.coe_le_coe.mpr hab

  rw [integral_eq_lintegral_of_nonneg_ae]
  · apply ENNReal.toReal_le_of_le_ofReal
    · exact h_B_nonneg
    · refine le_trans ?_ h_lintegral_bound
      apply lintegral_mono
      intro a
      exact ENNReal.ofReal_toReal_le
  · apply Filter.eventually_of_forall
    intro ω
    exact ENNReal.toReal_nonneg
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ennreal_toReal
    rw [h_sup_eq]
    apply measurable_iSup
    intro N
    apply Measurable.comp (measurable_discrete _) (h_meas N)



/-
have pos_jump_to_opt : ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    (∀ t, condexp (G t) μ ({ω | (fun t ω => x t ω) (t + 1) ω ≠ all_ones_bitstring ↑n}.indicator 1) ≤ᶠ[ae μ] fun a => 1-p.toReal) := by sorry

  have hitting_time_integrable : Integrable ((fun (a : Ω) =>  ↑(hitting (fun t ω => potential1 (x t ω)) non_positive 0 N a)) : Ω → ℝ) μ := by
    rcases pos_jump_to_opt with ⟨p, p_pos, p_lt_one, pos_jump_to_opt'⟩
    apply integrable_generic_runtime fm prob_meas n hm x x_adapt onemax potential1 valid_pot ?h p p_pos p_lt_one pos_jump_to_opt'
    exact fun x a => onemax_all_ones_is_optimal n x a

-/

lemma algorithm_opt_prob_rev
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (P : FunctionClass X)
  (i : P.Instances)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (A : BlackBoxAlgorithm X)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand A))
  (potential : Potential P A)
  (opt_prob :
    ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    (∀ t : ℕ, (fun _ => p.toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | ((potential.g i) (run_black_box_algorithm (P.F i) rand A (t+1) ω)) = 0}.indicator 1)))

  :

  ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
  (∀ t : ℕ, condexp (G t) μ ({ω | (potential.g i) (run_black_box_algorithm (P.F i) rand A (t+1) ω) ≠ 0}.indicator 1) ≤ᶠ[ae μ] fun a => 1 - p.toReal) := by

  rcases opt_prob with ⟨p, p_pos, p_lt_one, opt_prob'⟩
  use p
  constructor
  exact p_pos
  constructor
  exact p_lt_one
  intro t

  let x t ω := (potential.g i) (run_black_box_algorithm (P.F i) rand A t ω)

  have sm: StronglyMeasurable[G (t+1)] (run_black_box_algorithm (P.F i) rand A (t + 1)) :=
    hadap (t+1)

  have sm2: StronglyMeasurable (run_black_box_algorithm (P.F i) rand A (t + 1)) := by
    exact StronglyMeasurable.mono sm (hm (t + 1))

  have m3: Measurable (run_black_box_algorithm (P.F i) rand A (t + 1)) := by
    exact StronglyMeasurable.measurable sm2

  have m4: Measurable (x (t+1)) := by
    dsimp[x]
    apply Measurable.comp (potential.measurable i) m3

  have meas : MeasurableSet {ω | x (t + 1) ω ≠ 0} := by
    rw [show {ω | x (t + 1) ω ≠ 0} =
         x (t + 1) ⁻¹' {0}ᶜ by { ext; simp }]
    apply m4
    apply MeasurableSet.compl
    exact measurableSet_singleton 0

  have compl_opt : {ω | x (t + 1) ω ≠ 0}ᶜ = {ω | x (t + 1) ω = 0} := by
    exact compl_eq_comm.mp rfl


  apply my_compl_indicator --t p meas

  exact meas

  rw[compl_opt]
  dsimp[x]

  apply opt_prob'


theorem runtime_generic_bbalg_adapted
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (P : FunctionClass X)
  (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X)
  (hadap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg))
  (potential : Potential P bbalg)
  (ε : ℝ) (eps_pos : 0 < ε)
  (pos_jump_to_opt :
    ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    (∀ t : ℕ, (fun _ => p.toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | (potential.g i) (run_black_box_algorithm (P.F i) rand bbalg (t + 1) ω) = 0}.indicator 1)))
  (x_drift : ∀ N, has_drift_general fm prob_meas N hm filt (run_black_box_algorithm (P.F i) rand bbalg) (potential.g i) ε)
  :

  let fitness := P.F i
  let T := runtime_bbalg_fun fitness rand bbalg
  ∫ ω, ((T ω : ENNReal).toReal) ∂μ ≤ 1 / ε := by

  intro fitness T
  let A := bbalg
  let y t ω := run_black_box_algorithm fitness rand A t ω
  let g t ω := (potential.g i) (y t ω)
  let T_bounded N := hitting g non_positive 0 N

  have adap : Adapted G (run_black_box_algorithm (P.F i) rand bbalg) := hadap

  have potential_adap : Adapted G g := by
    intro t
    dsimp[g]
    refine my_strongly_meas_comp_general A.State (fun ω => y t ω) ?xm (potential.g i) (potential.measurable i)
    dsimp[y]
    exact StronglyMeasurable.measurable (adap t)

  have pos_jump_to_opt0 : ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    ∀ t, condexp (G t) μ ({ω | (potential.g i) (run_black_box_algorithm (P.F i) rand bbalg (t + 1) ω) ≠ 0}.indicator 1) ≤ᶠ[ae μ] fun a => 1 - p.toReal :=
    by apply algorithm_opt_prob_rev fm prob_meas hm P i filt rand bbalg hadap potential pos_jump_to_opt

  have runtime_bounded_integrable N : Integrable ((fun (ω : Ω) =>  ↑(T_bounded N ω)) : Ω → ℝ) μ := by
      rcases pos_jump_to_opt0 with ⟨p, p_pos, p_lt_one, pos_jump_to_opt'⟩
      apply integrable_time_to_potential0 fm prob_meas hm bbalg.State y ?_ (potential.g i) (potential.measurable i)
      exact fun s => potential.nonneg i s
      exact p_pos
      exact p_lt_one
      exact fun t => pos_jump_to_opt' t
      exact adap

  have runtime_bounded N :
    (∫ (ω : Ω), (fun ω => ↑(T_bounded N ω)) ω ∂μ) ≤ 1 / ε := by
      dsimp[T_bounded]
      apply runtime_generic_bbalg0 N fm prob_meas hm filt bbalg.State (potential.g i)
      exact potential.measurable i
      exact fun s => potential.ub i s
      exact fun s => potential.nonneg i s
      exact adap
      exact eps_pos
      dsimp[y]
      apply x_drift N
      apply runtime_bounded_integrable N

  apply runtime_bound_from_truncated T (fun N => hitting (fun t ω => (potential.g i) (run_black_box_algorithm fitness rand bbalg t ω)) non_positive 0 N)
  · intro N ω
    rw [hitting_eq_min_runtime rand bbalg fitness (potential.g i)]
    exact fun s => potential.opt i s

  · intro N
    apply measurable_of_Ici
    apply hitting_meas1
    exact potential_adap

  · apply div_nonneg
    exact zero_le_one
    exact le_of_lt eps_pos

  · intro N
    exact runtime_bounded N

  · intro N
    exact runtime_bounded_integrable N

/-- Backwards-compatible wrapper: `runtime_generic_bbalg_adapted` with adaptedness supplied
by `adap_bbalg`.  Note that `rand_unif2` enters only through that call, i.e. only via its
first clause `StronglyMeasurable[G t] (rand t)`. -/
theorem runtime_generic_bbalg
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (rand_h : rand_unif2 μ G rand)
  (P : FunctionClass X)
  (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X)
  (potential : Potential P bbalg)
  (ε : ℝ) (eps_pos : 0 < ε)
  (pos_jump_to_opt :
    ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    (∀ t : ℕ, (fun _ => p.toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | (potential.g i) (run_black_box_algorithm (P.F i) rand bbalg (t + 1) ω) = 0}.indicator 1)))
  (x_drift : ∀ N, has_drift_general fm prob_meas N hm filt (run_black_box_algorithm (P.F i) rand bbalg) (potential.g i) ε)
  :

  let fitness := P.F i
  let T := runtime_bbalg_fun fitness rand bbalg
  ∫ ω, ((T ω : ENNReal).toReal) ∂μ ≤ 1 / ε :=
  runtime_generic_bbalg_adapted fm prob_meas hm filt rand P i bbalg
    (adap_bbalg fm prob_meas hm filt rand rand_h _ (P.measurable i) bbalg)
    potential ε eps_pos pos_jump_to_opt x_drift

/- We can use the following lemma to compose strongly measurable functions. -/
lemma strongly_measurable_comp
  {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Z]
  (f : Y → Z) (g : X → Y)
  (smf : StronglyMeasurable f)
  (mg : Measurable g) :
  StronglyMeasurable (f ∘ g) :=
  StronglyMeasurable.comp_measurable smf mg

lemma stronglyMeasurable_fst
  [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
  [PseudoMetrizableSpace (α × β)]
  [MeasurableSpace (α × β)] [OpensMeasurableSpace (α × β)]
  :
  StronglyMeasurable (fun x : α × β => x.1) := by
  refine Continuous.comp_stronglyMeasurable ?hg ?hf
  refine Continuous.fst ?hg.hf
  apply continuous_id
  apply stronglyMeasurable_id

lemma stronglyMeasurable_snd
  [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
  [PseudoMetrizableSpace (α × β)]
  [MeasurableSpace (α × β)] [OpensMeasurableSpace (α × β)]
  :
  StronglyMeasurable (fun x : α × β => x.2) := by
  refine Continuous.comp_stronglyMeasurable ?hg ?hf
  refine Continuous.snd ?hg.hf
  apply continuous_id
  apply stronglyMeasurable_id

-- Some utility lemmas

/-

lemma one_div_succ_lt_one (n : PNat) : (1 : ENNReal) / ((n : ENNReal) + 1) < 1
lemma one_div_succ_toReal (n : PNat) : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n : ℝ) + 1)
lemma one_div_succ_lt_half (n : PNat) (h : 2 < n) : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1/2
lemma one_div_succ_ne_half (n : PNat) (h : 2 < n) : (1 : ENNReal) / ((n : ENNReal) + 1) ≠ 1/2

lemma one_div_lt_one (n : PNat) (h : 2 < n) : (1 : ENNReal) / ((n : ENNReal) ) < 1
lemma one_div_toReal (n : PNat) : ((1 : ENNReal) / ((n : ENNReal) )).toReal = 1 / ((n : ℝ) )
lemma one_div_lt_half (n : PNat) (h : 2 < n) : ((1 : ENNReal) / ((n : ENNReal) )).toReal < 1/2
lemma one_div_ne_half (n : PNat) (h : 2 < n) : (1 : ENNReal) / (n : ENNReal)  ≠ 1/2

-/

lemma one_div_succ_lt_one (n : PNat) : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
  simp[div_lt_one]
  refine (ENNReal.sub_lt_iff_lt_right ?hb ?hab).mp ?_
  simp
  exact Preorder.le_refl 1
  simp

lemma one_div_lt_one (n : PNat) (h : 2 < n) : (1 : ENNReal) / ((n : ENNReal) ) < 1 := by
  simp[div_lt_one]
  exact lt_of_succ_lt h

lemma one_div_succ_toReal (n : PNat) : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n : ℝ) + 1) := by
  apply ENNReal.toReal_div

lemma one_div_toReal (n : PNat) : ((1 : ENNReal) / ((n : ENNReal) )).toReal = 1 / ((n : ℝ) ) := by
  apply ENNReal.toReal_div

lemma one_div_succ_lt_half (n : PNat) (h : 2 < n) : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1/2 := by
  rw [one_div_succ_toReal]
  have hn : (2 : ℝ) < (n : ℝ) := by exact_mod_cast h
  rw [div_lt_div_iff (by linarith) (by norm_num)]
  linarith

lemma one_div_lt_half (n : PNat) (h : 2 < n) : ((1 : ENNReal) / ((n : ENNReal) )).toReal < 1/2 := by
  rw [one_div_toReal]
  have hn : (2 : ℝ) < (n : ℝ) := by exact_mod_cast h
  rw [div_lt_div_iff (by linarith) (by norm_num)]
  linarith

lemma one_div_succ_ne_half (n : PNat) (h : 2 < n) : (1 : ENNReal) / ((n : ENNReal) + 1) ≠ 1/2 := by
  simp
  refine Ne.symm ?h
  apply @_root_.ne_of_lt
  refine (ENNReal.sub_lt_iff_lt_right ?h.h.hb ?h.h.hab).mp ?h.h.a
  exact one_ne_top
  exact one_le_two
  norm_cast
  calc
    2 - 1 < 2 := by exact Nat.lt_of_sub_eq_succ rfl
    _ < ↑↑n := by exact h

lemma one_div_ne_half (n : PNat) (h : 2 < n) : (1 : ENNReal) / (n : ENNReal)  ≠ 1/2 := by
  simp
  refine Ne.symm ?h
  apply @_root_.ne_of_lt
  exact ofNat_lt_cast.mpr h

@[simp]
lemma if_not_bool {α} (b : Bool) (t e : α) :
    (if ¬ b = true then t else e) = (if b = true then e else t) := by
  cases b <;> simp

lemma enn_real_ratio_lt_one (h : a < b) : ((a:ENNReal)/b) < 1 := by
  refine div_lt_of_lt_mul ?h
  calc
    a < b := h
    _ = 1 * b := by simp

lemma enn_real_ratio_not_top (h : a < b) : ((a:ENNReal)/b) ≠ ⊤ := by
  have lt_one : ((a:ENNReal)/b) < 1 := by exact enn_real_ratio_lt_one h
  apply ne_top_of_lt
  exact lt_one
