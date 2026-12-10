-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-

We prove that random walk has runtime O(2^n) on Onemax.
We will refer to random search as algorithm0.

-/

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.CombinatorialOptimisation
import Leanec4.CombinatorialRuntime
import Leanec4.MeasurableTuple
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Tactic
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Instances.Real       -- For Real/ENNReal topology
import Mathlib.Topology.Instances.Discrete   -- For discrete topology (Nat, Bool)
import Mathlib.Topology.Constructions        -- For product topology instances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic -- For Borel instances
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Constructions.Prod.Basic
import Mathlib.Probability.Independence.Basic


set_option maxHeartbeats 500000


set_option trace.Meta.Tactic.fun_prop true


open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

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

/-
All algorithms are provided with a random source, which for each iteration t, is an infinite sequence of
reals in the interval [0,1]. The random source is (G t)-measurable. The algorithm can use the random source
to implement a randomised algorithm. The definition of the algorithm does not explicitly use any property of
this random source. However, in the analysis, we assume that the random source satisfies the property rand_unif2.

This property is defined in a separate file, but the following lemma exposes the properties.

-/

/-

Algorithms are provided with an infinite sequences of reals in the interval [0,1].
When the init and step functions of the algorithm are called, this inifinte sequence will
be generated uniformly at random. Hence, the random source can be used to implement randomisation.
In particular, there exists a helper function
'rand_bits_of_rand2 n p rand' creates a bitstring of length n, where each bit
is true with probability p.

In another file, we have defined the following, so that we automatically infer that
rand_bits_of_rand2 is a stronglyMeasurable function using the measurability tactic.

attribute [measurability] rand_bits_of_rand2_stronglyMeasurable

You can see that algorithm0 uses this function to sample random bitstrings.

def rand_bits_of_rand2
  (n : ℕ+)
  (p : ℝ≥0∞)
  (rand : (ℕ → Set.Icc (0:ℝ) 1))
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if rand i ≤ p.toReal then true else false)

-/

/-
lemma rand_source_property
  (μ : MeasureTheory.Measure Ω)
  (G : MeasureTheory.Filtration ℕ m0)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h : rand_unif2 μ G rand) :

  -- Measurability: The random sequence at time `t` is `G t`-measurable.
  (∀ t, StronglyMeasurable[G t] (rand t)) ∧

  -- Independence and Uniformity: For any finite set of indices `I`, the random variables
  -- `(rand (t+1) ω) i` for `i ∈ I` are jointly independent of `G t` and i.i.d. uniform on `[0,1]`.
  -- The probability of the joint event is the product of individual probabilities.
  (∀ t, ∀ (I : Finset ℕ), ∀ (p_map : ℕ → Set.Icc (0:ℝ) 1), ∀ (b : ℕ → Bool), (fun _ => ∏ i ∈ I, if b i then (p_map i : ℝ) else 1 - (p_map i : ℝ)) =ᵐ[μ] condexp (G t) μ ((⋂ i ∈ I, if b i then {ω | (rand (t + 1) ω) i ≤ p_map i} else {ω | p_map i < (rand (t + 1) ω) i}).indicator 1)) ∧

  (ProbabilityTheory.iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ) :=

  by exact h
-/

/-

Given the random source, we can compute other random objects. Since we are focusing on pseudo-Boolean optimisation
it will be quite useful to be able to sample random bitstrings. We can use the function the function rand_bits_of_rand
produces a random sequence of bitstrings with a given length, where the sequence of bitstrings is adapted to the filtration
G and the bits are independent Bernoulli random variables. This can for example be used to implement a mutation-operator.

-/
/-
lemma convert_to_random_bitstrings
  (μ : MeasureTheory.Measure Ω)
  (G : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (p : ENNReal) (p_le_one : p ≤ 1)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand) :
  let rand_bits : ℕ → Ω → Bitstring n := rand_bits_of_rand n p rand
  (Adapted G rand_bits) ∧ (∀ t, ∀ x : Bitstring n, (fun _ => ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal) =ᵐ[μ] condexp (G t) μ ({ω | rand_bits (t + 1) ω = x}.indicator 1)) :=
  by exact rand_bits_of_rand_is_mut_prob_generic μ G n p p_le_one rand rand_h
-/

/-
lemma random_bitstrings_stronglyMeasurable
  (μ : MeasureTheory.Measure Ω)
  (G : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (p : ENNReal) (p_le_one : p ≤ 1)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  (t : ℕ) :
  StronglyMeasurable[G t] (rand_bits_of_rand n p rand t) := by
  exact (convert_to_random_bitstrings μ G n p p_le_one rand rand_h).1 t
-/

/- Helper to unify ENNReal division with its inverse form, which often helps norm_num. -/
@[simp]
lemma ennreal_inv_unify (n : ℕ) : (1 / (n : ENNReal)) = (n : ENNReal)⁻¹ := by rw [one_div]



/-

We now define a black box optimisation algorithm. The algorithm does not know which function to optimise, but can make queries to learn
function values of search points. Black box optimisation algorithms are formalised as structure that provides State a type which captures
the state of the algorithm. The function init produces an initial state, and the function step produces the next state from the
current state, randomness, and the function value of the queried search point for the curernt state. Finally, it has a function query
which provides a black box query from the current state.

algorithm0 is very simple. In every iteration, it simply queries a bitstring sampled uniformly at random.

 -/
/-
def test_match (f g : Bool → X) (b : Bool) : X :=
  match b with
  | true => f b
  | false => g b

lemma ms_test_match [MeasurableSpace X] (f g : Bool → X) : Measurable (test_match f g) := by
  exact fun ⦃t⦄ a => trivial

instance (n:ℕ+) : MeasurableSpace (Bitstring n) := by
  exact bitstringsInstMeasurable ↑n

def myState (n:ℕ+):= Sum (Bitstring n) ((Bitstring n × ℝ) × Bitstring n)

instance (n:ℕ+) : MeasurableSpace (myState n) := by
  unfold myState
  exact Sum.instMeasurableSpace

def test_query (n:ℕ+) (state : myState n) :=
  match state with
    | Sum.inl x => x
    | Sum.inr (_,x') => x'

lemma ms_test_query
  (n:ℕ+)
  : Measurable (test_query n) := by
  unfold test_query
  apply Measurable.sumElim
  · exact measurable_id
  · exact measurable_snd

lemma measurable_sum_isLeft {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
  Measurable (Sum.isLeft : Sum α β → Bool) := by
  apply Measurable.sumElim <;> simp [measurable_const]

abbrev Algorithm0State (n : ℕ) := Sum (Bitstring n) ((Bitstring n × ℝ) × Bitstring n)


-/

/- The following helper tools make it easier to prove measurability of functions applied to product spaces. -/
class MeasurableNth (n : ℕ) (α : Type*) (β : outParam Type*) [MeasurableSpace α] [MeasurableSpace β] where
  proj : α → β
  measurable : Measurable proj

-- Base case 1: Index 0 of a non-product (or end of tuple) is the element itself.
-- We give this low priority so it's only used when 'nth_fst' doesn't apply.
instance (priority := low) nth_self {α : Type*} [MeasurableSpace α] :
  MeasurableNth 0 α α where
  proj := id
  measurable := measurable_id

-- Base case 2: Index 0 of a product is the first element (head).
instance (priority := high) nth_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
  MeasurableNth 0 (α × β) α where
  proj := Prod.fst
  measurable := measurable_fst

-- Recursive step: Index (n+1) of a product is Index n of the second element (tail).
instance nth_succ {n : ℕ} {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [h : MeasurableNth n β γ] :
  MeasurableNth (n + 1) (α × β) γ where
  proj p := h.proj p.2
  measurable := Measurable.comp h.measurable measurable_snd

-- Helper: A function that summons the proof for the n-th element
def m_nth {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (n : ℕ) [h : MeasurableNth n α β] : Measurable h.proj :=
  h.measurable

abbrev Alg0State (n: PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
def algorithm0_init (n : PNat) (rand : (ℕ → Set.Icc (0:ℝ) 1)) : Alg0State n:= ((rand_bits_of_rand2 n (1/2) rand), false, all_zeros_bitstring n, 0)
def algorithm0_query (n : PNat) (state : Alg0State n) : (Bitstring n) := state.1

lemma algorithm0_query_non_injective (n : PNat) :
  ∃ s1 s2 : Alg0State n,
  algorithm0_query n s1 = algorithm0_query n s2 ∧ s1 ≠ s2 := by
  use (all_zeros_bitstring n, True, all_ones_bitstring n , 0)
  use (all_zeros_bitstring n, False, all_ones_bitstring n, 0)
  constructor
  rfl
  simp

lemma algorithm0_completeness (n : PNat) :
  ∀ x : Bitstring n, ∃ state : Alg0State n,
  algorithm0_query n state = x := by
  intro x
  use (x,false,all_zeros_bitstring n,0)
  unfold algorithm0_query
  simp

def algorithm0_step (n : PNat) (p :  (ℕ → (Set.Icc (0:ℝ) 1)) × Alg0State n × ℝ ) : (Alg0State n) :=
  let (rand, state, fx') := p
    let (x', isInitialised, x, fx) := state
    let nextQuery := rand_bits_of_rand2_vec n (fun _ => (1/2)) rand--rand_bits_of_rand2 n (1/2) rand
    let (current_best,current_best_fitness) :=
      -- If the algorithm has not been initialised, we use the current query as the current best solution.
      if isInitialised then
        (if (fx' ≥ fx)  then
          (x', fx')
        else
          (x, fx))
      else
      (x', fx')

    (nextQuery, true, current_best, current_best_fitness)



-- NOTE: algorithm0's bias is the fixed constant 1/2, so completeness1 holds for EVERY value of
-- Alg0State n, not just reachable ones — the `hreach` hypothesis below is unused here. It is kept
-- in the signature so this lemma matches the general Completeness1 shape used by the pipeline
-- (see pipeline_claude_opus_48_split_v5.lean, Stage 2), where a state-dependent bias design DOES
-- need it. Designs whose bound is only an invariant (not true for arbitrary state) should use
-- `induction hreach` instead of ignoring it — see ReachableState in Common.lean.
lemma algorithm0_completeness1 (n : PNat) (x : Bitstring n) (state : Alg0State n)
    (hreach : ReachableState (algorithm0_init n) (algorithm0_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm0_query n (algorithm0_step n (rand, state, f)) = x := by
  let rand := rand_of_bitstring n x
  use rand, 0
  unfold algorithm0_step
  simp[algorithm0_query]
  apply rand_inverse_vec
  exact fun i => ENNReal.one_half_lt_one

lemma algorithm0_explorative (n : PNat) :
  ∀ state : Alg0State n, ∃ rand, ∃ f : ℝ,
  algorithm0_query n state ≠
  algorithm0_query n (algorithm0_step n (rand,state,f)) := by
  intro state
  -- We compute the random input that leads to the inverse bitstring of the query
  let rand := rand_of_bitstring n (invBitstring (algorithm0_query n state))
  have h1 : algorithm0_query n (algorithm0_step n (rand,state,0)) =
    rand_bits_of_rand2 n (1/2) rand := by exact rfl
  have h2 : algorithm0_query n (algorithm0_step n (rand,state,0)) =
    (invBitstring (algorithm0_query n state)) := by
      rw[h1]
      apply Eq.symm
      apply rand_inverse

  use rand, (0 : ℝ)
  -- We then use that the inverse of a bitstring is unequal to a bitstring
  simp[h2,ne_invBitstring]

lemma algorithm0_adaptiveness (n : PNat) :
  ∃ state : Alg0State n, ∃ rand, ∃ f1 f2 : ℝ,
    algorithm0_step n (rand, state, f1) ≠
    algorithm0_step n (rand, state, f2) := by

  let state := (all_zeros_bitstring n, true, all_ones_bitstring n, (1 : ℝ))
  let rand := (fun _ => 0 : ℕ → Set.Icc (0:ℝ) 1)
  let f1 := (0 : ℝ)
  let f2 := (2 : ℝ)
  use state, rand, f1, f2

  have h1 : (algorithm0_step n (rand, state, f1)).2.2.2 = 1 := by
    dsimp [algorithm0_step]
    dsimp[f1]
    norm_num
    cases (instDecidableNot (p := False)) with
    | isFalse h =>
      norm_num
      exact rfl
    | isTrue h =>
      exact rfl

  have h2 : (algorithm0_step n (rand, state, f2)).2.2.2 = 2 := by
    dsimp [algorithm0_step]
    dsimp[f2]
    norm_num
    cases (instDecidableNot (p := False)) with
    | isFalse h =>
      norm_num
      exact rfl
    | isTrue h =>
      exact rfl

  have h' : (algorithm0_step n (rand, state, f1)).2.2.2 ≠ (algorithm0_step n (rand, state, f2)).2.2.2 := by
    rw[h1,h2]
    linarith

  exact ne_of_apply_ne Prod.snd fun a => h' (congrArg Prod.snd (congrArg Prod.snd a))

/- This is the property that it is possible to reach anywhere in a number of steps. However
   the opt_prob is stronger, we should be able to reach in a single step.
-/

def alg_path_to_query
  [MeasurableSpace X]
  (A : BlackBoxAlgorithm X)
  (x : X) (state0 : A.State) (t : ℕ) :=
  match t with
  | 0 => A.query state0 = x
  | succ t =>
    ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
    ∃ f : ℝ,
    let next_state := A.step (rand, state0, f)
    alg_path_to_query A x next_state (t-1)

/-
The following property shows that for any bitstring x, there exists a sequence of random input and function
values such that the algorithm will reach x in t iterations.

TODO: It might be possible to prove the opt-condition simply by using the alg_completeness2 property.
-/

def alg_completeness2
  (n : PNat)
  (x : Bitstring n)
  (state0 : State)
  (step : (ℕ → Set.Icc (0:ℝ) 1) × State × ℝ → State)
  (query : State → Bitstring n)
  (t : ℕ) : Prop :=
  match t with
  | 0 => query state0 = x
  | succ t =>
    ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
    ∃ f : ℝ,
    let next_state := step (rand, state0, f)
    alg_completeness2 n x next_state step query (t-1)

lemma algorithm0_completeness2 (n : PNat) (x : Bitstring n) (state0 : Alg0State n) :
  ∃ t : ℕ, alg_completeness2 n x state0 (algorithm0_step n) (algorithm0_query n) t := by
    use 1
    simp[alg_completeness2]
    use (rand_of_bitstring n x), 0
    unfold algorithm0_step
    unfold algorithm0_query
    change (rand_bits_of_rand2 n (1 / 2) (rand_of_bitstring (↑n) x) = x)
    apply Eq.symm
    apply rand_inverse n

lemma algorithm0_randomised (n : PNat) :
  ∃ state : Alg0State n,
  ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm0_query n (algorithm0_step n (rand1, state, f)) ≠
  algorithm0_query n (algorithm0_step n (rand2, state, f)) := by

  let state := (all_ones_bitstring n, true, all_ones_bitstring n, (0 : ℝ))
  let x := all_ones_bitstring n
  let rand1 := rand_of_bitstring n x
  let rand2 := rand_of_bitstring n (invBitstring x)
  let f := (0 : ℝ)
  use state, rand1, rand2, f
  calc
    algorithm0_query n (algorithm0_step n (rand1, _, f))
    _ = rand_bits_of_rand2 n (1/2) rand1 := by exact rfl
    _ = x := by apply Eq.symm; apply rand_inverse
    _ ≠ invBitstring x := by apply ne_invBitstring
    _ = rand_bits_of_rand2 n (1/2) rand2 := by apply rand_inverse
    _ = algorithm0_query n (algorithm0_step n (rand2, _, f)) := by exact rfl

lemma algorithm0_non_absorbing (n : PNat) :
  ∀ state : Alg0State n, ∀ f : ℝ,
  ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm0_query n (algorithm0_step n (rand1, state, f)) ≠
    algorithm0_query n (algorithm0_step n (rand2, state, f)) := by
  intro state f
  let x := all_ones_bitstring n
  let rand1 := rand_of_bitstring n x
  let rand2 := rand_of_bitstring n (invBitstring x)
  refine ⟨rand1, rand2, ?_⟩
  calc
    algorithm0_query n (algorithm0_step n (rand1, state, f))
    _ = rand_bits_of_rand2 n (1/2) rand1 := by exact rfl
    _ = x := by apply Eq.symm; apply rand_inverse
    _ ≠ invBitstring x := by apply ne_invBitstring
    _ = rand_bits_of_rand2 n (1/2) rand2 := by apply rand_inverse
    _ = algorithm0_query n (algorithm0_step n (rand2, state, f)) := by exact rfl

def Alg0State_ms (n : PNat) : MeasurableSpace (Alg0State n) := by exact Prod.instMeasurableSpace
def Alg0State_ts (n : PNat) : TopologicalSpace (Alg0State n) := by exact instTopologicalSpaceProd
def Alg0State_pms (n : PNat) : PseudoMetrizableSpace (Alg0State n) := by exact pseudoMetrizableSpace_prod
def Alg0State_borel (n : PNat) : BorelSpace (Alg0State n) := by exact Prod.borelSpace
def Alg0State_sct (n : PNat) : SecondCountableTopology (Alg0State n) := by exact instSecondCountableTopologyProd

lemma algorithm0_query_meas (n : PNat) : Measurable (algorithm0_query n) := by
  apply MeasurableNth.measurable (n := 0)

lemma algorithm0_init_meas (n : PNat) : Measurable (algorithm0_init n) := by
  unfold algorithm0_init
  measurability

lemma algorithm0_step_meas (n : PNat) : Measurable (algorithm0_step n) := by
  unfold algorithm0_step
  dsimp only
  measurable_tuple
  all_goals exact (measurable_rand_bits_of_rand2 n (1/2)).comp measurable_fst


abbrev algorithm0 (n:ℕ+) : BlackBoxAlgorithm (Bitstring n) where

  State := Alg0State n
  instMState := Alg0State_ms n
  instTState := Alg0State_ts n
  instPMState := Alg0State_pms n
  instBState := Alg0State_borel n
  instSCTState := Alg0State_sct n
  query := algorithm0_query n
  ms_query := algorithm0_query_meas n
  init := algorithm0_init n
  ms_init := algorithm0_init_meas n
  step := algorithm0_step n
  ms_step := algorithm0_step_meas n

theorem algorithm0_type (n:PNat) :
  ((algorithm0 n : BlackBoxAlgorithm (Bitstring n)) = algorithm0 n) ∧
  ((algorithm0 n).State = Alg0State n) ∧
  ((algorithm0 n).query = algorithm0_query n) ∧
  ((algorithm0 n).step = algorithm0_step n) := by
  constructor
  exact rfl
  constructor
  exact rfl
  constructor
  exact rfl
  exact rfl



 /- We can run an algorithm to create a stochastic process over the state space of the algorithm.
   The following function is defined in a separate file.

def run_black_box_algorithm
  {X : Type}
  (f : X → ℝ) -- Fitness function
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) -- Randomness source discussed above
  (bbalg : BlackBoxAlgorithm Ω X) -- The algorithm to run
  (num_steps : ℕ) -- The number of steps to run
  (ω : Ω)  -- The sample point
  : bbalg.State :=
  match num_steps with
  | 0 => bbalg.init rand ω
  | t+1 =>
    let state := run_black_box_algorithm f rand bbalg t ω
    bbalg.step rand state (f (bbalg.query state)) ω


-/

/-

lemma algorithm0_invariant (n:ℕ+)
  (f : Bitstring n → ℝ)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (t: ℕ) (ω : Ω) :
  (run_black_box_algorithm f rand (algorithm0 n) t ω).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold run_black_box_algorithm
    exact Nat.add_right_cancel_iff.mpr ih

-/

/-
lemma my_ite_simp (P:Prop) : (if P then (0:ℝ) else 1) ≤ 0 ↔ P := by
  constructor
  · intro h
    split_ifs at h
    · assumption
    · linarith
  · intro h
    simp [h]

lemma my_ite_simp2 (P : Prop) : (0 < if P then (0 : ℝ) else 1) ↔ ¬ P := by
  constructor
  intro h
  by_contra h2
  simp[h2] at h

  intro h
  simp[h]

-/

/-
We now define the problem class Onemax (counting the number of onebits in a bitstring). For every bitstring z,
we have the function f_z(x) = onemax (x xor z). Hence, the function f_z has optimum the complement bitstring to x.

-/

abbrev onemax_class (n : ℕ+) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n
  nonempty := by
    apply Set.nonempty_of_mem
    exact allBitstrings_mem (all_ones_bitstring ↑n)

  F z x := onemax (xorBitstring x z)

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

lemma mytrivial (P Q : Prop) (h : P ↔ Q) : Q ↔ P := by exact id (Iff.symm h)

/- The following lemma characterises the optimal solutions to the onemax_class.
   Informally, bitstringCompl z is the only optimal solution to the problem instance z. -/

lemma onemax_class_optimality (n : ℕ+) (z : (onemax_class n).Instances) (x : Bitstring n) :

  (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl z  := by

  constructor

  intro h
  have h2: n ≤ onemax (xorBitstring x z.val) := by
    calc
      n = onemax (all_ones_bitstring n) := by exact Eq.symm (onemax_all_ones n)
      _ = onemax (xorBitstring (bitstringCompl z.val) z.val) := by rw[xor_complement]
      _ ≤ onemax (xorBitstring x z.val) := by apply h
  have h3: onemax (xorBitstring x z.val) ≤ n := by apply onemax_ub
  have h4 : onemax (xorBitstring x z.val) = n := by
    exact le_antisymm h3 h2
  have h5: (xorBitstring x z.val) = all_ones_bitstring n := by
    apply (onemax_eq_n_iff n (xorBitstring x z.val)).mp
    apply h4
  have h6: all_ones_bitstring n = (xorBitstring (bitstringCompl z.val) z.val) := by
    rw[xor_complement]
  have h7 : xorBitstring x z.val = xorBitstring (bitstringCompl z.val) z.val := by
    calc
      (xorBitstring x z.val) = all_ones_bitstring n := by exact h5
      _ = (xorBitstring (bitstringCompl z.val) z.val) := by exact h6
  apply xor_bitstring_reduce
  exact h7

  intro h
  simp[h]

  rw[onemax_all_ones n]
  simp[onemax_ub]

/-

To analyse the runtime of algorithms with the additive drift theorem, we need potential functions.
Informally, a potential function measures how far the algorithm is from finding an optimal search point.
The potential is described by the following structure.

structure Potential [MeasurableSpace X] (P : FunctionClass X) (A : BlackBoxAlgorithm X)  [MeasurableSpace A.State] where

  -- For each problem instance i, we have a potential function which maps the state of the algorithm to a real number called the potential.
  g : P.Dom → A.State → ℝ

  -- For all problem instances, the potential function should be measurable.
  measurable : ∀ i : P.Dom, Measurable (g i)

  -- The potential function is always non-negative.
  nonneg : ∀ i : P.Dom, ∀ s : A.State, g i s ≥ 0

  -- The potential function is upper bounded by 1.
  ub : ∀ i : P.Dom, ∀ s : A.State, g i s ≤ 1

  -- The value of the potential function is 0 if and only if the algorithm queries an optimal search point in the current state.
  opt : ∀ i : P.Dom, ∀ s : A.State, (g i s ≤ 0 ↔ ∀ y : X, P.F i y ≤ P.F i (A.query s))

-/

/-

We now define a simple potential for algorithm0 on the onemax_class: the potential is zero if and only iff algorithm0 queries
the optimum, otherwise it is 1.
-/

def potential0_fun (n : ℕ+) (z : (onemax_class n).Instances) (state : (algorithm0 n).State) : ℝ :=
  if (algorithm0 n).query state = bitstringCompl z.val then 0 else 1

lemma potential0_fun_opt :
  let A := algorithm0 n
  let P := onemax_class n
  let g := potential0_fun n
  ∀ z : P.Instances, ∀ s : A.State, (g z s ≤ 0 ↔ ∀ y : Bitstring n, P.F z y ≤ P.F z (A.query s)) := by
    dsimp[potential0_fun]
    intro z s
    rw[(onemax_class_optimality n z ((algorithm0 n).query s))]
    simp_all
    split_ifs with h
    simp
    exact h
    refine (iff_false_right h).mpr ?_
    simp

def potential0 (n : ℕ+) : Potential (onemax_class n) (algorithm0 n) where

  g := potential0_fun n

  measurable z := by
    dsimp [potential0_fun]
    measurable_tuple

  nonneg _ _ := by
    simp
    dsimp[potential0_fun]
    split_ifs
    simp
    simp

  ub _ _ := by
    dsimp[potential0_fun]

    split_ifs
    simp
    simp

  opt := potential0_fun_opt

theorem potential0_type (n : ℕ+) :
  (potential0 n : Potential (onemax_class n) (algorithm0 n)) = potential0 n := by exact rfl

/-
Eventually, we would like to develop a potential for the laminate class problem. I suspect that we can simply use the
normalised fitness as potential.

We define a potential function for the laminate class.

def laminate_potential_fun (m : ℕ+) (probInstance : (laminate_cover m).Instances) (state : (algorithm0 (2*m)).State) : ℝ := by
    obtain ⟨σ, σ_mem⟩ := probInstance
    let x := (algorithm0 (2*m)).query state
    let z := bitstring_ofFn (fun i => getBit x (σ i))

-/


/-

We are now ready to analyse the basic properties of algorithm0. We first show that
running the algorithm gives an adapted stochastic process.

Actually, we do not need to prove that the algorithm is adapted. This follows already
for all black box algorithms given my general lemmas. So, instead, we need to prove that
the algorithm can find the optimum from any point with non-zero probability.

 -/
lemma my_half_le_one : (2⁻¹ :  ℝ≥0∞) ≤ 1 := by
  exact ENNReal.inv_le_one.mpr one_le_two





lemma punif_n_lt_one' (n : ℕ+) : (punif_n n).toReal < 1 := by
    dsimp [punif_n]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    refine pow_lt_one (by norm_num) (by norm_num) (PNat.ne_zero n)

/- It would be useful to have a lemma which says that we can mutate anywhere with non-zero probability.

lemma rand_xor_to_opt
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  (mask : Bitstring n)
  (opt : Bitstring n)

  :
  let rand_bits t ω := rand_bits_of_rand2 n p (rand t ω)
  let p_star := min p (1-p)
  (∀ t : ℕ, (fun _ => (∏ _ : Fin n, p_star).toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | xorBitstring mask (rand_bits (t + 1) ω) = opt }.indicator 1))
  := by
  intro rand_bits p_star t

  have algorithm0_adapted :
    let y t ω := run_black_box_algorithm ((onemax_class n).F z) rand A t ω
    Adapted G y := by
    apply adap_bbalg fm prob_meas hm filt rand rand_h
    exact fun ⦃t⦄ a => trivial

  have punif_pos : @OfNat.ofNat ℝ 0 (@Zero.toOfNat0 ℝ Real.instZero) < (punif_n n).toReal := by
    dsimp[punif_n]
    simp_all
    refine pow_pos ?H ↑n
    refine toReal_pos ?H.ha₀ ?H.ha_top
    simp_all
    refine inv_ne_top.mpr ?H.ha_top.a
    exact Ne.symm (NeZero.ne' 2)



  /-
  have meas_rb : ∀ t, MeasurableSet {ω | rand_bits (t + 1) ω = opt} := by
    intro t
    have : Measurable (rand_bits (t + 1)) :=
      ((unif_bits.1 (t+1)).mono (hm (t+1))).measurable
    measurability

  have meas_rs : ∀ t, MeasurableSet {ω | x (t + 1) ω = 0} := by
    intro t
    refine StronglyMeasurable.measurableSet_eq_fun ?hf ?hg
    have mh: StronglyMeasurable[(G (t + 1))] fun ω => x (t + 1) ω := by
      apply StronglyMeasurable.comp_measurable
      · apply Measurable.stronglyMeasurable
        dsimp[x]
        exact measurable_from_prod_countable fun _ ⦃t⦄ _ => trivial
      · apply StronglyMeasurable.measurable (algorithm0_adapted (t + 1))

    exact StronglyMeasurable.mono mh (hm (t + 1))
    exact stronglyMeasurable_const
  -/

  calc

    (fun _ => (∏ _ : Fin n, p_star).toReal)

    _ =ᵐ[μ] (fun _ => ∏ i : Fin n, if getBit opt i then (2⁻¹ : ENNReal).toReal else 1 - (2⁻¹ : ENNReal).toReal) := by
      refine my_ae_eq_of_eq ?h3
      intro _
      refine Eq.symm (prod_congr rfl ?h3.a)
      intro i _
      simp_all
      split_ifs
      exact rw_inv_two
      rw[rw_inv_two]
      norm_num

    _ =ᵐ[μ] condexp (G t) μ ({ω | rand_bits (t + 1) ω = opt}.indicator 1) := by
      apply unif_bits.2
-/

lemma measurable_set_rand_bits
  (n : ℕ+) (p : ENNReal) (p_le_one : p ≤ 1)
  (z : (onemax_class n).Instances)
  (u : Bitstring n)
  (hm : ∀t, G t ≤ m0)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  :
  let rand_bits t ω := rand_bits_of_rand2 n p (rand t ω)
  ∀ t : ℕ, MeasurableSet {ω | rand_bits (t + 1) ω = u} := by
  intro rand_bits
  intro t
  have unif_bits : mut_prob_generic μ G n rand_bits p := by
    apply rand_bits_of_rand_is_mut_prob_generic μ G n p p_le_one rand rand_h
  have : Measurable (rand_bits (t + 1)) := ((unif_bits.1 (t+1)).mono (hm (t+1))).measurable
  measurability


lemma potential_adapted [MeasurableSpace X]  [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (P : FunctionClass X)
  (z : P.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential P A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  :
  let f := P.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  Adapted G g := by
  intro f y g
  have adap : Adapted G (run_black_box_algorithm (P.F z) rand A) := by
    apply adap_bbalg fm prob_meas hm filt rand h_rand
    exact P.measurable z
  intro t
  dsimp[g]
  refine my_strongly_meas_comp_general A.State (fun ω => y t ω) ?xm (potential.g z) (potential.measurable z)
  dsimp[y]
  exact StronglyMeasurable.measurable (adap t)

lemma measurable_set_potential_0 [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (bbalg : BlackBoxAlgorithm X)
  (potential : Potential prob bbalg)
  (z : prob.Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  :
  let x t ω := (potential.g z) (run_black_box_algorithm (prob.F z) rand bbalg t ω)
  ∀ t, MeasurableSet {ω | x (t + 1) ω = 0} := by
    intro x t
    apply StronglyMeasurable.measurableSet_eq_fun ?hf ?hg
    have mh: StronglyMeasurable[(G (t + 1))] fun ω => x (t + 1) ω := by
      apply StronglyMeasurable.comp_measurable
      · apply Measurable.stronglyMeasurable
        dsimp[x]
        exact potential.measurable z
      · apply StronglyMeasurable.measurable
        apply adap_bbalg fm prob_meas hm filt rand rand_h
        exact prob.measurable z

    exact StronglyMeasurable.mono mh (hm (t + 1))
    exact stronglyMeasurable_const

/- The following lemmas are available

lemma my_ae_eq_of_eq
  {f g : Ω → ℝ}
  (h : ∀ ω, f ω = g ω)
  : f =ᵐ[μ] g

lemma my_condexp_ineq
  (f g : Ω → ℝ)
  (int_g : Integrable g μ)
  (int_f : Integrable f μ)
  (a : g ≤ f) :
  condexp m μ g ≤ᵐ[μ] condexp m μ f

-/

/-
def function_agrees_vector {n : ℕ} (f : ℕ → α) (x : Vector α n) := ∀ i : Fin n, Vector.get x i = f i.val

def alg_can_reach_optimum
  [MeasurableSpace X]
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  (bbalg : BlackBoxAlgorithm X)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (potential : Potential prob bbalg)
  (opt_set : Fin m → Set (Set.Icc (0:ℝ) 1) )
  (opt_set_pos : ∀ i : Fin m, MeasurableSet (opt_set i))

  (can_reach_opt :
    ∀ state : bbalg.State, ∀ f, ∀ rand_inst : (ℕ → Set.Icc (0:ℝ) 1),
    function_agrees_vector rand_inst v → (potential.g z) (bbalg.step rand_inst state f) = (0 : ℝ))
  :=
  let x t ω := (potential.g z) (run_black_box_algorithm (prob.F z) rand bbalg t ω)
  (∀ t : ℕ, (fun _ => ∏ _ : Fin m, p_min.val) ≤ᵐ[μ] condexp (G t) μ ({ω | x (t + 1) ω = 0}.indicator 1))

-/

lemma my_smul_le
    (f1 f2 g : Ω → ℝ)
    (le : f1 ≤ᵐ[μ] f2)
    (g_pos : 0 ≤ g )
    --(int1 : Integrable (g • f1) μ)
    --(int2 : Integrable (g • f2) μ)
    : g • f1  ≤ᵐ[μ] g • f2 := by
    filter_upwards [le] with ω h
    simp
    apply mul_le_mul_of_nonneg_left h (g_pos ω)


lemma ind_prob_chained
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, G t ≤ G (succ t))
  (event0 event1 : Set Ω)
  (t : ℕ)
  (ms0 : MeasurableSet event0)
  (ms1 : MeasurableSet event1)
  (ms_events1 : AEStronglyMeasurable' (G (t+1)) ((event0).indicator (1:Ω→ℝ))  μ)
  (p0 p1 : ENNReal)
  (prob_events0 : (fun _ => (p0).toReal) ≤ᵐ[μ] condexp (G t) μ ((event0).indicator (1:Ω→ℝ)))
  (prob_events1 : (fun _ => (p1).toReal) ≤ᵐ[μ] condexp (G (t+1)) μ ((event1).indicator (1:Ω→ℝ)))
  :
  (fun _ => ((p0)*(p1)).toReal) ≤ᵐ[μ] condexp (G t) μ ((event0 ∩ event1).indicator (1:Ω→ℝ))
  := by
  let ind0 ω := ((event0).indicator (1:Ω→ℝ)) ω
  let ind1 ω := ((event1).indicator (1:Ω→ℝ)) ω
  have ind0_nonneg : 0 ≤ ind0 := by
    dsimp[ind0]
    refine Set.le_indicator ?hfg ?hf
    simp_all
    intro ω h
    simp
  have int1 : Integrable ind1 μ := by
    dsimp[ind1]
    refine Integrable.indicator ?h ?hs
    apply integrable_const
    apply ms1
  have int_prod : Integrable (ind0 • ind1) μ := by
    apply Integrable.bdd_mul int1
    · apply Measurable.aestronglyMeasurable
      apply Measurable.indicator measurable_const (ms0)
    · use 1
      intro ω
      dsimp [ind0]
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
  have int_smul0 : Integrable (ind0 • fun x => (p1).toReal) μ := by
    apply Integrable.bdd_mul
    · apply integrable_const
    · apply Measurable.aestronglyMeasurable
      apply Measurable.indicator measurable_const (ms0)
    · use 1
      intro ω
      dsimp [ind0]
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
  have int_condexp0 : Integrable (ind0 • μ[ind1| G (t+1)]) μ := by
    apply Integrable.bdd_mul
    · exact integrable_condexp
    · apply Measurable.aestronglyMeasurable
      apply Measurable.indicator measurable_const (ms0)
    · use 1
      intro ω
      dsimp [ind0]
      simp only [Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num

  have mult_ind : (event0 ∩ event1 ).indicator (1:Ω→ℝ)  = ind0 • ind1 := by
    ext ω
    simp
    by_cases h : ω ∈ (event0 ∩ event1 )
    -- Case 1: h is true
    simp[h]
    have h0 : ω ∈ event0 := by exact Set.mem_of_mem_inter_left h
    have h1 : ω ∈ event1 := by exact Set.mem_of_mem_inter_right h
    dsimp[ind0,ind1]
    simp[h1,h0]
    -- Case 2: h is false
    simp[h]
    by_cases h0 : ω ∈ event0
    have h1: ω ∉ event1 := by exact trivial_bool (ω ∈ event0) (ω ∈ event1) h0 h
    dsimp[ind0,ind1]
    simp[h1]
    dsimp[ind0,ind1]
    simp
    exact (Decidable.not_and_iff_or_not (ω ∈ event0) (ω ∈ event1)).mp h
  have tower1 : condexp (G t) μ (ind0 • ind1) =ᵐ[μ] condexp (G t) μ (condexp (G (t+1)) μ (ind0 • ind1)) := by
    exact EventuallyEq.symm (condexp_condexp_of_le (filt t) (Filtration.le G (t+1)))
  have takeout : condexp (G (t+1)) μ (ind0 • ind1) =ᵐ[μ] ind0 • (condexp (G (t+1)) μ ind1) := by
    apply MeasureTheory.condexp_stronglyMeasurable_mul₀
    apply ms_events1
    apply int_prod
    apply int1

  have bound1: (fun _ => (p1).toReal) ≤ᵐ[μ] (condexp (G (t+1)) μ ind1) := by
    apply prob_events1

  have bound1b: ind0 • (fun _ => (p1).toReal) ≤ᵐ[μ] ind0 • (condexp (G (t+1)) μ ind1) := by
    filter_upwards [bound1] with ω h
    apply mul_le_mul_of_nonneg_left
    exact h
    apply ind0_nonneg

  have bound2 : condexp (G t) μ (ind0 • (fun _ => (p1).toReal))  ≤ᵐ[μ] condexp (G t) μ (ind0 • (condexp (G (t+1)) μ ind1)) := by
    apply condexp_mono int_smul0 int_condexp0 bound1b


  have takeout2 : condexp (G t) μ (ind0 • (fun _ => (p1).toReal)) =ᵐ[μ] (fun (_ : Ω) => (p1).toReal) • (condexp (G t) μ ind0 ) := by
    have s: ind0 • (fun _ => (p1).toReal) =  (fun (_ : Ω) => (p1).toReal) • ind0 := by
      ext ω
      simp
      apply mul_comm
    rw[s]
    apply condexp_smul

  have bound3 : (fun (_ : Ω) => (p1).toReal) • (fun (_ : Ω) => (p0).toReal) ≤ᵐ[μ] (fun (_ : Ω) => (p1).toReal) • (condexp (G t) μ ind0 ) := by
    filter_upwards [prob_events0] with ω h
    simp
    apply mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

  have rhs_eq : condexp (G t) μ ((event0 ∩ event1 ).indicator (1:Ω→ℝ)) =ᵐ[μ] condexp (G t) μ (ind0 • (condexp (G (t+1)) μ ind1)) := by
    rw [mult_ind]
    simp_all
    filter_upwards [tower1, condexp_congr_ae takeout] with ω h1 h2

    rw [h1,h2]


  have lhs_eq : (fun _ => ((p0) * (p1)).toReal) = (fun (_ : Ω) => (p1).toReal) • (fun (_ : Ω) => (p0).toReal) := by
    ext
    simp [ENNReal.toReal_mul, mul_comm]

  rw [lhs_eq]
  filter_upwards [bound3, takeout2, bound2, rhs_eq] with ω h3 h_to2 h2 h_rhs
  rw [h_rhs]
  rw [h_to2] at h2
  exact le_trans h3 h2



/-
lemma ind_prob_chained
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, G t ≤ G (succ t))
  (event0 event1 : Set Ω)
  (t : ℕ)
  (ms0 : MeasurableSet event0)
  (ms1 : MeasurableSet event1)
  (ms_events1 : AEStronglyMeasurable' (G (t+1)) ((event0).indicator (1:Ω→ℝ))  μ)
  (p0 p1 : ENNReal)
  (prob_events0 : (fun _ => (p0).toReal) ≤ᵐ[μ] condexp (G t) μ ((event0).indicator (1:Ω→ℝ)))
  (prob_events1 : (fun _ => (p1).toReal) ≤ᵐ[μ] condexp (G (t+1)) μ ((event1).indicator (1:Ω→ℝ)))
  :
  (fun _ => ((p0)*(p1)).toReal) ≤ᵐ[μ] condexp (G t) μ ((event0 ∩ event1).indicator (1:Ω→ℝ))

-/

lemma my_ea_ineq (f g : Ω → ℝ) (h1 :  g =ᶠ[ae μ] f) (h2 : h ≤ᶠ[ae μ] g) : h ≤ᶠ[ae μ] f := by
  calc
    h ≤ᶠ[ae μ] g := by exact h2
    _ =ᶠ[ae μ] f := by exact h1

lemma my_ea_ineq2 (f g : Ω → ℝ) (h1 :  g ≤ᶠ[ae μ] f) (h2 : h ≤ᶠ[ae μ] g) : h ≤ᶠ[ae μ] f := by
  calc
    h ≤ᶠ[ae μ] g := by exact h2
    _ ≤ᶠ[ae μ] f := by exact h1

lemma my_ea_ineq3 (f g h k : Ω → ℝ) (h1 :  f ≤ᶠ[ae μ] g * h) (h2 : h ≤ᶠ[ae μ] k) (hg : (0 : Ω → ℝ) ≤ᶠ[ae μ] g) : f ≤ᶠ[ae μ] g * k := by
  calc
    f ≤ᶠ[ae μ] g * h:= by exact h1
    _ ≤ᶠ[ae μ] g * k := by
      filter_upwards [h2, hg] with ω h2' hg'
      exact mul_le_mul_of_nonneg_left h2' hg'


lemma my_ea_comm_right (f g h : Ω → ℝ) (h1 :  f ≤ᶠ[ae μ] g * h)  : f ≤ᶠ[ae μ] h * g := by
  calc
    f ≤ᶠ[ae μ] g * h := by exact h1
    _ =ᶠ[ae μ] h * g := by
      refine my_ae_eq_of_eq ?h
      intro ω
      simp_all
      exact CommMonoid.mul_comm (g ω) (h ω)

lemma ind_prob_chained_induct
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, G t ≤ G (succ t))
  (events : ℕ → Set Ω)
  (t : ℕ)
  (ms2 : ∀ t, MeasurableSet[G (t+1)] (events t))
  (p : ℕ → ENNReal)
  (prob_events : ∀ t'∈ Set.Icc 0 t, (fun _ => (p t').toReal) ≤ᵐ[μ] condexp (G t') μ ((events t').indicator (1:Ω→ℝ)))
  :
  (fun _ => ((∏ i ∈ Set.Icc 0 t, (p i)).toReal)) ≤ᵐ[μ] condexp (G 0) μ ((⋂ i∈ Set.Icc 0 t, (events i)).indicator (1:Ω→ℝ)) := by
  induction t with
  | zero =>
    simp
    apply prob_events 0 (by simp)
  | succ t ih =>
    have rw1 : ⋂ i ∈ Set.Icc 0 (t + 1), events i = (⋂ i ∈ Set.Icc 0 t, events i) ∩ events (t+1) := by
      exact my_Icc_inter (fun k => events k) t
    have rw2 : ∏ i ∈ (Set.Icc 0 (t + 1)).toFinset, p i = (∏ i ∈ (Set.Icc 0 t).toFinset, p i)*(p (t+1)) := by
      simp_all
      refine prod_Icc_succ_top ?hab fun k => p k
      exact Nat.le_add_left 0 (t + 1)
    rw[rw1,rw2]
    simp only [ENNReal.toReal_mul]

    let A := (⋂ i ∈ Set.Icc 0 t, events i)
    let B := events (t+1)
    let indA := A.indicator (1:Ω→ℝ)
    let indB := B.indicator (1:Ω→ℝ)
    let pA := (∏ i ∈ Set.Icc 0 t, (p i)).toReal
    let pB := (p (t+1)).toReal

    have msA : MeasurableSet[G (t+1)] A := by
      dsimp[A]
      apply MeasurableSet.biInter
      exact Set.to_countable (Set.Icc 0 t)
      intro b bh
      have b_le_t : b ≤ t := by apply bh.right
      have ms': MeasurableSet[G (b+1)] (events b) := by apply ms2 b
      apply G.mono (Nat.succ_le_succ b_le_t)
      exact ms'

    -- Measurability of A at G (t+1)
    have h_indA_meas : AEStronglyMeasurable' (G (t+1)) indA μ := by
      refine StronglyMeasurable.aeStronglyMeasurable' ?hf
      refine StronglyMeasurable.indicator ?hf.hf ?hf.hs
      exact stronglyMeasurable_one
      exact msA

      --have eq_prod : indA = fun ω => ∏ i ∈ (Set.Icc 0 t).toFinset, (events i).indicator (1:Ω→ℝ) ω := by
       -- dsimp [indA, A]
       -- ext ω
       -- simp [Set.indicator]
       -- rw [Set.mem_biInter]
       -- by_cases h : ∀ i ∈ Set.Icc 0 t, ω ∈ events i
       -- · rw [if_pos h, Finset.prod_eq_one]
       --   intro i hi; rw [Set.mem_toFinset] at hi; rw [if_pos (h i hi)]
       -- · rw [if_neg h, Finset.prod_eq_zero_iff]
       --   push_neg at h; rcases h with ⟨i, hi, hnot⟩
       --   use i; constructor; rw [Set.mem_toFinset]; exact hi; rw [if_neg hnot]
      --rw [eq_prod]
      --refine @AEStronglyMeasurable.finset_prod Ω ℝ _ _ (G (t+1)) _ _ _ _ ?_
      --intro i hi; rw [Set.mem_toFinset] at hi
      --refine @AEStronglyMeasurable.mono Ω ℝ _ _ (G (i+1)) (G (t+1)) _ μ (ms_events i) (G.mono (by simp at hi; linarith))

    have int_indA : Integrable indA μ := by
      apply Integrable.indicator (integrable_const 1)
      refine Set.Finite.measurableSet_biInter ?hs fun b a => G.le (b+1) _ (ms2 b)
      exact Set.finite_Icc 0 t

    have int_indB : Integrable indB μ := by
      apply Integrable.indicator (integrable_const 1)
      exact G.le (t+2) _ (ms2 (t+1))

    have int_prod : Integrable (indA * indB) μ := by
      apply Integrable.bdd_mul int_indB
      · refine aestronglyMeasurable_iff_aemeasurable.mpr ?hm.a
        exact Integrable.aemeasurable int_indA
      · use 1; intro ω; simp [indA, Set.indicator]; split_ifs <;> norm_num

    have step1 : condexp (G 0) μ (indA * indB) =ᵐ[μ] condexp (G 0) μ (condexp (G (t+1)) μ (indA * indB)) := by
      refine (condexp_condexp_of_le ?hle (Filtration.le G (t+1))).symm
      apply G.mono; exact Nat.zero_le (t + 1)

    have step2 : condexp (G (t+1)) μ (indA * indB) =ᵐ[μ] indA * condexp (G (t+1)) μ indB := by
      exact condexp_stronglyMeasurable_mul₀ h_indA_meas int_prod int_indB

    have step3 : indA * condexp (G (t+1)) μ indB ≥ᵐ[μ] indA * (fun _ => pB) := by
      filter_upwards [prob_events (t+1) (by simp)] with ω h
      apply mul_le_mul_of_nonneg_left h
      simp [indA, Set.indicator]; split_ifs <;> norm_num

    have step4 : condexp (G 0) μ (condexp (G (t+1)) μ (indA * indB)) ≥ᵐ[μ] condexp (G 0) μ (indA * (fun _ => pB)) := by
      apply condexp_mono
      exact Integrable.mul_const' int_indA pB
      exact integrable_condexp
      exact EventuallyLE.trans_eq step3 (id (EventuallyEq.symm step2))

    have step5 : condexp (G 0) μ (indA * (fun _ => pB)) =ᵐ[μ] (fun _ => pB) * condexp (G 0) μ indA := by
      rw [mul_comm]
      apply my_takeout
      simp
      refine StronglyMeasurable.aeStronglyMeasurable' ?fmeas.hf
      exact stronglyMeasurable_const
      simp_all
      refine Integrable.const_mul ?int.h pB
      apply int_indA
      exact int_indA

    have step6 : condexp (G 0) μ (indA * indB) ≥ᵐ[μ] (fun _ => pB) * condexp (G 0) μ (indA ) := by
      exact EventuallyLE.congr step4 step5 (id (EventuallyEq.symm step1))


    have rw3: ((⋂ i ∈ Set.Icc 0 t, events i) ∩ events (t + 1)).indicator 1 = indA * indB := by
      exact Set.inter_indicator_one

    --have rw4 : fun x => (p (t + 1)).toReal = := by sorry

    rw[rw3]
    apply my_ea_ineq2 (μ[indA * indB|G 0]) ((fun x => pB) * μ[indA|G 0])

    apply step6
    --
    apply my_ea_ineq3 ((fun x => (∏ i ∈ (Set.Icc 0 t).toFinset, p i).toReal * (p (t + 1)).toReal)) ((fun x => pB)) ((fun x => (∏ i ∈ (Set.Icc 0 t).toFinset, p i).toReal)) (μ[indA|G 0])
    · apply my_ea_comm_right
      dsimp [pB]
      apply EventuallyLE.refl
    · apply ih
      intro t' ht'
      apply prob_events
      rw [Set.mem_Icc] at ht' ⊢
      exact ⟨ht'.1, Nat.le_trans ht'.2 (Nat.le_succ t)⟩
    · apply ae_of_all
      intro ω
      dsimp [pB]
      exact ENNReal.toReal_nonneg













/-

lemma algorithm0_opt_prob
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)

  :
  let A := algorithm0 n
  let x t ω := ((potential0 n).g z) (run_black_box_algorithm ((onemax_class n).F z) rand A t ω)
  (∀ t : ℕ, (fun _ => (punif_n n).toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | x (t + 1) ω = 0}.indicator 1))
  := by
  intro A x

  have punif_pos : @OfNat.ofNat ℝ 0 (@Zero.toOfNat0 ℝ Real.instZero) < (punif_n n).toReal := by
    dsimp[punif_n]
    simp_all
    refine pow_pos ?H ↑n
    refine toReal_pos ?H.ha₀ ?H.ha_top
    simp_all
    refine inv_ne_top.mpr ?H.ha_top.a
    exact Ne.symm (NeZero.ne' 2)

  intro t
  let rand_bits t ω := rand_bits_of_rand2 n 2⁻¹ (rand t ω)
  have unif_bits : mut_prob_generic μ G n rand_bits 2⁻¹ := by
    apply rand_bits_of_rand_is_mut_prob_generic μ G n 2⁻¹ ?p_le_one rand rand_h
    exact my_half_le_one

  let opt := bitstringCompl z.val
  let e := { ω : Ω | x (t+1) ω = 0 }
  let e' := { ω : Ω | rand_bits (t+1) ω = opt }

  have is_subset : e' ⊆ e := by
    dsimp[e,e']
    intro ω hω
    dsimp[rand_bits] at hω
    dsimp[x,run_black_box_algorithm,potential0]
    --simp[hω]
    dsimp[potential0_fun]
    dsimp[opt] at hω
    --simp
    apply if_pos
    dsimp[algorithm0_step]
    simp[hω]
    exact rfl


  calc

    (fun _ => (punif_n n).toReal)

    _ =ᵐ[μ] (fun _ => ∏ _ : Fin n, 2⁻¹) := by
      dsimp[punif_n]
      apply my_ae_eq_of_eq
      intro _
      simp[rewrite_exponents]

    _ =ᵐ[μ] (fun _ => ∏ i : Fin n, if getBit opt i then (2⁻¹ : ENNReal).toReal else 1 - (2⁻¹ : ENNReal).toReal) := by
      refine my_ae_eq_of_eq ?h3
      intro _
      refine Eq.symm (prod_congr rfl ?h3.a)
      intro i _
      simp_all
      split_ifs
      exact rw_inv_two
      rw[rw_inv_two]
      norm_num

    _ =ᵐ[μ] condexp (G t) μ ({ω | rand_bits (t + 1) ω = opt}.indicator 1) := by
      apply unif_bits.2

    _ ≤ᵐ[μ] condexp (G t) μ ({ω | x (t + 1) ω = 0}.indicator 1) := by

      apply  my_condexp_ineq

      apply Integrable.indicator
      apply integrable_const
      apply measurable_set_rand_bits n ((2⁻¹ : ENNReal)) my_half_le_one z opt hm rand rand_h

      apply Integrable.indicator
      apply integrable_const
      apply measurable_set_potential_0 fm hm filt prob_meas (onemax_class n) (algorithm0 n) (potential0 n) z rand rand_h

      apply my_ind_subset_ineq
      exact is_subset

-/

/- We are now getting into the drift analysis of the process. We show that there exists some epsilon such
   that as long as we have not reached the optimum, then we have positive drift epsilon.

-/
/-
def ε0 (n : ℕ+) := ENNReal.toReal (punif_n n)

lemma eps0_lt_one (n : ℕ+) : ε0 n < 1 := by
  dsimp [ε0]
  exact punif_n_lt_one' n

lemma eps_pos (n : ℕ+) : 0 < ε0 n := by
  dsimp[ε0]
  refine toReal_pos_iff.mpr ?_
  constructor
  exact punif_n_pos n
  refine Ne.lt_top' ?right.h
  exact Ne.symm (punif_n_ne_top n)
-/
lemma meas_set_process_singleton [MeasurableSpace X]  [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (A : BlackBoxAlgorithm X)
  (z : prob.Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (u : X)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let x t ω := A.query (y t ω)
  ∀ t, MeasurableSet {ω : Ω| x (t + 1) ω = u} := by
    intro f y x t
    have alg_adapted : Adapted G y := by
      dsimp[y]
      apply adap_bbalg fm prob_meas hm filt rand h_rand f (prob.measurable z) A
    have : Measurable (x (t + 1)) := by
      apply Measurable.comp A.ms_query
      exact (alg_adapted (t + 1)).measurable.mono (hm (t + 1)) le_rfl
    exact this (measurableSet_singleton u)

lemma drift_meas0 [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  MeasurableSet[(G t)] {ω | hitting (fun t ω => (potential.g z) (y t ω)) non_positive 0 N ω ≥ t + 1} := by
  intro f y --g T not_found_opt
  refine IsStoppingTime.measurableSet_gt ?_ t
  apply my_runtime_is_stopping_time
  simp_all
  intro t
  refine meas_to_strongly_meas ((fun t ω => potential.g z (y t ω)) t) ?adap.fm
  apply (potential_adapted fm hm filt prob_meas prob z A potential rand h_rand t).measurable

lemma drift_int_a [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (ε : Real)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1 }
  Integrable ((not_found_opt t) (fun _ => -ε)) μ := by
  intro f y g T not_found_opt
  dsimp[not_found_opt,T,g]
  apply Integrable.indicator
  apply integrable_const
  apply hm t
  apply drift_meas0 fm hm filt prob_meas prob z A potential rand h_rand t

lemma drift_int_b  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1 }
  Integrable ((not_found_opt t) ({ω | g (t+1) ω = 0}.indicator (1 : Ω → ℝ))) μ := by
  intro f y g T not_found_opt
  dsimp[not_found_opt,T,g]
  apply Integrable.indicator
  refine Integrable.indicator ?h.h ?hh
  apply integrable_const
  apply measurable_set_potential_0 fm hm filt prob_meas prob A potential z rand h_rand t
  apply hm t
  apply drift_meas0 fm hm filt prob_meas prob z A potential rand h_rand t


lemma if_else_pos (p : Prop) [Decidable p] (h : (0 : ℝ) < if p then 0 else 1) : ¬ p := by
  intro hp
  simp [hp] at h

/- We are proving the new combinatorial-style drift conditions. -/
set_option autoImplicit false

def ε0 (n : ℕ+) : ℝ := 1
lemma ε0_le_one ( n : ℕ+) : ε0 n ≤ 1 := Preorder.le_refl (ε0 n)
lemma ε0_pos (n : ℕ+) : 0 < ε0 n := by apply zero_lt_one

def algorithm0_pos_drift_set
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (_ : (algorithm0 n).State)
  : Set (ℕ → Set.Icc (0:ℝ) 1)
  :=
  { rand | rand_bits_of_rand2_vec n (fun _ => (1/2)) rand = bitstringCompl z.val }

lemma algorithm0_pos_drift_set_h
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (state : (algorithm0 n).State)
  (h_reachable : ReachableWith ((onemax_class n).F z) (algorithm0 n) state)
  (h_not_opt : 0 < (potential0 n).g z state)
  :
  let A := algorithm0 n
  let fitness := (onemax_class n).F z
  let g s : ℝ := (potential0 n).g z s

  ∀ rand ∈ algorithm0_pos_drift_set n z state,
  g (A.step (rand, state, fitness (A.query state))) ≤ g state - ε0 n := by
  intro A fitness g rand rand_h

  have h_pot : g state = 1 := by
    dsimp[g,potential0,potential0_fun]
    dsimp[potential0,potential0_fun] at h_not_opt
    apply if_neg
    apply if_else_pos _
    exact h_not_opt

  have h_next (f : ℝ) : algorithm0_query n (algorithm0_step n (rand, state, f)) = bitstringCompl z.val := by
    dsimp[algorithm0_query,algorithm0_step]
    dsimp[algorithm0_pos_drift_set] at rand_h
    simp at rand_h
    rw[rand_h.symm]
    simp

  have zero_pot : g (A.step (rand, state, fitness (A.query state))) = 0 := by
    dsimp[potential0,potential0_fun,g]
    rw[h_next]
    exact if_pos rfl

  rw[zero_pot]
  rw[h_pot]
  simp
  exact ε0_le_one n

def p0 (n : ℕ+) := (punif_n n).toReal

lemma p0_pos (n : ℕ+) : 0 < p0 n := by
  dsimp[p0,punif_n]
  refine toReal_pos ?ha₀ ?ha_top
  refine ENNReal.pow_ne_zero ?ha₀.a ↑n
  refine ENNReal.inv_ne_zero.mpr ?ha₀.a.a
  exact two_ne_top
  refine pow_ne_top ?ha_top.h
  apply ENNReal.inv_ne_top.mpr
  exact Ne.symm (NeZero.ne' 2)

lemma p0_lt_one (n : ℕ+) : p0 n < 1 := by
  dsimp[p0]
  exact punif_n_lt_one' n

lemma algorithm0_pos_drift
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif3 μ rand) :
  ∀ t, ∀ state, ReachableWith ((onemax_class n).F z) (algorithm0 n) state → 0 < (potential0 n).g z state → p0 n ≤ (μ {ω | rand (t+1) ω ∈ algorithm0_pos_drift_set n z state }).toReal := by
    intro t state _ _
    have r1 : { ω | rand (t+1) ω ∈ algorithm0_pos_drift_set n z state } =
              { ω | rand_bits_of_rand2 n (1/2) (rand (t+1) ω) = (bitstringCompl z.val) } := by exact rfl
    rw [r1, prob_rand_bits_half_of_unif3 n rand h_rand (t+1) (bitstringCompl z.val)]
    exact le_of_eq rfl

def algorithm0_low_neg_drift_set
  (n : ℕ+)
  (_ : (onemax_class n).Instances)
  (_ : (algorithm0 n).State)
  : Set (ℕ → Set.Icc (0:ℝ) 1)
  := ∅

lemma algorithm0_low_neg_drift_set_h
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (state : (algorithm0 n).State)
  (h_reachable : ReachableWith ((onemax_class n).F z) (algorithm0 n) state)
  (h_not_opt : 0 < (potential0 n).g z state) :
  let A := algorithm0 n
  let fitness := (onemax_class n).F z
  let g s : ℝ := (potential0 n).g z s
  ∀ rand, (g state < g (A.step (rand, state, fitness (A.query state)))) →
  rand ∈ algorithm0_low_neg_drift_set n z state := by
    intro A fitness g rand
    have at_dist_one : g state = 1 := by
      dsimp[g,potential0,potential0_fun]
      dsimp[potential0,potential0_fun] at h_not_opt
      apply if_else_pos at h_not_opt
      rw[if_neg h_not_opt]
    have max_pot : g (A.step (rand, state, fitness (A.query state))) ≤ 1 := by
      apply (potential0 n).ub
    apply Not.elim
    refine not_lt_of_ge ?H1.h
    exact le_of_le_of_eq max_pot (id (Eq.symm at_dist_one))

lemma algorithm0_low_neg_drift
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif3 μ rand)
  :
  ∀ t, ∀ state, ReachableWith ((onemax_class n).F z) (algorithm0 n) state → 0 < (potential0 n).g z state →
  (μ {ω | rand (t+1) ω ∈ algorithm0_low_neg_drift_set n z state}).toReal ≤ (p0 n) / 2 := by
    intro t state _ _
    have h : { ω | rand (t + 1) ω ∈ algorithm0_low_neg_drift_set n z state } = ∅ := by exact rfl
    dsimp[p0]
    rw[h]
    simp
    refine div_nonneg toReal_nonneg zero_le_two

def algorithm0_jump_set
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (state : (algorithm0 n).State) :=
  { rand | rand_bits_of_rand2_vec n (fun _ => (1/2)) rand = bitstringCompl z.val }

lemma algorithm0_jump_set_h
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (state : (algorithm0 n).State)
  (h_reachable : ReachableWith ((onemax_class n).F z) (algorithm0 n) state) :
  ∀ u ∈ algorithm0_jump_set n z state,
    (potential0 n).g z ((algorithm0 n).step (u, state, (onemax_class n).F z ((algorithm0 n).query state))) = 0 := by
  intro rand rand_pos
  dsimp[algorithm0_jump_set] at rand_pos
  dsimp[potential0,potential0_fun,algorithm0_query]
  dsimp[algorithm0_step]
  rw[if_pos rand_pos]

lemma ms0_jump_set
  (n : ℕ+)
  (z : (onemax_class n).Instances):
  MeasurableSet { state_rand : (algorithm0 n).State × (ℕ → Set.Icc (0:ℝ) 1) | state_rand.2 ∈ algorithm0_jump_set n z state_rand.1} := by
  exact ((measurable_rand_bits_of_rand2 n (1/2)).comp measurable_snd)
    (measurableSet_singleton (bitstringCompl z.val))

def pj0 (n : ℕ+) := p0 n

lemma pj0_pos (n : ℕ+) : 0 < pj0 n := by
  dsimp[pj0,punif_n]
  refine toReal_pos ?ha₀ ?ha_top
  refine ENNReal.pow_ne_zero ?ha₀.a ↑n
  refine ENNReal.inv_ne_zero.mpr ?ha₀.a.a
  exact two_ne_top
  refine pow_ne_top ?ha_top.h
  apply ENNReal.inv_ne_top.mpr
  exact Ne.symm (NeZero.ne' 2)

lemma pj0_lt_one (n : ℕ+) : pj0 n < 1 := by
  dsimp[pj0]
  exact punif_n_lt_one' n

lemma algorithm0_jump
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif3 μ rand)
  : ∀ t, ∀ s, ReachableWith ((onemax_class n).F z) (algorithm0 n) s → pj0 n ≤ (μ {ω | rand (t+1) ω ∈ algorithm0_jump_set n z s}).toReal := by
  intro t state _
  --dsimp[pj0,algorithm0_jump_set]
  have r1 : { ω | rand (t+1) ω ∈ algorithm0_jump_set n z state } =
            { ω | rand_bits_of_rand2_vec n (fun _ => (1/2)) (rand (t+1) ω) = (bitstringCompl z.val) } := by exact rfl
  --rw[prob_rand_bits_of_vec_half_of_unif3 n rand h_rand ()]
  rw[r1]
  rw[prob_rand_bits_of_vec_half_of_unif3]
  exact le_of_eq rfl
  exact h_rand


def algorithm0_high_neg_drift_set
  (n : ℕ+)
  (_ : (onemax_class n).Instances)
  (_ : (algorithm0 n).State)
  : Set (ℕ → Set.Icc (0:ℝ) 1)
  := ∅

lemma algorithm0_high_neg_drift_set_h
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (state : (algorithm0 n).State)
  (h_reachable : ReachableWith ((onemax_class n).F z) (algorithm0 n) state)
  (h_not_opt : 0 < (potential0 n).g z state) :
  let A := algorithm0 n
  let fitness := (onemax_class n).F z
  let g s : ℝ := (potential0 n).g z s
  ∀ rand,
  (g state + ε0 n < g (A.step (rand, state, fitness (A.query state)))) →
  rand ∈ algorithm0_high_neg_drift_set n z state := by
    intro A fitness g rand
    have at_dist_one : g state = 1 := by
      dsimp[g,potential0,potential0_fun]
      dsimp[potential0,potential0_fun] at h_not_opt
      apply if_else_pos at h_not_opt
      rw[if_neg h_not_opt]
    have max_pot : g (A.step (rand, state, fitness (A.query state))) ≤ 1 := by
      apply (potential0 n).ub
    apply Not.elim
    refine not_lt_of_ge ?H1.h
    rw[at_dist_one]
    dsimp[ε0]
    linarith


lemma algorithm0_high_neg_drift
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif3 μ rand)
  :
  ∀ t, ∀ state, ReachableWith ((onemax_class n).F z) (algorithm0 n) state → 0 < (potential0 n).g z state →
  (μ {ω | rand (t+1) ω ∈ algorithm0_high_neg_drift_set n z state}).toReal
     ≤ (ε0 n) *  ((p0 n) / 4) := by
    intro t state _ _
    have h : { ω | rand (t + 1) ω ∈ algorithm0_high_neg_drift_set n z state } = ∅ := by exact rfl
    --dsimp[p0]
    rw[h]
    simp
    apply Left.mul_nonneg
    apply le_of_lt (ε0_pos n)
    refine div_nonneg (le_of_lt (p0_pos n)) zero_le_four

lemma ms0_pos_drift_set (n : ℕ+)
  (z : (onemax_class n).Instances):
  MeasurableSet { state_rand : (algorithm0 n).State × (ℕ → Set.Icc (0:ℝ) 1) | state_rand.2 ∈ algorithm0_pos_drift_set n z state_rand.1} := by
  --dsimp[algorithm0_pos_drift_set]
  exact ((measurable_rand_bits_of_rand2 n (1/2)).comp measurable_snd)
    (measurableSet_singleton (bitstringCompl z.val))

lemma ms0_low_neg_drift_set (n : ℕ+)
  (z : (onemax_class n).Instances):
  MeasurableSet { state_rand : (algorithm0 n).State × (ℕ → Set.Icc (0:ℝ) 1) | state_rand.2 ∈ algorithm0_low_neg_drift_set n z state_rand.1} := by
  simp [algorithm0_low_neg_drift_set]

lemma ms0_high_neg_drift_set (n : ℕ+)
  (z : (onemax_class n).Instances):
  MeasurableSet { state_rand : (algorithm0 n).State × (ℕ → Set.Icc (0:ℝ) 1) | state_rand.2 ∈ algorithm0_high_neg_drift_set n z state_rand.1} := by
  simp [algorithm0_high_neg_drift_set]

theorem algorithm0_runtime
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif3 μ rand)
  (z : (onemax_class n).Instances)
  :

  ∫ ω, ((runtime_bbalg_fun ((onemax_class n).F z) rand (algorithm0 n) ω : ENNReal).toReal) ∂μ ≤ 4 / ((ε0 n)*(p0 n)) := by

    apply runtime_bbalg_of_combinatorial_natural
      fm
      prob_meas
      rand
      h_rand.1
      h_rand.2.1
      (onemax_class n)
      z
      (algorithm0 n)
      (potential0 n)
      (ε0 n) (p0 n)
      (ε0_pos n) (p0_pos n)
      (algorithm0_pos_drift_set n z)
      (algorithm0_low_neg_drift_set n z)
      (algorithm0_high_neg_drift_set n z)
      (algorithm0_jump_set n z)
      (ms0_pos_drift_set n z)
      (ms0_low_neg_drift_set n z)
      (ms0_high_neg_drift_set n z)
      (ms0_jump_set n z)

    apply algorithm0_pos_drift_set_h
    apply algorithm0_low_neg_drift_set_h
    apply algorithm0_high_neg_drift_set_h
    apply algorithm0_jump_set_h

    apply (pj0_pos n)
    apply (pj0_lt_one n)

    apply algorithm0_pos_drift
    apply h_rand

    apply algorithm0_low_neg_drift
    apply h_rand

    apply algorithm0_high_neg_drift
    apply h_rand

    apply algorithm0_jump n z
    apply h_rand

-- def check_algorithm1 (n : ℕ+) : BlackBoxAlgorithm Ω (Bitstring n) := algorithm1 n
/-

def potential1 (n : ℕ+) : Potential (Ω := Ω) (onemax_class n) (algorithm1 n) where

  g z state := sorry

  measurable z := by sorry

  nonneg z state := by sorry

  ub z state := by sorry

  opt z state := by sorry

  nonopt z state := by sorry

-/
/-

We will now prove that for the onemax problem, there exists an algorithm with lower runtime bound than algorithm0.
This is done in the following theorem and proof. The proof invokes the theorem runtime_generic_bbalg which is defined
elsewhere. That theorem invokes the additive drift theorem.

To complete the proof, you first need to define

algorithm1 (n:ℕ+) : BlackBoxAlgorithm Ω (Bitstring n)
potential1 (n : ℕ+) : Potential (Ω := Ω) (onemax_class n) (algorithm1 n)
ε1 (n : ℕ+) : ℝ

you also need to prove the the following sub-goals within the proof.

eps_pos
larger_drift
pos_jump_to_opt
x_drift
adapt

The proof also mentions hitting_time and non_positive.

Hitting time: given a stochastic process `u` and a set `s`, `hitting u s n m` is the first time
`u` is in `s` after time `n` and before time `m` (if `u` does not hit `s` after time `n` and
before `m` then the hitting time is simply `m`). It is formally defined as follows

noncomputable def hitting [Preorder ι] [InfSet ι] (u : ι → Ω → β) (s : Set β) (n m : ι) : Ω → ι :=
  fun x => if ∃ j ∈ Set.Icc n m, u j x ∈ s then sInf (Set.Icc n m ∩ {i : ι | u i x ∈ s}) else m

furthermore, we use the definition

def non_positive := {x : ℝ | x ≤ 0}

-/

/-
theorem algorithm1_has_lower_runtime_bound_than_algorithm0
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)

  :

  (ε0 n) < (ε1 n) ∧
  runtime_bbalg_fun_class (μ := μ) (onemax_class n) rand (algorithm1 n) ≤  1 / (ε1 n)

  := by

  let P := onemax_class n

  have eps_pos : 0 < ε1 n := by sorry

  have larger_drift : ε0 n < ε1 n := by sorry

  have pos_jump_to_opt z :
    ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    ∀ (t : ℕ),
        (fun x => p.toReal)
        ≤ᶠ[ae μ]
        condexp (G t) μ ({ω | (potential1 n).g z (run_black_box_algorithm (P.F z) rand (algorithm1 n) (t + 1) ω) = 0}.indicator 1) := by sorry

  have drift z : ∀ (N : ℕ),
    let x t ω := run_black_box_algorithm ((onemax_class n).F z) rand (algorithm1 n) t ω
    let g t ω := ((potential1 n).g z) (x t ω)
    ∀ (t : ℕ), (0 : Ω → ℝ) ≤ᶠ[ae μ] condexp (G t) μ ((fun t => {ω | hitting g non_positive 0 N ω ≥ t + 1}.indicator) t (g t - g (t + 1) - fun _ => ε1 n)) := by sorry

  constructor
  exact larger_drift

  unfold runtime_bbalg_fun_class
  apply Real.sSup_le
  intro r hr
  rcases hr with ⟨z, rfl⟩
  apply runtime_generic_bbalg fm prob_meas hm filt rand h_rand (onemax_class n) z (algorithm1 n) (potential1 n) (ε1 n) eps_pos
  apply pos_jump_to_opt z
  apply drift z
  refine one_div_nonneg.mpr (le_of_lt eps_pos)

-/

/- The proof of the following meta-theorem will fail if the statement of the theorem
algorithm1_has_lower_runtime_bound has been manipulated to something else than what we intended it to be.
-/

/-
theorem check_statement1
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand1 : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand1 : rand_unif2 μ G rand1)

  :

  (ε0 n) < (ε1 n) ∧
  runtime_bbalg_fun_class (μ := μ) (onemax_class n) rand (algorithm1 n) ≤  1 / (ε1 n)


  := by exact algorithm1_has_lower_runtime_bound_than_algorithm0 fm prob_meas n hm filt rand1 h_rand1
-/
