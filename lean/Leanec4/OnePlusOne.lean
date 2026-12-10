-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/- Runtime analysis of (1+1) EA on Onemax. We show that the expected runtime of the algorithm is E[T] ≤ (1+o(1))enln(n).
-/

import Mathlib.Data.Vector.Basic
--import Mathlib.Data.BitVec.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Function -- Provides Set.indicator
--import Mathlib.Data.Real.ENNReal
import Mathlib.Data.ENNReal.Basic
--import Mathlib.Data.NNReal.Basic
--import Mathlib.Data.Real.NNReal
import Mathlib.Probability.Notation
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Order.Filter.Basic
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Field.Defs
import Mathlib.Data.Complex.ExponentialBounds
-- import Mathlib.Data.Nat.Cast.Order -- For Nat.cast_nonneg
--import Mathlib.Data.Nat.Cast.Order.Ring
--import Mathlib.Data.Nat.Order.Basic

import Leanec4.PmfUtil
import Leanec4.Mutation

import Mathlib.Tactic.Linarith


import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.EventuallyConst

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Order.Lattice
--import Mathlib.Analysis.NormedSpace.Basic
--import Mathlib.Analysis.NormedSpace.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.NormedSpace.Pointwise
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner
--import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.VitaliCaratheodory
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
--import Mathlib.MeasureTheory.Function.L1Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Notation
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Kernel
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.Group.Abs
--import Mathlib.Algebra.Group.Pi

import Mathlib.Tactic.Positivity

import Mathlib.Data.Real.Basic
--import Mathlib.Data.Real.ENNReal
import Mathlib.Data.Set.Basic
--import Mathlib.Data.Nat.Basic
--import Mathlib.Data.Nat.Interval

import Mathlib.Data.Finset.Basic

import Leanec4.DriftAnalysis

set_option maxHeartbeats 0

open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset

noncomputable section
open Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1}
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}

variable {μ : MeasureTheory.Measure Ω}
variable {fm : IsFiniteMeasure μ}

variable {𝒢 : MeasureTheory.Filtration ℕ m0}

variable {α F F' 𝕜 : Type*} {p : ℝ≥0∞} -- [IsROrC 𝕜]
  -- 𝕜 for ℝ or ℂ
  -- F for a Lp submodule
  [NormedAddCommGroup F]
  -- [NormedSpace 𝕜 F]
  -- F' for integrals on a Lp submodule
  [NormedAddCommGroup F']
  --[NormedSpace 𝕜 F']
  [NormedSpace ℝ F'] [CompleteSpace F']

-- For convenience, we introduce this notation
notation:50 f " ≥ᵐ[" l:50 "] " g:50 => g ≤ᵐ[l] f

lemma test_notation (f : Ω → ℝ) : μ[f|m] ≥ᵐ[μ] μ[f|m] := by exact Filter.EventuallyLE.rfl


lemma my_condexp_add_h0 (f g : Ω → ℝ) (a : ∀ ω, f ω = g ω) : μ[f|m] = μ[g|m] := by
  have a2: f = g := by exact funext a
  simp[a2]



/-
Definition of the (1+1) Evolutionary Algorithm.
-/

def oneplusone_ea
  (n : ℕ+)
  (f : Bitstring n → ℝ)
  (x0 : Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (t : ℕ) (ω : Ω) : Bitstring n
  :=
  match t with
  | 0 => x0
  | t+1 =>
    let x := oneplusone_ea n f x0 rand_bits rand_is_mut_prob t ω
    let x' := mutate x (rand_bits (t+1) ω)
    if f x ≤ f x' then x' else x


lemma test_measurable_comp (f : Ω → ℝ) (fm : Measurable f) (g : ℝ → ℝ) (gm : Measurable g) : Measurable (g ∘ f) := by
  exact Measurable.comp gm fm

lemma mutation_measurable0
  (x : Bitstring n)
  [Zero (Bitstring n)]
  : Measurable (fun (y : Bitstring n) => mutate x y) := by
    exact measurable_of_finite fun y => mutate x y

lemma measurable_xor (x : Bitstring n):
  Measurable (fun (y : Bitstring n) => xorBitstring x y) := by
    exact measurable_of_finite _ -- Lean infers the function `(fun y => xorBitstring x y)`

lemma mutation_measurable1
  (rand_bits : Ω → Bitstring n)
  (mr: Measurable rand_bits)
  [Zero (Bitstring n)]
  : ∀x, Measurable[m0] (fun ω => mutate x (rand_bits ω)) := by
    intro x
    apply Measurable.comp
    apply measurable_xor
    exact mr

--- A helper lemma for unions.

lemma trivial_memIunion (f : α → Set β) (b : Set α) : ω ∈ ⋃ p ∈ b, f p → ∃ p ∈ b, ω ∈ f p := by
  intro mem
  refine bex_def.mp ?_
  exact Set.mem_iUnion₂.mp mem

-- A function defined in terms of two measurable functions is also measurable.
lemma measurable_two_variable_fun
  (f : Bitstring n → Bitstring n → Bitstring n)
  (g h : Ω → Bitstring n)
  (gm : Measurable[m] g)
  (hm : Measurable[m] h)
  : Measurable[m] (fun ω => f (g ω) (h ω)) := by

    apply measurable_to_countable' ?h
    intro z
    let f_preimage := { p : (Bitstring n × Bitstring n) | f p.fst p.snd = z }

    have h0: ∀ p ∈ f_preimage, MeasurableSet[m] ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd }) := by
      intro p _
      refine MeasurableSet.inter ?h₁ ?h₂
      apply measurableSet_eq_fun_of_countable gm measurable_const
      apply measurableSet_eq_fun_of_countable hm measurable_const

    have h0b: MeasurableSet[m] (⋃ p ∈ f_preimage, ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd })) := by
      refine Set.Finite.measurableSet_biUnion ?hs h0
      exact Set.toFinite f_preimage

    have h0c1dir1: ∀ ω' ∈ (⋃ p ∈ f_preimage, ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd })), ω' ∈ {ω | f (g ω) (h ω) = z} := by
      intro ω' mem1
      have e1: ∃ p ∈ f_preimage, ω' ∈ ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd }) := by
        apply trivial_memIunion
        exact mem1
      exact Exists.elim e1
        (fun p ph =>
          have ca1b: ω' ∈ { ω | g ω = p.fst } := by exact Set.mem_of_mem_inter_left ph.right
          have ca2b: ω' ∈ { ω | h ω = p.snd } := by exact Set.mem_of_mem_inter_right ph.right
          calc
            f (g ω') (h ω') = f p.fst p.snd := by rw[ca1b,ca2b]
                          _ = z := by apply ph.left)

    have h0c1dir2: ∀ ω' ∈ {ω | f (g ω) (h ω) = z}, ω' ∈  (⋃ p ∈ f_preimage, ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd })) := by
      intro ω' mem2
      have e2: ((g ω'),(h ω')) ∈ f_preimage := by exact mem2
      have e3: ω' ∈ ({ ω | g ω = g ω' } ∩ { ω | h ω = h ω' }) := by simp
      exact Set.mem_biUnion e2 e3

    have h0c: (⋃ p ∈ f_preimage, ({ ω | g ω = p.fst } ∩ { ω | h ω = p.snd })) = {ω | f (g ω) (h ω) = z} := by

      exact Set.Subset.antisymm h0c1dir1 h0c1dir2
    exact MeasurableSet.congr h0b h0c

-- The muation operator is measurable.
lemma mutation_measurable
  (x : Ω → Bitstring n)
  (mutate : Bitstring n → Bitstring n → Bitstring n)
  (t : ℕ)
  (xm : Measurable[𝒢 (succ t)] x)
  (rand_bits : ℕ → Ω → Bitstring n)
  (ms0 : Measurable[𝒢 (succ t)] (rand_bits (t+1)))
  :
  Measurable[𝒢 (succ t)] (fun ω => mutate (x ω) (rand_bits (t+1) ω)) := by
    apply measurable_two_variable_fun mutate x (rand_bits (t+1)) xm ms0

lemma mutation_strongly_measurable
  (x : Ω → Bitstring n)
  [Zero (Bitstring n)]
  (t : ℕ)
  (xm : Measurable[𝒢 (succ t)] x)
  (rand_bits : ℕ → Ω → Bitstring n)
  (ms0 : Measurable[𝒢 (t+1)] (rand_bits (t+1))) :
  StronglyMeasurable[𝒢 (succ t)] (fun ω => mutate (x ω) (rand_bits (t+1) ω)) := by

    refine Iff.mpr stronglyMeasurable_iff_measurable_separable ?_
    have mm: Measurable[𝒢 (succ t)] fun ω => mutate (x ω) (rand_bits (t+1) ω) := by
      refine mutation_measurable x mutate t xm rand_bits ms0
    have sep: IsSeparable (Set.range fun ω => mutate (x ω) (rand_bits (t+1) ω)) := by
      exact IsSeparable.of_separableSpace (Set.range fun ω => mutate (x ω) (rand_bits (t + 1) ω))
    exact { left := mm, right := sep }


-- The current bitstring of (1+1) EA at time t is (𝒢 t)-measurable.
lemma oneplusone_measurable
  {n : ℕ+}
  (x0 : Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (fitness : Bitstring n → ℝ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (fm : Measurable fitness)
  (ms0 : ∀ t, Measurable[𝒢 t] (rand_bits t))
  (t : ℕ)
  : Measurable[𝒢 t] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t) :=

    have ms0b: ∀t, Measurable[𝒢 (succ t)] (rand_bits (t+1)) := by
      intro t
      refine Measurable.le ?_ (ms0 (t+1))
      simp

    have base_step: Measurable[𝒢 0] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob 0) := by
      apply measurable_const

    have induction_step: ∀t, Measurable[𝒢 t] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t) →
                             Measurable[𝒢 (succ t)] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob (succ t)) := by

      intro t ih
      let x ω := oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t ω
      let x' := (fun ω => mutate (x ω) (rand_bits (t+1) ω))
      have xm : Measurable[𝒢 (succ t)] x := by
        refine Measurable.le ?_ ih
        apply filt

      have ih2: Measurable[𝒢 (succ t)] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t) := by
        refine Measurable.le ?_ ih
        apply filt

      have x_prime_m : Measurable[𝒢 (succ t)] (fun ω => mutate (x ω) (rand_bits (t+1) ω)) := by
        apply mutation_measurable x mutate t xm rand_bits (ms0b t)

      have mgeqset : MeasurableSet[𝒢 (succ t)] { ω : Ω | fitness (x ω) ≤ fitness (x' ω)} := by
        have fxomega : Measurable[𝒢 (succ t)] (fun ω => fitness (x ω)) := by apply Measurable.comp fm xm
        have fxomega_prime : Measurable[𝒢 (succ t)] (fun ω => fitness (x' ω)) := by apply Measurable.comp fm x_prime_m
        apply @measurableSet_le _ _ _ _ _ (𝒢 (succ t)) _ _ _ _ _ fxomega fxomega_prime

      have ite_m: Measurable[𝒢 (succ t)] (fun ω => if fitness (x ω) ≤ fitness (x' ω) then (x' ω) else (x ω)) := by
        apply Measurable.ite mgeqset x_prime_m ih2

      exact ite_m

    Nat.recOn (motive := fun t => Measurable[𝒢 t] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t))
    t
    base_step
    induction_step

lemma oneplusoneStronglyMeasurable
  {n : ℕ+}
  (x0 : Bitstring n)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (fitness : Bitstring n → ℝ)
  (fm : Measurable fitness)
  (ms0 : ∀ t, Measurable[𝒢 t] (rand_bits t))
  (t : ℕ)
  : StronglyMeasurable[𝒢 t] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t) := by
    have opo_m: Measurable[𝒢 t] (oneplusone_ea n fitness x0 rand_bits rand_is_mut_prob t) := by
      apply oneplusone_measurable x0 rand_bits rand_is_mut_prob fitness filt fm ms0 t
    apply Measurable.stronglyMeasurable opo_m

lemma set_measurable
    (y : Bitstring n)
    (f : Ω → Bitstring n) (fm : StronglyMeasurable f) :
  MeasurableSet { ω : Ω | f ω = y } := by
    have hg: StronglyMeasurable[m0] (fun _ => y) := by exact stronglyMeasurable_const
    refine StronglyMeasurable.measurableSet_eq_fun fm hg

def const_one (_ : Ω) := (1 : ℝ)

-- The infamous fitness function in runtime analysis of evolutionary algorithms.

 def onemax : Bitstring n → ℝ :=
  (fun x => ∑ i : Fin n, bool_to_real (getBit x i))

-- Definition of optimality condition.

lemma onemax_opt_cond (x : Bitstring n) (all_one : ∀ i, ((getBit x i) = true)) : onemax x = (n :ℝ) := by
  calc
    onemax x = ∑ i : Fin n, bool_to_real (getBit x i) := by exact rfl
           _ = ∑ _ : Fin n, bool_to_real true := by simp[all_one]
           _ = ∑ _ : Fin n, (1 : ℝ) := by exact rfl
           _ = ∑ _ ∈ univ, (1 : ℝ) := by exact rfl
           _ = card univ • (1 : ℝ) := by apply sum_const
           _ = (n : ℝ) := by simp

-- Upper bound on the real value of a boolean.
lemma bool_to_real_ub : ∀ x, bool_to_real x ≤ (1 : ℝ) := by
  intro x
  dsimp only [bool_to_real]

  have case1 : x = true → ((bif x then 1 else 0) : ℝ) ≤ (1: ℝ) := by
    intro assmpt
    calc
      ((bif x then 1 else 0) : ℝ) = (1 : ℝ) := by simp[assmpt]
      _ ≤ (1 : ℝ) := by linarith

  have case2 : ¬ x = true → ((bif x then 1 else 0) : ℝ) ≤ (1: ℝ) := by
    intro assmpt
    calc
      ((bif x then 1 else 0) : ℝ) = (0 : ℝ) := by simp[assmpt]
      _ ≤ (1 : ℝ) := by linarith

  apply byCases case1 case2

-- Upper bound on the onemax-value of a bitstring.
lemma onemax_ub (x : Bitstring n) : onemax x ≤ n := by
  calc
    (onemax x) = ((∑ i : Fin n, bool_to_real (getBit x i))) := by dsimp only [onemax]
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply bool_to_real_ub (getBit x i)
    _ = n * (1 : ℝ) := by simp
    _ = (n : ℝ) := by simp

lemma trivial_quant (p : Fin n → Prop) (h : (¬ ∃ i, p i)): ∀ i, ¬ (p i) := by
  exact fun i => forall_not_of_not_exists h i

lemma onemax_non_opt_cond (x : Bitstring n) (not_opt : ¬ (onemax x = n)) : (∃ i : Fin n, ((getBit x i) = false)) := by
  have h1: (¬ (∃ (i : Fin n),  ((getBit x i) = false))) → False := by
    intro assmpt
    have h2: ∀ (i : Fin n), ¬ (((getBit x i) = false)) := by
       exact fun i => forall_not_of_not_exists assmpt i
    have h3: ∀ (i : Fin n), (((getBit x i) = true)) := by
       intro i
       simp[h2]
    have opt: onemax x = n := by apply onemax_opt_cond x h3
    exact not_opt opt

  apply byContradiction h1

lemma bool_to_real_upper_bound : ∀ b, bool_to_real b ≤ 1 := by
  intro b
  have d1: b = true → bool_to_real b ≤ 1 := by
    intro a1
    calc
      bool_to_real b = (cond b 1 0) := by exact rfl
                   _ = 1 := by simp[a1]
                   _ ≤ 1 := by simp
  have d2: ¬(b = true) → bool_to_real b ≤ 1 := by
    intro a2
    calc
      bool_to_real b = (cond b 1 0) := by exact rfl
                   _ = 0 := by simp[a2]
                   _ ≤ 1 := by simp
  apply byCases d1 d2

lemma onemax_non_opt_cond2 { n:ℕ+} (x : Bitstring n) (not_opt : ¬ (onemax x = n)) : onemax x ≤ (n:ℝ) - 1 :=
  Exists.elim (onemax_non_opt_cond x not_opt)
    (fun j h =>
      calc
        onemax x = (∑ i : Fin n, (bool_to_real (getBit x i))) := by exact rfl
               _ = (∑ i ∈ univ, (bool_to_real (getBit x i))) := by exact rfl
               _ = bool_to_real (getBit x j) + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp[add_sum_erase]
               _ = bool_to_real false + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp[h]
               _ = 0 + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by exact rfl
               _ = ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp
               _ ≤ ∑ i ∈ erase univ j, 1 := by
                      refine sum_le_sum ?_
                      intro i _
                      apply bool_to_real_upper_bound
               _ = card (erase univ j) • 1 := by simp[sum_const]
               _ = (n:ℝ) - 1 := by
                    simp
                    )

lemma onemax_non_opt_cond3 { n:ℕ+} (x : Bitstring n) (not_opt : ∃ i, getBit x i = false) : onemax x ≤ (n:ℝ) - 1 :=
  Exists.elim not_opt
    (fun j h =>
      calc
        onemax x = (∑ i : Fin n, (bool_to_real (getBit x i))) := by exact rfl
               _ = (∑ i ∈ univ, (bool_to_real (getBit x i))) := by exact rfl
               _ = bool_to_real (getBit x j) + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp[add_sum_erase]
               _ = bool_to_real false + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp[h]
               _ = 0 + ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by exact rfl
               _ = ∑ i ∈ erase univ j, bool_to_real (getBit x i) := by simp
               _ ≤ ∑ i ∈ erase univ j, 1 := by
                      refine sum_le_sum ?_
                      intro i _
                      apply bool_to_real_upper_bound
               _ = card (erase univ j) • 1 := by simp[sum_const]
               _ = (n:ℝ) - 1 := by
                    simp)

lemma mybooleantest (a b : Bool) (h : (!a) = b) : a = !b := by
  calc
    a = ! (! a) := by exact Eq.symm (Bool.not_not a)
    _ = ! b := by rw[h]

lemma onemax_eq_n_iff (n : ℕ+) (x : Bitstring n) : onemax x = n ↔ x = all_ones_bitstring n := by
  constructor

  intro h
  apply (bitstring_ext_iff _ _).mp
  intro i
  by_contra h_false
  have h_false' : getBit x i = false := by
    calc
      getBit x i = ! (getBit (all_ones_bitstring n) i) := by
        exact Bool.eq_not_of_ne h_false
      _ = !true := by rw[all_ones_bitstring_i]
      _ = false := by simp

  have h_lt : onemax x < n := by
    calc
      onemax x ≤ n - 1 := by
        apply onemax_non_opt_cond3
        use i

      _ < n := by
        simp
  linarith

  intro h
  rw [h]
  apply onemax_opt_cond
  intro i
  apply all_ones_bitstring_i



-- A proof that the fitness of the current search point in (1+1) EA is monotonically increasing.

lemma oneplusone_monotone_incr_fitness
  (n : ℕ+)
  (f : Bitstring n → ℝ)
  (x0 : Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits) :
    ∀ t : ℕ, ∀ ω : Ω,
    (f (oneplusone_ea n f x0 rand_bits rand_is_mut_prob (t+1) ω)) ≥
    (f (oneplusone_ea n f x0 rand_bits rand_is_mut_prob t ω)) := by
      intro t
      intro ω
      let opo (k : ℕ) := oneplusone_ea n f x0 rand_bits rand_is_mut_prob k ω
      let x := opo t
      let x' := mutate x (rand_bits (t+1) ω)

      have case1: f x ≤ f x' → f (opo (t+1)) ≥ f (opo t) := by
        intro assumption
        have ifeq: (if f x ≤ f x' then x' else x) = x' := by exact if_pos assumption
        calc
          f (opo (t+1)) = f (if f x ≤ f x' then x' else x) := by exact rfl
                      _ = f x' := by rw[ifeq]
                      _ ≥ f x  := by exact assumption
                      _ = f (opo t) := by rfl

      have case2: ¬ (f x ≤ f x') → f (opo (t+1)) ≥ f (opo t) := by
        intro assumption
        have ifeq: (if f x ≤ f x' then x' else x) = x := by exact if_neg assumption
        calc
          f (opo (t+1)) = f (if f x ≤ f x' then x' else x) := by exact rfl
                      _ = f x := by rw[ifeq]
                      _ = f (opo t) := by rfl
                      _ ≥ f (opo t) := by exact Eq.ge rfl

      have both_cases: f (opo (t+1)) ≥ f (opo t) := by
        apply byCases
        apply case1
        apply case2

      apply both_cases

lemma xor_test (b : Bool) : b = xor false b := by exact Eq.symm (Bool.false_xor b)

-- The next step is to show that flipping a single 0-bit on Onemax increases the fitness by one.

lemma oneplusone_flip_zero_bit_onemax
  (n : ℕ+)

  (x0 : Bitstring n)
  (i : Fin n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits) :
    ∀ ω : Ω, ∀ t,
    let opo (k : ℕ) := oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob k ω
    let x' := mutate (opo t) (rand_bits (t+1) ω)
    rand_bits (t+1) ω = bitstring_i i → getBit (opo t) i = false → onemax (opo (t+1)) = onemax (opo t) + 1 := by
      intro ω t opo x'
      intro flip_bit_i
      intro bit_i_is_zero

      have other_bits_than_i: ∀ j ∈ (erase Finset.univ i), (bool_to_real (getBit (opo t) j) = bool_to_real (getBit (mutate (opo t) (bitstring_i i)) j)) := by
        intro j
        intro j_val
        have diff: j≠i := by exact ne_of_mem_erase j_val
        have j_elt: getBit (opo t) j = getBit (mutate (opo t) (bitstring_i i)) j := by
          apply Eq.symm (mutate_bitstring_not_i (opo t) diff)
        exact congrArg bool_to_real j_elt

      have other_bits_than_i_sum: ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) = ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (mutate (opo t) (bitstring_i i)) j) := by
        apply Finset.sum_congr
        exact rfl
        exact fun x a => other_bits_than_i x a

      have improvement: onemax (opo t) = onemax x' - 1 := by
        calc onemax (opo t) = ∑ j, bool_to_real (getBit (opo t) j) := by simp[onemax]
                          _ = bool_to_real (getBit (opo t) i) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) := by simp[add_sum_erase]
                          _ = bool_to_real false + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) := by simp[bit_i_is_zero]
                          _ = -1 + bool_to_real true + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) := by simp[bool_to_real]
                          _ = -1 + bool_to_real (not (getBit (opo t) i)) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) := by simp[bit_i_is_zero]
                          _ = -1 + bool_to_real (getBit (mutate (opo t) (bitstring_i i)) i) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (opo t) j) := by simp[mutate_bitstring_i (opo t)]
                          _ = -1 + bool_to_real (getBit (mutate (opo t) (bitstring_i i)) i) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (mutate (opo t) (bitstring_i i)) j) := by rw[other_bits_than_i_sum]
                          _ = -1 + bool_to_real (getBit (mutate (opo t) (rand_bits (t+1) ω)) i) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit (mutate (opo t) (rand_bits (t+1) ω)) j) := by rw[flip_bit_i]
                          _ = -1 + bool_to_real (getBit x' i) + ∑ j ∈ erase Finset.univ i, bool_to_real (getBit x' j) := by exact rfl
                          _ = -1 + ∑ j , bool_to_real (getBit x' j) := by simp[add_sum_erase]
                          _ = -1 + onemax x' := by simp[onemax]
                          _ = onemax x' - 1 := by linarith

      have improvement': onemax (opo t) ≤ onemax x' := by linarith[improvement]

      calc
        onemax (opo (t+1)) = onemax (if onemax (opo t) ≤ onemax x' then x' else opo t) := by exact rfl
                         _ = onemax x' := by simp[improvement']
                         _ = onemax (opo t) + 1 := by simp[improvement]


/-
For the integrability of the running time of (1+1) EA on Onemax, we need to show that there is a positive probability
that the algorithm jumps directly to the optimum in the next iteration.

We first define the event that all 0-bits flip simulateneously.
-/

def flip_all_zero_bits_event2
  (n : ℕ+)
  (x : ℕ → Ω → Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (t:ℕ) :=
  { ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) (x t ω) }

/-
We then show that if the flip_all_zero_bits_event2 occurs, then we reach the optimum on Onemax.
-/

lemma oneplusone_flip_all_zero_bits_onemax2
  (n : ℕ+)
  (x0 : Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits) :
    ∀ t, ∀ ω : Ω,
    let x t ω := oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω
    let x' := mutate (x t ω) (rand_bits (t+1) ω)
    ω ∈ (flip_all_zero_bits_event2 n x rand_bits t) → onemax x' = (n:ℝ) := by
    intro t ω x x'
    intro flip_all_zero_bits
    have flip_all_zero_bits': (rand_bits (t+1) ω) = (xorBitstring (all_ones_bitstring n) (x t ω)) := by exact flip_all_zero_bits
    have x_prime_opt : (mutate (x t ω) (rand_bits (t+1) ω)) = all_ones_bitstring n := by
      calc
        (mutate (x t ω) (rand_bits (t+1) ω))
        _ = xorBitstring (x t ω) (rand_bits (t+1) ω) := by exact rfl
        _ = xorBitstring (x t ω) (xorBitstring (all_ones_bitstring n) (x t ω)) := by rw[flip_all_zero_bits']
        _ = xorBitstring (x t ω) (xorBitstring (x t ω) (all_ones_bitstring n)) := by rw[xor_bitstring_symm _ (x t ω)]
        _ = xorBitstring (xorBitstring (x t ω) (x t ω)) (all_ones_bitstring n) := by rw[xor_bitstring_assoc]
        _ = (xorBitstring (all_zeros_bitstring n) (all_ones_bitstring n)) := by rw[xor_bitstring_self]
        _ = all_ones_bitstring n := by rw[xor_all_zeros (all_ones_bitstring n)]

    calc
      ((onemax x') : ℝ) = onemax (mutate (x t ω) (rand_bits (t+1) ω)) := by exact rfl
      _ = onemax (all_ones_bitstring n) := by rw[x_prime_opt]
      _ = ∑ i : Fin n, bool_to_real (getBit (all_ones_bitstring n) i) := by exact rfl
      _ = ∑ i : Fin n, bool_to_real true := by
        apply Finset.sum_congr
        exact rfl
        intro i _
        apply congr_arg
        apply all_ones_bitstring_i


      _ = ∑ i : Fin n, 1 := by exact rfl
      _ = card univ • (1 : ℝ) := by apply Finset.sum_const
      _ = (n:ℝ) := by simp


/-

If a random bitstring x is measurable, then every single bit of that bitstring is also measurable.

-/

lemma bit_of_bitstring_measurable
  {n : ℕ+}
  (x : Ω → Bitstring n)
  (mx : ∀ y, MeasurableSet {ω | x ω = y }) :
  ∀i, ∀b, MeasurableSet {ω | getBit (x ω) i = b } := by
  intro i b
  let get_bit_i (x : Bitstring n) := getBit x i

  have x_meas: Measurable x := by
    exact measurable_to_countable' mx

  have xi_meas: Measurable (get_bit_i ∘ x) := by
    apply Measurable.comp
    exact measurable_to_bool trivial
    exact x_meas

  refine StronglyMeasurable.measurableSet_eq_fun ?hf2 ?hg2
  exact Measurable.stronglyMeasurable xi_meas
  exact stronglyMeasurable_const

/-
Proof that the event that all 0-bits are flipped is measurable.
-/

lemma flip_all_zero_bits_event_measurable2
  {n : ℕ+}
  (x : ℕ → Ω → Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (mr : ∀ t, ∀ y, MeasurableSet {ω | x t ω = y })
  : ∀ t, MeasurableSet (flip_all_zero_bits_event2 n x rand_bits t) := by

    intro t
    dsimp only[flip_all_zero_bits_event2]
    let xor_all_ones (x : Bitstring n) := xorBitstring (all_ones_bitstring n) x

    have rb_meas: Measurable (rand_bits (t+1)) := by
      exact measurable_to_countable' (mx (t+1))
    have x_meas : Measurable (x t) := by
      exact measurable_to_countable' (mr t)
    have x_meas2 : Measurable (xor_all_ones ∘ (x t)) := by
      apply Measurable.comp
      exact measurable_xor (all_ones_bitstring ↑n)
      exact x_meas

    refine StronglyMeasurable.measurableSet_eq_fun ?hf2 ?hg2
    refine Measurable.stronglyMeasurable rb_meas
    refine Measurable.stronglyMeasurable x_meas2


/-
A lower bound on a product of positive reals.
-/

lemma prod_congr_le0 (n : ℕ) (f g : ℕ → ℝ≥0∞) (h1 : ∀ x , f x ≥ g x) :
  ∏ i ∈ range n, f i ≥ ∏ i ∈ range n, g i := by
  induction n
  case zero =>
    calc
      ∏ i ∈ range zero, f i
      _ = ∏ i ∈ range zero, g i := by exact rfl
      _ ≥ ∏ i ∈ range zero, g i := by exact Eq.ge rfl

  case succ n ih =>

    calc
      ∏ i ∈ range (succ n), f i

      _ = f n * ∏ i ∈ range n, f i := by
        apply prod_range_succ_comm

      _ ≥ g n * ∏ i ∈ range n, f i := by
        apply mul_le_mul_right'
        exact h1 n

      _ ≥ g n * ∏ i ∈ range n, g i := by
        apply mul_le_mul_left'
        exact ih

      _ = ∏ i ∈ range (succ n), g i := by
        exact (prod_range_succ_comm g n).symm

lemma prod_congr_le1 (n : ℕ) (f g : ℕ → ℝ≥0∞) (h1 : ∀ x , f x ≥ g x) : ∏ i : Fin n, f i ≥ ∏ i : Fin n, g i := by
  calc
    ∏ i : Fin n, f i = ∏ i ∈ range n, f i := by apply Fin.prod_univ_eq_prod_range f
    _ ≥ ∏ i ∈ range n, g i := by apply prod_congr_le0 n f g h1
    _ = ∏ i : Fin n, g i := by apply (Fin.prod_univ_eq_prod_range g n).symm

lemma prod_congr_le2 (n : ℕ) (f g : Fin n → ℝ≥0∞) (h1 : ∀ x , f x ≥ g x) : ∏ i : Fin n, f i ≥ ∏ i : Fin n, g i := by
  let f' x := if h : x < n then f {val := x, isLt := h } else 1
  let g' x := if h : x < n then g {val := x, isLt := h } else 1
  let h1b : ∀ x , f' x ≥ g' x := by
    intro x
    have case1 : x < n → f' x ≥ g' x := by
      intro assmpt
      calc
        f' x = if h : x < n then f {val := x, isLt := h } else 1 := by exact rfl
        _ = f {val := x, isLt := assmpt } := by simp[assmpt]
        _ ≥ g {val := x, isLt := assmpt } := by apply h1
        _ = if h : x < n then g {val := x, isLt := h } else 1 := by simp[assmpt]
        _ = g' x := by exact rfl
    have case2 : ¬ x < n → f' x ≥ g' x := by
      intro assmpt
      calc
        f' x = 1 := by exact (Ne.dite_eq_right_iff fun h a => assmpt h).mpr assmpt
        _ = g' x := by
          dsimp[g']
          apply Eq.symm
          exact (Ne.dite_eq_right_iff fun h a => assmpt h).mpr assmpt

        _ ≥ g' x := by  exact Eq.ge rfl

    apply byCases case1 case2

  calc
    ∏ i : Fin n, f i = ∏ i : Fin n, f' i := by
      apply Finset.prod_congr rfl
      intro i
      simp
      exact Eq.symm (dif_pos i.isLt)

    _ ≥ ∏ i : Fin n, g' i := by
      apply prod_congr_le1 n f' g' h1b

    _ = ∏ i : Fin n, g i := by
      apply Finset.prod_congr rfl
      intro i
      simp
      exact dif_pos i.isLt

/-
The probability that every bit flips.
-/

def p_lower_bound (n : ℕ+) := ((1/n) : ℝ≥0∞)^(n : ℕ)

/-
The probability that every bit flips is positive.
-/

lemma p_lower_bound_pos (n : ℕ+) : 0 <  ENNReal.toReal (p_lower_bound n) := by
  dsimp only [p_lower_bound]
  simp
  refine pow_pos ?H n
  rw[ENNReal.toReal_inv]
  refine inv_pos.mpr ?H.a
  simp

/-
The probability that every bit flips is less than 1.
-/

lemma p_lower_bound_lt_one (n : ℕ+) (n_geq_two : 2 ≤ n): ENNReal.toReal (p_lower_bound n) < 1 := by
  dsimp only [p_lower_bound]
  simp
  apply pow_lt_one
  rw[ENNReal.toReal_inv]
  refine inv_nonneg.mpr ?H.a
  exact toReal_nonneg
  rw[ENNReal.toReal_inv]
  simp
  apply inv_lt_one
  simp
  apply n_geq_two
  exact PNat.ne_zero n


/-
A lower bound on the probability that the random bits take a particular value.
-/

lemma flip_bits_lower_bound
  (n : ℕ+)
  (geq_two : 2 ≤ n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits) :
  ∀ t, ∀ x,
  μ {ω | rand_bits t ω = x } ≥ p_lower_bound n := by
  intro t x
  have geq_two_b : 2 ≤ (n : ℝ≥0∞) := by apply Nat.cast_le.mpr geq_two
  have bound : ∀ (x: Bitstring n), ∀ (j:Fin n), (if getBit x j = true then 1 / (n : ℝ≥0∞) else 1 - 1 / (n : ℝ≥0∞)) ≥ 1 / (n : ℝ≥0∞) := by
    intro x j
    by_cases h : getBit x j

    case pos =>
      simp[h]

    case neg =>
      simp[h]
      calc
        (n : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by exact ENNReal.inv_le_inv.mpr geq_two_b
        _ = 1 - (2 : ℝ≥0∞)⁻¹ := by exact one_sub_inv_two.symm
        _ ≤ 1 - (n : ℝ≥0∞)⁻¹ := by
          apply tsub_le_tsub (Eq.ge rfl)
          exact ENNReal.inv_le_inv.mpr geq_two_b

  calc
    μ {ω | rand_bits t ω = x } = ∏ i, μ {ω | bitvec_to_bernoulli (rand_bits t) i ω = getBit x i} := by
      apply rand_is_mut_prob.right.right t x

    _ = ∏ i, if getBit x i = true then μ {ω | bitvec_to_bernoulli (rand_bits t) i ω = true} else μ {ω | bitvec_to_bernoulli (rand_bits t) i ω = false} := by
      apply Finset.prod_congr rfl

      intro i _
      by_cases h : getBit x i
      case pos =>
        rw[if_pos]
        simp[h]
        exact h

      case neg =>
        rw[if_neg]
        simp[h]
        exact h

    _ = ∏ i : Fin n, if getBit x i = true then ((1/n) : ℝ≥0∞) else ((1-1/n) : ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro i _
      rw[prob_mutate_bit rand_bits rand_is_mut_prob t i]
      rw[prob_not_mutate_bit rand_bits rand_is_mut_prob t i]

    _ ≥ ∏ i : Fin n,  ((1/n) : ℝ≥0∞) := by
      apply prod_congr_le2 n
      intro i
      apply bound x i

    _ = ((1/n) : ℝ≥0∞)^(card univ) := by
      apply Finset.prod_const

    _ = ((1/n) : ℝ≥0∞)^(n : ℕ) := by simp

    _ = p_lower_bound n := by exact rfl


/-

The indicator-variable with respect to the union over all bitstrings equals the sum of indicator variables over all bitstrings.
-/

lemma my_sum_disjoint_indicator
  (n : ℕ)
  (s : Bitstring n → Set Ω)
  (disjoint_hyp : ∀ x y : Bitstring n, x ≠ y → (s x) ∩ (s y) = ∅) :
  ∀ (ω : Ω), ((⋃ z ∈ allBitstrings n, s z).indicator const_one ω) = (∑ z ∈ allBitstrings n, (s z).indicator const_one ω) := by
  intro ω
  have h_pairwise_disjoint : (allBitstrings n : Set (Bitstring n)).PairwiseDisjoint s := by
    unfold Set.PairwiseDisjoint Set.Pairwise
    simp only [Finset.mem_coe, Finset.mem_univ, forall_true_left]
    intro i _ j _ hij
    exact Set.disjoint_iff_inter_eq_empty.mpr (disjoint_hyp i j hij)

  exact indicator_biUnion_apply (allBitstrings n) (fun i => s i) h_pairwise_disjoint ω


lemma add_eq_of_eq_zero_right (a b : ℝ) (b_zero : b = 0) : a + b = a := by
  simp[add_zero]
  exact b_zero
/-
The sum of the indicator variables over all bitstrings equal 1.
-/

lemma sum_ind_over_allBitstrings (x : ℕ → Ω → Bitstring n) :
  ∀ t, (∑ z ∈ (allBitstrings n), { ω : Ω | (x t ω) = z }.indicator (1: Ω → ℝ) ) = (1 : Ω → ℝ) := by

    intro t
    ext ω
    rw [Finset.sum_apply]

    calc

      ∑ z ∈ (allBitstrings n), { ω : Ω | (x t ω) = z }.indicator const_one ω

      _ = { ω : Ω | (x t ω) = (x t ω) }.indicator const_one ω + ∑ z ∈ (allBitstrings n) \ {x t ω}, { ω : Ω | (x t ω) = z }.indicator const_one ω := by
        apply Finset.sum_eq_add_sum_diff_singleton
        apply allBitstrings_mem

      _ = { ω : Ω | (x t ω) = (x t ω) }.indicator const_one ω := by
        apply add_eq_of_eq_zero_right
        apply Finset.sum_eq_zero
        intro z z_assmpt
        have z_neq_x : z ≠ x t ω := by
          have h_mem_sdiff := Finset.mem_sdiff.mp z_assmpt
          have h_not_mem_singleton := h_mem_sdiff.right
          exact Finset.not_mem_singleton.mp h_not_mem_singleton

        exact Set.indicator_of_not_mem (id (Ne.symm z_neq_x)) const_one

      _ = const_one ω := by simp

      _ = (1 : Ω → ℝ) ω := by exact rfl


/-
Mathlib has a generic notation smul which can be used to multiply functions and other objects.
The generality of this operator leads to frequent type checking problems. Instead, we define a
specific operator which multiplies two functions.
-/

def mul_func (f g : Ω → ℝ) (ω : Ω) := f ω * g ω



/-
Constants can be moved outside the conditional expectation.
-/

lemma mul_func_const_condexp (c : ℝ) (f : Ω → ℝ) (hf : Integrable f μ) : mul_func (fun _ => c) (μ[f|𝒢 t]) =ᵐ[μ] μ[(mul_func (fun _ => c) f)|𝒢 t] := by
  have hfg : Integrable ((fun _ => c) * f) μ  := by exact Integrable.const_mul' hf c
  have hc : AEStronglyMeasurable' (𝒢 t) (fun _ => c) μ := by
    refine StronglyMeasurable.aeStronglyMeasurable' ?hf
    exact stronglyMeasurable_const
  unfold mul_func
  simp
  apply (MeasureTheory.condexp_stronglyMeasurable_mul₀ hc hfg hf).symm

/-
Upper bounds involving mul_func and conditional expectation.
-/

lemma mul_func_const_le_condexp
  (a b : ℝ)
  (a_le_b : a ≤ b)
  (f : Ω → ℝ)
  (h_condexp_nonneg : 0 ≤ᵐ[μ] μ[f|𝒢 t]) :
  mul_func (fun _ => a) (μ[f|𝒢 t]) ≤ᵐ[μ] mul_func (fun _ => b) (μ[f|𝒢 t]) := by

  unfold mul_func
  simp
  apply Filter.Eventually.mono h_condexp_nonneg
  intro ω ω_assmpt
  exact mul_le_mul_of_nonneg_right a_le_b ω_assmpt

/-
Distributivity wrt mul_func
-/

lemma mul_func_sum_distr (f : Ω → ℝ) (g : Bitstring n → Ω → ℝ): mul_func f (∑ z ∈ allBitstrings n, g z) = ∑ z ∈ allBitstrings n, mul_func f (g z) := by
  calc
    mul_func f (∑ z ∈ allBitstrings n, g z)
    _ = (fun ω => f ω * ((∑ z ∈ allBitstrings n, g z) ω)) := by exact rfl
    _ = (fun ω => ∑ z ∈ allBitstrings n, (f ω) * (g z ω)) := by
      refine funext ?h
      intro ω
      simp
      exact mul_sum (allBitstrings n) (fun i => g i ω) (f ω)

    _ = (fun ω => ∑ z ∈ allBitstrings n, (mul_func f (g z)) ω) := by dsimp[mul_func]

    _ = ∑ z ∈ allBitstrings n, mul_func f (g z) := by
       exact (sum_fn (allBitstrings n) fun c => mul_func f (g c)).symm

-- Proof by Gemini who claimed this is in mathlib...
theorem my_EventuallyLE_sum
  (f g : Bitstring n → Ω → ℝ)
  (h_f_le_g_eventually : ∀ z ∈ allBitstrings n, (f z) ≤ᵐ[μ] (g z)) :
  ∑ z ∈ allBitstrings n, f z ≤ᵐ[μ] ∑ z ∈ allBitstrings n, g z := by

  let s := allBitstrings n
  have h_all_le_eventually : ∀ᶠ (ω : Ω) in ae μ, ∀ z ∈ s, f z ω ≤ g z ω := by
    apply (Finset.eventually_all s).mpr
    exact h_f_le_g_eventually

  apply h_all_le_eventually.mono
  intro ω h_pointwise_all_le
  simp
  exact Finset.sum_le_sum h_pointwise_all_le

lemma measurable_set_eq (f : Ω → Bitstring n) (hf : Measurable f) (z : Bitstring n) : MeasurableSet {ω | f ω = z} := by
  exact hf (measurableSet_singleton z)

/-
A lower bound on the probability of mutating all zero-bits. This results makes use of independence of random bits
in the mutation operator.
-/

lemma flip_bits_lower_bound2
  (n : ℕ+)
  (x : ℕ → Ω → Bitstring n)
  (mr : ∀ t, ∀ y, MeasurableSet {ω | x t ω = y })
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (geq_two : 2 ≤ n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀ t, Measurable[𝒢 t] (rand_bits t))
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (x t ω) = z }.indicator const_one | 𝒢 t] )
   :
  ∀ t,  (fun _ => ENNReal.toReal (p_lower_bound n) ) ≤ᵐ[μ] (μ[ { ω : Ω | rand_bits (t+1) ω = (xorBitstring (all_ones_bitstring n) (x t ω))}.indicator const_one | 𝒢 t]) := by
  intro t
  let orig_event := { ω : Ω | rand_bits (t+1) ω = (xorBitstring (all_ones_bitstring n) (x t ω))}
  let alt_event (z :Bitstring n) := { ω : Ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) z ∧ (x t ω) = z }

  have equiv_events: orig_event = ⋃ z ∈ allBitstrings n, alt_event z := by

    refine Set.ext ?h9
    intro ω
    constructor

    -- Prove inclusion in one direction
    intro ω_assmpt
    apply Set.mem_iUnion.mpr
    use (x t ω)
    dsimp [alt_event]
    dsimp [orig_event] at ω_assmpt

    simp
    refine (and_iff_right ?h.ha).mpr ω_assmpt
    apply allBitstrings_mem

    -- Prove inclusion in the other direction
    intro ω_assmpt

    rw [Set.mem_iUnion] at ω_assmpt
    dsimp [orig_event]
    dsimp [alt_event] at ω_assmpt

    rcases ω_assmpt with ⟨z₀, h_ω_in_alt_event_z₀⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at h_ω_in_alt_event_z₀
    rcases h_ω_in_alt_event_z₀ with ⟨z_w, _h_zw_mem, h_props⟩

    rcases h_props with ⟨h_rand_eq_zw, h_xtω_eq_zw⟩
    exact _h_zw_mem

  let orig_indicator := orig_event.indicator const_one
  let alt_indicator := ∑ z : Bitstring n, (alt_event z).indicator const_one

  have equiv_indicator : orig_indicator = alt_indicator := by
    ext ω

    dsimp only[orig_indicator,alt_indicator]

    rw[equiv_events]
    simp

    apply my_sum_disjoint_indicator n (fun z => {ω | rand_bits (t + 1) ω = xorBitstring (all_ones_bitstring ↑n) z ∧ x t ω = z})

    -- Prove pairwise disjointness
    intro u v uv_assmpt
    refine Set.eq_empty_of_forall_not_mem ?h11
    intro ω ω_assmpt

    have mem1 : ω ∈ {ω | rand_bits (t + 1) ω = xorBitstring (all_ones_bitstring ↑n) u ∧ x t ω = u} := by exact Set.mem_of_mem_inter_left ω_assmpt
    have mem2 : ω ∈ {ω | rand_bits (t + 1) ω = xorBitstring (all_ones_bitstring ↑n) v ∧ x t ω = v} := by exact Set.mem_of_mem_inter_right ω_assmpt
    have c1: x t ω = u := by exact mem1.right
    have c2: x t ω = v := by exact mem2.right
    have contradiction : x t ω ≠ x t ω := by
      calc
        x t ω = u := by exact c1
        _ ≠ v := by exact uv_assmpt
        _ = x t ω := by exact c2.symm
    exact contradiction rfl


  calc

    (fun _ => (ENNReal.toReal (p_lower_bound n)) : Ω → ℝ)

    _ =ᵐ[μ] mul_func (fun ω =>(ENNReal.toReal (p_lower_bound n))) (μ[(fun _ => (1:ℝ))| 𝒢 t]) := by
      rw[condexp_const (hm t) (1:ℝ)]
      apply ae_of_all
      intro ω
      simp
      dsimp [mul_func]
      linarith

    _ =ᵐ[μ] μ[mul_func (fun _ => (ENNReal.toReal (p_lower_bound n))) (fun _ => (1:ℝ)) | 𝒢 t] := by
      apply mul_func_const_condexp (ENNReal.toReal (p_lower_bound n))
      exact integrable_const 1

    _ =ᵐ[μ] μ[mul_func (fun _ => (ENNReal.toReal (p_lower_bound n))) (∑ z ∈ allBitstrings n, Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t] := by
      rw[(sum_ind_over_allBitstrings x t)]
      apply ae_of_all
      intro ω
      dsimp [mul_func]
      exact rfl

    _ =ᵐ[μ] μ[∑ z ∈  allBitstrings n, mul_func (fun _ => (ENNReal.toReal (p_lower_bound n))) (Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t] := by
      rw[mul_func_sum_distr]

    _ =ᵐ[μ] ∑ z ∈ allBitstrings n, μ[mul_func (fun _ => (ENNReal.toReal (p_lower_bound n))) (Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t] := by
      apply MeasureTheory.condexp_finset_sum
      intro z _
      unfold mul_func
      simp
      apply Integrable.const_mul
      apply Integrable.indicator
      apply integrable_const
      apply (mr t)

    _ =ᵐ[μ] ∑ z ∈ allBitstrings n, mul_func (fun _ => (ENNReal.toReal (p_lower_bound n))) (μ[(Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t]) := by
      apply eventuallyEq_sum
      intro z _
      apply Filter.EventuallyEq.symm
      apply mul_func_const_condexp
      apply Integrable.indicator
      apply integrable_const
      apply (mr t)

    _ ≤ᵐ[μ] ∑ z ∈ allBitstrings n, mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) z})) (μ[(Set.indicator { ω : Ω | (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t]) := by
      apply my_EventuallyLE_sum
      intro z _
      apply mul_func_const_le_condexp
      apply ENNReal.toReal_mono
      exact measure_ne_top μ {ω | rand_bits (t + 1) ω = xorBitstring (all_ones_bitstring ↑n) z}
      apply (flip_bits_lower_bound n geq_two rand_bits rand_is_mut_prob (t+1) (xorBitstring (all_ones_bitstring n) z))
      apply MeasureTheory.condexp_nonneg
      --apply Filter.eventually_of_forall
      apply Filter.univ_mem'
      intro ω
      simp
      apply Set.indicator_nonneg
      intro ω _
      simp

    _ =ᵐ[μ] ∑ z ∈ allBitstrings n, (μ[(Set.indicator { ω : Ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) z ∧ (x t ω) = z } (1 : Ω → ℝ)) | 𝒢 t]) := by
      apply eventuallyEq_sum
      intro z _
      apply indep_mut2 t

    _ =ᵐ[μ] ∑ z ∈ allBitstrings n, (μ[(Set.indicator (alt_event z) (1 : Ω → ℝ)) | 𝒢 t]) := by
      apply eventuallyEq_sum
      intro z _
      dsimp only [alt_event]
      apply Filter.EventuallyEq.refl

    _ =ᵐ[μ] (μ[∑ z ∈ allBitstrings n, (Set.indicator (alt_event z) (1 : Ω → ℝ)) | 𝒢 t]) := by
      apply Filter.EventuallyEq.symm
      apply MeasureTheory.condexp_finset_sum
      intro z _
      apply Integrable.indicator
      apply integrable_const
      dsimp [alt_event]
      apply MeasurableSet.inter

      refine measurable_set_eq (rand_bits (t+1)) ?rand_bits_meas (xorBitstring (all_ones_bitstring n) z)
      exact Measurable.le (hm (t + 1)) (ms0 (t + 1))
      apply (mr t z)

    _ =ᵐ[μ] μ[ alt_indicator | 𝒢 t ] := by
      dsimp only[alt_indicator]
      apply Filter.EventuallyEq.refl

    _ =ᵐ[μ] μ[ orig_indicator | 𝒢 t] := by
      rw[equiv_indicator.symm]

    _ =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = (xorBitstring (all_ones_bitstring n) (x t ω))}.indicator const_one | 𝒢 t] := by
      dsimp only[orig_indicator]
      apply Filter.EventuallyEq.refl

/-
Reversing the almost everywhere inequality.
-/

lemma my_eventuallyLE_neg_le_neg_iff (f g : Ω → ℝ)(h : f ≤ᵐ[μ] g) : (fun ω => - g ω) ≤ᵐ[μ] (fun ω => - f ω) := by

  dsimp only[Filter.EventuallyLE]
  dsimp only [Filter.EventuallyLE] at h
  simp[h]

/-
Prove equivalence between two formulations of the event that all zero-bits flip.
-/

lemma equiv_flip_all_zero_bits_event
  {n : ℕ+}
  (t : ℕ)
  (rand_bits : ℕ → Ω → Bitstring n)
  (x : ℕ → Ω → Bitstring n) :
  let alt_event (z :Bitstring n) := { ω : Ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) z ∧ (x t ω) = z }
  (flip_all_zero_bits_event2 n x rand_bits t) = ⋃ z ∈ allBitstrings n, alt_event z := by

  intro alt_event
  let orig_event := { ω : Ω | rand_bits (t+1) ω = (xorBitstring (all_ones_bitstring n) (x t ω))}
  --let alt_event (z :Bitstring n) := { ω : Ω | rand_bits (t+1) ω = xorBitstring (all_ones_bitstring n) z ∧ (x t ω) = z }

  refine Set.ext ?h9
  intro ω
  constructor

  -- Prove inclusion in one direction
  intro ω_assmpt
  apply Set.mem_iUnion.mpr
  use (x t ω)
  dsimp [alt_event]

  simp
  refine (and_iff_right ?h.ha).mpr ω_assmpt
  apply allBitstrings_mem

  -- Prove inclusion in the other direction
  intro ω_assmpt

  rw [Set.mem_iUnion] at ω_assmpt
  dsimp [orig_event]
  dsimp [alt_event] at ω_assmpt

  rcases ω_assmpt with ⟨z₀, h_ω_in_alt_event_z₀⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq] at h_ω_in_alt_event_z₀
  rcases h_ω_in_alt_event_z₀ with ⟨z_w, _h_zw_mem, h_props⟩

  rcases h_props with ⟨h_rand_eq_zw, h_xtω_eq_zw⟩
  exact _h_zw_mem

/-
The event that all zero-bits flip is measurable.
-/

lemma flip_all_zero_bits_event2_measurable
  {n : ℕ+}
  (x : ℕ → Ω → Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (mr : ∀ t, ∀ y, MeasurableSet {ω | x t ω = y })
  : ∀ t, MeasurableSet (flip_all_zero_bits_event2 n x rand_bits t) := by

    intro t
    rw[equiv_flip_all_zero_bits_event t rand_bits x]
    apply MeasurableSet.biUnion
    exact Set.to_countable fun b => b ∈ (allBitstrings ↑n).val

    intro b _
    apply MeasurableSet.inter
    exact mx (t + 1) (xorBitstring (all_ones_bitstring ↑n) b)
    apply mr t

/-
p ≤ Prob(E) implies Prob(E) ≤ 1 - p.
-/

lemma my_compl_indicator
  (t : ℕ) [IsFiniteMeasure μ]
  (p :  ℝ≥0∞)
  (meas : MeasurableSet s)
  (bound : (fun _ => ENNReal.toReal p) ≤ᵐ[μ] μ[Set.indicator sᶜ 1| 𝒢 t] )
  : μ[Set.indicator s 1| 𝒢 t] ≤ᵐ[μ] (fun _ => 1 - ENNReal.toReal p) := by

    calc
      μ[Set.indicator s 1| 𝒢 t]

      _ =ᵐ[μ] μ[(1 : Ω → ℝ) - (Set.indicator sᶜ 1)| 𝒢 t] := by
        apply condexp_congr_ae (Filter.univ_mem' _)
        intro ω
        simp
        rw [eq_sub_iff_add_eq]
        simp[Set.indicator_self_add_compl s (1 : Ω → ℝ)]

      _ =ᵐ[μ] μ[(1 : Ω → ℝ)| 𝒢 t] - μ[(Set.indicator sᶜ 1)| 𝒢 t] := by
        apply condexp_sub
        apply integrable_const
        apply Integrable.indicator
        apply integrable_const
        refine MeasurableSet.compl meas

      _ =ᵐ[μ] (1 : Ω → ℝ) - μ[(Set.indicator sᶜ 1)| 𝒢 t] := by
        apply Filter.EventuallyEq.sub

        refine condexp_of_aestronglyMeasurable' (Filtration.le 𝒢 t) ?h.hf ?h.hfi
        refine StronglyMeasurable.aeStronglyMeasurable' ?h.hf.hf
        exact stronglyMeasurable_one
        apply integrable_const

        apply Filter.EventuallyEq.refl

      _ ≤ᵐ[μ] (1 : Ω → ℝ) - (fun _ => ENNReal.toReal p) := by
        apply Filter.EventuallyLE.add_le_add
        apply Filter.EventuallyLE.refl
        apply my_eventuallyLE_neg_le_neg_iff
        apply bound

/-
The probability that we do not hit the optimum in the next iteration is upper bounded by 1-p_lower_bound.
-/
lemma upper_bound_not_hit_target
  (n : ℕ+)
  (x0 : Bitstring n)
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (geq_two : 2 ≤ n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀ t, Measurable[𝒢 t] (rand_bits t))
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (opo_meas : ∀ t, ∀ y, MeasurableSet {ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = y })
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z }.indicator const_one | 𝒢 t] ) :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  let T := hitting g non_positive 0 N
  ∀ (t : ℕ), μ[Set.indicator {ω | g (t + 1) ω ∉ non_positive} 1| 𝒢 t] ≤ᵐ[μ] (fun _ => 1 - ENNReal.toReal (p_lower_bound n)) := by
  intro x g T t


  have mr : ∀ t, ∀ y, MeasurableSet {ω | x t ω = y } := by exact opo_meas

  have meas_flip_all_zero : MeasurableSet (flip_all_zero_bits_event2 n x rand_bits t) := by
    apply flip_all_zero_bits_event2_measurable x rand_bits mx mr

  have onemax_meas : Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top


  have compl_sets : {ω | n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob (t + 1) ω) ∉ non_positive}ᶜ
    = {ω | ↑↑n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob (t + 1) ω) ∈ non_positive} := by
    exact compl_eq_comm.mp rfl

  have meas_not_opt : MeasurableSet {ω | g (t + 1) ω ∉ non_positive} := by
    dsimp only[g]
    refine MeasurableSet.of_compl ?h
    let x_tp1 := fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob (t + 1) ω
    have h_xtp1_meas_Gtp1 : Measurable[𝒢 (t + 1)] x_tp1 := by
      exact oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt onemax_meas ms0 (t+1)
    have h_xtp1_meas_m0 : Measurable[m0] x_tp1 := by
      exact Measurable.le (hm (t+1)) h_xtp1_meas_Gtp1
    let h := fun ω => onemax (x_tp1 ω)
    have h_composed_meas : Measurable[m0] h := by
      exact Measurable.comp' onemax_meas h_xtp1_meas_m0

    rw[compl_sets]

    apply measurableSet_preimage
    exact Measurable.const_sub h_composed_meas ↑↑n

    dsimp only[non_positive]
    refine IsClosed.measurableSet ?h.ht.h
    refine isClosed_le ?_ ?_
    exact continuous_id'
    exact continuous_const


  -- If the flip_all_zero_bits_event2 happens, then we have found the optimum.
  have sufficient_event : (flip_all_zero_bits_event2 n x rand_bits t) ⊆ {ω | g (t + 1) ω ∈ non_positive} := by
    intro ω ω_assmpt
    let x' := mutate (x t ω) (rand_bits (t+1) ω)
    have mut_to_opt : onemax x' = (n:ℝ) := by
      apply oneplusone_flip_all_zero_bits_onemax2 n x0 rand_bits rand_is_mut_prob
      exact ω_assmpt
    have found_opt : g (t+1) ω = 0 := by
      calc
        g (t+1) ω
        _ = n - onemax (x (t+1) ω) := by exact rfl
        _ = n - onemax (if onemax (x t ω) ≤ onemax x' then x' else (x t ω)) := by exact rfl
        _ = n - onemax (if onemax (x t ω) ≤ n then x' else (x t ω)) := by rw[mut_to_opt]
        _ = n - onemax x' := by simp[onemax_ub (x t ω)]
        _ = n - n := by rw[mut_to_opt]
        _ = 0 := by linarith
    have found_opt2 : g (t+1) ω ∈ non_positive := by
      rw[found_opt]
      dsimp only[non_positive]
      simp

    exact found_opt2

  apply my_compl_indicator t (p_lower_bound n) meas_not_opt ?bound

  --apply fm

  have compl_event : {ω | g (t + 1) ω ∉ non_positive}ᶜ = {ω | g (t + 1) ω ∈ non_positive} := by exact compl_eq_comm.mp rfl

  rw[compl_event]

  calc

    (fun x => ENNReal.toReal (p_lower_bound ↑n))

    _ ≤ᵐ[μ] (μ[ { ω : Ω | rand_bits (t+1) ω = (xorBitstring (all_ones_bitstring n) (x t ω))}.indicator const_one | 𝒢 t]) := by
      apply flip_bits_lower_bound2 n x mr fm hm geq_two rand_bits rand_is_mut_prob ms0 indep_mut2

    _ =ᵐ[μ] (μ[ (flip_all_zero_bits_event2 n x rand_bits t).indicator const_one | 𝒢 t]) := by
      dsimp only[flip_all_zero_bits_event2]
      apply Filter.EventuallyEq.refl

    _ ≤ᵐ[μ] (μ[ {ω | g (t + 1) ω ∈ non_positive}.indicator const_one | 𝒢 t]) := by
      apply condexp_mono
      apply Integrable.indicator (integrable_const 1)
      apply meas_flip_all_zero
      apply Integrable.indicator (integrable_const 1)
      exact MeasurableSet.of_compl meas_not_opt
      apply Filter.univ_mem'
      intro ω
      simp
      apply Set.indicator_le_indicator_of_subset
      exact sufficient_event
      intro ω
      dsimp [const_one]
      exact zero_le_one



-- The set of indices where the bitstring has a 0-bit.
def zero_bit_positions (x : Bitstring n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => getBit x i = false)

-- Some helper lemmas regarding the set of indices where the bitstring has a 0-bit.
lemma zero_bit_positions_lemma (x : Bitstring n) : ∀ i ∈ zero_bit_positions x, getBit x i = false := by simp[zero_bit_positions]
lemma zero_bit_positions_lemma1 (x : Bitstring n) : ∀ i ∈ (zero_bit_positions x)ᶜ, getBit x i = true := by simp[zero_bit_positions]
lemma zero_bit_positions_lemma2 (x : Bitstring n) : ∀ i, i ∈ zero_bit_positions x → (bool_to_real (¬ (getBit x i))) = 1 := by
  intro i
  intro i_pred
  have bit_i_zero: getBit x i = false := by
    apply (zero_bit_positions_lemma x)
    apply i_pred
  calc bool_to_real (¬ (getBit x i)) = bool_to_real (¬ false) := by simp[bit_i_zero]
                                         _ = bool_to_real true := by simp
                                         _ = 1 := by simp[bool_to_real]

lemma zero_bit_positions_lemma2b (x : Bitstring n) : (∑ j ∈ zero_bit_positions x, (bool_to_real (¬ (getBit x j)))) = (zero_bit_positions x).card := by
  calc
    (∑ j ∈ zero_bit_positions x, (bool_to_real (¬ (getBit x j))))
    _ = (∑ j ∈ zero_bit_positions x, 1) := by
      apply Finset.sum_congr rfl
      apply zero_bit_positions_lemma2
    _ = (zero_bit_positions x).card := by simp[Finset.sum_const]

lemma zero_bit_positions_lemma3 (x : Bitstring n) : ∀ i ∈ (zero_bit_positions x)ᶜ, (bool_to_real (¬ (getBit x i))) = 0 := by
  intro i
  intro i_pred
  have bit_i_one: getBit x i = true := by
    apply (zero_bit_positions_lemma1 x)
    apply i_pred
  calc bool_to_real (¬ (getBit x i)) = bool_to_real (¬ true) := by simp[bit_i_one]
                                         _ = bool_to_real false := by simp
                                         _ = 0 := by simp[bool_to_real]

lemma zero_bit_positions_lemma3b (x : Bitstring n) : (∑ j ∈ (zero_bit_positions x)ᶜ, (bool_to_real (¬ (getBit x j)))) = 0 := by
  calc (∑ j ∈ (zero_bit_positions x)ᶜ, (bool_to_real (¬ (getBit x j))))
  _ = (∑ j ∈ (zero_bit_positions x)ᶜ, 0) := by
    apply Finset.sum_congr rfl
    apply zero_bit_positions_lemma3
  _ = 0 := by simp[Finset.sum_const]



-- Relationship between the onemax-value and the number of 0-bits.
lemma zero_bits_card (x : Bitstring n) : onemax x = n - card (zero_bit_positions x) := by
  calc
    onemax x = ∑ j, bool_to_real (getBit x j) := by simp[onemax]
           _ = ∑ j, (1 - bool_to_real (¬ (getBit x j))) := by
                refine Fintype.sum_congr _ _ ?h
                intro j
                apply btr (getBit x j)

           _ = ∑ j ∈ univ, (1 - bool_to_real (¬ (getBit x j))) := by exact rfl
           _ = (∑ j ∈ univ, 1) + (∑ j ∈ univ, -(bool_to_real (¬ (getBit x j)))) := by apply sum_add_distrib
           _ = n + (∑ j ∈ univ, -(bool_to_real (¬ (getBit x j)))) := by simp[Finset.sum_const]
           _ = n + -(∑ j ∈ univ, (bool_to_real (¬ (getBit x j)))) := by simp
           _ = n - (∑ j ∈ univ, (bool_to_real (¬ (getBit x j)))) := by exact rfl
           _ = n - ((∑ j ∈ (zero_bit_positions x), bool_to_real (¬ (getBit x j))) + (∑ j ∈ (zero_bit_positions x)ᶜ, bool_to_real (¬ (getBit x j)))) := by
              rw[Finset.sum_add_sum_compl (zero_bit_positions x) (fun j => bool_to_real (¬ (getBit x j)))]
           _ = n - ((zero_bit_positions x).card + (∑ j ∈ (zero_bit_positions x)ᶜ, bool_to_real (¬ (getBit x j)))) := by rw[zero_bit_positions_lemma2b]
           _ = n - ((zero_bit_positions x).card + 0) := by rw[zero_bit_positions_lemma3b]
           _ = n - (zero_bit_positions x).card := by linarith

def zero_bit_masks {n:ℕ+} (x : Bitstring n) := (⋃ i ∈ zero_bit_positions x,  { m : Bitstring n | m = bitstring_i i})


-- This event definition is used to reason about the probability of flipping single 0-bits.
def flip_zero_bit_events {n:ℕ+}
  (x : ℕ → Ω → Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (t:ℕ) :=

  ⋃ i : Fin n, { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false }

lemma trivialbiimpl (p q : Prop) (a : p → q) (b : q → p) : p ↔ q := by exact { mp := a, mpr := b }

lemma trivial_and (p q : Prop) (a : p ∧ q) : p := by exact a.left


lemma flip_zero_bit_events_measurable
  {n : ℕ+}
  (x : ℕ → Ω → Bitstring n)
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (mr : ∀ t, ∀ y, MeasurableSet {ω | x t ω = y })
  :
  ∀ t, MeasurableSet (flip_zero_bit_events x rand_bits t) := by
    have equiv: ∀t, ∀i, {ω | bit_i_is_zero i (x t ω) } = ⋃ y ∈ (bitstring_zero_i i), {ω | x t ω = y} := by
      intro t i
      refine Set.ext ?h
      intro ω
      apply trivialbiimpl
      case h.a =>
        intro mem1
        have xi : bit_i_is_zero i (x t ω) := by exact mem1
        have xi2: x t ω ∈ bitstring_zero_i i := by
          apply bitstring_zero_i_h2 (x t ω) i xi

        refine Iff.mpr Set.mem_iUnion ?_
        use (x t ω)
        refine Set.mem_iUnion_of_mem ?h.i rfl
        exact xi2

      case h.b =>
        intro mem2

        have c: ∃ y ∈ bitstring_zero_i i, ω ∈ ((fun (y : Bitstring n) => {ω | x t ω = y}) (y : Bitstring n)) := by
          refine Iff.mp bex_def ?_
          exact Iff.mp Set.mem_iUnion₂ mem2

        apply Exists.elim c
          (fun y yh =>
            have c1: y ∈ bitstring_zero_i i := by exact yh.left
            have c1b: (bit_i_is_zero i y) := by apply bitstring_zero_i_h y i c1
            have c2: ω ∈ { ω | x t ω = y } := by exact yh.right
            have c3: getBit (x t ω) i = false := by
              calc
                getBit (x t ω) i = getBit y i := by rw[c2]
                                   _ = false := by exact c1b
            by exact c3
          )

    have mr1 : ∀ t, ∀ i, MeasurableSet (⋃ y ∈ (bitstring_zero_i i), (fun y => {ω | x t ω = y}) y) := by
      intro t i
      apply MeasurableSet.iUnion
      intro b
      refine MeasurableSet.iUnion ?h.h
      intro _
      apply mr t b

    have mr2 : ∀ t, ∀ i, MeasurableSet {ω | bit_i_is_zero i (x t ω)} := by
      intro t i
      refine MeasurableSet.congr (mr1 t i) ?mr3
      simp[equiv t i]

    intro t
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.inter
    apply mx (t+1) (bitstring_i i)
    apply mr2 t i

-- Some helper lemmas about sets.

lemma trivial_intersect (a b : Set Ω) (d1: ∀ x ∈ a, x ∉ b) : a ∩ b = ∅ := by
  refine Set.eq_empty_of_forall_not_mem ?h
  intro x
  intro p
  have x_not_in_inter: x ∉ a ∩ b := by
    simp[(Set.inter_comm b a)]
    apply d1
  exact x_not_in_inter p

lemma trivial_intersect2 (a b : Set Ω) (d1: ∀ x ∈ a, x ∉ b) : b ∩ a = ∅ := by
  calc
    b ∩ a = a ∩ b := by exact Set.inter_comm b a
        _ = ∅ := by exact trivial_intersect a b d1

-- TODO: Explain what this lemma says.

lemma disjoint_flip_zero_events { n: ℕ+} (x : ℕ → Ω → Bitstring n) (rand_bits : ℕ → Ω → Bitstring n) (t:ℕ) :
  ∀ i j, i ≠ j →
  { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } ∩
  { ω | rand_bits (t+1) ω = bitstring_i j ∧ getBit (x t ω) j = false } = ∅ := by
    intro i j diff
    have d1: ∀ ω ∈ { ω | (rand_bits (t+1) ω = bitstring_i j) ∧ (getBit (x t ω) j = false) }, ¬ ω ∈ { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } := by
      intro ω p
      have bj1: (rand_bits (t+1) ω = bitstring_i j) ∧ (getBit (x t ω) j = false) := by
        exact p
      have bj2: rand_bits (t+1) ω = bitstring_i j := And.left bj1
      have bj3: rand_bits (t+1) ω ≠ bitstring_i i := by
        calc
          rand_bits (t+1) ω = bitstring_i j := by apply bj2
                          _ ≠ bitstring_i i := by apply bitstring_diff j i diff
      intro h
      have c1: rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false := by apply h
      have c2: rand_bits (t+1) ω = bitstring_i i := And.left c1
      exact bj3 c2
    apply trivial_intersect2 { ω | rand_bits (t+1) ω = bitstring_i j ∧ getBit (x t ω) j = false } { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } d1

-- A helper lemma about booleans.

lemma trivial_bool (p q : Prop) (p_true : p) (diff : ¬ (p ∧ q) ) : ¬q := by
  intro q_true
  have p_and_q: p ∧ q := And.intro p_true q_true
  exact diff p_and_q

-- A helper lemma for if-then-else statements.

lemma if_disjoint_add (p q : Prop) (diff : ¬ (p ∧ q)): ((if p ∨ q then 1 else 0) : ℝ)= (if p then 1 else 0) + (if q then 1 else 0) := by
  have case1: p → (if p ∨ q then 1 else 0 : ℝ) = (if p then 1 else 0) + (if q then 1 else 0) := by
    intro p1
    have not_q : ¬q := by apply trivial_bool p q p1 diff
    calc
      (if p ∨ q then 1 else 0 : ℝ) = 1 := by simp[p1]
                                 _ = (if p then 1 else 0) := by simp[p1]
                                 _ = (if p then 1 else 0) + (if q then 1 else 0) := by simp[not_q]
  have case2: ¬ p → (if p ∨ q then 1 else 0 : ℝ) = (if p then 1 else 0) + (if q then 1 else 0) := by
    intro p1
    calc
      (if p ∨ q then 1 else 0 : ℝ) = (if q then 1 else 0 : ℝ) := by simp[p1]
                                 _ = 0 + if q then 1 else 0 := by simp
                                 _ = (if p then 1 else 0) + (if q then 1 else 0) := by simp[p1]
  apply byCases
  apply case1
  apply case2

-- If a set has a member, then the set is not empty.

lemma trivial_set_mem (s : Set α) (mem : ∃ a, a ∈ s) : (s ≠ ∅) := by exact Set.Nonempty.ne_empty mem

-- An indicator function over disjoint events is the sum of two indicator functions.

lemma test_ind (a b : Set Ω) (disj : a ∩ b = ∅) (ω : Ω): (Set.indicator (a ∪ b) 1 ω : ℝ) = (Set.indicator a 1 ω) + (Set.indicator b (fun _ => 1) ω) := by
  have not_both: ¬(ω ∈ a ∧ ω ∈ b) := by
    intro h
    have in_int' : ∃ ω, ω ∈ a ∩ b := by exact Exists.intro ω h
    have int_not_empty : a ∩ b ≠ ∅ := by apply Set.Nonempty.ne_empty in_int'
    exact int_not_empty disj
  calc
    (Set.indicator (a ∪ b) 1 ω : ℝ) = if ω ∈ a ∪ b then 1 else 0 := by exact Set.indicator_apply (a ∪ b) 1 ω
                                  _ = if (ω ∈ a ∨ ω ∈ b) then 1 else 0 := by simp
                                  _ = (if ω ∈ a then 1 else 0) + (if ω ∈ b then 1 else 0) := by apply if_disjoint_add (ω ∈ a) (ω ∈ b) not_both
                                  _ = (Set.indicator a 1 ω) + (Set.indicator b (fun _ => 1) ω) := by exact rfl


def univ_to (m : Fin n) := { i : Fin n | i ≤ m }

lemma intersect_distr (s : Fin n → Set Ω) (s1 : Finset (Fin n)) (a : Fin n): (s a) ∩ (⋃ (i : Fin n) (_ : i ∈ s1), s i) = (⋃ (i : Fin n) (_ : i ∈ s1), (s a) ∩ (s i)) := by
  exact Set.inter_iUnion₂ (s a) fun i _ => s i

-- A proof by induction.
lemma test_ind2 (s : Fin n → Set Ω) (disj : ∀ i j, i ≠ j → s i ∩ s j = ∅) (ω : Ω) :
  ∀ u : Finset (Fin n), (Set.indicator (⋃ i ∈ u, s i) 1 ω = (∑ i ∈ u, Set.indicator (s i) (fun _ => 1) ω : ℝ)) := by
    intro u
    refine' Finset.induction_on' u _ _
    { calc
        (Set.indicator (⋃ (i : Fin n) (_ : i ∈ ∅), s i) 1 ω : ℝ)
        _ = 0 := by simp
        _ = ∑ i ∈ ∅, Set.indicator (s i) (fun x => 1) ω := by simp }
    { intro a s1 _ _
      intro a_not_in_s1
      intro indhyp
      have rw0: ∀ i ∈ s1, (s a) ∩ (s i) = ∅ := by
        intro i
        intro i_in_s1
        have a_neq_i: a ≠ i := by exact Ne.symm (ne_of_mem_of_not_mem i_in_s1 a_not_in_s1)
        apply disj a i a_neq_i
      have rw1: (⋃ (i : Fin n) (_ : i ∈ insert a s1), s i) = (⋃ (i : Fin n) (_ : i ∈ {a} ∪ s1), s i) := by simp
      have rw2: (⋃ (i:Fin n) (_ : i ∈ {a} ∪ s1), s i) = ((⋃ (i:Fin n) (_ : i ∈ ({a} : Finset _)), s i) ∪ (⋃ (i:Fin n) (_ : i ∈ s1), s i)) := by
        exact set_biUnion_union {a} s1 fun x => s x
      have rw3: (s a) ∩ (⋃ (i : Fin n) (_ : i ∈ s1), s i) = ∅ := by
        calc
          (s a) ∩ (⋃ (i : Fin n) (_ : i ∈ s1), s i)
            = (⋃ (i : Fin n) (_ : i ∈ s1), (s a) ∩ (s i)) := by
              apply intersect_distr
          _ = (⋃ (i : Fin n) (_ : i ∈ s1), ∅) := by exact Set.iUnion₂_congr rw0
          _ = ∅ := by simp
      calc
        (Set.indicator (⋃ (i : Fin n) (_ : i ∈ insert a s1), s i) 1 ω : ℝ) = Set.indicator (⋃ (i:Fin n) (_ : i ∈ {a} ∪ s1), s i) 1 ω := by simp[rw1]
                                                                         _ = Set.indicator ((⋃ (i:Fin n) (_ : i ∈ ({a} : Finset _)), s i) ∪ (⋃ (i:Fin n) (_ : i ∈ s1), s i)) 1 ω := by simp[rw2]
                                                                         _ = Set.indicator ((s a) ∪ (⋃ (i:Fin n) (_ : i ∈ s1), s i)) 1 ω := by simp
                                                                         _ = (Set.indicator (s a) 1 ω) + Set.indicator ((⋃ (i:Fin n) (_ : i ∈ s1), s i)) (fun _ => 1) ω := by
                                                                            apply test_ind
                                                                            apply rw3
                                                                         _ = (Set.indicator (s a) 1 ω) + ∑ i ∈ s1, Set.indicator (s i) (fun x => 1) ω := by
                                                                              exact congrArg (HAdd.hAdd (Set.indicator (s a) 1 ω)) indhyp
                                                                         _ = (Set.indicator (s a) 1 ω) + ∑ i ∈ s1, Set.indicator (s i) (fun x => 1) ω := by simp
                                                                         _ = ∑ i ∈ insert a s1, Set.indicator (s i) (fun x => 1) ω := by
                                                                              exact Eq.symm (sum_insert a_not_in_s1)
    }

-- This is cumbersome...

lemma test_ind3 (s : Fin n → Set Ω) (disj : ∀ i j, i ≠ j → s i ∩ s j = ∅) :
  (fun ω => (Set.indicator (⋃ i : Fin n, s i) 1 ω : ℝ)) = (fun ω => (∑ i, Set.indicator (s i) (fun _ => 1) ω : ℝ)) := by
    have step: ∀ ω : Ω, ((Set.indicator (⋃ i, s i) 1) ω : ℝ) = (∑ i, Set.indicator (s i) (fun _ => 1) ω)  := by
      intro ω
      let zero_to_n : Finset (Fin n) := Finset.univ
      have ind_eq: (⋃ i, s i) = (⋃ (i : Fin n) (_ : i ∈ zero_to_n), s i) := by
        refine Set.ext ?h
        intro x
        have d1:  x ∈ (⋃ (i : Fin n), s i) → x ∈ (⋃ (i : Fin n) (_ : i ∈ zero_to_n), s i) := by
          intro x_mem
          have exists_i : ∃ i : Fin n, x ∈ s i := by exact Iff.mp Set.mem_iUnion x_mem
          have fa: ∀ i : Fin n, i ∈ zero_to_n := by exact fun i => mem_univ i
          have exists2 : ∃ i, i ∈ zero_to_n ∧ x ∈ s i := by
            apply Exists.elim exists_i (fun i x_in_si =>
              have i_in_zero_to_n: i ∈ zero_to_n := by simp[fa]
              Exists.intro i (And.intro i_in_zero_to_n x_in_si))
          refine Iff.mpr Set.mem_iUnion₂ ?_
          exact Iff.mpr bex_def exists2

        have d2: x ∈ (⋃ (i : Fin n) (_ : i ∈ zero_to_n), s i) → x ∈ (⋃ (i : Fin n), s i) := by
          intro a
          simp_all only [ne_eq, Set.mem_iUnion, mem_univ, Set.iUnion_true, implies_true, zero_to_n]

        exact { mp := d1, mpr := d2 }

      calc
        ((Set.indicator (⋃ i : Fin n, s i) 1) ω : ℝ) = (Set.indicator (⋃ (i : Fin n) (_ : i ∈ Finset.univ), s i) 1) ω := by simp[ind_eq]
                                                   _ = (∑ i ∈ Finset.univ, Set.indicator (s i) (fun _ => 1) ω) := by apply (test_ind2 s disj ω)
                                                   _ = (∑ i, Set.indicator (s i) (fun _ => 1) ω) := by exact rfl
    simp[step]


lemma meas_le_meas (meas1 : MeasurableSet[m1] s) (l : m1 ≤ m2) : MeasurableSet[m2] s := by exact l s meas1

lemma trivial_id (f g: Ω → ℝ)(id : f = g) (t : ℕ) : μ[f|𝒢 t] = μ[ g | 𝒢 t] := by
  exact congrArg (condexp (↑(𝒢 t)) μ) id

lemma trivial_id2 (f : Fin n → Ω → ℝ) (t : ℕ) : μ[ (fun ω => (∑ i, f i ω)) | 𝒢 t ] = μ[ ∑ i, f i | 𝒢 t ] := by
  refine trivial_id (fun ω => ∑ i : Fin n, f i ω) (∑ i : Fin n, f i) ?id t
  exact Eq.symm (sum_fn univ fun c => f c)

lemma congr_ae_finsum (f g : Fin n → Ω → ℝ) (h : ∀ i, μ[ f i | m ] =ᵐ[μ] μ[ g i | m ] ) : ∑ i, μ[  f i | m ] =ᵐ[μ] ∑ i, μ[  g i | m ] := by
  refine eventuallyEq_sum ?hs
  simp[h]

-- If f is m-measurable, then it can be taken out of the expectation.

lemma my_condexp_of_stronglyMeasurable [IsFiniteMeasure μ] (f : Ω → ℝ) (int_f : Integrable f μ) (hm : m ≤ m0) (fm : StronglyMeasurable[m] f) : μ[ f | m ] =ᵐ[μ] f := by
  have a: μ[ f | m ] = f := by

    apply condexp_of_stronglyMeasurable hm fm int_f
  exact Iff.mp Filter.Germ.coe_eq (congrArg Filter.Germ.ofFun a)

-- Linearity of conditional expectation.
lemma my_condexp_linear (f : Fin n → Ω → ℝ) (hf : ∀i, Integrable (f i) μ) : ∑ i, μ[ f i | m ] =ᵐ[μ] μ[ ∑ i, f i | m ] := by
  exact Filter.EventuallyEq.symm (condexp_finset_sum fun i _ => hf i)
  --exact Filter.EventuallyEq.symm (condexp_finset_sum (fun i a => hf i) m)

lemma bool_ind_flip (f : Ω → Bool) : { ω : Ω | f ω = false }ᶜ = { ω : Ω | f ω = true } := by
  refine Set.ext ?h
  have d1: ∀ (x : Ω), x ∈ {ω | f ω = false}ᶜ → x ∈ {ω | f ω = true} := by
    intro x x_not_false
    have d1a: ¬ (f x = false) := by exact x_not_false
    have d1b: f x = true := by simp[d1a]
    exact d1b
  have d2: ∀ (x : Ω), x ∈ {ω | f ω = true} → x ∈ {ω | f ω = false}ᶜ := by
    intro x x_true
    have d2a: f x = true := by exact x_true
    have d2b: ¬ (f x = false) := by simp[d2a]
    exact d2b
  exact fun x => { mp := d1 x, mpr := d2 x }

-- Utility functions involving indicator functions.

lemma bool_ind_to_real (f : Ω → Bool) : ∀ω, ({ x : Ω | f x = true }.indicator const_one ω) = bool_to_real (f ω) := by
  intro ω
  have d1: (f ω = true) → ({ x : Ω | f x }.indicator 1 ω) = bool_to_real (f ω) := by
    intro f_true
    calc
      ({ x : Ω | f x = true }.indicator 1 ω) = 1 := by simp[f_true]
                                           _ = bool_to_real true := by simp[bool_to_real]
                                           _ = bool_to_real (f ω) := by simp[f_true]
  have d2: ¬ (f ω = true) → ({ x : Ω | f x = true }.indicator 1 ω) = bool_to_real (f ω) := by
    intro f_false
    calc
      ({ x : Ω | f x = true }.indicator 1 ω) = 0 := by simp[f_false]
                                           _ = bool_to_real false := by simp[bool_to_real]
                                           _ = bool_to_real (f ω) := by simp[f_false]
  apply byCases
  apply d1
  apply d2

lemma bool_ind_to_real_compl (f : Ω → Bool)
  : ∀ ω, { x : Ω | (f x) = false }.indicator const_one ω = (bool_to_real (¬ (f ω))) := by
  let not_f : Ω → Bool := (fun ω => (decide (¬(f ω))))
  intro ω
  calc
    { x : Ω | (f x) = false }.indicator const_one ω
    _ = { x : Ω | (¬ (not_f x)) = false }.indicator const_one ω := by
      refine set_indicator_congr ?_ const_one ω
      simp
      simp_all only [Bool.not_eq_true, Bool.decide_eq_false, Bool.not_eq_true', not_f]

    _ = { x : Ω | not_f x = true }.indicator const_one ω := by simp
    _ = bool_to_real (not_f ω) := by apply bool_ind_to_real not_f ω
    _ = bool_to_real (¬ (f ω)) := by exact rfl

lemma bool_ind_to_real_compl2 (f : Ω → Bool)
  : ∀ ω, { x : Ω | (f x) = false }.indicator const_one ω = 1 - (bool_to_real (f ω)) := by
  intro ω
  calc
    { x : Ω | (f x) = false }.indicator const_one ω = (bool_to_real (¬ (f ω))) := by apply bool_ind_to_real_compl
                                                  _ = 1 - (bool_to_real (f ω)) := by apply btr_rev (f ω)

-- Some utility functions involving conditional expectation. Pointwise equality implies same conditional expectation.



lemma my_condexp_ineq0
    (f g : Ω → ℝ)
    (int_g : Integrable g μ)
    (int_f : Integrable f μ)
    (a : g ≤ f) : ∀ (s : Set Ω), MeasurableSet s → μ s < ∞ → ∫ (x : Ω) in s, g x ∂μ ≤ ∫ (x : Ω) in s, f x ∂μ :=  by
      intro s _ _
      apply integral_mono
      exact Integrable.integrableOn int_g
      exact Integrable.integrableOn int_f
      exact a

lemma my_condexp_ineq0b
  (f g : Ω → ℝ)
  (int_g : Integrable g μ) (int_f : Integrable f μ) (a : f ≥ g) : f ≥ᵐ[μ] g := by
    refine ae_le_of_forall_setIntegral_le int_g int_f ?_
    exact fun s a_1 a_2 => my_condexp_ineq0 (fun x => f x) (fun x => g x) int_g int_f a s a_1 a_2

lemma my_condexp_ineq
  (f g : Ω → ℝ)
  (int_g : Integrable g μ) (int_f : Integrable f μ) (a : g ≤ f) : μ[g|m] ≤ᵐ[μ] μ[f|m] := by
  have m1: g ≤ᵐ[μ] f := by
    refine ae_le_of_forall_setIntegral_le int_g int_f ?_
    exact fun s a_1 a_2 => my_condexp_ineq0 (fun x => f x) (fun x => g x) int_g int_f a s a_1 a_2
  apply (condexp_mono int_g int_f m1)

lemma my_rev_condexp_ineq
  (g f : Ω → ℝ)
  (int_g : Integrable g μ) (int_f : Integrable f μ) (a : g ≥ f) : μ[g|m] ≥ᵐ[μ] μ[f|m] := by
  have a2: f ≤ g := by simp[a]
  have rev: μ[f|m] ≤ᵐ[μ] μ[g|m] := by simp[my_condexp_ineq g f int_f int_g a2]
  exact rev

lemma my_condexp_sub
  (f g h : Ω → ℝ) (a : g =ᵐ[μ] f) : g - h =ᵐ[μ] f - h := by
    have h: h =ᵐ[μ] h := by apply Filter.EventuallyEq.refl
    apply Filter.EventuallyEq.sub a h

lemma condexp_meas_smul (f : Ω → ℝ) (f_int : Integrable f μ) (s_meas: MeasurableSet[m] s) : μ[ s.indicator f | m] =ᵐ[μ] (s.indicator (μ[f | m])) := by
  refine condexp_indicator f_int s_meas

lemma condexp_move_out_const [IsFiniteMeasure μ](sm : m ≤ m0) (f ε : Ω → ℝ) (f_int: Integrable f μ) (c : ℝ) : μ[ (f - (fun _ => c)) | m]  =ᵐ[μ] μ[ f | m] - (fun _ => c) := by
  have const_int : Integrable (fun _ => c) μ := by exact integrable_const c
  calc
    μ[ f - (fun _ => c) | m]
    _ =ᵐ[μ] μ[ f | m] - μ[ fun _ => c | m] := by simp[condexp_sub f_int const_int]
    _ =ᵐ[μ] μ[ f | m] - (fun _ => c) := by rw[condexp_const sm c]


lemma trivial_mult (p : ℝ) (a : ∀ ω, f ω = g ω) : p • f = p • g := by
  refine Eq.symm (funext ?h)
  simp[a]

lemma trivial_sum_mult (p : ℝ) (f : Fin n → Ω → ℝ) : ∀ ω, (p • ∑ i, f i) ω = (∑ i, (p • (f i) )) ω := by
  intro ω
  calc
    (p • ∑ i, f i) ω = p • ∑ i, f i ω := by simp
                   _ = ∑ i, p • (f i ω) := by exact smul_sum
                   _ = (∑ i, (p • (f i) )) ω := by simp



lemma my_ae_condexp_takeout_const (f g : Ω → ℝ) (int_f : Integrable f μ) (int_g : Integrable g μ) (mh : m ≤ m0) (h : StronglyMeasurable[m] f):
  (condexp m μ (f-g)) =ᶠ[ae μ] f - condexp m μ g := by
  calc
    condexp m μ (f - g) =ᶠ[ae μ] condexp m μ f - condexp m μ g := by
      refine condexp_sub int_f int_g
    _ =ᶠ[ae μ] f - condexp m μ g := by
      refine my_condexp_sub f (condexp m μ f) (condexp m μ g) ?a
      refine my_condexp_of_stronglyMeasurable f int_f ?a.hm ?a.fm
      exact mh
      exact h

lemma prob_flip_zero_bit_event

  {n : ℕ+}
  (x : ℕ → Ω → Bitstring n) (rand_bits : ℕ → Ω → Bitstring n) --[CompleteSpace ℕ] [NormedAddCommGroup ℕ] [NormedSpace ℝ ℕ]
  (m2 : mut_prob μ n rand_bits)
  -- We are assuming that the mutation operator is independent on which search point it has been applied to.
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (x t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (x t ω) i = false }.indicator const_one | 𝒢 t] )
  (int1 : ∀ t, ∀ i, Integrable (fun ω => Set.indicator {ω | getBit (x t ω) i = false} const_one ω) μ)
  (int2 : ∀ t : ℕ, ∀ (i : Fin n), i ∈ univ → Integrable (Set.indicator { ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (x t ω) i = false)} (fun _ => (1:ℝ))) μ)
  (int3 : ∀ t, ∀ (i : Fin n), i ∈ univ → Integrable (ENNReal.toReal (p1 n) • Set.indicator {ω | getBit (x t ω) i = false} const_one) μ)
  --(int3 : ∀ t,  ∀ (i : Fin n), Integrable (fun ω => Set.indicator {ω | getBit (x t ω) i = false} const_one ω) \mu)
 : ∀ t : ℕ, μ[ (flip_zero_bit_events x rand_bits t).indicator 1 | 𝒢 t ] =ᵐ[μ] μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) | 𝒢 t] := by
    intro t

    have rw1a: ∀ (t:ℕ), (fun ω => ((Set.indicator (⋃ i : Fin n, { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false })) 1 ω : ℝ) ) =
                        (fun ω => (∑ i, (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } 1 ω) : ℝ) ) := by
                          intro t
                          apply test_ind3 (fun i => { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false })
                                          (disjoint_flip_zero_events x rand_bits t)

    have om_h ( p : ℝ≥0∞) : μ[ p.toReal • ∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one | 𝒢 t] =ᵐ[μ] μ[p.toReal • (fun ω =>  n - (onemax (x t ω))) | 𝒢 t] := by
      have ind_m (ω : Ω) : (∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) ω = (n - onemax (x t ω)) := by
        calc
          (∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) ω

              = ∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one ω := by simp

            _ = ∑ i, (1 - bool_to_real (((getBit (x t ω) i))))  := by
                refine Fintype.sum_congr _ _ (fun i => (bool_ind_to_real_compl2 (fun z => getBit (x t z) i) ω))

            _ = n - ∑ i, bool_to_real (((getBit (x t ω) i))) := by simp

            _ = n - onemax (x t ω) := by simp[onemax]

      have ind_m' (ω : Ω) : p.toReal • ((∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) ω) = p.toReal • (n - onemax (x t ω)) := by
        exact congrArg (HSMul.hSMul (ENNReal.toReal p)) (ind_m ω)

      have ind_m2: μ[ p.toReal • (∑ i : Fin n, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) | 𝒢 t] =ᵐ[μ] μ[p.toReal • (fun ω =>  (n - onemax (x t ω))) | 𝒢 t] := by
        refine my_condexp_add_h2
          (p.toReal • (∑ i : Fin n, { ω : Ω | getBit (x t ω) i = false }.indicator const_one))
          (p.toReal • (fun ω =>  (n - onemax (x t ω)))) ?_
        intro ω
        calc
          (ENNReal.toReal p • ∑ i : Fin n, Set.indicator {ω | getBit (x t ω) i = false} const_one) ω
                = p.toReal • (∑ i, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) ω := by simp
              _ = (p.toReal • (n - onemax (x t ω))) := by apply ind_m' ω
              _ = (p.toReal • (fun ω =>  (n - onemax (x t ω)))) ω := by exact rfl

      exact ind_m2

    calc
      μ[ (flip_zero_bit_events x rand_bits t).indicator 1 | 𝒢 t ]

          = μ[ (⋃ i, { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false }).indicator 1 | 𝒢 t] := by exact rfl

        _ = μ[ (fun ω => (⋃ i, { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false }).indicator 1 ω) | 𝒢 t] := by exact rfl

        _ = μ[ (fun ω => (Set.indicator (⋃ i : Fin n, { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false })) 1 ω) | 𝒢 t] := by exact rfl

        _ = μ[ (fun ω => (∑ i, (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } 1 ω) : ℝ)) | 𝒢 t] := by
              apply trivial_id (fun ω => (Set.indicator (⋃ i : Fin n, { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false })) 1 ω)
                               (fun ω => (∑ i : Fin n, (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } 1 ω)))
                               (rw1a t)

        _ = μ[ (fun ω => (∑ i, (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } (fun _ => (1:ℝ)) ω))) | 𝒢 t] := by exact rfl

        _ = μ[ (∑ i, (fun ω => (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } (fun _ => (1:ℝ)) ) ω)) | 𝒢 t] := by
            exact trivial_id2 (fun i ω => Set.indicator {ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false} (fun _ => 1) ω) t

        _ = μ[ (∑ i, (Set.indicator { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } (fun _ => (1:ℝ)) ) ) | 𝒢 t] := by exact rfl

        _ =ᵐ[μ] ∑ i, μ[ { ω : Ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false }.indicator 1 | 𝒢 t] := by
              apply condexp_finset_sum
              apply int2

        _ =ᵐ[μ] ∑ i, (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = bitstring_i i})) • μ[ { ω : Ω | getBit (x t ω) i = false }.indicator 1 | 𝒢 t] := by
              refine eventuallyEq_sum ?hs
              exact fun i _ => indep_mut t (bitstring_i i) i

        _ =ᵐ[μ] ∑ i, (ENNReal.toReal (p1 n)) • μ[ { ω : Ω | getBit (x t ω) i = false }.indicator 1 | 𝒢 t] := by
              refine eventuallyEq_sum ?hs2
              exact (fun i _ =>
                have simp_i: ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = bitstring_i i}) = ENNReal.toReal (p1 n) := by
                  apply congrArg ENNReal.toReal _
                  apply prob_mutate_bitstring_single n rand_bits m2
                by exact
                  Iff.mp Filter.Germ.coe_eq
                    (congrArg Filter.Germ.ofFun
                      (congrFun (congrArg HSMul.hSMul simp_i)
                        (μ[Set.indicator {ω | getBit (x t ω) i = false} 1| 𝒢 t])))
                )

        _ =ᵐ[μ] ∑ i, μ[ (ENNReal.toReal (p1 n)) • { ω : Ω | getBit (x t ω) i = false }.indicator 1 | 𝒢 t] := by
              refine eventuallyEq_sum ?hs_3
              intro i a
              apply Filter.EventuallyEq.symm
              apply condexp_smul (ENNReal.toReal (p1 n)) (Set.indicator {ω | getBit (x t ω) i = false} 1)

        _ =ᵐ[μ] μ[ (∑ i : Fin n, (ENNReal.toReal (p1 n)) • ({ ω : Ω | getBit (x t ω) i = false }.indicator const_one)) | 𝒢 t] := by
              apply Filter.EventuallyEq.symm
              apply (condexp_finset_sum ?hf33)
              apply (int3 t)

        _ =ᵐ[μ] μ[  (ENNReal.toReal (p1 n)) • (∑ i : Fin n, { ω : Ω | getBit (x t ω) i = false }.indicator const_one) | 𝒢 t] := by
              refine
                Filter.EventuallyEq.symm
                  (my_condexp_add_h2
                    (ENNReal.toReal (p1 n) • (∑ i : Fin n, (Set.indicator {ω | getBit (x t ω) i = false} const_one)))
                    (∑ i : Fin n, (ENNReal.toReal (p1 n) • (Set.indicator {ω | getBit (x t ω) i = false} const_one)))
                    ?aaa)
              intro ω
              apply trivial_sum_mult (ENNReal.toReal (p1 n)) (fun i => fun ω => (Set.indicator {ω | getBit (x t ω) i = false} const_one) ω) ω

--
        _ =ᵐ[μ] μ[(ENNReal.toReal (p1 n)) • (fun ω =>  (n - onemax (x t ω))) | 𝒢 t] := by
              apply om_h (p1 n)

-- If two functinos f and g are almost everywhere equal and s is a measurable set, then the indicator variables with
-- respect to s and f and g are also ae equal.

lemma condexp_ind_ee (_ : MeasurableSet s) (f g : Ω → ℝ) (a: f =ᵐ[μ] g) : (s.indicator f) =ᵐ[μ] (s.indicator g) := by
  exact Filter.EventuallyEq.indicator a

-- A variant of the law of total probability

lemma my_law_of_total_probability0
  (f g : Ω → ℝ)
  (s : Set Ω)
  : ∀ ω, (f + g) ω  =  ((s.indicator f) + (sᶜ.indicator f) + g) ω := by
    have ind_sep: ∀ ω, f ω = ((s.indicator f) + (sᶜ.indicator f)) ω := by
      intro ω
      simp[Set.indicator_self_add_compl s f]
    intro ω
    calc
        (f + g) ω = (f ω + g ω) := by simp
                _ = (Set.indicator s f + Set.indicator sᶜ f) ω + g ω := by
                  exact congrFun (congrArg HAdd.hAdd (ind_sep ω)) (g ω)
                _ = ((Set.indicator s f + Set.indicator sᶜ f) + g) ω := by simp

-- Another variant of the law of total probability.

lemma my_law_of_total_probability2
  (f g : Ω → ℝ)
  (s : Set Ω)
  : μ[ f + g | 𝒢 t] =ᵐ[μ] μ[ (s.indicator f) + (sᶜ.indicator f) + g | 𝒢 t] := by
  calc
    μ[ f + g | 𝒢 t] =ᵐ[μ] μ[ (s.indicator f) + (sᶜ.indicator f) + g | 𝒢 t] := by
                        refine my_condexp_add_h2 (f+g) ((s.indicator f) + (sᶜ.indicator f) + g) ?_
                        apply my_law_of_total_probability0


-- We now want to analyse the drift

lemma trivial_calc (f : Ω → ℝ) : μ[f|m] ≥ᵐ[μ] μ[f|m] := by
  calc
    μ[f|m] =ᵐ[μ] μ[f|m] := by exact my_condexp_add_h2 f f (congrFun rfl)
         _ ≥ᵐ[μ] μ[f|m] := by exact Filter.EventuallyLE.rfl
         _ =ᵐ[μ] μ[f|m] := by exact my_condexp_add_h2 f f (congrFun rfl)

lemma my_ind_eq (s:Set Ω) (u v : Ω → ℝ) (m_cond : ∀ ω ∈ s, u ω = v ω) : ∀ ω, (s.indicator u) ω = (s.indicator v) ω := by
  intro ω
  calc
    (s.indicator u) ω = if ω ∈ s then u ω else 0 := by exact rfl
                    _ = if ω ∈ s then v ω else 0 := by exact ite_congr rfl (m_cond ω) (congrFun rfl)

-- Helper lemma for if-then-else expressions.

lemma if_then_else_bound (a b : ℝ) (ageb: a ≥ b) (p : Prop) : (if p then a else c) ≥ (if p then b else c) := by
  have c1: p → (if p then a else c) ≥ (if p then b else c) := by
    intro p_true
    calc
      (if p then a else c) = a := by simp[p_true]
                         _ ≥ b := by simp[ageb]
                         _ = if p then b else c := by simp[p_true]
  have c2: (¬p) → ((if p then a else c) ≥ (if p then b else c)) := by
    intro p_false
    calc
      (if p then a else c) = c := by simp[p_false]
                         _ = (if p then b else c) := by simp[p_false]
                         _ ≥ (if p then b else c) := by simp[p_false]

  apply byCases c1 c2

lemma if_then_else_bound2 (a b c : ℝ) (p : Prop) (ageb: p → a ≥ b ) : (if p then a else c) ≥ (if p then b else c) := by
  have c1: p → (if p then a else c) ≥ (if p then b else c) := by
    intro p_true
    calc
        (if p then a else c) = a := by simp[p_true]
                           _ ≥ b := by simp[ageb p_true]
                           _ = if p then b else c := by simp[p_true]
  have c2: (¬p) → ((if p then a else c) ≥ (if p then b else c)) := by
      intro p_false
      calc
        (if p then a else c) = c := by simp[p_false]
                           _ = (if p then b else c) := by simp[p_false]
                           _ ≥ (if p then b else c) := by simp[p_false]

  apply byCases c1 c2

lemma add_ge_add_left (g : b ≥ c) (a : ℝ)  : a + b ≥ a + c := by exact add_le_add_left g a

lemma my_mult_geq  (a b c d : ℝ) (ageqb : a ≥ b) (cpos : c ≥ 0) : c * a + d ≥ c * b + d:= by
  simp[mul_le_mul_of_nonneg_left ageqb cpos]

def const_zero : Ω → ℝ := (fun _ => 0 )

  --
lemma my_int_sum (f g : Ω → ℝ) (int_g : Integrable g μ) (int_f : Integrable f μ) : Integrable (f+g) μ := by
  exact Integrable.add int_f int_g

lemma integrable_sub (f g : Ω → ℝ) (int_f : Integrable f μ) (int_g : Integrable g μ) : Integrable (f-g) μ := by
  exact Integrable.sub int_f int_g

lemma measurable_bit_from_measurable_vector
  (f : Ω → Bitstring n)
  (fm : Measurable f)
  (i : Fin n) :
  MeasurableSet { ω | getBit (f ω) i = false } := by
    let bit_i_false := { y | getBit y i = false }
    have fmeas : ∀y, MeasurableSet {ω | f ω = y} := by
      intro y
      refine measurableSet_eq_fun_of_countable fm ?hg
      exact measurable_const
    have repr_dir1 : ∀ω', ω' ∈ { ω | getBit (f ω) i = false } → ω' ∈ (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      intro ω' mem1
      exact Set.mem_biUnion mem1 rfl
    have repr_dir2 : ∀ω', ω' ∈ (⋃ y ∈ bit_i_false, {ω | f ω = y }) → ω' ∈ { ω | getBit (f ω) i = false } := by
      intro ω' mem1
      have mem1: ∃y ∈ bit_i_false, ω' ∈ {ω | f ω = y } := by
        exact trivial_memIunion (fun p => {ω | f ω = p}) bit_i_false mem1
      exact Exists.elim mem1
        (fun y yh =>
          calc
            getBit (f ω') i = getBit y i := by rw[yh.right]
                              _ = false := by exact yh.left)
    have repr: { ω | getBit (f ω) i = false } = (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      exact Set.Subset.antisymm repr_dir1 repr_dir2
    have repr_meas: MeasurableSet (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      refine MeasurableSet.biUnion ?hs ?h
      exact Set.to_countable bit_i_false
      intro y _
      apply fmeas y

    exact MeasurableSet.congr repr_meas (id repr.symm)

lemma measurable_bit_from_measurable_vector_b
  (f : Ω → Bitstring n)
  (fm : Measurable f)
  (i : Fin n) :
  MeasurableSet { ω | getBit (f ω) i = false } := by
    let bit_i_false := { y | getBit y i = false }
    have fmeas : ∀y, MeasurableSet {ω | f ω = y} := by
      intro y
      refine measurableSet_eq_fun_of_countable fm ?hg
      exact measurable_const
    have repr_dir1 : ∀ω', ω' ∈ { ω | getBit (f ω) i = false } → ω' ∈ (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      intro ω' mem1
      exact Set.mem_biUnion mem1 rfl
    have repr_dir2 : ∀ω', ω' ∈ (⋃ y ∈ bit_i_false, {ω | f ω = y }) → ω' ∈ { ω | getBit (f ω) i = false } := by
      intro ω' mem1
      have mem1: ∃y ∈ bit_i_false, ω' ∈ {ω | f ω = y } := by
        exact trivial_memIunion (fun p => {ω | f ω = p}) bit_i_false mem1
      exact Exists.elim mem1
        (fun y yh =>
          calc
            getBit (f ω') i = getBit y i := by rw[yh.right]
                          _ = false := by exact yh.left)
    have repr: { ω | getBit (f ω) i = false } = (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      exact Set.Subset.antisymm repr_dir1 repr_dir2
    have repr_meas: MeasurableSet (⋃ y ∈ bit_i_false, {ω | f ω = y }) := by
      refine MeasurableSet.biUnion ?hs ?h
      exact Set.to_countable bit_i_false
      intro y _
      apply fmeas y

    exact MeasurableSet.congr repr_meas (id repr.symm)

lemma measurable_bit_from_measurable_vector2
  (f : Ω → Bitstring n)
  (fm : Measurable f)
  (i : Fin n) :
  Measurable (fun ω => getBit (f ω) i) := by
    have inv_set : {ω | getBit (f ω) i = false} = ((fun ω => getBit (f ω) i) ⁻¹' {true})ᶜ  := by
      refine Set.ext ?h
      intro ω'
      have d1: ω' ∈ {ω | getBit (f ω) i = false} → ω' ∈ ((fun ω => getBit (f ω) i) ⁻¹' {true})ᶜ := by
        intro i_false
        have c1: getBit (f ω') i = false := by exact i_false
        simp[c1]
      have d2: ω' ∈ ((fun ω => getBit (f ω) i) ⁻¹' {true})ᶜ → ω' ∈ {ω | getBit (f ω) i = false} := by
        intro not_compl
        have c3: getBit (f ω') i = false := by exact Bool.eq_false_iff.mpr not_compl
        simp[c3]
      apply trivialbiimpl _ _ d1 d2
    refine measurable_to_countable' ?h2
    intro x
    match x with
    | false => apply measurable_bit_from_measurable_vector f fm i
    | true =>
        refine MeasurableSet.of_compl ?h3
        apply MeasurableSet.congr (measurable_bit_from_measurable_vector_b f fm i)
        apply inv_set


lemma cond_lb (p : Bool) : 0 ≤ cond p (1:ℝ) 0 :=
  match p with
  | true => calc
      0 ≤ 1 := by simp
      _ = cond true (1:ℝ) 0 := by simp
  | false => calc
      0 ≤ 0 := by simp
      _ = cond false (1:ℝ) 0 := by simp

lemma cond_ub (p : Bool) (a b : ℝ) : (cond p a b) ≤ max a b :=
  match p with
  | true => calc cond true a b ≤ max a b := by exact le_max_left a b
  | false => calc cond false a b ≤ max a b := by exact le_max_right a b

lemma cond_ub2 (p : Bool) : |(cond p (1:ℝ) 0)| ≤ |1| := by
  calc
    |cond p (1:ℝ) 0| = cond p (1:ℝ) 0 := by
                                            refine abs_eq_self.mpr ?_
                                            apply cond_lb
                   _ ≤ max (1:ℝ) 0 := by apply cond_ub p
                   _ = 1 := by simp
                   _ = |1| := by simp

lemma nub (a b : ℝ) (a_leq_b : |a| ≤ |b|) : ‖a‖ ≤ ‖b‖ := by
  refine HasSolidNorm.solid ?_
  apply a_leq_b

lemma int_comp_bool_to_real_f [IsFiniteMeasure μ](f : Ω → Bool) (fm_m : Measurable f) : Integrable (fun ω => bool_to_real (f ω)) μ := by

  have intg: Integrable const_one μ := by exact integrable_const (1:ℝ)

  have sm00: Measurable bool_to_real := by
    exact measurable_from_top
  have sm0: Measurable (fun ω => bool_to_real (f ω)) := by
    apply Measurable.comp' sm00 fm_m

  have sm1: StronglyMeasurable (fun ω => bool_to_real (f ω)) := by
    exact meas_to_strongly_meas (fun ω => bool_to_real (f ω)) sm0
  have sm3: AEStronglyMeasurable (fun ω => bool_to_real (f ω)) μ := by
    exact StronglyMeasurable.aestronglyMeasurable sm1

  apply Integrable.mono intg
  apply sm3

  apply Filter.univ_mem'
  intro ω
  calc
    ‖bool_to_real (f ω)‖ = ‖cond (f ω) (1:ℝ) 0‖ := by exact rfl
                       _ ≤ ‖(1:ℝ)‖ := by
                              apply nub
                              apply cond_ub2
                       _ = ‖const_one ω‖ := by exact rfl

lemma int_onemax_x (x : Ω → Bitstring n) (mi : ∀ i, Measurable fun ω => getBit (x ω) i) (fm_i : IsFiniteMeasure μ) : Integrable (fun ω => onemax (x ω)) μ := by
  have om_sum_int: Integrable (fun ω => ∑ i, bool_to_real (getBit (x ω) i)) μ := by
    refine integrable_finset_sum univ ?hf
    intro i _
    apply int_comp_bool_to_real_f (fun ω => getBit (x ω) i)
    apply mi i

  apply Integrable.congr om_sum_int
  exact ae_eq_refl fun ω => ∑ i : Fin n, bool_to_real (getBit (x ω) i)

-- NB! This is very specific to discrete search spaces!

lemma my_strongly_meas_comp (x : Ω → Bitstring n) (xm : Measurable[m] x) (f : Bitstring n → ℝ) (fm : Measurable f)
  : StronglyMeasurable[m] (fun ω => f (x ω)) := by
    refine meas_to_strongly_meas (fun ω => f (x ω)) ?fm
    apply Measurable.comp'
    exact fm
    exact xm

lemma my_strongly_meas_comp_general
  (State : Type) [MeasurableSpace State]
  (x : Ω → State) (xm : Measurable[m] x) (f : State → ℝ) (fm : Measurable f)
  : StronglyMeasurable[m] (fun ω => f (x ω)) := by
    refine meas_to_strongly_meas (fun ω => f (x ω)) ?fm
    apply Measurable.comp'
    exact fm
    exact xm


lemma ind_const_one_mul (a b : Set Ω) (ω : Ω)
  : (a ∩ b).indicator const_one ω = a.indicator const_one ω * b.indicator const_one ω :=
  have case1: ω ∈ (a ∩ b) → (a ∩ b).indicator const_one ω = a.indicator const_one ω * b.indicator const_one ω := by
    intro in_inter
    have ina : ω ∈ a := by exact Set.mem_of_mem_inter_left in_inter
    have inb : ω ∈ b := by exact Set.mem_of_mem_inter_right in_inter
    calc
      Set.indicator (a ∩ b) const_one ω = if ω ∈ (a ∩ b) then const_one ω else 0 := by apply Set.indicator_apply
                                      _ = const_one ω := by exact if_pos in_inter
                                      _ = 1 := by exact rfl
                                      _ = 1 * 1 := by linarith
                                      _ = (const_one ω) * (const_one ω) := by exact rfl
                                      _ = a.indicator const_one ω * b.indicator const_one ω := by simp[ina,inb]

  have case2a: ω ∉ a → (a ∩ b).indicator const_one ω = a.indicator const_one ω * b.indicator const_one ω := by
    intro not_in_a
    have not_in_inter: ω ∉ (a ∩ b) := by simp[not_in_a]
    calc
      Set.indicator (a ∩ b) const_one ω = if ω ∈ (a ∩ b) then const_one ω else 0 := by apply Set.indicator_apply
                                      _ = 0 := by exact if_neg not_in_inter
                                      _ = 0 * b.indicator const_one ω := by linarith
                                      _ = a.indicator const_one ω * b.indicator const_one ω := by simp[not_in_a]

  have case2b: ω ∉ b → (a ∩ b).indicator const_one ω = a.indicator const_one ω * b.indicator const_one ω := by
    intro not_in_b
    have not_in_inter: ω ∉ (a ∩ b) := by simp[not_in_b]
    calc
      Set.indicator (a ∩ b) const_one ω = if ω ∈ (a ∩ b) then const_one ω else 0 := by apply Set.indicator_apply
                                      _ = 0 := by exact if_neg not_in_inter
                                      _ = a.indicator const_one ω * 0 := by linarith
                                      _ = a.indicator const_one ω * b.indicator const_one ω := by simp[not_in_b]

  have case2:  ¬ω ∈ (a ∩ b) → (a ∩ b).indicator const_one ω = a.indicator const_one ω * b.indicator const_one ω := by
    intro not_in_inter
    have conj2: (¬ ω ∈ a) ∨ (¬ω ∈ b) := by exact not_and_or.mp not_in_inter
    have conj3: (ω ∉ a) ∨ (ω ∉ b) := by exact conj2
    apply Or.elim conj3
      (fun not_in_a : ω ∉ a => by apply case2a not_in_a)
      (fun not_in_b : ω ∉ b => by apply case2b not_in_b)

  byCases case1 case2

-- If f is (𝒢 t)-measurable, then it can be taken out of the conditional expectation.
lemma my_takeout
    (f g : Ω → ℝ)
    (fmeas : AEStronglyMeasurable' (𝒢 t) f μ)
    --(int0 : Integrable ((fun ω => f ω) * (fun ω => g ω)) μ)
    (int : Integrable (fun ω => (f ω) * (g ω)) μ)
    (int_g : Integrable g μ)
    : μ [ f • g | 𝒢 t] =ᵐ[μ] f • μ [ g | 𝒢 t] := by
      apply MeasureTheory.condexp_stronglyMeasurable_mul₀
      apply fmeas
      apply int
      apply int_g

-- The main theorem establishing the drift of (1+1) EA on Onemax.
-- As far as possible, we work with pointwise inequalities rather than manipulating expectations directly because it is less
-- tedious to handle in Lean. In the end of the proof, we transfer the pointwise inequalities into statements about
-- expectations.

lemma drift_opo_onemax
  (n : ℕ+)
  (x0 : Bitstring n)
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )

   :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  let Δ (t : ℕ) : Ω → ℝ := (fun ω => onemax (x t ω) - onemax (x (t-1) ω))
  let ε : Ω → ℝ := (fun _ => ENNReal.toReal (p1 n) )
  let ind_non_opt := (fun t => (fun f => (fun ω => (Set.indicator { ω | g t ω > 0} f) ω)))
  (∀ t : ℕ,  0 ≤ᵐ[μ] μ[(ind_non_opt t) (g t - g (t+1) - ε)|𝒢 t] ) := by
      intro x g Δ
      intro ε
      intro ind_non_opt
      intro t

      -- Measurability statements

      have ms00 : ∀t, Measurable (rand_bits t) := by
        intro t
        exact Measurable.le (hm t) (ms0 t)

      have om_meas0: Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top

      have om_meas: ∀ t, StronglyMeasurable[𝒢 t] (fun ω => onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)) := by
        intro t
        refine my_strongly_meas_comp (x t) ?_ onemax om_meas0
        apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t


      have om_meas2: ∀ t, StronglyMeasurable[𝒢 t] (fun ω => n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)) := by
        intro t
        refine StronglyMeasurable.sub ?_ ?_
        exact stronglyMeasurable_const
        apply om_meas t

      have hmeas_t : ∀ t, MeasurableSet[𝒢 t] { ω | n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0} := by
        intro t
        refine StronglyMeasurable.measurableSet_lt ?_ (om_meas2 t)
        exact stronglyMeasurable_const

      have hmeas : ∀ t, MeasurableSet { ω | n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0} := by
        intro t
        exact
          hm t
            {ω | ↑n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0}
            (hmeas_t t)

      have mx : ∀ t y, MeasurableSet {ω | rand_bits t ω = y} := by
        intro t y
        refine measurableSet_eq_fun_of_countable (ms00 t) ?_
        exact measurable_const

      have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t
        refine Measurable.le (hm t) h

      have mr : ∀ t, ∀ y, MeasurableSet {ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = y } := by
        intro t y
        refine measurableSet_eq_fun_of_countable (opo_m t) ?hg
        exact measurable_const

      have hit_subs_univ: ∀ t, { ω | g t ω > 0} ⊆ Set.univ := by
        intro t
        simp

      have hmeas3: MeasurableSet (flip_zero_bit_events x rand_bits t) := by
        apply flip_zero_bit_events_measurable x rand_bits mx mr

      have zbits_meas: MeasurableSet (flip_zero_bit_events x rand_bits t) := by exact hmeas3

      have d5b_meas: StronglyMeasurable[𝒢 t] (fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) := by
        refine StronglyMeasurable.const_mul ?hf (ENNReal.toReal (p1 n))
        refine StronglyMeasurable.sub ?hf2 ?hf3
        apply stronglyMeasurable_const
        apply om_meas t

      have meas_inter0: ∀t, ∀ i, MeasurableSet ({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) } ∩ {ω | (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)}) := by
        intro t i
        apply MeasurableSet.inter
        exact mx (t+1) (bitstring_i i)
        exact
          measurable_bit_from_measurable_vector
            (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) (opo_m t) i

      have meas_inter0b: ∀t, ∀i, (({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) } ∩ {ω | (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)})
                                    = ({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)}) ) := by
        intro t i
        exact rfl

      have meas_inter: ∀ t, ∀ i, MeasurableSet { ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)} := by
        intro t i
        apply MeasurableSet.congr
        apply meas_inter0 t i
        apply meas_inter0b t i

      have meas_bit_i: ∀t, ∀ i, Measurable (fun ω => getBit (x t ω) i) := by
        intro t i
        apply measurable_bit_from_measurable_vector2 (x t) (opo_m t) i

      have int : (∀ t, Integrable (g t) μ) := by
        intro t
        refine Integrable.sub ?_ ?_
        apply integrable_const
        apply int_onemax_x (x t)
        apply meas_bit_i t
        exact fm

      have int1 : ∀ t, ∀ i, Integrable (fun ω => Set.indicator {ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false} const_one ω) μ := by
        intro t i
        refine Integrable.indicator ?_ ?_
        apply integrable_const
        apply measurable_bit_from_measurable_vector
        exact opo_m t

      have int2 : ∀ (t : ℕ), ∀ (i : Fin n), i ∈ univ → Integrable (Set.indicator { ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)} (fun _ => (1:ℝ))) μ := by
        intro t i _
        refine Integrable.indicator ?_ ?_
        apply integrable_const
        apply meas_inter t i

      have int3 : ∀ t, ∀ (i : Fin n), i ∈ univ → Integrable (ENNReal.toReal (p1 n) • Set.indicator {ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false} const_one) μ := by
        intro t i _
        exact Integrable.smul (ENNReal.toReal (p1 n)) (int1 t i)

      have intdrifteps: Integrable ε μ := by
        apply integrable_const

      have intdrift: Integrable (fun ω => g t ω - g (t+1) ω - ε ω) μ := by
        refine Integrable.sub ?_ intdrifteps
        apply Integrable.sub (int t) (int (t+1))

      have int_sig : Integrable (Set.indicator { ω | g t ω > 0} (g t - g (t+1)  - ε)) μ := by
        refine IntegrableOn.integrable_indicator ?intdrift (hmeas t)
        case intdrift =>
          have int_sig_univ : IntegrableOn (fun ω => g t ω - g (t+1) ω - ε ω) Set.univ μ := by
            apply integrableOn_univ.mpr
            apply intdrift
          apply IntegrableOn.mono_set int_sig_univ (hit_subs_univ t)

      have rhs_int: Integrable (fun ω => ((Set.indicator { ω | g t ω > 0}) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε)) ω) μ := by
        refine IntegrableOn.integrable_indicator ?int_flip_zero (hmeas t)
        case int_flip_zero =>
          refine IntegrableOn.mono_set ?int_const_min_zero (hit_subs_univ t)
          case int_const_min_zero =>
            apply integrableOn_univ.mpr
            refine Integrable.sub ?int_flipzero_ind intdrifteps
            case int_flipzero_ind =>
              refine IntegrableOn.integrable_indicator (integrable_const 1) hmeas3

      have hitzero_int2: Integrable (Set.indicator (flip_zero_bit_events x rand_bits t) const_one) μ := by
        apply Integrable.indicator
        apply integrable_const
        apply zbits_meas

      have hitzero_int: Integrable ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) μ := by
        apply integrable_sub
        apply hitzero_int2
        apply integrable_const

      have d5b_int: Integrable (fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) μ := by
        exact Integrable.const_mul (int t) (ENNReal.toReal (p1 n))

      have d6_int: Integrable ((ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε)) μ := by
        apply Integrable.indicator
        apply integrable_sub
        exact d5b_int
        exact intdrifteps
        exact hm t {ω | g t ω > 0} (hmeas_t t)

      -- Main drift analysis

      have drift_mono: ∀ t, ∀ ω, Δ (t+1) ω ≥ const_zero ω := by
        intro t ω
        calc
          Δ (t+1) ω = onemax (x (t+1) ω) - onemax (x t ω) := by exact rfl
                  _ = onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob (t+1) ω) - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) := by exact rfl
                  _ ≥ 0 := by simp[oneplusone_monotone_incr_fitness n onemax x0 rand_bits rand_is_mut_prob t ω]
                  _ = const_zero ω := by exact rfl

      have indicator_mono (s : Set Ω) (u v : Ω → ℝ) (ugev: ∀ ω : Ω, u ω ≥ v ω) (ω : Ω) : (s.indicator u) ω ≥ (s.indicator v) ω := by
        apply Set.indicator_le_indicator (ugev ω)

      have mono2: ∀ ω, (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) ω ≥ 0 := by
        intro ω
        calc (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) ω
            ≥ (flip_zero_bit_events x rand_bits t)ᶜ.indicator const_zero ω := by
              refine indicator_mono (flip_zero_bit_events x rand_bits t)ᶜ _ const_zero ?_ ω
              exact fun ω => drift_mono t ω
          _ = if ω ∈ (flip_zero_bit_events x rand_bits t)ᶜ then const_zero ω else 0 := by
              exact Set.indicator_apply (flip_zero_bit_events x rand_bits t)ᶜ const_zero ω
          _ = if ω ∈ (flip_zero_bit_events x rand_bits t)ᶜ then 0 else 0 := by exact rfl
          _ = 0 := by simp

      have improve_flipping_zero: ∀ ω ∈ (flip_zero_bit_events x rand_bits t), (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω = const_one ω := by
        intro ω flip_zero
        have zero_bit1: ∃ i : Fin n, ω ∈ { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } := by exact Iff.mp Set.mem_iUnion flip_zero
        have zero_bit: ∃ i : Fin n, rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false := by exact zero_bit1
        have improvement: onemax (x (t+1) ω) = onemax (x t ω) + 1 :=
          Exists.elim zero_bit
            (fun i ih =>
              have ifzc: onemax (x (t+1) ω) = onemax (x t ω) + 1 := by
                refine oneplusone_flip_zero_bit_onemax n x0 i rand_bits rand_is_mut_prob ω t ?_ ?_
                simp[ih]
                simp[ih]
              ifzc)
        calc
          (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω
              = (onemax (x (t+1) ω) - onemax (x t ω)) := by simp
            _ = 1 := by simp[improvement]

      have improve_flipping_zero2: ∀ω, (flip_zero_bit_events x rand_bits t).indicator (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω = (flip_zero_bit_events x rand_bits t).indicator const_one ω := by
        apply my_ind_eq (flip_zero_bit_events x rand_bits t) _ _ improve_flipping_zero

      have d0: ∀ ω : Ω, (g t - g (t+1)  - ε) ω ≥ ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) ω := by
        intro ω
        calc
          ((g t - g (t+1)  - ε)) ω

              = ((fun ω => (n - onemax (x t ω)) - (n - (onemax (x (t+1) ω))) - (ε ω))) ω := by exact rfl

            _ = ((fun ω => onemax (x (t+1) ω) - (onemax (x t ω)) - ε ω)) ω := by simp

            _ = ((Δ (t+1) - ε)) ω := by exact rfl

            _ = (((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) +
                  (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) - ε)) ω  := by simp[my_law_of_total_probability0]

            _ = ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω +
                ((flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1))) ω - (ε ω) := by simp

            _ = ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - (ε ω) +
                ((flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1))) ω := by linarith

            _ ≥ ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - ε ω + 0  := by
                    exact add_ge_add_left (mono2 ω) (((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - (ε ω))

            _ = (flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) ω - ε ω := by simp

            _ = (flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) ω - ε ω := by simp

            _ = (flip_zero_bit_events x rand_bits t).indicator (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω  - ε ω := by exact rfl

            _ = (flip_zero_bit_events x rand_bits t).indicator const_one ω - ε ω := by
                  simp[improve_flipping_zero2 ω]

            _ = ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) ω := by exact rfl

      have d1b: (fun ω => ((ind_non_opt t) (g t - g (t+1)  - ε)) ω) ≥ (fun ω => ((ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε)) ω) := by
        exact
          indicator_mono {ω | g t ω > 0} (g t - g (t + 1) - ε)
            (Set.indicator (flip_zero_bit_events x rand_bits t) const_one - ε) d0

      have d2: μ[ (ind_non_opt t) (g t - g (t+1)  - ε)| 𝒢 t]
         ≥ᵐ[μ] μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) | 𝒢 t] := by
        apply my_rev_condexp_ineq (fun ω => ((ind_non_opt t) (g t - g (t+1)  - ε)) ω) (fun ω => ((ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε)) ω) int_sig rhs_int d1b

      have d3: μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) | 𝒢 t]
         =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - ε | 𝒢 t]) := by
        apply condexp_meas_smul
        exact hitzero_int
        apply hmeas_t t

      have d4: (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - ε | 𝒢 t])
         =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - ε) := by
        apply condexp_ind_ee (hmeas t)
        apply condexp_move_out_const (hm t) _ _ _ _
        --exact fm
        exact ε
        exact hitzero_int2

      have d5a: (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - ε)
          =ᵐ[μ] (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - ε) := by
        apply condexp_ind_ee (hmeas t)
        apply my_condexp_sub
        apply prob_flip_zero_bit_event x rand_bits rand_is_mut_prob indep_mut int1 int2 int3 t

      have d5b: (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - ε)
          =ᵐ[μ] (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) := by
        apply condexp_ind_ee (hmeas t)
        apply my_condexp_sub
        apply my_condexp_of_stronglyMeasurable _ d5b_int (hm t) d5b_meas
        --exact fm

      have d6a: ∀ ω, (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) ω ≥ 0 := by
        intro ω
        calc
          (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) ω
              = Set.indicator { ω | g t ω > 0} ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) ω := by exact rfl
            _ = if ω ∈ { ω | g t ω > 0} then (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)) - ε ω else 0 := by exact rfl
            _ ≥ if ω ∈ { ω | g t ω > 0} then (ENNReal.toReal (p1 n)) * (n - (n-1)) - ε ω else 0 := by
                  refine if_then_else_bound2 _ _ _ (ω ∈ { ω | g t ω > 0}) ?_
                  intro p_true
                  have non_opt0:  n - onemax (x t ω) > 0 := by exact p_true
                  have non_opt : ¬(onemax (x t ω) = n) := by linarith[non_opt0]
                  refine my_mult_geq (n - onemax (x t ω)) (n - (n-1)) ((ENNReal.toReal (p1 n))) (- ε ω) ?_ toReal_nonneg
                  linarith[onemax_non_opt_cond2 (x t ω) non_opt]
            _ ≥ if ω ∈ { ω | g t ω > 0} then (ENNReal.toReal (p1 n)) - ε ω else 0 := by simp
            _ = if ω ∈ { ω | g t ω > 0} then 0 else 0 := by
                dsimp only[ε]
                simp_all only[sub_add_cancel]
                simp

            _ = 0 := by simp

      have d6: (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) ≥ᵐ[μ] 0 := by
        apply my_condexp_ineq0b
        apply integrable_const
        apply d6_int
        apply d6a

      calc
          0 ≤ᵐ[μ] (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - ε) := by apply d6
          _ =ᵐ[μ] (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - ε) := by apply Filter.EventuallyEq.symm d5b
          _ =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - ε) := by apply Filter.EventuallyEq.symm d5a
          _ =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - ε | 𝒢 t]) := by apply Filter.EventuallyEq.symm d4
          _ =ᵐ[μ] μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - ε) | 𝒢 t] := by apply Filter.EventuallyEq.symm d3
          _ ≤ᵐ[μ] μ[ (ind_non_opt t) (g t - g (t+1)  - ε)| 𝒢 t] := by apply d2

-- Analysis of the drift of the (1+1) EA on Onemax as a function of the current potential. This will
-- be useful when applying the multiplicative drift theorem.

lemma drift_opo_onemax_multiplicative
  (n : ℕ+)
  (x0 : Bitstring n)
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )

   :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  let Δ (t : ℕ) : Ω → ℝ := (fun ω => onemax (x t ω) - onemax (x (t-1) ω))
  let δ : Ω → ℝ := (fun _ => ENNReal.toReal (p1 n) )
  --let δ := (p1 n
  let ind_non_opt := (fun t => (fun f => (fun ω => (Set.indicator { ω | g t ω > 0} f) ω)))
  (∀ t : ℕ,  0 ≤ᵐ[μ] μ[(ind_non_opt t) (((1-δ) * (g t) - g (t+1)  ))|𝒢 t] ) := by
      intro x g Δ
      intro δ
      intro ind_non_opt
      intro t

      -- Measurability statements

      have ms00 : ∀t, Measurable (rand_bits t) := by
        intro t
        exact Measurable.le (hm t) (ms0 t)

      have om_meas0: Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top

      have om_meas: ∀ t, StronglyMeasurable[𝒢 t] (fun ω => onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)) := by
        intro t
        refine my_strongly_meas_comp (x t) ?_ onemax om_meas0
        apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t


      have om_meas2: ∀ t, StronglyMeasurable[𝒢 t] (fun ω => n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)) := by
        intro t
        refine StronglyMeasurable.sub ?_ ?_
        exact stronglyMeasurable_const
        apply om_meas t

      have hmeas_t : ∀ t, MeasurableSet[𝒢 t] { ω | n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0} := by
        intro t
        refine StronglyMeasurable.measurableSet_lt ?_ (om_meas2 t)
        exact stronglyMeasurable_const

      have hmeas : ∀ t, MeasurableSet { ω | n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0} := by
        intro t
        exact
          hm t
            {ω | ↑n - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) > 0}
            (hmeas_t t)

      have mx : ∀ t y, MeasurableSet {ω | rand_bits t ω = y} := by
        intro t y
        refine measurableSet_eq_fun_of_countable (ms00 t) ?_
        exact measurable_const

      have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t
        refine Measurable.le (hm t) h

      have mr : ∀ t, ∀ y, MeasurableSet {ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = y } := by
        intro t y
        refine measurableSet_eq_fun_of_countable (opo_m t) ?hg
        exact measurable_const

      have hit_subs_univ: ∀ t, { ω | g t ω > 0} ⊆ Set.univ := by
        intro t
        simp

      have hmeas3: MeasurableSet (flip_zero_bit_events x rand_bits t) := by
        apply flip_zero_bit_events_measurable x rand_bits mx mr

      have zbits_meas: MeasurableSet (flip_zero_bit_events x rand_bits t) := by exact hmeas3

      have d5b_meas: StronglyMeasurable[𝒢 t] (fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) := by
        refine StronglyMeasurable.const_mul ?hf (ENNReal.toReal (p1 n))
        refine StronglyMeasurable.sub ?hf2 ?hf3
        apply stronglyMeasurable_const
        apply om_meas t

      have meas_inter0: ∀t, ∀ i, MeasurableSet ({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) } ∩ {ω | (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)}) := by
        intro t i
        apply MeasurableSet.inter
        exact mx (t+1) (bitstring_i i)
        exact
          measurable_bit_from_measurable_vector
            (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) (opo_m t) i

      have meas_inter0b: ∀t, ∀i, (({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) } ∩ {ω | (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)})
                                    = ({ ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)}) ) := by
        intro t i
        exact rfl

      have meas_inter: ∀ t, ∀ i, MeasurableSet { ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)} := by
        intro t i
        apply MeasurableSet.congr
        apply meas_inter0 t i
        apply meas_inter0b t i

      have meas_bit_i: ∀t, ∀ i, Measurable (fun ω => getBit (x t ω) i) := by
        intro t i
        apply measurable_bit_from_measurable_vector2 (x t) (opo_m t) i

      have int : (∀ t, Integrable (g t) μ) := by
        intro t
        refine Integrable.sub ?_ ?_
        apply integrable_const
        apply int_onemax_x (x t)
        apply meas_bit_i t
        exact fm

      have int1 : ∀ t, ∀ i, Integrable (fun ω => Set.indicator {ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false} const_one ω) μ := by
        intro t i
        refine Integrable.indicator ?_ ?_
        apply integrable_const
        apply measurable_bit_from_measurable_vector
        exact opo_m t

      have int2 : ∀ (t : ℕ), ∀ (i : Fin n), i ∈ univ → Integrable (Set.indicator { ω : Ω | (rand_bits (t+1) ω = bitstring_i i) ∧ (getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false)} (fun _ => (1:ℝ))) μ := by
        intro t i _
        refine Integrable.indicator ?_ ?_
        apply integrable_const
        apply meas_inter t i

      have int3 : ∀ t, ∀ (i : Fin n), i ∈ univ → Integrable (ENNReal.toReal (p1 n) • Set.indicator {ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false} const_one) μ := by
        intro t i _
        exact Integrable.smul (ENNReal.toReal (p1 n)) (int1 t i)

      have intdriftdelta : Integrable ((δ ) * (g t )) μ := by
        exact Integrable.const_mul' (int t) (p1 n).toReal

      have intdrift: Integrable (fun ω => g t ω - g (t+1) ω - (δ ω) * (g t ω)) μ := by
        refine Integrable.sub ?_ (intdriftdelta)
        apply Integrable.sub (int t) (int (t+1))

      have int_sig : Integrable (Set.indicator { ω | g t ω > 0} (g t - g (t+1)  - δ  * (g t ))) μ := by
        refine IntegrableOn.integrable_indicator ?intdrift (hmeas t)
        case intdrift =>
          have int_sig_univ : IntegrableOn (fun ω => g t ω - g (t+1) ω - (δ ω) * (g t ω)) Set.univ μ := by
            apply integrableOn_univ.mpr
            apply intdrift
          apply IntegrableOn.mono_set int_sig_univ (hit_subs_univ t)

      have rhs_int: Integrable (fun ω => ((Set.indicator { ω | g t ω > 0}) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ  * (g t ))) ω) μ := by
        refine IntegrableOn.integrable_indicator ?int_flip_zero (hmeas t)
        case int_flip_zero =>
          refine IntegrableOn.mono_set ?int_const_min_zero (hit_subs_univ t)
          case int_const_min_zero =>
            apply integrableOn_univ.mpr
            refine Integrable.sub ?int_flipzero_ind intdriftdelta
            case int_flipzero_ind =>
              refine IntegrableOn.integrable_indicator (integrable_const 1) hmeas3

      have hitzero_int2: Integrable (Set.indicator (flip_zero_bit_events x rand_bits t) const_one) μ := by
        apply Integrable.indicator
        apply integrable_const
        apply zbits_meas

      have hitzero_int: Integrable ((flip_zero_bit_events x rand_bits t).indicator const_one - δ  * (g t )) μ := by
        apply integrable_sub
        apply hitzero_int2
        exact intdriftdelta


      have d5b_int: Integrable (fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) μ := by
        exact Integrable.const_mul (int t) (ENNReal.toReal (p1 n))

      have d6_int: Integrable ((ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - δ  * (g t ))) μ := by
        apply Integrable.indicator
        apply integrable_sub
        exact d5b_int
        exact intdriftdelta
        exact hm t {ω | g t ω > 0} (hmeas_t t)

      -- Main drift analysis

      have drift_mono: ∀ t, ∀ ω, Δ (t+1) ω ≥ const_zero ω := by
        intro t ω
        calc
          Δ (t+1) ω = onemax (x (t+1) ω) - onemax (x t ω) := by exact rfl
                  _ = onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob (t+1) ω) - onemax (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) := by exact rfl
                  _ ≥ 0 := by simp[oneplusone_monotone_incr_fitness n onemax x0 rand_bits rand_is_mut_prob t ω]
                  _ = const_zero ω := by exact rfl

      have indicator_mono (s : Set Ω) (u v : Ω → ℝ) (ugev: ∀ ω : Ω, u ω ≥ v ω) (ω : Ω) : (s.indicator u) ω ≥ (s.indicator v) ω := by
        apply Set.indicator_le_indicator (ugev ω)

      have mono2: ∀ ω, (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) ω ≥ 0 := by
        intro ω
        calc (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) ω
            ≥ (flip_zero_bit_events x rand_bits t)ᶜ.indicator const_zero ω := by
              refine indicator_mono (flip_zero_bit_events x rand_bits t)ᶜ _ const_zero ?_ ω
              exact fun ω => drift_mono t ω
          _ = if ω ∈ (flip_zero_bit_events x rand_bits t)ᶜ then const_zero ω else 0 := by
              exact Set.indicator_apply (flip_zero_bit_events x rand_bits t)ᶜ const_zero ω
          _ = if ω ∈ (flip_zero_bit_events x rand_bits t)ᶜ then 0 else 0 := by exact rfl
          _ = 0 := by simp

      have improve_flipping_zero: ∀ ω ∈ (flip_zero_bit_events x rand_bits t), (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω = const_one ω := by
        intro ω flip_zero
        have zero_bit1: ∃ i : Fin n, ω ∈ { ω | rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false } := by exact Iff.mp Set.mem_iUnion flip_zero
        have zero_bit: ∃ i : Fin n, rand_bits (t+1) ω = bitstring_i i ∧ getBit (x t ω) i = false := by exact zero_bit1
        have improvement: onemax (x (t+1) ω) = onemax (x t ω) + 1 :=
          Exists.elim zero_bit
            (fun i ih =>
              have ifzc: onemax (x (t+1) ω) = onemax (x t ω) + 1 := by
                refine oneplusone_flip_zero_bit_onemax n x0 i rand_bits rand_is_mut_prob ω t ?_ ?_
                simp[ih]
                simp[ih]
              ifzc)
        calc
          (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω
              = (onemax (x (t+1) ω) - onemax (x t ω)) := by simp
            _ = 1 := by simp[improvement]

      have improve_flipping_zero2: ∀ω, (flip_zero_bit_events x rand_bits t).indicator (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω = (flip_zero_bit_events x rand_bits t).indicator const_one ω := by
        apply my_ind_eq (flip_zero_bit_events x rand_bits t) _ _ improve_flipping_zero

      have d0: ∀ ω : Ω, (g t - g (t+1)  - δ  * (g t )) ω ≥ ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t)) ω := by
        intro ω
        calc
          ((g t - g (t+1)  - δ * (g t))) ω

              = ((fun ω => (n - onemax (x t ω)) - (n - (onemax (x (t+1) ω))) - (δ ω) * (g t ω))) ω := by exact rfl

            _ = ((fun ω => onemax (x (t+1) ω) - (onemax (x t ω)) - (δ ω) * (g t ω))) ω := by simp

            _ = ((Δ (t+1) - δ * (g t ))) ω := by exact rfl

            _ = (((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) +
                  (flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1)) - δ * (g t ))) ω  := by simp[my_law_of_total_probability0]

            _ = ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω +
                ((flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1))) ω - (δ ω) * (g t ω) := by simp

            _ = ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - (δ ω) * (g t ω) +
                ((flip_zero_bit_events x rand_bits t)ᶜ.indicator (Δ (t+1))) ω := by linarith

            _ ≥ ((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - (δ ω) * (g t ω) + 0  := by
                    exact add_ge_add_left (mono2 ω) (((flip_zero_bit_events x rand_bits t).indicator (Δ (t+1))) ω - (δ ω) * (g t ω))

            _ = (flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) ω - (δ ω) * (g t ω) := by simp

            _ = (flip_zero_bit_events x rand_bits t).indicator (Δ (t+1)) ω - (δ ω) * (g t ω) := by simp

            _ = (flip_zero_bit_events x rand_bits t).indicator (fun ω => onemax (x (t+1) ω) - onemax (x t ω)) ω  - (δ ω) * (g t ω) := by exact rfl

            _ = (flip_zero_bit_events x rand_bits t).indicator const_one ω - (δ ω) * (g t ω) := by
                  simp[improve_flipping_zero2 ω]

            _ = ((flip_zero_bit_events x rand_bits t).indicator const_one - δ  * (g t )) ω := by exact rfl

      have d1b: (fun ω => ((ind_non_opt t) (g t - g (t+1)  - δ * (g t))) ω) ≥ (fun ω => ((ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t))) ω) := by
        exact
          indicator_mono {ω | g t ω > 0} (g t - g (t + 1) - δ * (g t))
            (Set.indicator (flip_zero_bit_events x rand_bits t) const_one - δ * (g t)) d0

      have d2: μ[ (ind_non_opt t) (g t - g (t+1)  - δ * (g t))| 𝒢 t]
         ≥ᵐ[μ] μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t)) | 𝒢 t] := by
        apply my_rev_condexp_ineq (fun ω => ((ind_non_opt t) (g t - g (t+1)  - δ * (g t))) ω) (fun ω => ((ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t))) ω) int_sig rhs_int d1b

      have d3: μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t)) | 𝒢 t]
         =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t) | 𝒢 t]) := by
        apply condexp_meas_smul
        exact hitzero_int
        apply hmeas_t t

      have d4: (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t) | 𝒢 t])
         =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - δ * (g t)) := by
        apply condexp_ind_ee (hmeas t)
        have hδg_meas : StronglyMeasurable[𝒢 t] (δ * (g t)) :=
          StronglyMeasurable.mul stronglyMeasurable_const (om_meas2 t)
        have hδg_condexp : μ[δ * (g t) | 𝒢 t] =ᵐ[μ] δ * (g t) :=
          my_condexp_of_stronglyMeasurable (δ * (g t)) intdriftdelta (hm t) hδg_meas
        refine (condexp_sub hitzero_int2 intdriftdelta).trans ?_
        exact Filter.EventuallyEq.rfl.sub hδg_condexp


      have d5a: (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - δ * (g t))
          =ᵐ[μ] (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - δ * (g t)) := by
        apply condexp_ind_ee (hmeas t)
        apply my_condexp_sub
        apply prob_flip_zero_bit_event x rand_bits rand_is_mut_prob indep_mut int1 int2 int3 t

      have d5b: (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - δ * (g t))
          =ᵐ[μ] (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - δ * (g t)) := by
        apply condexp_ind_ee (hmeas t)
        apply my_condexp_sub
        apply my_condexp_of_stronglyMeasurable _ d5b_int (hm t) d5b_meas
        --exact fm


      -- TODO: This is the one that I need to improve. I need to show that this is going to be delta *
      have d6a: ∀ ω, (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - δ * (g t)) ω ≥ 0 := by
        dsimp[g,δ]
        intro ω
        dsimp[ind_non_opt]
        apply Set.indicator_nonneg
        intro a ah
        simp


      have d6: (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - δ * (g t)) ≥ᵐ[μ] 0 := by
        apply my_condexp_ineq0b
        apply integrable_const
        apply d6_int
        apply d6a

      calc
          0 ≤ᵐ[μ] (ind_non_opt t) ((fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω))) - δ * (g t)) := by apply d6
          _ =ᵐ[μ] (ind_non_opt t) (μ[(fun ω => (ENNReal.toReal (p1 n)) * (n - onemax (x t ω)))| 𝒢 t] - δ * (g t)) := by apply Filter.EventuallyEq.symm d5b
          _ =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one | 𝒢 t] - δ * (g t)) := by apply Filter.EventuallyEq.symm d5a
          _ =ᵐ[μ] (ind_non_opt t) (μ[ (flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t) | 𝒢 t]) := by apply Filter.EventuallyEq.symm d4
          _ =ᵐ[μ] μ[ (ind_non_opt t) ((flip_zero_bit_events x rand_bits t).indicator const_one - δ * (g t)) | 𝒢 t] := by apply Filter.EventuallyEq.symm d3
          _ ≤ᵐ[μ] μ[ (ind_non_opt t) ((g t) - g (t+1) - δ * (g t))| 𝒢 t] := by apply d2
          _ =ᵐ[μ] μ[ (ind_non_opt t) ((1-δ)*(g t) - g (t+1))| 𝒢 t] := by
            have heq : (g t - g (t+1) - δ * (g t)) = ((1-δ)*(g t) - g (t+1)) := by
              funext ω
              dsimp [δ]
              ring
            rw [heq]


-- A definition of the random variable T describing the runtime of (1+1) EA. We do not work directly with this.


def runtime_oneplusone
  (N : ℕ)
  (n : ℕ+)
  (x0 : Bitstring n) -- [NormedAddCommGroup ℕ] [CompleteSpace ℕ] [NormedSpace ℝ ℕ]
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (f_max : ℝ)
  (f : Bitstring n → ℝ)
  :=
  let X := (fun t ω => f_max - (f (oneplusone_ea n f x0 rand_bits rand_is_mut_prob t ω)))
  ((fun ω => ↑(hitting X {x : ℝ | x ≤ 0} 0 N ω)) : Ω → ℝ)




lemma not_found_opt_ind_non_opt (g : ℕ → Ω → ℝ) (f : Ω → ℝ) :

  let T := hitting g non_positive 0 N
  let not_found_opt t (f : Ω → ℝ) := Set.indicator { ω | T ω ≥ t+1} f
  let ind_non_opt t (f : Ω → ℝ) := Set.indicator { ω | g t ω > 0} f
  ∀ (t:ℕ), ∀ (ω:Ω), T ω ≥ t + 1 → (ind_non_opt t) f ω = (not_found_opt t) f ω := by
    intro T not_found_opt ind_non_opt t ω t_assmpt
    apply Eq.symm

    have no : g t ω > 0 := by

      have not_mem : (g t ω) ∉ non_positive := by
        apply not_mem_of_lt_hitting
        exact t_assmpt
        exact Nat.zero_le t
      exact not_le.mp not_mem

    calc
      (not_found_opt t) f ω = Set.indicator {ω | T ω ≥ t + 1} f ω := by dsimp only [not_found_opt]
      _ = if ω ∈ {ω | T ω ≥ t + 1} then f ω else 0 := by rw [Set.indicator_apply]
      _ = f ω := by exact if_pos t_assmpt
      _ = (ind_non_opt t) f ω := by
        refine (Set.indicator_of_mem ?no2 f).symm
        exact no

lemma indicator_subset (g : Ω → ℝ) (h : s' ⊆ s) :
  Set.indicator s' (Set.indicator s g) = Set.indicator s' g := by
    funext ω
    have case1 : ω ∈ s' → Set.indicator s' (Set.indicator s g) ω = Set.indicator s' g ω := by
      intro ω_assmpt
      have ω_assmpt2 : ω ∈ s := by exact h ω_assmpt
      calc
        Set.indicator s' (Set.indicator s g) ω = Set.indicator s g ω := by apply Set.indicator_of_mem ω_assmpt
        _ = g ω := by apply Set.indicator_of_mem ω_assmpt2
        _ = Set.indicator s' g ω := by exact (Set.indicator_of_mem ω_assmpt g).symm
    have case2 : ¬ (ω ∈ s') → Set.indicator s' (Set.indicator s g) ω = Set.indicator s' g ω := by
      intro ω_assmpt
      calc
        Set.indicator s' (Set.indicator s g) ω = 0 := by apply Set.indicator_of_not_mem ω_assmpt
        _ = Set.indicator s' g ω := by exact (Set.indicator_of_not_mem ω_assmpt g).symm
    apply byCases case1 case2


lemma my_ae_eq_of_eq {f g : Ω → ℝ} (h : ∀ ω, f ω = g ω) : f =ᵐ[μ] g := by
  have h2: f = g := funext h
  exact Filter.Germ.coe_eq.mp (congrArg Filter.Germ.ofFun h2)

lemma my_ae_le_of_le {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) (int_f : Integrable f μ) (int_g : Integrable g μ): f ≤ᵐ[μ] g := by
  exact my_condexp_ineq0b g f int_f int_g h

lemma indicator_ineq1
  {f : Ω → ℝ} [IsFiniteMeasure μ]
  (hs' : MeasurableSet s')
  (ineq : 0 ≤ᵐ[μ] Set.indicator s f) :
  (0 ≤ᵐ[μ] (Set.indicator s' (Set.indicator s f))) := by
    have h: ∀ ω, ((Set.indicator s' 1) ω) * ((Set.indicator s f) ω) = Set.indicator s' (Set.indicator s f) ω := by
      intro ω
      have case2: ¬ (ω ∈ s') → (Set.indicator s' 1 ω) * ((Set.indicator s f) ω) = Set.indicator s' (Set.indicator s f) ω := by
        intro ω_assmpt
        have is_zero: ((Set.indicator s' 1 ω) = (0 : ℝ)) := by
          apply Set.indicator_of_not_mem
          exact ω_assmpt
        calc
          ((Set.indicator s' 1) ω) * ((Set.indicator s f) ω) = 0 * ((Set.indicator s f) ω) := by rw[is_zero] --exact congrFun (congrArg HMul.hMul is_zero) (Set.indicator s f ω)
          _ = 0 := by linarith
          _ = Set.indicator s' (Set.indicator s f) ω := by
              apply Eq.symm
              apply Set.indicator_of_not_mem
              exact ω_assmpt

      have case1:  (ω ∈ s') → ((Set.indicator s' 1) ω) * ((Set.indicator s f) ω) = Set.indicator s' (Set.indicator s f) ω := by
        intro ω_assmpt
        have is_one : (Set.indicator s' 1) ω = (1 : ℝ) := by apply Set.indicator_of_mem ω_assmpt
        calc
          ((Set.indicator s' 1) ω) * ((Set.indicator s f) ω) = 1 * ((Set.indicator s f) ω) := by rw[is_one]
          _ = (Set.indicator s f) ω := by linarith
          _ = Set.indicator s' (Set.indicator s f) ω := by
            apply Eq.symm
            apply Set.indicator_of_mem ω_assmpt

      apply byCases case1 case2

    have lb: (Set.indicator s' fun _ => (1:ℝ) ) ≥ 0 := by
      intro ω
      simp [Set.indicator]
      split_ifs <;> simp

    have ineq2: 0 ≤ᵐ[μ] (Set.indicator s' (fun _ => (1 : ℝ))) := by
      apply my_condexp_ineq0b
      exact integrable_const 0
      apply Integrable.indicator
      exact integrable_const 1
      exact hs'
      exact lb

    have h2: 0 ≤ᵐ[μ] (Set.indicator s' (fun _ => (1: ℝ))) * (Set.indicator s f) := by
      exact Filter.EventuallyLE.mul_nonneg ineq2 ineq

    calc
      0 ≤ᵐ[μ] (Set.indicator s' (fun _ => (1: ℝ))) * (Set.indicator s f) := by exact h2
      _ =ᵐ[μ] Set.indicator s' (Set.indicator s f) := by apply my_ae_eq_of_eq h

lemma my_biInter_simple {s : Set ℕ} (f : ℕ → Set ℝ) (h : x ∈ (⋂ k ∈ s, f k)) (mem : l ∈ s) : x ∈ f l := by
  rw[Set.mem_iInter₂] at h
  exact h l mem

lemma my_biInter_simple2 {s : Set ℕ} (f g : ℕ → Set ℝ) (sub : ∀ k, g k ⊆ f k) (h : x ∈ (⋂ k ∈ s, g k)) (mem : (l:ℕ) ∈ s) : x ∈ f l := by
  have h2: x ∈ g l := by exact my_biInter_simple g h mem
  have sub2: g l ⊆ f l := by exact sub l
  exact sub2 h2


lemma my_simple_insert {s : Set ℕ} (mem : x ∈ insert y s ) : x = y ∨ x ∈ s := by
  exact mem

lemma my_icc_insert (t: ℕ) : insert (t+1) (Set.Icc 0 t) = Set.Icc 0 (t+1) := by
  refine (Set.ext ?h).symm
  intro x
  constructor

  intro in_icc_tplus
  have x_le : x ≤ t+1 := by exact in_icc_tplus.right
  have case1: x = t+1 → x ∈ insert (t + 1) (Set.Icc 0 t) := by
    intro x_assmpt
    simp
    simp [x_assmpt]

  have case2: ¬ (x = t+1) → x ∈ insert (t + 1) (Set.Icc 0 t) := by
    intro x_assmpt
    have x_ne : x ≠ t+1 := by simp[x_assmpt]
    have x_lt : x < t+1 := by apply lt_of_le_of_ne x_le x_ne
    have x_le_t : x ≤ t := by apply Nat.le_of_lt_succ x_lt
    simp[x_le_t]

  apply byCases case1 case2

  intro in_icc

  have xoi : x = t+1 ∨ x ∈ Set.Icc 0 t := by apply my_simple_insert in_icc
  cases xoi with
  | inl plus_one =>
      simp[plus_one]
  | inr icc =>
      simp
      linarith [icc.right]


lemma my_Icc_inter (f : ℕ → Set Ω) :
  ∀t, ((⋂ k ∈ Set.Icc 0 (t + 1), f k)  =  ((⋂ k ∈ Set.Icc 0 t, f k) ∩ f (t+1))) := by
  intro t

  have ins: Set.Icc 0 (t+1) = insert (t+1) (Set.Icc 0 t) := by
    apply (my_icc_insert t).symm
  rw[ins]
  conv =>
    rhs
    rw[Set.inter_comm]

  apply Set.biInter_insert (t+1) (Set.Icc 0 t) f


lemma my_indicator_inter (s : Set Ω): ∀ ω, (Set.indicator s (1 : Ω → ℝ) ω) * (Set.indicator s' 1 ω) = Set.indicator (s ∩ s') 1 ω := by
  intro ω

  have case1 : ω ∈ (s ∩ s') → (Set.indicator s (1 : Ω → ℝ) ω) * (Set.indicator s' 1 ω) = Set.indicator (s ∩ s') 1 ω := by
    intro ω_assmpt
    have mem1: ω ∈ s := by exact Set.mem_of_mem_inter_left ω_assmpt
    have mem2: ω ∈ s' := by exact Set.mem_of_mem_inter_right ω_assmpt
    rw[Set.indicator_of_mem ω_assmpt]
    rw[Set.indicator_of_mem mem1]
    rw[Set.indicator_of_mem mem2]
    simp

  have case2: ¬ ω ∈ (s ∩ s') → (Set.indicator s (1 : Ω → ℝ) ω) * (Set.indicator s' 1 ω) = Set.indicator (s ∩ s') 1 ω := by
    intro ω_assmpt
    have mem0: ω ∉ (s ∩ s') := by exact ω_assmpt
    have mem1: ω ∉ s ∨ ω ∉ s' := by exact not_and_or.mp ω_assmpt
    rw[Set.indicator_of_not_mem mem0]
    cases mem1 with
    | inl nots =>
      rw[Set.indicator_of_not_mem nots]
      linarith
    | inr nots' =>
      rw[Set.indicator_of_not_mem nots']
      linarith

  apply byCases case1 case2

-- TODO: It is interesting to note that I do not use the integrability assumption here.
lemma my_condexp_int [IsFiniteMeasure μ] (f : Ω → ℝ) (int : Integrable f μ) : ∫ ω, f ω ∂μ = ∫ ω, (μ[f | 𝒢 t]) ω ∂μ := by
  refine (integral_condexp (Filtration.le 𝒢 t) ?hf).symm
  exact int


lemma my_int_meas_takeout
  (f : Ω → ℝ)
  (int : Integrable ((fun ω => f ω) * fun ω => g ω) μ)
  (intg : Integrable g μ) (fmeas : StronglyMeasurable[m] f) :
  ∫ ω, (μ[(fun ω => f ω * g ω)| m]) ω ∂μ  = ∫ ω, f ω * (μ[g | m]) ω ∂μ := by
  refine (integral_congr_ae ?h).symm
  apply Filter.EventuallyEq.symm
  apply MeasureTheory.condexp_stronglyMeasurable_mul
  apply fmeas
  apply int
  apply intg

lemma reformulate_fun_eq (f g : Ω → ℕ) (eq: ∀ (ω:Ω), ∀ (x:ℕ), (f ω = x) ↔ (g ω = x)) : f = g := by
  funext ω
  specialize eq ω (f ω)
  have r: f ω = f ω := by exact rfl
  have b:  (f ω = f ω) → (g ω = f ω) := by exact eq.mp
  simp_all only [forall_const]

-- Take one term out of a finite sum (variant 1)
lemma sum_take_one_out (f : ℕ → ℕ) (mem : k ∈ Icc 0 N) : (∑ t ∈ Finset.Icc 0 N, (f t)) = (f k) + (∑ t ∈ Finset.Icc 0 N \ {k},  (f t)) := by
  have u: Finset.Icc 0 N = {k} ∪ (Finset.Icc 0 N \ {k}) := by
    apply Eq.symm
    simp
    exact mem_Iic.mp mem

  calc
    (∑ t ∈ Finset.Icc 0 N, (f t)) = (∑ t ∈ ({k} ∪ (Finset.Icc 0 N \ {k})), (f t)) := by
      exact congrFun (congrArg Finset.sum u) fun t => f t

    _ = (∑ t ∈ {k} , (f t)) + (∑ t ∈ (Finset.Icc 0 N \ {k}), (f t)) := by
      apply sum_union disjoint_sdiff

    _ = f k + (∑ t ∈ (Finset.Icc 0 N \ {k}), (f t)) := by
      exact rfl
-- Take one term out of a finite sum (variant 2)
lemma sum_take_one_out2 (f : ℕ → ℝ≥0∞) (mem : k ∈ Icc 0 N) : (∑ t ∈ Finset.Icc 0 N, (f t)) = (f k) + (∑ t ∈ Finset.Icc 0 N \ {k},  (f t)) := by
  have u: Finset.Icc 0 N = {k} ∪ (Finset.Icc 0 N \ {k}) := by
    apply Eq.symm
    simp
    exact mem_Iic.mp mem

  calc
    (∑ t ∈ Finset.Icc 0 N, (f t)) = (∑ t ∈ ({k} ∪ (Finset.Icc 0 N \ {k})), (f t)) := by
      exact congrFun (congrArg Finset.sum u) fun t => f t

    _ = (∑ t ∈ {k} , (f t)) + (∑ t ∈ (Finset.Icc 0 N \ {k}), (f t)) := by
      apply sum_union disjoint_sdiff

    _ = f k + (∑ t ∈ (Finset.Icc 0 N \ {k}), (f t)) := by
      simp

-- An alternative description of the hitting time.
lemma hitting_reformulation1
    (g : ℕ → Ω → ℝ)
    (N : ℕ)
    (s : Set ℝ) :

    hitting g s 0 N = ∑ t ∈ Finset.Icc 0 N, Set.indicator {ω | (hitting g s 0 N ω) = t} (fun _ => (t : ℕ))

    := by
      let h1 := hitting g s 0 N
      let f t := Set.indicator {ω | (h1 ω) = t} (fun _ => (t : ℕ))
      let h2 := ∑ t ∈ Finset.Icc 0 N, (f t)

      ext ω

      have k_bound : (h1 ω) ∈ Set.Icc 0 N := by
        dsimp only [h1]
        apply hitting_mem_Icc (Nat.zero_le N) ω

      have k_val: f (h1 ω) ω = (h1 ω) := by
        calc
          f (h1 ω) ω
          _ = (Set.indicator {ω | (h1 ω) = (h1 ω) } (fun _ => (h1 ω : ℕ))) ω := by exact rfl
          _ = h1 ω := by
            apply Set.indicator_of_mem
            exact rfl

      have k_val_not_mem : ∀ (l:ℕ), (l ≠ (h1 ω)) → (f l ω = 0) := by
        intro l l_assmpt
        calc
          f l ω
          _ = (Set.indicator {ω | (h1 ω) = l } (fun _ => (l : ℕ))) ω := by exact rfl
          _ = 0 := by
            have not_mem : ω ∉ { ω | (h1 ω) = l } := by
              exact id (Ne.symm l_assmpt)
            apply Set.indicator_of_not_mem not_mem

      apply Eq.symm

      calc

        h2 ω

        _ = (∑ t ∈ Finset.Icc 0 N, (f t)) ω := by
          exact rfl

        _ = (∑ t ∈ Finset.Icc 0 N, (f t ω)) := by
          apply Finset.sum_apply

        _ = f (h1 ω) ω + (∑ t ∈ Finset.Icc 0 N \ {(h1 ω)}, (f t ω)) := by
          apply sum_take_one_out
          exact (mem_Icc.mpr k_bound)

        _ = (h1 ω) + (∑ t ∈ Finset.Icc 0 N \ {h1 ω}, (f t ω)) := by
          rw[k_val]

        _ = (h1 ω) + 0 := by
          rw[add_left_cancel_iff]
          apply Finset.sum_eq_zero

          intro l l_assmpt
          apply k_val_not_mem l
          rw [Finset.sdiff_singleton_eq_erase] at l_assmpt
          exact ne_of_mem_erase l_assmpt

        _ = (h1 ω) := by
          simp

lemma hitting_reformulation2
    (g : ℕ → Ω → ℝ)
    (N : ℕ)
    (s : Set ℝ) :


    hitting g s 0 N ≤ ∑ t ∈ Finset.Icc 0 N, Set.indicator {ω | t ≤ (hitting g s 0 N ω) } (fun _ => (t : ℕ)) := by

      calc

        hitting g s 0 N
        _ = ∑ t ∈ Finset.Icc 0 N, Set.indicator {ω | (hitting g s 0 N ω) = t} (fun _ => (t : ℕ)) := by
            apply hitting_reformulation1 g N s

        _ ≤ ∑ t ∈ Finset.Icc 0 N, Set.indicator {ω | t ≤ (hitting g s 0 N ω)  } (fun _ => (t : ℕ)) := by
            apply Finset.sum_le_sum
            intro t t_assmpt
            apply Set.indicator_le
            intro ω ω_assmpt
            rw[Set.indicator_of_mem]
            simp[ω_assmpt, t_assmpt]
            exact Eq.ge ω_assmpt

lemma my_nat_cast_le (f g : Ω → ℕ) (le_fg : f ≤ g) : (fun ω => ((f ω) : ℝ≥0∞ )) ≤ (fun ω => ((g ω) : ℝ≥0∞)) := by
  intro ω
  have h_nat_le : f ω ≤ g ω := by exact le_fg ω
  exact Nat.cast_le.mpr h_nat_le

lemma my_nat_int_cast (f g : Ω → ℕ) (le_fg : f ≤ g) : (fun ω => ((f ω) : ℝ≥0∞ )) ≤ (fun ω => ((g ω) : ℝ≥0∞)) := by
  intro ω
  have h_nat_le : f ω ≤ g ω := by exact le_fg ω
  exact Nat.cast_le.mpr h_nat_le

lemma my_t_icc_bounds {N:ℕ} (t_assmpt : t ∈ Icc 1 N) : (t: ℝ≥0∞) ≠ 0 ∧ (t: ℝ≥0∞) ≠ ⊤ := by
  have t_ge_one : 1 ≤ t := by
    rw[Finset.mem_Icc] at t_assmpt
    exact t_assmpt.left

  have t_not_zero0 : t ≠ 0 := by
    exact Nat.pos_iff_ne_zero.mp t_ge_one

  have t_not_zero : ( t : ℝ≥0∞ ) ≠ 0  := by
    exact cast_ne_zero.mpr t_not_zero0

  have t_not_infty : ((t: ℝ≥0∞) ≠ ⊤) := by
    exact natCast_ne_top t

  exact And.intro t_not_zero t_not_infty

lemma my_t_icc_bounds2 {N:ℕ} (t_assmpt : t ∈ Icc 1 N) : 1 ≤ t ∧ t ≤ N := by
  apply And.intro
  rw[Finset.mem_Icc] at t_assmpt
  exact t_assmpt.left
  rw[Finset.mem_Icc] at t_assmpt
  exact t_assmpt.right


lemma ennreal_coe_nat_mul_ofReal (n : ℕ) (y : ℝ) : ↑n * ENNReal.ofReal y = ENNReal.ofReal (n*y) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  simp_all only [ofReal_natCast]

-- Show summability of expectation of geometric rv.:  sum_t * (1-p)^t / (1-p).
-- This will be used to prove integrability of the hitting time of (1+1) EA on any function.
lemma my_summable_expression
  (p : ℝ)
  (p_pos : 0 < p)
  (p_lt_one : p < 1) :
  Summable (fun (t:ℕ) => (↑(t)) * (((1 - p) ^ t) * ((1 - p)⁻¹)))
  := by
    -- The first step is to get rid of the factor (1-p)⁻¹
    conv =>
      arg 1
      intro t
      arg 1
      rw[(pow_one t).symm]
    conv =>
      arg 1
      intro t
      rw[← mul_assoc]
      rw[mul_comm]

    have h_1mp_pos : 1 - p > 0 := sub_pos.mpr p_lt_one -- 1-p > 0 because p < 1
    have hc_ne_zero : (1 - p)⁻¹ ≠ 0 := inv_ne_zero (h_1mp_pos.ne') -- So (1-p)⁻¹ ≠ 0

    rw [summable_mul_left_iff hc_ne_zero]

    simp only [Nat.cast_pow]
    apply summable_pow_mul_geometric_of_norm_lt_one 1
    rw [Real.norm_eq_abs]
    rw [abs_of_pos h_1mp_pos]
    exact sub_lt_self 1 p_pos

lemma my_add_zero_cancel (a b : ℝ): a = 0 → a + b = b := by
  intro a_zero
  rw[a_zero]
  exact zero_add b

/-
This is a core part of the integrability analysis of the hitting time.
Show that any process which can hit the target in each iteration with positive probability p
has finite expected hitting time. The finite expected hitting time of (1+1) EA then follows
as a corollary.
-/

theorem integrable_hitting_time
  (g : ℕ → Ω → ℝ)
  (N : ℕ)
  (s : Set ℝ) (hs : MeasurableSet s)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (g_meas : ∀t, Measurable[𝒢 t] (g t))
  (p : ℝ) (p_pos : 0 < p) (p_lt_one : p < 1)
  (pos_prob : ∀ (t:ℕ), (μ[(Set.indicator {ω | g (t+1) ω ∉ s} (1 : Ω → ℝ)) | 𝒢 t]) ≤ᵐ[μ] (fun a => 1 - p))

  : ∫⁻ (ω : Ω), (fun ω =>  ↑(hitting g s 0 N ω)) ω ∂μ < ∞ := by
    let A t := {ω | g t ω ∉ s}

    let A_upto t := ⋂ k ∈ Set.Icc 0 t, A k

    have A_upto_equiv : ∀ t ∈ Set.Icc 1 N, A_upto (t-1) = {ω | t ≤ (hitting g s 0 N ω) } := by
      intro t t_assmpt

      have tt: t-1 < t := by
        refine div_rec_lemma ?_
        constructor
        linarith
        exact t_assmpt.left

      refine Set.ext ?h5
      intro ω
      constructor

      -- If we are in A_upto (t-1), then we are also in {ω | t ≤ (hitting g s 0 N ω) }
      intro ω_assmpt

      have ω_assmpt2: ∀ j ∈ Set.Icc 0 (t-1), ¬ g j ω ∈ s := by
        intro j j_assmpt
        dsimp [A_upto, A] at ω_assmpt
        simp only [Set.mem_iInter₂, Set.mem_setOf_eq] at ω_assmpt
        exact ω_assmpt j j_assmpt

      have t_leq: ¬ (hitting g s 0 t ω ≤ t-1) := by
        intro inverse

        rw[(hitting_le_iff_of_lt _ tt)] at inverse
        have h_not_exists_hit : ¬ (∃ j ∈ Set.Icc 0 (t-1), g j ω ∈ s) := by
          push_neg
          exact ω_assmpt2

        exact h_not_exists_hit inverse

      have t_leq2: t - 1 < hitting g s 0 t ω := by
        linarith[t_leq]

      have t_leq3: t ≤ hitting g s 0 t ω := by
        exact le_of_pred_lt t_leq2

      simp[t_leq3]

      calc
        t ≤ hitting g s 0 t ω := by exact le_of_pred_lt t_leq2
        _ ≤ hitting g s 0 N ω := by
          apply hitting_mono
          apply t_assmpt.right

      -- If we are in {ω | t ≤ (hitting g s 0 N ω) }, then we are also in A_upto (t-1)
      intro ω_assmpt
      dsimp only [A_upto, A]
      rw [Set.mem_iInter₂]
      intro i i_assmpt
      simp
      simp at ω_assmpt

      have ω_assmpt2: t-1 < hitting g s 0 N ω := by
        calc
          t-1 < t := by exact tt
          _ ≤ hitting g s 0 N ω := by exact ω_assmpt

      have ω_assmpt3: i < hitting g s 0 N ω := by
        calc
          i ≤ t-1 := by exact i_assmpt.right
          _ < hitting g s 0 N ω := by exact ω_assmpt2

      apply not_mem_of_lt_hitting ω_assmpt3

      exact i_assmpt.left

    have A_upto_meas : ∀ t, MeasurableSet[𝒢 t] (A_upto t) := by
      intro t
      refine MeasurableSet.biInter (Set.to_countable _) ?_
      intro k hk_mem
      apply (𝒢.mono hk_mem.right)
      exact measurableSet_preimage (g_meas k) hs.compl

    have hA_upto_meas_m0 : ∀ t, MeasurableSet[m0] (A_upto t) := by intro t; exact hm t _ (A_upto_meas t)
    have hA_upto_meas_tp1_m0 : ∀ t, MeasurableSet[m0] (A_upto (t+1)) := by intro t; exact hm (t+1) _ (A_upto_meas (t+1))
    have hA_tp1_meas_m0 : ∀ t, MeasurableSet[m0] (A (t+1)) := by intro t; exact hm (t+1) _ (measurableSet_preimage (g_meas (t+1)) hs.compl)
    have sets_equal : ∀ t, (⋂ k ∈ Set.Icc 0 (t + 1), {ω | g k ω ∉ s} = (⋂ k ∈ Set.Icc 0 t, {ω | g k ω ∉ s}) ∩ {ω | g (t + 1) ω ∉ s}) := by
      intro t
      apply my_Icc_inter (fun k => {ω | g k ω ∉ s}) t

    have adap : Adapted 𝒢 g := fun t => Measurable.stronglyMeasurable (g_meas t)

    have hitting_meas : ∀ t, MeasurableSet {ω | t ≤ hitting g s 0 N ω} := by
      intro t
      have h_stop: IsStoppingTime 𝒢 (hitting g s 0 N) := hitting_isStoppingTime adap hs
      have h_meas_sub : Measurable[IsStoppingTime.measurableSpace h_stop] (hitting g s 0 N) :=
          IsStoppingTime.measurable h_stop
      have h_le : IsStoppingTime.measurableSpace h_stop ≤ m0 :=
          IsStoppingTime.measurableSpace_le h_stop
      exact h_le {ω | t ≤ hitting g s 0 N ω} (h_meas_sub trivial)


    have prob_decay : ∀ t, ENNReal.toReal (μ (A_upto (t+1))) ≤ (1 - p) * ENNReal.toReal (μ (A_upto t)) := by
      intro t

      have ind_bounded_norm: ∀ (s : Set Ω), ∃ (C:ℝ), ∀ (ω : Ω), ‖Set.indicator s (1 : Ω → ℝ) ω‖ ≤ C := by
        intro s
        use (1:ℝ)
        intro ω
        simp only [Set.indicator_apply]
        split_ifs with h_mem
        simp
        rw[norm_zero]
        exact zero_le_one

      have ind_lower_bound {s : Set Ω} : ∀ ω, (0 :ℝ) ≤ Set.indicator s (1 : Ω → ℝ) ω := by
        intro ω
        have case1: ω ∈ s → 0 ≤ Set.indicator s (1:Ω→ℝ) ω := by
          intro ω_assmpt
          calc
            (0:ℝ) ≤ (1 :ℝ)  := by exact zero_le_one
            _ = Set.indicator s (1 : Ω → ℝ) ω := by apply (Set.indicator_of_mem ω_assmpt _).symm

        have case2: ¬ ω ∈ s → 0 ≤ Set.indicator s (1:Ω→ℝ) ω := by
          intro ω_assmpt
          calc
            (0:ℝ) ≤ 0 := by exact Eq.ge rfl
            _ = Set.indicator s (1 : Ω → ℝ) ω := by apply (Set.indicator_of_not_mem ω_assmpt _).symm

        apply byCases case1 case2

      have h_int_A_upto : Integrable (Set.indicator (A_upto t) (1 : Ω → ℝ)) μ :=
        Integrable.indicator (integrable_const 1) (hA_upto_meas_m0 t) -- Use measurability wrt m0
      have h_sm_A_upto : StronglyMeasurable[𝒢 t] (Set.indicator (A_upto t) (1 : Ω → ℝ)) :=
        (Measurable.stronglyMeasurable (Measurable.indicator measurable_const (A_upto_meas t)))
      have h_int_A_next : Integrable (Set.indicator (A (t+1)) (1 : Ω → ℝ)) μ :=
        Integrable.indicator (integrable_const 1) (hA_tp1_meas_m0 t) -- Use measurability wrt m0

      have h_int_comp : Integrable ((fun (ω:Ω) => Set.indicator (A_upto t) (1:Ω→ ℝ) ω) * fun ω => Set.indicator (A (t + 1)) 1 ω) μ := by
        have rw_step: ((fun (ω:Ω) => Set.indicator (A_upto t) (1:Ω→ℝ) ω) * (fun ω => Set.indicator (A (t + 1)) 1 ω)) = (fun ω => (Set.indicator (A_upto t) 1 ω) * (Set.indicator (A (t + 1)) 1 ω)) := by
          funext ω
          let f1 : Ω → ℝ := fun ω => Set.indicator (A_upto t) (1 : Ω → ℝ) ω
          let f2 : Ω → ℝ := fun ω => Set.indicator (A (t + 1)) (1 : Ω → ℝ) ω
          exact Pi.mul_apply f1 f2 ω

        rw[rw_step]
        refine Integrable.bdd_mul h_int_A_next (h_sm_A_upto.mono (hm t)).aestronglyMeasurable ?hfbdd
        apply ind_bounded_norm

      let condexp_A_next : Ω → ℝ := μ[Set.indicator (A (t+1)) 1 | 𝒢 t]
      have h_int_condexp : Integrable condexp_A_next μ :=
        integrable_condexp

      calc
        ENNReal.toReal (μ (A_upto (t+1))) = ∫ ω, Set.indicator (A_upto (t+1)) 1 ω ∂μ := by
          rw [integral_indicator_one (hA_upto_meas_tp1_m0 t)] -- Use integral version

        _ = ∫ ω, Set.indicator (A_upto t ∩ A (t+1)) 1 ω ∂μ := by
          congr with ω
          dsimp only [A_upto] -- A_upto (t+1) = ⋂ k ∈ Icc 0 (t+1), A k
          rw[sets_equal]

        _ = ∫ ω, Set.indicator (A_upto t) 1 ω * Set.indicator (A (t+1)) 1 ω ∂μ := by
          congr with ω
          exact (my_indicator_inter (A_upto t) ω).symm

        _ = ∫ ω, (μ[fun ω => Set.indicator (A_upto t) 1 ω * (Set.indicator (A (t+1)) 1 ω)| 𝒢 t]) ω ∂μ := by
          rw[my_condexp_int]

          apply Integrable.bdd_mul
          exact h_int_A_next
          exact Integrable.aestronglyMeasurable h_int_A_upto
          apply ind_bounded_norm
          --exact fm

        _ = ∫ ω, Set.indicator (A_upto t) 1 ω * (μ[Set.indicator (A (t+1)) 1 | 𝒢 t]) ω ∂μ := by
          apply my_int_meas_takeout
          exact h_int_comp
          exact h_int_A_next
          exact h_sm_A_upto

        _ ≤ ∫ ω, Set.indicator (A_upto t) 1 ω * (1 - p) ∂μ := by
          apply integral_mono_ae -- Need integrability of both sides
          apply Integrable.bdd_mul
          exact h_int_condexp
          exact Integrable.aestronglyMeasurable h_int_A_upto
          apply ind_bounded_norm

          exact Integrable.mul_const h_int_A_upto (1 - p)
          apply Filter.EventuallyLE.mul_le_mul
          apply Filter.EventuallyLE.refl
          dsimp only[A]
          simp[pos_prob t]

          apply MeasureTheory.condexp_nonneg

          apply Filter.univ_mem'
          intro x
          simp

          apply ind_lower_bound x
          apply Filter.univ_mem'
          intro x
          simp
          apply ind_lower_bound x

        _ = ∫ ω, (1 - p) * Set.indicator (A_upto t) 1 ω ∂μ := by
          congr with ω
          linarith

        _ = (1 - p) * ∫ ω, Set.indicator (A_upto t) 1 ω ∂μ := by
          exact integral_mul_left (1 - p) fun a => (A_upto t).indicator 1 a

        _ = (1 - p) * ENNReal.toReal (μ (A_upto t)) := by
          rw [integral_indicator_one (hA_upto_meas_m0 t)] -- Use integral version


    -- Induction to show μ (A_upto t) ≤ (1 - p)^t
    have prob_bound_pow : ∀ t, ENNReal.toReal (μ (A_upto t)) ≤ (1 - p)^t := by
      intro t
      induction t with
      | zero =>

        simp_all only [Set.Icc_self, Set.mem_singleton_iff, Set.iInter_iInter_eq_left]

        simp only [@pow_zero ℝ _ (1 - p)]

        have prob_bound_one_b : (0 : ℝ) ≤ (1:ℝ) -  ENNReal.toReal (μ (A 0)) := by
          calc
            0 ≤ ENNReal.toReal (1 - (μ (A 0))) := by exact toReal_nonneg --simp_all only [prob_le_one]
            _ = (ENNReal.toReal 1) - ENNReal.toReal (μ (A 0)) := by
              apply ENNReal.toReal_sub_of_le prob_le_one
              exact one_ne_top
            _ = (1:ℝ) -  ENNReal.toReal (μ (A 0)) := by simp

        dsimp only [A_upto]
        dsimp only [A] at prob_bound_one_b
        simp
        linarith[prob_bound_one_b]

      | succ k ih =>
        calc
          ENNReal.toReal (μ (A_upto (k + 1))) ≤ (1 - p) * ENNReal.toReal (μ (A_upto k)) := prob_decay k
          _ ≤ (1 - p) * (1 - p) ^ k := by
            apply mul_le_mul_of_nonneg_left ih
            linarith [p_lt_one]
          _ = ((1 - p)^(k + 1) : ℝ) := by exact Eq.symm (pow_succ' (1 - p) k)


    calc
      ∫⁻ ω, ↑(hitting g s 0 N ω) ∂μ

      _ ≤ ∫⁻ ω, (∑ t ∈ Finset.Icc 0 N, Set.indicator {ω | t ≤ (hitting g s 0 N ω) } (fun _ => (t : ℕ)) ) ω ∂μ := by
        apply lintegral_mono
        refine my_nat_cast_le (fun a => hitting g s 0 N a) (fun a => Finset.sum (Icc 0 N) (fun t => Set.indicator {ω | t ≤ hitting g s 0 N ω} fun x => t) a) ?le
        apply hitting_reformulation2 g N s

      _ = ∫⁻ ω, (∑ t ∈ Finset.Icc 0 N, ↑((fun t => (Set.indicator {ω | t ≤ (hitting g s 0 N ω) } (fun _ => t) ) ) t)) ω ∂μ := by
        apply lintegral_congr
        intro ω
        simp

      _ = ∫⁻ ω, (∑ t ∈ Finset.Icc 0 N, ((fun t => (Set.indicator {ω | t ≤ (hitting g s 0 N ω) } (fun _ => (t :ℝ≥0∞)) ) ) t)) ω ∂μ := by
        apply lintegral_congr
        intro ω
        simp
        refine Finset.sum_congr rfl ?h.a
        intro x _

        dsimp only [Set.indicator]
        split_ifs with h_mem_S

        exact rfl
        simp

      _ = (∑ t ∈ Finset.Icc 0 N, (fun t => ∫⁻ ω, Set.indicator {ω | t ≤ (hitting g s 0 N ω) } (fun _ => (t : ℝ≥0∞)) ω ∂μ) t)  := by
        simp
        apply lintegral_finset_sum' (Finset.Icc 0 N)
        intro t _

        refine Measurable.aemeasurable ?_
        apply Measurable.indicator
        exact measurable_const
        exact hitting_meas t

      _ = (∑ t ∈ Finset.Icc 0 N, (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) t)  := by
        apply Finset.sum_congr rfl ?h.b
        intro t _
        dsimp

        refine lintegral_indicator_const ?meas (t : ℝ≥0∞)
        exact hitting_meas t

      _ = (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) 0 + (∑ t ∈ Finset.Icc 1 N, (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) t)  := by

        have zero_in_icc: 0 ∈ Icc 0 N := by
          rw[Finset.mem_Icc]
          constructor
          exact Nat.zero_le 0
          exact Nat.zero_le N

        refine sum_take_one_out2 (fun (t:ℕ) => (t * μ {ω | t ≤ (hitting g s 0 N ω) }) ) zero_in_icc

      _ = 0 * μ {ω | 0 ≤ (hitting g s 0 N ω) } + (∑ t ∈ Finset.Icc 1 N, (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) t) := by
        simp

      _ = 0 + (∑ t ∈ Finset.Icc 1 N, (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) t) := by
        rw[zero_mul]

      _ = (∑ t ∈ Finset.Icc 1 N, (fun t => t * μ {ω | t ≤ (hitting g s 0 N ω) } ) t)  := by
        apply zero_add

      _ = (∑ t ∈ Finset.Icc 1 N, (fun t => t * μ (A_upto (t-1))) t) := by
        apply Finset.sum_congr rfl ?h.c
        intro t t_assmpt
        have t_bounds0 : 1 ≤ t ∧ t ≤ N := by apply my_t_icc_bounds2 t_assmpt
        --have t_bounds : (t: ℝ≥0∞) ≠ 0 ∧ (t: ℝ≥0∞) ≠ ⊤ := by apply my_t_icc_bounds t_assmpt
        exact
          Eq.symm
            (Mathlib.Tactic.LinearCombination.mul_pf rfl (congrArg (⇑μ) (A_upto_equiv t t_bounds0)))
        --exact Eq.symm (Mathlib.Tactic.LinearCombination.mul_const_eq (congrArg (⇑μ) (A_upto_equiv t t_bounds0)) ↑t)
        --apply (mul_right_inj t_bounds.left t_bounds.right).mpr
        --rw[A_upto_equiv t t_bounds0]

      _ ≤ (∑ t ∈ Finset.Icc 1 N, (fun t => ↑t * ENNReal.ofReal ((1-p)^(t-1)) ) t) := by
        apply Finset.sum_le_sum
        intro t t_assmpt
        change (t * (μ (A_upto (t-1)):ℝ≥0∞) ≤ ↑t * ENNReal.ofReal ((1 - p) ^ (t - 1)))
        have t_bounds : (t: ℝ≥0∞) ≠ 0 ∧ (t: ℝ≥0∞) ≠ ⊤ := by apply my_t_icc_bounds t_assmpt

        apply (mul_le_mul_left t_bounds.left t_bounds.right).mpr

        apply (le_ofReal_iff_toReal_le ?hy ?hx).mpr

        apply prob_bound_pow (t-1)
        exact measure_ne_top μ (A_upto (t - 1))

        -- Prove that 0 ≤ (1-p)^(t-1)
        refine pow_nonneg ?hx.H (t - 1)
        linarith[p_pos]

      _ ≤ (∑' t : ℕ, ↑t * ENNReal.ofReal ((1-p)^(t-1)) ) := by
        exact ENNReal.sum_le_tsum (Icc 1 N)

      _ = ((∑' (t : ℕ), ↑t * ENNReal.ofReal ((1-p)^t * (1-p)⁻¹) )) := by
        apply tsum_congr
        intro t

        have h_1mp_pos : 0 < 1-p := sub_pos.mpr p_lt_one
        have h_1mp_ne_zero : 1-p ≠ 0 := ne_of_gt h_1mp_pos

        by_cases ht_zero : t = 0

        -- Case 1: t = 0
        simp[ht_zero]

        -- Case 2: t ≠ 0
        congr 2

        rw [eq_mul_inv_iff_mul_eq₀ h_1mp_ne_zero]
        rw[mul_comm]
        exact (mul_pow_sub_one ht_zero (1 - p))

      _ =  ((∑' (t : ℕ), ENNReal.ofReal (t * ((1-p)^t * (1-p)⁻¹)) )) := by
        apply tsum_congr
        intro t
        rw[ennreal_coe_nat_mul_ofReal]

      _ = ENNReal.ofReal ((∑' (t : ℕ),  (t * ((1-p)^t * (1-p)⁻¹)) )) := by

        have hf_nonneg : ∀ (t : ℕ), 0 ≤ ↑t * ((1 - p) ^ t * (1 - p)⁻¹) := by
          intro n
          apply mul_nonneg
          exact cast_nonneg n
          apply mul_nonneg
          apply pow_nonneg
          linarith[p_pos]
          apply inv_nonneg.mpr
          simp
          linarith[p_lt_one]

        refine (ofReal_tsum_of_nonneg hf_nonneg ?summable_f2).symm
        apply my_summable_expression p p_pos p_lt_one

      _ < ∞ := by
        exact ofReal_lt_top

-- Show that the distance is adapted to the filtration
lemma g_adapted
  (n : ℕ+)
  (x0 : Bitstring n)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  Adapted 𝒢 g := by

    intro x g t
    dsimp only [g]
    have onemax_m : Measurable (onemax : Bitstring n → ℝ) := measurable_from_top

    have xt_sm : StronglyMeasurable[𝒢 t] (x t) := by
      dsimp only [x]
      apply oneplusoneStronglyMeasurable x0 filt rand_bits rand_is_mut_prob onemax measurable_from_top ms0 t
    have xt_m : Measurable[𝒢 t] (x t) := by exact StronglyMeasurable.measurable xt_sm

    have onemax_xt_sm : StronglyMeasurable[𝒢 t] (fun ω => onemax (x t ω)) := by
      have comp_m : Measurable[𝒢 t] (onemax ∘ (x t)) := by
        apply Measurable.comp onemax_m xt_m
      exact Measurable.stronglyMeasurable comp_m

    have const_n_sm : StronglyMeasurable[𝒢 t] (fun _ => (n : ℝ)) := stronglyMeasurable_const

    apply StronglyMeasurable.sub
    exact const_n_sm
    exact onemax_xt_sm

-- Show that the distance is measurable
lemma g_meas
  (n : ℕ+)
  (x0 : Bitstring n)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t)) :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  ∀ (t : ℕ), Measurable[𝒢 t] (g t) := by
    intro x g t
    have adap : Adapted 𝒢 g := by exact g_adapted n x0 filt rand_bits rand_is_mut_prob ms0
    have g_sm : StronglyMeasurable[𝒢 t] (g t) := by exact adap t
    have g_m : Measurable[𝒢 t] (g t) := StronglyMeasurable.measurable g_sm
    exact g_m

-- Show that the distance is integrable.
lemma g_int
  (n : ℕ+)
  (x0 : Bitstring n)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (fm_i : IsFiniteMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)

  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t)) :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  ∀ t : ℕ, Integrable (g t) μ := by

  intro x g t
  have om_meas0: Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top

  have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
    intro t
    have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
      apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t
    refine Measurable.le (hm t) h

  have meas_bit_i: ∀t, ∀ i, Measurable (fun ω => getBit (x t ω) i) := by
    intro t i
    apply measurable_bit_from_measurable_vector2 (x t) (opo_m t) i

  refine Integrable.sub ?_ ?_
  apply integrable_const
  apply int_onemax_x (x t)
  apply meas_bit_i t
  exact fm_i

-- The corollary to the theorem above showing that the (1+1) EA has finite expected hitting time on Onemax.
theorem runtime_oneplusone_onemax_integrable
  (N : ℕ)
  (n : ℕ+)
  (geq_two : 2 ≤ n)
  (x0 : Bitstring n)
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (opo_m : ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)))
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))

  :
  let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
  let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
  let T := hitting g non_positive 0 N
  Integrable (fun ω => ((T ω) : ℝ)) μ := by

  intro x g T

  have adap : Adapted 𝒢 g := by
    exact g_adapted n x0 filt rand_bits rand_is_mut_prob ms0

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
    apply Filter.univ_mem'--eventually_of_forall
    intro ω
    simp

  have non_pos_meas: MeasurableSet non_positive := by
    dsimp only[non_positive]
    refine IsClosed.measurableSet ?h_closed
    refine isClosed_le ?_ ?_
    exact continuous_id'
    exact continuous_const

  have meas_g : ∀ (t : ℕ), Measurable[𝒢 t] (g t) := by
    exact g_meas n x0 filt rand_bits rand_is_mut_prob ms0

  constructor
  exact T_ae_meas
  refine (hasFiniteIntegral_iff_ofReal ?h3).mpr ?_
  apply T_nonneg

  change ∫⁻ (a : Ω), ENNReal.ofReal (Nat.cast (hitting g non_positive 0 N a)) ∂μ < ⊤
  simp_rw [ENNReal.ofReal_natCast]
  change (∫⁻ (ω : Ω), (fun ω' => ↑(hitting g non_positive 0 N ω')) ω ∂μ < ⊤)

  have p_pos : 0 <  ENNReal.toReal (p_lower_bound n) := by exact p_lower_bound_pos n
  have p_lt_one : ENNReal.toReal (p_lower_bound n) < 1 := by exact p_lower_bound_lt_one n geq_two
  apply integrable_hitting_time g N non_positive non_pos_meas prob_meas hm meas_g (ENNReal.toReal (p_lower_bound n)) p_pos p_lt_one


  have opo_meas : ∀ t, ∀ y, MeasurableSet {ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = y } := by
    intro t y
    exact measurable_set_eq (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) (opo_m t) y

  apply upper_bound_not_hit_target n x0 fm hm filt geq_two rand_bits rand_is_mut_prob ms0 mx opo_meas indep_mut2
  exact N

  exact fm


/-

Theorem showing that the (1+1) EA has expected runtime O(n^2) on Onemax. This theorem
assumes that the expected hitting time is finite. Later, we precise a more precise (1+o(1))enln(n) bound.
-/

theorem runtime_oneplusone_onemax_conditional_integrability
  (N : ℕ)
  (n : ℕ+)
  (x0 : Bitstring n)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
    let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
    let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
    let T := hitting g non_positive 0 N

    Integrable (fun ω => ((T ω) : ℝ)) μ →
    (n : ℝ) ≥ ENNReal.toReal (p1 n) * ∫ (ω : Ω), ↑(T ω) ∂μ := by

    intro x g T runtime_int

    let Δ (t : ℕ) : Ω → ℝ := (fun ω => onemax (x t ω) - onemax (x (t-1) ω))
    let ε : Ω → ℝ := (fun _ => ENNReal.toReal (p1 n) )
    let ind_non_opt (t:ℕ) (f : Ω→ ℝ) := Set.indicator { ω | g t ω > 0} f


    let not_found_opt (t:ℕ) (f : Ω → ℝ) := Set.indicator { ω | T ω ≥ t+1} f

    have adap : Adapted 𝒢 g := by exact g_adapted n x0 filt rand_bits rand_is_mut_prob ms0

    have om_meas0: Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top

    have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t
        refine Measurable.le (hm t) h

    have meas_bit_i: ∀t, ∀ i, Measurable (fun ω => getBit (x t ω) i) := by
      intro t i
      apply measurable_bit_from_measurable_vector2 (x t) (opo_m t) i

    have int: ∀t, Integrable (g t) μ := by
      intro t
      refine Integrable.sub ?_ ?_
      apply integrable_const
      apply int_onemax_x (x t) (meas_bit_i t) fm

    have drift_int: ∀t, Integrable (g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) μ := by
      intro t
      apply Integrable.sub
      apply Integrable.sub
      apply int t
      apply int (t+1)
      exact integrable_const (ENNReal.toReal (p1 n))

    have eps_pos : 0 ≤ ENNReal.toReal (p1 n) := by exact toReal_nonneg

    have eps_drift: (∀ t : ℕ,  0 ≤ᵐ[μ] μ[(ind_non_opt t) (g t - g (t+1) - ε)|𝒢 t] ) :=
      by apply drift_opo_onemax n x0 fm hm filt rand_bits rand_is_mut_prob ms0 indep_mut

    have c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[(ind_non_opt t) (g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t]  :=
      by apply eps_drift

    have g_meas: ∀t, MeasurableSet[𝒢 t] {ω | g t ω > 0} := by
      intro t
      have g_sm : StronglyMeasurable[𝒢 t] (g t) := by exact adap t
      have g_m : Measurable[𝒢 t] (g t) := StronglyMeasurable.measurable g_sm
      exact g_m (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))

    have c2 : ∀ t : ℕ, 0 ≤ᵐ[μ] ((ind_non_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) := by
      intro t
      calc
        0 ≤ᵐ[μ] μ[(ind_non_opt t) (g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t] := by exact c1 t
        _ =ᵐ[μ] ((ind_non_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) := by
          apply condexp_meas_smul
          apply drift_int t
          exact g_meas t

    have c3 : ∀ t : ℕ, 0 ≤ᵐ[μ] (not_found_opt t) ((ind_non_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) := by
      intro t
      apply indicator_ineq1
      apply hitting_meas1
      apply adap
      apply c2 t

    have subs: ∀ t, { ω | T ω ≥ t+1} ⊆ { ω | g t ω > 0} := by
      intro t
      refine Set.setOf_subset_setOf.mpr ?_
      intro ω
      intro t_assmpt
      have g_not_hit : g t ω ∉ non_positive := by
        apply not_mem_of_lt_hitting
        linarith[t_assmpt]
        exact Nat.zero_le t
      exact not_le.mp g_not_hit

    have c4 : ∀ t : ℕ, 0 ≤ᵐ[μ] (not_found_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t]) := by
      intro t
      calc
        0 ≤ᵐ[μ] (not_found_opt t) ((ind_non_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) := by exact c3 t
        _ ≤ᵐ[μ] (not_found_opt t) ( (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) := by
          dsimp only [not_found_opt]
          rw[(indicator_subset  ( (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t])) (subs t))]

    have c5 : ∀ t : ℕ, 0 ≤ᵐ[μ]  μ[(not_found_opt t) (g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t] := by
      intro t
      calc
        0 ≤ᵐ[μ] (not_found_opt t) (μ[(g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t]) := by exact c4 t
        _ =ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1)  - (fun _ =>  ENNReal.toReal (p1 n))) | 𝒢 t] := by
          apply Filter.EventuallyEq.symm
          apply condexp_meas_smul
          apply drift_int t
          have T_is_stopping : IsStoppingTime 𝒢 T := by
            apply hitting_isStoppingTime adap (measurableSet_Iic : MeasurableSet {x : ℝ | x ≤ 0})
          have T_le_t_meas :  MeasurableSet[𝒢 t] {ω | T ω ≤ t} := T_is_stopping t
          have set_eq : { ω | T ω ≥ t+1 } = {ω | T ω ≤ t}ᶜ := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
            exact Iff.trans Nat.succ_le_iff Nat.not_le.symm
          exact set_eq ▸ MeasurableSet.compl T_le_t_meas

    have c6: ∫ (ω : Ω), (fun ω => n - onemax (x 0 ω)) ω ∂μ - ∫ (ω : Ω), (n - onemax (x (T ω) ω)) ∂μ ≥ ENNReal.toReal (p1 n) * ∫ (ω : Ω), ↑(T ω) ∂μ := by
      apply additive_drift2 fm adap int eps_pos runtime_int
      apply c5

    have simpl1: ∀ω, (0:ℝ) ≤ (n - onemax (x (T ω) ω))  := by
      intro ω
      apply sub_nonneg.mpr
      apply onemax_ub

    have simpl2 (x : Bitstring n) : onemax x ≥ 0  := by
      dsimp only [onemax]
      apply Finset.sum_nonneg
      intro i _
      dsimp [bool_to_real]
      exact cond_lb (getBit x i)

    have simpl4 : ∫ (ω : Ω), (fun ω => n - onemax (x 0 ω)) ω ∂μ ≤ n := by
      calc
        ∫ (ω : Ω), (fun ω => n - onemax (x 0 ω)) ω ∂μ ≤ ∫ (ω : Ω), (fun _ => (n:ℝ)) ω ∂μ := by
          apply integral_mono
          apply integrable_sub
          apply integrable_const (n:ℝ)
          dsimp only [x, oneplusone_ea]
          apply integrable_const (onemax x0)

          simp

          intro x
          simp
          exact simpl2 _

        _ = n := by
          rw [integral_const]
          simp
          --simp_all only [measureReal_univ_eq_one, smul_eq_mul, one_mul]


    have simpl5: ∫ (ω : Ω), (n - onemax (x (T ω) ω)) ∂μ ≥ 0 := by
      apply integral_nonneg
      exact simpl1


    have simpl6 : (n : ℝ) ≥ ENNReal.toReal (p1 n) * ∫ (ω : Ω), ↑(T ω) ∂μ := by
      calc
        (n : ℝ) ≥ ∫ (ω : Ω), (fun ω => n - onemax (x 0 ω)) ω ∂μ - ∫ (ω : Ω), (n - onemax (x (T ω) ω)) ∂μ := by linarith[simpl4, simpl5]
        _ ≥ ENNReal.toReal (p1 n) * ∫ (ω : Ω), ↑(T ω) ∂μ := by exact c6

    exact simpl6

lemma int_log (f : Ω → ℝ) (h : Integrable f μ) (hf_nonneg : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω => Real.log (1 + f ω)) μ := by
  apply Integrable.mono h
  · exact (Real.measurable_log.comp (measurable_const.add measurable_id)).comp_aemeasurable
      h.1.aemeasurable |>.aestronglyMeasurable
  · filter_upwards with ω
    have h0 : (0:ℝ) ≤ f ω := hf_nonneg ω
    have hlog_nonneg : 0 ≤ Real.log (1 + f ω) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + f ω) ≤ f ω := by
      have := Real.log_le_sub_one_of_pos (x := 1 + f ω) (by linarith)
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, abs_of_nonneg h0]
    exact hlog_le


theorem runtime_oneplusone_onemax_conditional_integrability_multiplicative
  (N : ℕ)
  (n : ℕ+)
  (n_geq_two : 2 ≤ n)
  (c_pos : 0 < c)
  (x0 : Bitstring n)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
    let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
    let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
    let T := hitting g non_positive 0 N

    Integrable (fun ω => ((T ω) : ℝ)) μ →
    ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1+c) * (Real.exp 1) * n * Real.log (1+n/c) := by

    intro x g T runtime_int

    let δ : Ω → ℝ := (fun _ => ENNReal.toReal (p1 n) )
    let ind_non_opt (t:ℕ) (f : Ω→ ℝ) := Set.indicator { ω | g t ω > 0} f

    let not_found_opt (t:ℕ) (f : Ω → ℝ) := Set.indicator { ω | T ω ≥ t+1} f

    have adap : Adapted 𝒢 g := by exact g_adapted n x0 filt rand_bits rand_is_mut_prob ms0

    have om_meas0: Measurable (onemax : Bitstring n → ℝ) := by exact measurable_from_top

    have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt om_meas0 ms0 t
        refine Measurable.le (hm t) h

    have meas_bit_i: ∀t, ∀ i, Measurable (fun ω => getBit (x t ω) i) := by
      intro t i
      apply measurable_bit_from_measurable_vector2 (x t) (opo_m t) i

    have int: ∀t, Integrable (g t) μ := by
      intro t
      refine Integrable.sub ?_ ?_
      apply integrable_const
      apply int_onemax_x (x t) (meas_bit_i t) fm

    have eps_pos : 0 ≤ ENNReal.toReal (p1 n) := by exact toReal_nonneg

    have delta_drift: (∀ t : ℕ,  0 ≤ᵐ[μ] μ[(ind_non_opt t) ((1-δ)*(g t) - g (t+1) )|𝒢 t] ) :=
      by apply drift_opo_onemax_multiplicative n x0 fm hm filt rand_bits rand_is_mut_prob ms0 indep_mut

    have c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[(ind_non_opt t) ((1-δ)*(g t) - g (t+1) ) | 𝒢 t]  :=
      by apply delta_drift

    have g_meas: ∀t, MeasurableSet[𝒢 t] {ω | g t ω > 0} := by
      intro t
      have g_sm : StronglyMeasurable[𝒢 t] (g t) := by exact adap t
      have g_m : Measurable[𝒢 t] (g t) := StronglyMeasurable.measurable g_sm
      exact g_m (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))

    have c2 : ∀ t : ℕ, 0 ≤ᵐ[μ] ((ind_non_opt t) (μ[((1-δ)*(g t) - g (t+1) ) | 𝒢 t])) := by

      intro t
      calc
        (0 : Ω → ℝ) ≤ᵐ[μ] μ[(ind_non_opt t) ((1-δ)*(g t) - g (t+1) ) | 𝒢 t] := by exact c1 t
        _ =ᵐ[μ] ((ind_non_opt t) (μ[((1-δ)*(g t) - g (t+1)  ) | 𝒢 t])) := by
          apply condexp_meas_smul
          refine Integrable.sub ?f_int.hf (int (t + 1))
          exact Integrable.const_mul (int t) (1 - ENNReal.toReal (p1 n))
          exact g_meas t

    have c3 : ∀ t : ℕ, 0 ≤ᵐ[μ] (not_found_opt t) ((ind_non_opt t) (μ[((1-δ)*(g t) - g (t+1)  ) | 𝒢 t])) := by
      intro t
      apply indicator_ineq1
      apply hitting_meas1
      apply adap
      apply c2 t

    have subs: ∀ t, { ω | T ω ≥ t+1} ⊆ { ω | g t ω > 0} := by
      intro t
      refine Set.setOf_subset_setOf.mpr ?_
      intro ω
      intro t_assmpt
      have g_not_hit : g t ω ∉ non_positive := by
        apply not_mem_of_lt_hitting
        linarith[t_assmpt]
        exact Nat.zero_le t
      exact not_le.mp g_not_hit

    have c4 : ∀ t : ℕ, 0 ≤ᵐ[μ] (not_found_opt t) (μ[((1-δ)*(g t) - g (t+1) ) | 𝒢 t]) := by
      intro t
      calc
        0 ≤ᵐ[μ] (not_found_opt t) ((ind_non_opt t) (μ[((1-δ)*(g t) - g (t+1)  ) | 𝒢 t])) := by exact c3 t
        _ ≤ᵐ[μ] (not_found_opt t) ( (μ[((1-δ)*(g t) - g (t+1) ) | 𝒢 t])) := by
          dsimp only [not_found_opt]
          rw[(indicator_subset  ( (μ[((1-δ)*(g t) - g (t+1) ) | 𝒢 t])) (subs t))]

    have c5 : ∀ t : ℕ, 0 ≤ᵐ[μ]  μ[(not_found_opt t) ((1-δ)*(g t) - g (t+1) ) | 𝒢 t] := by
      intro t
      calc
        0 ≤ᵐ[μ] (not_found_opt t) (μ[((1-δ)*(g t) - g (t+1)) | 𝒢 t]) := by exact c4 t
        _ =ᵐ[μ] μ[(not_found_opt t) ((1-δ)*(g t) - g (t+1)  ) | 𝒢 t] := by
          apply Filter.EventuallyEq.symm
          apply condexp_meas_smul
          refine Integrable.sub (Integrable.const_mul (int t) (1 - ENNReal.toReal (p1 n))) (int (t + 1))
          have T_is_stopping : IsStoppingTime 𝒢 T := by
            apply hitting_isStoppingTime adap (measurableSet_Iic : MeasurableSet {x : ℝ | x ≤ 0})
          have T_le_t_meas :  MeasurableSet[𝒢 t] {ω | T ω ≤ t} := T_is_stopping t
          have set_eq : { ω | T ω ≥ t+1 } = {ω | T ω ≤ t}ᶜ := by
            ext ω; simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
            exact Iff.trans Nat.succ_le_iff Nat.not_le.symm
          exact set_eq ▸ MeasurableSet.compl T_le_t_meas

    let x_min := 1
    have x_min_prop : ∀ (t : ℕ) (ω : Ω), 0 < g t ω → ↑x_min ≤ g t ω := by
      intro t ω non_opt
      dsimp[x_min]
      dsimp[g] at non_opt ⊢
      have hne : onemax (x t ω) ≠ (n:ℝ) := by
        intro h
        rw [h] at non_opt
        linarith
      have hle : onemax (x t ω) ≤ (n:ℝ) - 1 := onemax_non_opt_cond2 (x t ω) hne
      push_cast
      linarith


    have g_nonneg : ∀ (t : ℕ) (ω : Ω), 0 ≤ g t ω := by
      intro t ω
      dsimp[g]
      simp
      exact onemax_ub (x t ω)


    have c6: ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1/ENNReal.toReal (p1 n)) * (1 + c / 1) * ∫ (ω : Ω), (1 + g 0 ω / c).log ∂μ := by
      dsimp[g]
      have x_min_pos : (0 : ℝ) < 1 := by linarith
      have delta_pos : (0 : ℝ) < ENNReal.toReal (p1 n) := by
        apply ENNReal.toReal_pos (p1_pos n n_geq_two).ne' (p1_ne_top n)

      apply multiplicative_drift_normalised fm adap int delta_pos x_min_pos c_pos ?h_x_min ?h_f_nonneg runtime_int
      apply c5
      dsimp[x_min] at x_min_prop
      exact_mod_cast x_min_prop
      dsimp[x_min]
      exact g_nonneg

    have simpl2 (x : Bitstring n) : onemax x ≥ 0  := by
      dsimp only [onemax]
      apply Finset.sum_nonneg
      intro i _
      dsimp [bool_to_real]
      exact cond_lb (getBit x i)

    have simpl4 : ∫ (ω : Ω), (Real.log (1 + (n - onemax (x 0 ω))/c)) ∂μ ≤ Real.log (1+n/c) := by
      calc
        ∫ (ω : Ω), (Real.log (1 + (n - onemax (x 0 ω))/c)) ∂μ ≤ ∫ (ω : Ω), (fun _ => Real.log (1+(n:ℝ)/c)) ω ∂μ := by
          apply integral_mono
          apply int_log (f := fun ω => (n - onemax (x 0 ω))/c)
          exact Integrable.div_const (int 0) c
          intro a
          apply div_nonneg
          exact g_nonneg 0 a
          exact le_of_lt c_pos

          apply integrable_const (1 + ↑↑n / c).log
          simp
          intro a
          beta_reduce
          apply Real.log_le_log
          refine Right.add_pos_of_pos_of_nonneg ?h.hx.ha ?h.hx.hb
          exact zero_lt_one

          apply div_nonneg
          simp
          apply onemax_ub
          apply le_of_lt c_pos

          simp
          apply div_le_div
          exact cast_nonneg ↑n

          simp
          exact simpl2 (x 0 a)
          apply c_pos
          exact Preorder.le_refl c

        _ = Real.log (1+(n:ℝ)/c) := by
          rw [integral_const]
          simp

    have simpl8 : ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1+c) * (Real.exp 1) * n * Real.log (1+n/c) := by
      calc
        ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1/ENNReal.toReal (p1 n)) * (1 + c / 1) * ∫ (ω : Ω), (1 + g 0 ω / c).log ∂μ := by exact c6

        _ = ((1/ENNReal.toReal (p1 n)) * (1 + c )) * ∫ (ω : Ω), (1 + g 0 ω / c).log ∂μ := by
          linarith

        _ ≤ ((1/ENNReal.toReal (p1 n)) * (1 + c )) *  (1 + n / c).log := by
          refine mul_le_mul ?h₁ ?h₂ ?c0 ?b0
          apply Preorder.le_refl
          apply simpl4
          apply integral_nonneg
          intro a
          beta_reduce
          simp
          apply Real.log_nonneg
          simp
          apply div_nonneg
          exact g_nonneg 0 a
          apply le_of_lt c_pos

          apply mul_nonneg
          exact one_div_nonneg.mpr eps_pos
          linarith[c_pos]

        _ ≤ (1+c) * (Real.exp 1) * n * Real.log (1+n/c) := by

          have hd : (0:ℝ) < Real.exp (-1) * (1 / (n:ℝ)) :=
            mul_pos (Real.exp_pos _) (by positivity)
          have hinv : 1 / ENNReal.toReal (p1 n) ≤ Real.exp 1 * n := by
            have h1 : 1 / ENNReal.toReal (p1 n) ≤ 1 / (Real.exp (-1) * (1 / (n:ℝ))) :=
              one_div_le_one_div_of_le hd (p1_lb n n_geq_two)
            have h2 : 1 / (Real.exp (-1) * (1 / (n:ℝ))) = Real.exp 1 * n := by
              rw [Real.exp_neg]
              field_simp
            linarith [h1, h2.le, h2.ge]
          have hL : (0:ℝ) ≤ Real.log (1 + (n:ℝ)/c) :=
            Real.log_nonneg (by have : (0:ℝ) ≤ (n:ℝ)/c := by positivity
                                linarith)
          have hc1 : (0:ℝ) ≤ 1 + c := by linarith [c_pos]
          refine mul_le_mul_of_nonneg_right ?_ hL
          calc 1 / ENNReal.toReal (p1 n) * (1 + c)
              = (1 + c) * (1 / ENNReal.toReal (p1 n)) := by ring
            _ ≤ (1 + c) * (Real.exp 1 * n) := mul_le_mul_of_nonneg_left hinv hc1
            _ = (1 + c) * Real.exp 1 * n := by ring


    exact simpl8



/-

This is a preliminary analysis that uses the additive drift theorem directly. This is the unconditional theorem stating
that (1+1) EA has expected runtime O(n^2) on Onemax. The theorem first uses the corrolary above to show that the expected
hitting time is finite, then invokes the additive drift theorem to show the upper bound on the expected running time.

Note that this bound is mathematically correct but not asymptotically tight. The true expected running time is
enlog n(1+o(1)). A more precise theorem can be obtained by formalising a multiplicative drift theorem.

The theorem makes two assumptions about the independence of random bits rand_bits (t+1) used to produce the
new search point in iteration t+1 from the current search point x t. These assumptions are met by the (1+1) EA

indep_mut assumes that rand_bits (t+1) is independent of each bit in x t.
indep_mut2 assumes that rand_bits (t+1) is independent of x t.

-/

theorem runtime_oneplusone_onemax
  (N : ℕ)
  (n : ℕ+)
  (x0 : Bitstring n)
  (geq_two : 2 ≤ n)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
    let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
    let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
    let T := hitting g non_positive 0 N

    (n : ℝ) ≥ ENNReal.toReal (p1 n) * ∫ (ω : Ω), ↑(T ω) ∂μ := by

    have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt measurable_from_top ms0 t
        refine Measurable.le (hm t) h

    apply runtime_oneplusone_onemax_conditional_integrability N n x0 prob_meas hm fm filt rand_bits rand_is_mut_prob indep_mut ms0
    apply runtime_oneplusone_onemax_integrable N n geq_two x0 fm prob_meas hm filt rand_bits rand_is_mut_prob mx opo_m indep_mut2 ms0

/-

The following theorem uses the multiplicative drift theorem to obtain (1+c)en ln(1+n/c) upper bound on the expected runtime of (1+1) EA
which is valid for all c. The multiplicative drift theorem is conditional on finite expected hitting time. We obtain an unconditional
result by showing that the expected hitting time is finite.

-/

theorem runtime_oneplusone_onemax_multiplicative
  (N : ℕ)
  (n : ℕ+)
  (x0 : Bitstring n)
  (geq_two : 2 ≤ n)
  (c_pos : 0 < c)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
    let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
    let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
    let T := hitting g non_positive 0 N

    ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1+c) * (Real.exp 1) * n * Real.log (1+n/c) := by

    have opo_m: ∀ t, Measurable ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
        intro t
        have h: Measurable[𝒢 t] ((oneplusone_ea n (onemax : Bitstring n → ℝ) x0 rand_bits rand_is_mut_prob t)) := by
          apply oneplusone_measurable x0 rand_bits rand_is_mut_prob onemax filt measurable_from_top ms0 t
        refine Measurable.le (hm t) h

    apply runtime_oneplusone_onemax_conditional_integrability_multiplicative N n geq_two c_pos x0 prob_meas hm fm filt rand_bits rand_is_mut_prob indep_mut ms0
    apply runtime_oneplusone_onemax_integrable N n geq_two x0 fm prob_meas hm filt rand_bits rand_is_mut_prob mx opo_m indep_mut2 ms0

lemma opo_om_bound (n_geq_three : 3 ≤ n): Real.log (1+n*(Real.log n)) ≤ Real.log n + Real.log ((Real.log n)) + 1:= by

  have rw_exp : Real.log n + Real.log ((Real.log n)) + 1 = Real.log (n * Real.log n * Real.exp 1) := by
    calc
      Real.log n + Real.log ((Real.log n)) + 1
      _ = (Real.log n + Real.log ((Real.log n))) + Real.log (Real.exp 1) := by field_simp
      _ = Real.log (n * (Real.log n)) + Real.log (Real.exp 1) := by
        refine add_right_cancel_iff.mpr ?_
        refine Eq.symm (Real.log_mul ?hx ?hy)
        linarith[n_geq_three]
        refine Real.log_ne_zero_of_pos_of_ne_one ?hy.hx_pos ?hy.hx
        linarith[n_geq_three]
        linarith[n_geq_three]
      _ = Real.log ((n * (Real.log n)) * (Real.exp 1)) := by
        refine Eq.symm (Real.log_mul ?hx2 ?hy3)
        apply (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
        exact Real.exp_ne_zero 1

  rw[rw_exp]
  apply Real.log_le_log
  apply add_pos
  exact Real.zero_lt_one
  apply Real.mul_pos
  linarith[n_geq_three]
  apply Real.log_pos
  linarith[n_geq_three]

  calc
    (1:ℝ) + n * n.log ≤ (Real.log 3) + n * n.log := by
      refine add_le_add_right ?bc (n * n.log)
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h := Real.exp_one_lt_d9
      norm_num at h
      linarith

    _ ≤ n.log + n * n.log := by
      refine add_le_add_right ?bc2 (n * n.log)
      apply Real.log_le_log
      exact three_pos
      exact n_geq_three

    _ ≤ n.log * n + n * n.log := by
      apply add_le_add_right
      apply le_mul_of_one_le_right
      refine Real.log_nonneg ?bc.ha.hx
      linarith[n_geq_three]
      linarith[n_geq_three]

    _ = 2 * (n * n.log) := by
      linarith

    _ ≤ (Real.exp 1) * (n * n.log) := by
      refine mul_le_mul ?h₁ ?h₂ ?c0 ?b0

      have h := Real.exp_one_gt_d9
      norm_num at h
      linarith

      apply le_of_eq rfl

      apply mul_nonneg
      linarith[n_geq_three]
      apply Real.log_nonneg
      linarith[n_geq_three]

      exact Real.exp_nonneg 1

    _ = (n * n.log) * (Real.exp 1)  := by linarith


/-

This is the statement of the expected running time of the (1+1) EA on Onemax. We instantiate the theorem above for
the special case where c=1/ln n. This leads to the asymptotically tight upper bound of (1+o(1))enln(n).

-/

theorem runtime_oneplusone_onemax_final
  (n : ℕ+)
  (x0 : Bitstring n)
  (n_geq_three : 3 ≤ n)
  (prob_meas : IsProbabilityMeasure μ)
  (hm : ∀t, 𝒢 t ≤ m0)
  (fm : IsFiniteMeasure μ)
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (rand_bits : ℕ → Ω → Bitstring n)
  (mx : ∀ t, ∀ y, MeasurableSet {ω | rand_bits t ω = y })
  (rand_is_mut_prob : mut_prob μ n rand_bits)
  (indep_mut : ∀ t : ℕ, ∀ y : Bitstring n, ∀ i : Fin n,
    μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t]
      =ᵐ[μ] (ENNReal.toReal (μ {ω : Ω | rand_bits (t+1) ω = y})) • μ[{ ω : Ω | getBit (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) i = false }.indicator const_one | 𝒢 t] )
  (indep_mut2 : ∀ t : ℕ, ∀ y z : Bitstring n,
    mul_func (fun _ => ENNReal.toReal (μ {ω | rand_bits (t+1) ω = y})) (μ[(Set.indicator { ω : Ω | (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z } (1 : Ω → ℝ)) | 𝒢 t])
      =ᵐ[μ] μ[ { ω : Ω | rand_bits (t+1) ω = y ∧ (oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω) = z }.indicator const_one | 𝒢 t] )
  (ms0 : ∀t, Measurable[𝒢 t] (rand_bits t))
  :
    let x (t : ℕ) : Ω → Bitstring n := (fun ω => oneplusone_ea n onemax x0 rand_bits rand_is_mut_prob t ω)
    let g (t : ℕ) : Ω → ℝ := (fun ω => n - onemax (x t ω))
    let T := hitting g non_positive 0 N

    ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1+1/Real.log n) * (Real.exp 1) * n * (Real.log n + Real.log (Real.log n) + 1) := by
      intro x g T
      have c_pos : 0 < 1 / Real.log n := by
        apply div_pos
        exact Real.zero_lt_one
        apply Real.log_pos
        simp
        exact lt_of_succ_lt n_geq_three

      have n_geq_two : 2 ≤ n := by
        exact le_of_lt n_geq_three

      have first_bound : ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1+1/Real.log n) * (Real.exp 1) * n * Real.log (1+n/(1/Real.log n)) := by
        apply runtime_oneplusone_onemax_multiplicative N n x0 n_geq_two c_pos prob_meas hm fm filt rand_bits mx rand_is_mut_prob indep_mut indep_mut2 ms0

      calc
        ∫ (ω : Ω), ↑(T ω) ∂μ
        _ ≤ (1+1/Real.log n) * (Real.exp 1) * n * Real.log (1+n/(1/Real.log n)) := by exact first_bound
        _ = ((1+1/Real.log n) * (Real.exp 1) * n) * Real.log (1+n*Real.log n) := by field_simp
        _ ≤ ((1+1/Real.log n) * (Real.exp 1) * n) * (Real.log n + Real.log ((Real.log n)) + 1) := by
          refine (mul_le_mul_iff_of_pos_left ?a0).mpr ?_
          refine Real.mul_pos ?a0.a ?a02
          apply Real.mul_pos
          linarith
          exact Real.exp_pos 1
          simp
          apply opo_om_bound
          exact ofNat_le_cast.mpr n_geq_three

end
