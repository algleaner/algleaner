-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
Mathlib's handling of discrete probability and more general measure-theoretic probability
is quite separate, and it is quite awkward to move between these. Discrete probability
distributions are described in terms of a probability mass function (type PMF). This file
provides some "glue" that connects discrete random variables with random variables defined
from a measure-theoretic perspective.
-/

import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Density
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner
--import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.VitaliCaratheodory
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith


open Nat Finset

open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure PMF

set_option maxHeartbeats 0

noncomputable section
open Classical


variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1}
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}
variable {μ : MeasureTheory.Measure Ω}

--lemma my_test2 : MeasurableSpace Bool := by exact Bool.instMeasurableSpace

def bool_to_real (b : Bool) : ℝ := cond b (1:ℝ) (0:ℝ)

lemma btr (b : Bool) : bool_to_real b = 1 - bool_to_real (¬ b) :=
  match b with
  | true => calc bool_to_real true = 1 := by exact rfl
                                 _ = 1-bool_to_real (¬ true) := by simp[bool_to_real]
  | false => calc bool_to_real false = 0 := by exact rfl
                                   _ = 1-bool_to_real (¬ false) := by simp[bool_to_real]

lemma btr_rev (b : Bool) : bool_to_real (¬ b) = 1 - bool_to_real b :=
  match b with
  | true => calc bool_to_real (¬ true) = bool_to_real false := by simp
                                     _ = 0 := by exact rfl
                                     _ = 1 - 1 := by simp
                                     _ = 1 - bool_to_real true := by simp[bool_to_real]

  | false => calc bool_to_real (¬ false) = bool_to_real true := by simp
                                       _ = 1 := by exact rfl
                                       _ = 1 - 0 := by simp
                                       _ = 1 - bool_to_real false := by exact rfl

-- Constraining a random variable X : Ω → Bool to have a Bernoulli distribution.
def bernoulli_has_pmf
  (Ω : Type u_1)
  (_ : MeasurableSpace Ω)
  (μ : MeasureTheory.Measure Ω)
  (X : Ω → Bool)
  (p : PMF Bool) :=
  ∀ b, (μ {ω | X ω = b} = p.toMeasure {b})

lemma bernoulli_rv_prob (b : Bool) (dist : bernoulli_has_pmf Ω m0 μ X p) : μ { ω | X ω = b } = p b := by
  calc
    μ { ω | X ω = b } = p.toMeasure { b } := by apply dist
                    _ = p b := by exact toMeasure_apply_singleton p b trivial

-- The statement that a (discrete) random variable X : Ω → ℝ has probability mass function p.
def rv_has_pmf
  {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : Type u_1}
  {m0 : MeasurableSpace Ω}
  (μ : MeasureTheory.Measure Ω)
  (X : Ω → ℝ)
  (f : α → ℝ)
  (p : PMF α) : Prop :=
    ((¬pdf f p.toMeasure =ᶠ[ae volume] 0) ∧ (¬pdf X μ =ᶠ[ae volume] 0) ∧ (Measure.map X μ ≪ volume)) ∧
    ((pdf X μ = pdf f p.toMeasure) ∧  Measure.map f p.toMeasure ≪ volume)

-- A bernoulli random variable with parameter p has expectation p.
theorem expect_bernoulli
  {Ω : Type u_1}
  {m0 : MeasurableSpace Ω}
  (μ : MeasureTheory.Measure Ω)
  (fm : IsFiniteMeasure μ)
  (X : Ω → ℝ)
  (p : ℝ≥0∞)
  (h : p ≤ 1)
  (bernoulli_dist : rv_has_pmf μ X bool_to_real (bernoulli p h))
    : ∫ (x : Ω), X x ∂μ = p.toReal := by
      have a1: ∫ b, cond b 1 0 ∂((bernoulli p h).toMeasure) = p.toReal := by apply (bernoulli_expectation h)
      have b_pdf1: HasPDF bool_to_real (bernoulli p h).toMeasure := by
        refine hasPDF_of_pdf_ne_zero ?hac ?hpdf
        apply bernoulli_dist.right.right
        apply bernoulli_dist.left.left
      have x_pdf: HasPDF X μ := by
        apply hasPDF_of_pdf_ne_zero
        apply bernoulli_dist.left.right.right
        apply bernoulli_dist.left.right.left

      have a0: ∫ x, x * (pdf X μ volume x).toReal = ∫ (x : Ω), X x ∂μ := by apply pdf.integral_mul_eq_integral

      calc
        ∫ (x : Ω), X x ∂μ = ∫ x, x * (pdf X μ volume x).toReal := by linarith[a0]
                       _ = ∫ x, x * (pdf bool_to_real (bernoulli p h).toMeasure volume x).toReal := by rw[bernoulli_dist.right.left]
                       _ = ∫ b, cond b 1 0 ∂((bernoulli p h).toMeasure) := by apply pdf.integral_mul_eq_integral
                       _ = p.toReal := by apply a1

-- The statement that a (discrete) random variable X : Ω → ℝ has binomial distribution.
def rv_has_binomial_pmf
  (μ : MeasureTheory.Measure Ω)
  (X : Ω → ℝ)
  (n : ℕ)
  (p : ℝ≥0∞)
  (h : p ≤ 1)
   := ∃ Y : ℕ → Ω → ℝ, (∀ i ∈ (Icc 1 n), rv_has_pmf μ (Y i) bool_to_real (bernoulli p h))
                      ∧ (∀ i ∈ (Icc 1 n), Integrable (Y i) μ)
                      ∧ (X = (fun x => ∑ i ∈ Icc 1 n, Y i x))

-- If X ~ Bin(n,p) then E[X] = np.
theorem expect_binomial
  {Ω : Type u_1}
  {m0 : MeasurableSpace Ω}
  (μ : MeasureTheory.Measure Ω)
  {fm : IsFiniteMeasure μ}
  (X : Ω → ℝ)
  (n : ℕ)
  (p : ℝ≥0∞)
  (h : p ≤ 1)
  (bin_dist : rv_has_binomial_pmf μ X n p h) :

  ∫ (x : Ω), X x ∂μ = n • p.toReal

  :=

    match bin_dist with
    | ⟨Y, y_bern , y_int , x_eq_sum_y⟩ =>

      have c4b: ∀ i, i ∈ (Icc 1 n) → ∫ (x : Ω), Y i x ∂μ = p.toReal := by
        intros i
        exact fun a => expect_bernoulli μ fm (fun x => Y i x) p h (y_bern i a)

      have c7a: (Icc 1 n).card = n := by apply card_Icc

      calc ∫ (x : Ω), X x ∂μ

              = ∫ (x : Ω), (fun x => ∑ i ∈ Icc 1 n, Y i x) x ∂μ := by rw[x_eq_sum_y]

            _ = ∑ i ∈ Icc 1 n, ∫ (x : Ω), Y i x ∂μ := by
                  apply integral_finset_sum
                  apply y_int

            _ = ∑ _ ∈ Icc 1 n, p.toReal := by
                  apply Finset.sum_congr
                  exact rfl
                  apply c4b

            _ = (Icc 1 n).card • p.toReal := by
                  apply Finset.sum_const

            _ = n • p.toReal := by
                  exact congrFun (congrArg HSMul.hSMul c7a) p.toReal

end
