-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0


-- Formalisation of additive and multiplicative drift theorems in Lean4.


import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Normed.Group.Basic
--import Mathlib.Analysis.NormedSpace.Basic
--import Mathlib.Analysis.NormedSpace.FiniteDimension
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.Jacobian
--import Mathlib.MeasureTheory.Integral.Bochner
--import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.VitaliCaratheodory

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Notation
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.ProbabilityMassFunction.Basic

--import Mathlib.Data.Nat.Basic
--import Mathlib.Data.Nat.Interval
--import Mathlib.Data.ENNReal.Basic
--import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Set.Basic
--import Mathlib.Data.Nat.Basic
--import Mathlib.Data.Nat.Order.Basic

import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Leanec4.LogBounds


set_option maxHeartbeats 0

noncomputable section

open Classical

section

open Set Filter TopologicalSpace ENNReal
open NNReal ENNReal MeasureTheory
open ProbabilityTheory
open MeasureTheory.Integrable

open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset


open scoped NNReal ENNReal MeasureTheory ProbabilityTheory BigOperators


variable {α : Type*} [MeasurableSpace α]
variable {E : Type*} [NormedGroup E] [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1}
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}
variable {μ : MeasureTheory.Measure Ω}
variable {𝒢 : MeasureTheory.Filtration ℕ m0}


variable {fm : IsFiniteMeasure μ}
-- *
lemma my_int_eq {u v : Ω → ℝ} (h : ∀ (x : Ω), u x = v x) :
  ∫ (x : Ω), u x ∂μ = ∫ (x : Ω), v x ∂μ := by
    have eq_expr: u = v := by exact (eqOn_univ u v).mp fun ⦃x⦄ _ => h x
    apply integral_congr_ae
    rw[eq_expr]

lemma my_integral_neg
{g : Ω → ℝ}
  : -(∫ x : Ω, g x ∂μ) = ∫ x : Ω, -(g x) ∂μ := by
  have inv: ∫ x : Ω, (-1) * (g x) ∂μ = (-1)*(∫ x : Ω, g x ∂μ) := by
    exact integral_mul_left (-1) g
  calc
    -(∫ x : Ω, g x ∂μ) = (-1)*(∫ x : Ω, g x ∂μ) := by linarith
    _ = ∫ x : Ω, (-1) * (g x) ∂μ := by rw[inv]
    _ = ∫ x : Ω, -(g x) ∂μ := by simp

-- *




lemma my_integral_sub
{f g : Ω → ℝ}
(hf : Integrable f μ) (hg : Integrable g μ) :
∫ a, f a ∂μ - ∫ a, g a ∂μ = ∫ a, f a - g a ∂μ := by
  have hg_neg: Integrable (-g) μ := by exact neg hg
  have inv: ∫ a, f a +(- g a) ∂μ = ∫ a, f a ∂μ + ∫ a, - g a ∂μ := by
    apply integral_add
    apply hf
    apply hg_neg
  calc
    ∫ a, f a ∂μ - ∫ a, g a ∂μ = ∫ a, f a ∂μ + -∫ a, g a ∂μ := by linarith
    _ = ∫ a, f a ∂μ + ∫ a, -(g a) ∂μ := by simp[my_integral_neg]
    _ = ∫ a, f a +(- g a) ∂μ := by rw[inv]

-- *
lemma my_integral_sub2
{f g : Ω → ℝ}
(hf : Integrable f μ) (hg : Integrable g μ) :
∫ a, f a - g a ∂μ = ∫ a, f a ∂μ - ∫ a, g a ∂μ := by
  rw[←my_integral_sub]
  apply hf
  apply hg

-- *
lemma integrable_proc2
  {ε : ℝ}
  (fm : IsFiniteMeasure μ)
  (int : ∀ t, Integrable (f t) μ) :
  ∀ t : ℕ, Integrable ((fun t x => -(f t x + ε * t)) t) μ := by
    intros t
    have int_c : Integrable (fun _ => ε * t) μ := by apply integrable_const
    have int2 : Integrable (fun x => f t x + ε * t) μ := by
      apply Integrable.add
      apply int
      apply int_c
    apply Integrable.neg
    apply int2

-- *
lemma adapted_proc
  {ε : ℝ}
  (a : Adapted 𝒢 f) : Adapted 𝒢 (fun t x => -(f t x + ε * t)) := by
    have ac: Adapted 𝒢 (fun t _ => ε * t) := by
      intros t
      apply stronglyMeasurable_const
    apply Adapted.neg
    apply Adapted.add
    apply a
    apply ac


lemma meas_to_strongly_meas (f : Ω → ℝ) (fm : Measurable f) : StronglyMeasurable f := by
  exact Measurable.stronglyMeasurable fm

-- *
lemma my_cond_exp_eq2
  {β : ℝ}
  {u1 u2 v1 v2 : Ω → ℝ}
  {𝓕 : MeasurableSpace Ω}
  (h : ∀ (x : Ω), u1 x - u2 x - (fun _ => β) x = v1 x - v2 x) :
  μ[u1 - u2 - (fun _ => β) | 𝓕 ] =ᵐ[μ] μ[v1 - v2 | 𝓕 ] := by
    refine condexp_congr_ae ?h -- condExp_congr_ae
    have h20 : (fun x => u1 x - u2 x - (fun _ => β) x) = (fun x => v1 x - v2 x) := by simp[h]
    have h2 : (fun x => u1 x - u2 x - (fun _ => β) x) =ᵐ[μ] (fun x => v1 x - v2 x) := by
      exact Iff.mp Germ.coe_eq (congrArg Germ.ofFun h20)
    apply h2

-- We will apply the optional stopping theorem to the process
theorem proc_is_submartingale
  {ε : ℝ}
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[f t - f (t+1)  - (fun _ => ε ) | 𝒢 t] ) :
  Submartingale (fun t x => -(f t x + ε * t)) 𝒢 μ := by
    -- We first show that (fun t x => -(f t x + ε * t)) is a submartingale
    have rewrite_expr:
    ∀ t : ℕ, ∀ x : Ω, f t x - f (t+1) x - (fun _ => ε) x = (fun t x => -(f t x + ε * t)) (t+1) x - (fun t x => -(f t x + ε * t)) t x := by
      intros t x
      calc
        f t x - f (t+1) x - (fun _ => ε) x = f t x - f (t+1) x - ε := by simp
        _ = f t x - f (t+1) x + ε * t - ε * (t+1) := by linarith
        _ = f t x + t * ε - (f (t+1) x + (t+1) * ε) := by linarith
        _ = (-(f (t+1) x + ε * (t+1))) - (-(f t x + ε * t)) := by linarith
        _ = (fun t x => -(f t x + ε * t)) (t+1) x - (fun t x => -(f t x + ε * t)) t x := by simp
    have eq_ce: (∀ t : ℕ, μ[ f t  - f (t+1) -  (fun _ => ε)| 𝒢 t ] =ᵐ[μ] μ[ (fun t x => -(f t x + ε * t)) (t+1) - (fun t x => -(f t x + ε * t)) t | 𝒢 t ]) := by
      intros t
      apply my_cond_exp_eq2
      apply rewrite_expr

    have incr: ∀ t : ℕ, 0 ≤ᵐ[μ] μ[ (fun t x => -(f t x + ε * t)) (t+1) - (fun t x => -(f t x + ε * t)) t | 𝒢 t ] := by
      intros t
      apply EventuallyLE.trans_eq
      have c12: 0 ≤ᵐ[μ] μ[f t - f (t+1)  - (fun _ => ε ) | 𝒢 t] := by apply c1
      apply c12
      apply eq_ce
    have int2: ∀ t : ℕ, Integrable ((fun t x => -(f t x + ε * t)) t) μ := by
      apply integrable_proc2
      apply fm
      apply int
    have adapt3: Adapted 𝒢 (fun t x => -(f t x + ε * t)) := by
      apply adapted_proc
      apply adap
    exact submartingale_of_condexp_sub_nonneg_nat adapt3 int2 incr

theorem proc_stopped_time
  {ε : ℝ}
  {τ π : Ω → ℕ}
  {N : ℕ}
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[f t - f (t+1)  - (fun _ => ε ) | 𝒢 t] )
  (tau_stopping : IsStoppingTime 𝒢 τ)
  (pi_stopping : IsStoppingTime 𝒢 π)
  (tau_leq_pi : τ ≤ π)
  (bounded_time : ∀ x, π x ≤ N)
  : ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) τ x ∂μ ≤ ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ := by
    have subm : Submartingale (fun t x => -(f t x + ε * t)) 𝒢 μ := by
      apply proc_is_submartingale
      apply fm
      apply adap
      apply int
      apply c1
    apply Submartingale.expected_stoppedValue_mono
    apply subm
    apply tau_stopping
    apply pi_stopping
    apply tau_leq_pi
    apply bounded_time

theorem additive_drift0
  {ε : ℝ}
  {π : Ω → ℕ}
  {N : ℕ}
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[f t - f (t+1)  - (fun _ => ε ) | 𝒢 t] )
  (pi_stopping : IsStoppingTime 𝒢 π)
  (pi_pos : 0 ≤ π)
  (bounded_time : ∀ x, π x ≤ N)
  : ∫ (x : Ω), -(f 0 x) ∂μ ≤ ∫ (x : Ω), (fun x => -(f (π x) x) - ε * (π x)) x ∂μ := by

    have zero_stopping: IsStoppingTime 𝒢 0 := isStoppingTime_const 𝒢 0

    have opt_stop_appl: ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) 0 x ∂μ ≤ ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ := by
      apply proc_stopped_time
      apply fm
      apply adap
      apply int
      apply c1
      apply zero_stopping
      apply pi_stopping
      apply pi_pos
      apply bounded_time

    have rewrite_int1: ∀ x, (-(f 0 x) = stoppedValue (fun t x => -(f t x + ε * t)) 0 x) := by
      intros x
      simp[stoppedValue]

    have rewrite_int3: ∫ (x : Ω), -(f 0 x) ∂μ = ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) 0 x ∂μ := by
      apply my_int_eq
      apply rewrite_int1

    have rewrite_int4: ∫ (x : Ω), -(f 0 x) ∂μ ≤ ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ := by
      calc ∫ (x : Ω), -(f 0 x) ∂μ = ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) 0 x ∂μ := by apply rewrite_int3
         _ ≤  ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ := by apply opt_stop_appl

    have rewrite_int5: ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ = ∫ (x : Ω), (fun x => -(f (π x) x) - ε * (π x)) x ∂μ := by
      apply my_int_eq
      simp[stoppedValue]
      intros x
      exact neg_add_eq_sub (ε * ↑(π x)) (-f (π x) x)

    calc ∫ (x : Ω), -(f 0 x) ∂μ ≤ ∫ (x : Ω), stoppedValue (fun t x => -(f t x + ε * t)) π x ∂μ := by apply rewrite_int4
       _ = ∫ (x : Ω), (fun x => -(f (π x) x) - ε * (π x)) x ∂μ := by apply rewrite_int5


def non_positive := {x : ℝ | x ≤ 0}

theorem my_runtime_is_stopping_time
  {N : ℕ} (adap : Adapted 𝒢 f) :
  IsStoppingTime 𝒢 (hitting f non_positive 0 N) := by
    apply hitting_isStoppingTime
    apply adap
    exact measurableSet_Iic

-- This version of the additive drift theorem assumes that the drift is always negative, even below 0.

theorem additive_drift
  {ε : ℝ}
  {N : ℕ}
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (hitting_time_integrable : Integrable ((fun (a : Ω) =>  ↑(hitting f non_positive 0 N a)) : Ω → ℝ) μ)
  (c1 :  ∀ t : ℕ, 0 ≤ᵐ[μ] μ[f t - f (t+1)  - (fun _ => ε ) | 𝒢 t] )
  : ∫ (x : Ω), f 0 x ∂μ - ∫ (x : Ω), (fun x => f (hitting f non_positive 0 N x) x ) x ∂μ ≥ ε * (∫ (x : Ω), (fun x => ↑(hitting f non_positive 0 N x)) x ∂μ) := by

    have h_stopping: IsStoppingTime 𝒢 (hitting f non_positive 0 N) := by
      apply my_runtime_is_stopping_time
      apply adap

    have h_bounded: ∀ x : Ω, (hitting f non_positive 0 N x) ≤ N := hitting_le

    have h_pos: ∀ x : Ω, 0 ≤ (hitting f non_positive 0 N x) := by
      apply le_hitting
      exact bot_le

    have ineq1: -∫ (x : Ω), f 0 x ∂μ ≤ -∫ (x : Ω), (fun x => (f ((hitting f non_positive 0 N x) ) x) ) x ∂μ - ε * ∫ (x : Ω), (fun x => ↑(hitting f non_positive 0 N x)) x ∂μ := by
      calc
        -∫ (x : Ω), f 0 x ∂μ  = ∫ (x : Ω), -(f 0 x) ∂μ := by rw[integral_neg]

        _ ≤ ∫ (x : Ω), (fun x => -(f ((hitting f non_positive 0 N x) ) x) - ε * (↑(hitting f non_positive 0 N x))) x ∂μ := by
              apply additive_drift0
              apply fm
              apply adap
              apply int
              apply c1
              apply h_stopping
              apply h_pos
              apply h_bounded

        _ = ∫ (x : Ω), (fun x => -(f ((hitting f non_positive 0 N x) ) x) ) x ∂μ - ∫ (x : Ω), (fun x => ε * (↑(hitting f non_positive 0 N x))) x ∂μ := by
              apply my_integral_sub2
              apply integrable_neg_iff.mpr
              apply integrable_stoppedValue
              exact h_stopping
              apply int
              apply h_bounded
              refine Integrable.const_mul ?_ ε
              apply hitting_time_integrable

        _ = (-∫ (x : Ω), (fun x => (f ((hitting f non_positive 0 N x) ) x) ) x ∂μ) - ∫ (x : Ω), (fun x => ε * (↑(hitting f non_positive 0 N x))) x ∂μ := by rw[integral_neg]

        _ = (-∫ (x : Ω), (fun x => (f ((hitting f non_positive 0 N x) ) x) ) x ∂μ) - ε * ∫ (x : Ω), (fun x => (↑(hitting f non_positive 0 N x))) x ∂μ := by
          congr
          rw[integral_mul_left]

    linarith[ineq1]

/-

The additive drift theorem assumes that the drift is always negative, even below 0. This is not the
case for (1+1) EA because once the algorithm reaches the optimum, we no longer have any drift. To work around
this, we make a version of the additive drift theorem that only requires drift as long as we have not hit the
target. Assuming the process g satisfies this restricted drift condition, we construct a new process g' which
is identical to g as long as we have not hit the target, and once we hit the target, we have deterministic
drift ε. We will show that g and g' have the same hitting time, and then we can analyse g using the original
drift theorem.

-/

def g_past_zero
  (ε : ℝ)
  (g : ℕ → Ω → ℝ)
  (N : ℕ)
  : ℕ → Ω → ℝ
  | 0, ω => g 0 ω
  | t+1, ω =>
    let T := hitting g non_positive 0 N
    Set.indicator {ω | T ω ≥ t+1 } (g (t+1)) ω + Set.indicator {ω | T ω < t+1 } (fun ω => g_past_zero ε g N t ω - ε) ω


lemma compl (a : Ω → ℕ) (b : ℕ) : ω ∉ ({ ω : Ω | a ω ≥ b } ∩ { ω : Ω | a ω < b }) := by
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  simp

lemma g_past_zero_T_equal : ∀ ω, ∀ t ∈ Set.Icc 0 (hitting g non_positive 0 N ω), (g_past_zero ε g N t ω) = g t ω := by
  intro ω t h_t_in_Icc
  let T := hitting g non_positive 0 N
  have case1: t = 0 → g_past_zero ε g N t ω = g t ω := by
    intro t_assumption
    calc
      g_past_zero ε g N t ω = g_past_zero ε g N 0 ω := by simp[t_assumption]
      _ = g 0 ω := by exact rfl
      _ = g t ω := by simp[t_assumption]
  have case2: ¬ t = 0 → g_past_zero ε g N t ω = g t ω := by
    intro t_assumption
    obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := Nat.exists_eq_succ_of_ne_zero t_assumption
    have k_leq_T: k+1 ≤ T ω := by
      rw[hk.symm]
      exact h_t_in_Icc.right
    rw[hk]
    calc
      (g_past_zero ε g N (k+1) ω) = Set.indicator {ω | T ω ≥ k+1 } (g (k+1)) ω + Set.indicator {ω | T ω < k+1 } (fun ω => g_past_zero ε g N k ω - ε) ω := by exact rfl
      _ = g (k+1) ω := by simp[k_leq_T]

  apply byCases case1 case2

-- Prove the drift condition of the modified process g'.

lemma g_past_zero_drift (ε : ℝ) (g : ℕ → Ω → ℝ) (N : ℕ) :
  let g' := g_past_zero ε g N
  let T := hitting g non_positive 0 N
  ∀ t, ∀ ω, g' t ω - g' (t+1) ω = Set.indicator { w | T ω ≥ t + 1} (fun ω => g t ω - g (t+1) ω) ω + Set.indicator {w | T ω < t + 1} (fun _ => ε) ω := by
    intro g' T t ω

    have is_univ: Set.univ = { ω | T ω ≥ t+1 } ∪ { ω | T ω < t+1} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq]
      rw[true_iff]
      exact le_or_lt (t + 1) (T ω)

    calc
      g' t ω - g' (t+1) ω

      _ = Set.indicator Set.univ (g' t) ω - g' (t+1) ω := by
        rw[Set.indicator_univ (g' t)]

      _ = Set.indicator ({ ω | T ω ≥ t+1 } ∪ { ω | T ω < t+1 }) (g' t) ω - g' (t+1) ω := by
        rw[is_univ]

      _ = Set.indicator { ω | T ω ≥ t+1 } (g' t) ω + Set.indicator { ω | T ω < t+1 } (g' t) ω - g' (t+1) ω := by
        rw[Set.indicator_union_of_not_mem_inter (compl T (t+1))]

      _ = Set.indicator { ω | T ω ≥ t+1 } (g' t) ω
        + Set.indicator { ω | T ω < t+1 } (g' t) ω
        - (Set.indicator {ω | T ω ≥ t+1 } (g (t+1)) ω
           + Set.indicator {ω | T ω < t+1 } (fun ω => g' t ω - ε) ω) := by
        dsimp only [g']
        exact rfl

      _ = Set.indicator { ω | T ω ≥ t+1 } (fun ω => g' t ω - g (t+1) ω) ω
        + Set.indicator { ω | T ω < t+1 } (fun ω => (g' t) ω - (g' t ω - ε)) ω := by
        rw[Set.indicator_sub { ω | T ω ≥ t+1 } (g' t) (g (t+1))]
        rw[Set.indicator_sub { ω | T ω < t+1 } (g' t) (fun ω => g' t ω - ε)]
        apply add_sub_add_comm

      _ = Set.indicator { ω | T ω ≥ t+1 } (fun ω => g' t ω - g (t+1) ω) ω
        + Set.indicator { ω | T ω < t+1 } (fun _ => ε) ω := by
          have ieq: Set.EqOn (fun ω => (g' t) ω - (g' t ω - ε)) (fun _ => ε) { ω | T ω < t+1 } := by
            intro ω _
            simp
          rw[Set.indicator_congr ieq]

      _ = Set.indicator { ω | T ω ≥ t+1 } (fun ω => g t ω - g (t+1) ω) ω
        + Set.indicator { ω | T ω < t+1 } (fun _ => ε) ω := by
          have ieq: Set.EqOn (fun ω => g' t ω - g (t+1) ω) (fun ω => g t ω - g (t+1) ω) { ω | T ω ≥ t+1 } := by
            intro ω ω_assumption
            simp
            apply g_past_zero_T_equal ω
            have left: 0 ≤ t := by exact Nat.zero_le t
            have right: t ≤ T ω := by exact Nat.le_of_lt ω_assumption
            exact And.intro left right
          rw[Set.indicator_congr ieq]

-- The hitting time is measurable (variant 1)

lemma hitting_meas1 (g : ℕ → Ω → ℝ) (adap : Adapted 𝒢 g) (N : ℕ):
  let T := hitting g non_positive 0 N
  ∀t, MeasurableSet { ω | t ≤ T ω} := by
  intro T
  have T_is_stopping: IsStoppingTime 𝒢 T := by
      apply my_runtime_is_stopping_time adap
  intro t
  have case1: t = 0 → MeasurableSet { ω | t ≤ T ω} := by
    intro t_zero
    rw[t_zero]
    have is_univ : { ω | 0 ≤ T ω} = Set.univ := by simp[Nat.zero_le]
    rw[is_univ]
    apply MeasurableSet.univ

  have case2: (¬ t=0) → MeasurableSet { ω | t ≤ T ω} := by

    intro t_not_zero
    let k := t - 1
    have ht_pos : t > 0 := by exact Nat.pos_of_ne_zero t_not_zero
    have hk : k + 1 = t := by exact Nat.sub_add_cancel ht_pos

    have expr_eq : ∀ω, (t ≤ T ω) = ¬ (T ω ≤ k) := by
      intro ω
      refine (propext ?_)
      constructor
      intro ee_case1
      simp
      linarith[ee_case1]
      intro ee_case2
      have ee_case2b: t ≤ T ω := by linarith[ee_case2]
      exact ee_case2b

        -- The set is the complement of {ω | T ω ≤ k}
    have set_eq : { ω | t ≤ T ω } = { ω | T ω ≤ k }ᶜ := by
      calc
        { ω | t ≤ T ω } = { ω | ¬ (T ω ≤ k) } := by simp[expr_eq]
        _ = { ω | T ω ≤ k }ᶜ := by exact rfl

    have compl_meas: MeasurableSet[𝒢 k] { ω | T ω ≤ k }ᶜ := by exact MeasurableSet.compl (T_is_stopping k)
    have compl_compl_meas: MeasurableSet[𝒢 k] { ω | t ≤ T ω } := by
      rw[set_eq]
      exact compl_meas
    exact 𝒢.le k { ω | t ≤ T ω } compl_compl_meas
  apply byCases case1 case2

-- The hitting time is measurable (variant 2)

lemma hitting_meas2 (g : ℕ → Ω → ℝ) (adap : Adapted 𝒢 g) (N : ℕ) :
  let T := hitting g non_positive 0 N
  ∀t, MeasurableSet { ω | t > T ω} := by
    intro T t
    have expr_eq: ∀ω, (t > T ω) = ¬ (t ≤ T ω) := by
      intro ω
      exact (not_le_eq t (T ω)).symm
    have compl: { ω | t > T ω} = { ω | t ≤ T ω}ᶜ := by
      simp_all only [gt_iff_lt, not_le, implies_true, T]
      ext x : 1
      simp_all only [mem_setOf_eq, mem_compl_iff, not_le]
    rw[compl]
    apply MeasurableSet.compl
    exact hitting_meas1 g adap N t


-- The transformed process g' is integrable.
lemma g_past_zero_int [IsFiniteMeasure μ]
  (ε : ℝ) (g : ℕ → Ω → ℝ) (N : ℕ)
  (adap : Adapted 𝒢 g) -- Added for measurability of T
  (int : ∀ (t:ℕ), Integrable (g t) μ) :
  let g' t ω := g_past_zero ε g N t ω
  ∀ t : ℕ,  Integrable (g' t) μ := by

    intro g' t

    induction t

    case zero =>
      dsimp only [g']
      dsimp only [g_past_zero]
      exact int 0

    case succ k ih =>
      dsimp only [g']
      dsimp only [g_past_zero]
      refine Integrable.add ?term1 ?term2
      case term1 =>
        refine Integrable.indicator (int (k+1)) (hitting_meas1 g adap N (k+1))

      case term2 =>
        refine Integrable.indicator ?v (hitting_meas2 g adap N (k+1))
        apply Integrable.sub ih (integrable_const ε)


-- The transformed process g' is measurable.
lemma g_past_zero_meas
  (ε : ℝ)
  (g : ℕ → Ω → ℝ)
  (adap : Adapted 𝒢 g) -- Added for measurability of T
  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t)) -- Added filt assumption
  (N : ℕ)
   :
  ∀ t, Measurable[𝒢 t] (g_past_zero ε g N t) := by
    let T ω := hitting g non_positive 0 N ω

    have g_meas : ∀ t, Measurable[𝒢 t] (g t) := by
      intro t
      exact (adap t).measurable

    have T_is_stopping : IsStoppingTime 𝒢 T := by
      apply hitting_isStoppingTime adap measurableSet_Iic

    intro t
    induction t

    case zero =>
      dsimp only [g_past_zero]
      exact g_meas 0

    case succ t ih =>
      simp only [g_past_zero]

      apply Measurable.add
      apply Measurable.indicator
      exact g_meas (t+1)

      exact IsStoppingTime.measurableSet_ge T_is_stopping (t + 1)

      apply Measurable.indicator

      apply Measurable.sub
      exact Measurable.le (filt t) ih
      exact measurable_const

      simp only [Nat.lt_succ_iff]
      exact filt t {ω | hitting g non_positive 0 N ω ≤ t} (T_is_stopping t)


-- The following lemma shows that after reaching 0, the transformed process g' has drift epsilon.

lemma g_past_zero_drift0 (ε : ℝ) (g : ℕ → Ω → ℝ) (N : ℕ) :
  let T := hitting g non_positive 0 N
  let g' : ℕ → Ω → ℝ := (fun t ω => g_past_zero ε g N t ω)

  ∀(ω : Ω), T ω < t+1 → g' t ω - g' (t+1) ω - (fun _ => ε) ω = 0 := by

    intro T g' ω past_hitting
    have h_not_ge : ω ∉ {ω | T ω ≥ t+1} := by simp only [Set.mem_setOf_eq, not_le] ; linarith[past_hitting]
    have h_lt : ω ∈ {ω | T ω < t+1 } := by simp only [Set.mem_setOf_eq] ; linarith[past_hitting]
    calc

      g' t ω - g' (t+1) ω - (fun _ => ε) ω

        = g' t ω - (Set.indicator {ω | T ω ≥ t+1 } (g (t+1)) ω + Set.indicator {ω | T ω < t+1 } (fun ω => g' t ω - ε) ω) - ε := by
          rw[show g' (t+1) ω = g_past_zero ε g N (t+1) ω from rfl]
          rw [g_past_zero]

      _ = g' t ω - (Set.indicator {ω | T ω < t+1 } (fun ω => g' t ω - ε) ω) - ε := by
          rw [Set.indicator_of_not_mem h_not_ge]
          simp only [zero_add]

      _ = g' t ω - (g' t ω - ε) - ε := by
          rw[Set.indicator_of_mem h_lt]

      _ = 0 := by linarith

-- Show that g T ≤ 0 where T is the hitting time.

lemma g_at_hitting_neg (g : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) (r_zero : ∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive) : g (hitting g non_positive 0 N ω) ω ≤ 0 := by
  let T := if ∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) else N
  let S := Set.Icc 0 N ∩ {i | non_positive (g i ω)}

  have Tleq0 : T = sInf S := by apply if_pos r_zero
  have S_nonempty : S.Nonempty := by
    rcases r_zero with ⟨t, t_in_Icc, t_prop⟩
    use t
    simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨t_in_Icc, t_prop⟩
  have Tmem: T ∈ S := by
    rw [Tleq0]
    exact Nat.sInf_mem S_nonempty

  have Tleq : T ∈ {i | g i ω ∈ non_positive} := by exact Tmem.right
  exact Tleq


-- A helper function for indicator variables.

lemma set_indicator_congr (eq : A = B ) : ∀ f : Ω → ℝ, ∀ ω, Set.indicator A f ω = Set.indicator B f ω := by
  exact fun f ω => congrFun (congrFun (congrArg Set.indicator eq) f) ω

lemma pos_ineq (t : ℕ) (ε : ℝ) (eps_pos : 0 ≤ ε) : - (↑t*ε) ≤ 0 := by
  rw[neg_nonpos]
  apply mul_nonneg
  have t_pos: 0 ≤ ↑t := by exact Nat.zero_le t
  simp[t_pos]
  exact eps_pos

-- The following lemma shows that the hitting time of a process g is the same as the hitting time of the same process
-- where we artificially add a drift after the hitting time.
lemma t_eq_n (always_positive : ¬ (∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive)) : hitting g non_positive 0 N ω = N := by
  calc
    hitting g non_positive 0 N ω = if ∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) else N := by exact rfl
    _ = N := by exact if_neg always_positive

lemma trivial_mem_Icc {N : ℕ} : N ∈ Set.Icc 0 N := by
    refine Set.right_mem_Icc.mpr ?_
    exact Nat.zero_le N

lemma trivial_subset_Icc {N : ℕ} (h : a ≤ N): Set.Icc 0 a ⊆ Set.Icc 0 N := by
    exact Set.Icc_subset_Icc_right h

lemma sInfsIcc (mem_icc : a ∈ Set.Icc 0 N) (mem_s: a ∈ s) : sInf (Set.Icc 0 a ∩ s) = sInf (Set.Icc 0 N ∩ s) := by

  let Sa := Set.Icc 0 a ∩ s
  let SN := Set.Icc 0 N ∩ s

  have a_in_SN : a ∈ SN := ⟨mem_icc, mem_s⟩
  have SN_nonempty : SN.Nonempty := ⟨a, a_in_SN⟩

  have a_in_Sa : a ∈ Sa := by
    refine Set.mem_inter ?ha mem_s
    apply trivial_mem_Icc

  have Sa_subset_SN : Sa ⊆ SN := by
    refine Set.inter_subset_inter_left s ?h
    apply trivial_subset_Icc mem_icc.right

  have subset_prop (A B : Set ℕ) (A_not_empty : A.Nonempty) (s : A ⊆ B) : sInf B ≤ sInf A := by exact csInf_le_csInf' A_not_empty s

  have step1: sInf Sa ≤ sInf SN := by
    have mN_mem_SN : sInf SN ∈ SN := by apply Nat.sInf_mem SN_nonempty
    have mN_le_a : sInf SN ≤ a := by exact Nat.sInf_le a_in_SN
    have mN_mem_Icc_0_a : sInf SN ∈ Set.Icc 0 a := ⟨Nat.zero_le (sInf SN), mN_le_a⟩
    have mN_mem_Sa : sInf SN ∈ Sa := ⟨mN_mem_Icc_0_a, mN_mem_SN.right⟩

    have Sa_bdd : BddBelow Sa := by
        use 0
        intro x hx
        exact hx.left.left

    exact csInf_le Sa_bdd mN_mem_Sa

  have step2: sInf SN ≤ sInf Sa := by
    apply subset_prop Sa SN
    exact Set.nonempty_of_mem a_in_Sa
    exact Sa_subset_SN


  apply le_antisymm step1 step2

/-

This is a central result in the rewriting of the process. We prove that the transformed process g' has the same hitting time as the
original process g.

-/

lemma g_past_zero_same_at_hitting (ε : ℝ) (g : ℕ → Ω → ℝ) (N : ℕ):
  let g' t := g_past_zero ε g N t
  let T := hitting g non_positive 0 N ω
  g' T ω = g T ω := by
    intro _ T
    have h_T_in_Icc_T : T ∈ Set.Icc 0 T := by
      exact And.intro (Nat.zero_le T) (Nat.le_refl T)
    apply g_past_zero_T_equal ω T h_T_in_Icc_T

lemma same_hitting_time (g : ℕ → Ω → ℝ) : ∀ε, ∀ ω, hitting g non_positive 0 N ω = hitting (g_past_zero ε g N) non_positive 0 N ω := by
    intro ε ω
    let g' := (g_past_zero ε g N)
    let T := hitting g non_positive 0 N ω

    have myimpl: (∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive) → (∃ j ∈ Set.Icc 0 N, g' j ω ∈ non_positive) := by
      intro h_g_hits
      have h_T_in_Icc: T ∈ Set.Icc 0 N := by
        apply And.intro (Nat.zero_le T)
        exact hitting_le ω
      have h_gT_nonpos: g T ω ≤ 0 := by
        apply g_at_hitting_neg g N ω h_g_hits
      have h_g'_eq_g_at_T : g' T ω = g T ω := by
        apply g_past_zero_same_at_hitting ε g N
      have h_g'T_nonpos : g' T ω ≤ 0 := by
        rw[h_g'_eq_g_at_T]
        exact h_gT_nonpos
      use T
      apply And.intro h_T_in_Icc h_g'T_nonpos

    have myimpl_rev: ¬ (∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive) → ¬ (∃ j ∈ Set.Icc 0 N, g' j ω ∈ non_positive) := by
      intro assumption
      have T_eq_N : T = N := by apply t_eq_n assumption
      have g'_positive : ∀ t ∈ Set.Icc 0 N, ¬ (g' t ω ∈ non_positive) := by
        intro t t_assumption
        have t_leq_N : t ≤ N := by simp[t_assumption.right]
        have t_leq_T : t ≤ T := by exact Eq.trans_ge (id T_eq_N.symm) t_leq_N
        have zero_leq_t : 0 ≤ t := by exact Nat.zero_le t
        have t_in_Icc : t ∈ Set.Icc 0 T := by exact And.intro zero_leq_t t_leq_T

        have g_positive : ¬ g t ω ∈ non_positive := by
          push_neg at assumption
          apply assumption
          exact t_assumption
        have g'_eq_g : g' t ω = g t ω := by exact g_past_zero_T_equal ω t t_in_Icc
        rw[g'_eq_g]
        exact g_positive

      push_neg
      exact g'_positive

    have eq_to_T : ∀ t ∈ Set.Icc 0 T, g' t ω = g t ω := by apply g_past_zero_T_equal
    have eq_at_T : g' T ω = g T ω := by
      apply eq_to_T T
      simp

    have eqsinf: sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) = sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) := by
      have ei_case1: (∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive) → (sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) = sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive})) := by
        intro assumption
        have T_in_icc: T = sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) := by
          calc
            T = if ∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) else N := by exact rfl
            _ = sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) := by exact if_pos assumption

        have icc_eq: { i ∈ Set.Icc 0 T | g i ω ∈ non_positive } = { i ∈ Set.Icc 0 T | g' i ω ∈ non_positive} := by
          apply Set.ext
          intro i
          simp
          intro i_leq_T


          have i_in_icc : i ∈ Set.Icc 0 T := by simp[i_leq_T]
          have eqi: g' i ω = g i ω := by apply g_past_zero_T_equal ω i i_in_icc
          have eqi2: (g_past_zero ε g N) i ω = g i ω := by exact eq_to_T i i_in_icc

          apply Iff.intro

          intro g_nonpos
          dsimp only[g']
          rw[eqi2]
          exact g_nonpos

          intro g'_nonpos
          calc
            g i ω = g' i ω := by exact eqi.symm
            _ ≤ 0 := by exact g'_nonpos

        have T_nonneg : 0 ≤ T := by exact Nat.zero_le T
        have T_leq_N : T ≤ N := by exact hitting_le ω

        have T_mem_icc: T ∈ Set.Icc 0 N := by apply And.intro T_nonneg T_leq_N

        have T_mem_icc_nonpos: T ∈ Set.Icc 0 N ∩ {i | g i ω ∈ non_positive} := by
          rw [T_in_icc]
          exact sInf_mem assumption

        have T_mem_nonpos: T ∈ {i | g i ω ∈ non_positive} := by
          exact T_mem_icc_nonpos.right

        have g'_neq_in_T : g' T ω ∈ non_positive := by
          calc
            g' T ω = g T ω := by exact eq_at_T
            _ ≤ 0 := by exact g_at_hitting_neg g N ω assumption
        have T_mem_nonpos': T ∈ {i | g' i ω ∈ non_positive} := by simp[g'_neq_in_T]


        calc
          sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) = sInf (Set.Icc 0 T ∩ {i | g i ω ∈ non_positive}) := by exact (sInfsIcc T_mem_icc T_mem_nonpos).symm
          _ = sInf (Set.Icc 0 T ∩ {i | g' i ω ∈ non_positive}) := by exact congrArg sInf icc_eq
          _ = sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) := by apply sInfsIcc T_mem_icc T_mem_nonpos'


      have ei_case2: (¬ (∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive)) → sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) = sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) := by
        intro assumption
        have N_eq_T : N = T := by exact Eq.symm (t_eq_n assumption)
        rw[N_eq_T]
        have aaa: { i | (0 ≤ i ∧ i ≤ T) ∧ g i ω ∈ non_positive} = { i | (0 ≤ i ∧ i ≤ T) ∧ g' i ω ∈ non_positive} := by
          ext i
          apply and_congr_right
          intro t_pos
          rw[eq_to_T]
          simp[t_pos]

        exact congrArg sInf aaa

      apply byCases ei_case1 ei_case2

    have case1: (∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive) → (hitting g non_positive 0 N ω) = (hitting g' non_positive 0 N ω) := by
      intro assumption_g
      have assumption_g' : ∃ t ∈ Set.Icc 0 N, g' t ω ∈ non_positive := by exact myimpl assumption_g
      calc
        (hitting g non_positive 0 N ω) = if ∃ t ∈ Set.Icc 0 N, g t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) else N := by exact rfl
        _ = sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) := by exact if_pos assumption_g
        _ = sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) := by simp[eqsinf]
        _ = if ∃ t ∈ Set.Icc 0 N, g' t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) else N := by exact (if_pos assumption_g').symm
        _ = (hitting g' non_positive 0 N ω) := by exact rfl

    have case2: (¬ ∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive) → (hitting g non_positive 0 N ω) = (hitting (g_past_zero ε g N) non_positive 0 N ω) := by
      intro assumption_g
      have assumption_g': ¬ (∃ j ∈ Set.Icc 0 N, g' j ω ∈ non_positive) := by exact myimpl_rev assumption_g
      calc
        (hitting g non_positive 0 N ω) = if ∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g i ω ∈ non_positive}) else N := by exact rfl
        _ = N := by exact if_neg assumption_g
        _ = if ∃ t ∈ Set.Icc 0 N, g' t ω ∈ non_positive then sInf (Set.Icc 0 N ∩ {i | g' i ω ∈ non_positive}) else N := by exact (if_neg assumption_g').symm
        _ = (hitting g' non_positive 0 N ω) := by exact rfl

    apply byCases case1 case2

lemma my_condexp_add_h2 (f g : Ω → ℝ) (a : ∀ ω, f ω = g ω) : μ[f|m] =ᵐ[μ] μ[g|m] := by
  refine Filter.EventuallyEq.symm (condexp_congr_ae ?h)
  refine Iff.mp Filter.Germ.coe_eq ?h.a
  have a4: g = f := by exact Eq.symm (funext a)
  exact congrArg Filter.Germ.ofFun a4

lemma drift_g_past_zero
--  (fm : IsFiniteMeasure μ)
--  (hm : ∀t, 𝒢 t ≤ m0)
--  (filt : ∀t, 𝒢 t ≤ 𝒢 (succ t))
  (g : ℕ → Ω → ℝ)
--  (adap : Adapted 𝒢 g)
--  (ms0 : ∀ t, Measurable[𝒢 t] (g t)) --
--  (int : ∀ t, Integrable (g t) μ)
--  (eps_pos : 0 ≤ ε)
  :
  -- For technical reasons in this proof, we define the indicator found_opt and not_found_opt slightly differently than usual.
  let T := hitting g non_positive 0 N
  let not_found_opt := (fun (t:ℕ) (f:Ω→ℝ) (ω:Ω) => (Set.indicator { ω | T ω ≥ t+1} f) ω)
  let g' := g_past_zero ε g N

  ((∀ t : ℕ,  0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1) - (fun _ => ε) )|𝒢 t]) →
    (∀ t : ℕ, (fun _ => 0) ≤ᵐ[μ] μ[g' t - g' (t+1) - (fun _ => ε)|𝒢 t])) := by
    intro T not_found_opt g'
    intro g_drift_assumption
    intro t

    let found_opt := (fun (t:ℕ) (f:Ω→ℝ) ω => (Set.indicator { ω | T ω < t+1 } f) ω)

    have is_univ: Set.univ = { ω | T ω ≥ t+1 } ∪ { ω | T ω < t+1} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq]
      rw[true_iff]
      exact le_or_lt (t + 1) (T ω)

    have eps_calc: ∀ω, (found_opt t) (fun _ => ε) ω - ε = - (not_found_opt t) (fun _ => ε) ω := by
      intro ω
      calc
        (found_opt t) (fun _ => ε) ω - ε
        _ = (found_opt t) (fun _ => ε) ω - (fun _ => ε) ω := by exact rfl
        _ = (found_opt t) (fun _ => ε) ω - Set.indicator Set.univ (fun _ => ε) ω := by rw[Set.indicator_univ (fun _ => ε)]
        _ = (found_opt t) (fun _ => ε) ω - Set.indicator ({ ω | T ω ≥ t+1 } ∪ { ω | T ω < t+1}) (fun _ => ε) ω := by rw[is_univ]
        _ = (found_opt t) (fun _ => ε) ω - (Set.indicator { ω | T ω ≥ t+1 } (fun _ => ε) ω + Set.indicator { ω | T ω < t+1} (fun _ => ε) ω) := by
            rw[Set.indicator_union_of_not_mem_inter (compl T (t+1))]
        _ = (found_opt t) (fun _ => ε) ω - ((not_found_opt t) (fun _ => ε) ω + (found_opt t) (fun _ => ε) ω) := by exact rfl
        _ = - (not_found_opt t) (fun _ => ε) ω := by linarith

    have drift : ∀ ω, g' t ω - g' (t+1) ω - ε = (not_found_opt t) (fun ω => g t ω - g (t+1) ω - ε) ω  := by
      intro ω
      calc
        g' t ω - g' (t+1) ω - ε = Set.indicator {ω | T ω ≥ t + 1} (fun ω => g t ω - g (t+1) ω) ω + Set.indicator {ω | T ω < t + 1} (fun _ => ε) ω - ε := by
            rw[g_past_zero_drift ε g N t ω]
            exact rfl
        _ = (not_found_opt t) (fun ω => g t ω - g (t+1) ω) ω + (found_opt t) (fun _ => ε) ω - ε := by exact rfl

        _ = (not_found_opt t) (fun ω => g t ω - g (t+1) ω) ω + (- (not_found_opt t) (fun _ => ε) ω) := by
            rw[(eps_calc ω).symm]
            linarith

        _ = (not_found_opt t) (fun ω => g t ω - g (t+1) ω) ω - (not_found_opt t) (fun _ => ε) ω := by linarith

        _ = (not_found_opt t) (fun ω => g t ω - g (t+1) ω - (fun _ => ε) ω) ω := by
              apply Eq.symm
              exact (congr_fun (Set.indicator_sub { ω | T ω ≥ t+1} (fun ω => g t ω - g (t+1) ω ) (fun _ => ε)).symm ω).symm

    calc
      0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1) - (fun _ => ε) )|𝒢 t] := by apply g_drift_assumption
      _ =ᵐ[μ] μ[g' t - g' (t+1) - (fun _ => ε) | 𝒢 t] := by

          apply my_condexp_add_h2 ((not_found_opt t) (g t - g (t+1) - (fun _ => ε) )) (g' t - g' (t+1) - (fun _ => ε))
          intro ω
          exact (drift ω).symm



/-
An improved version of the additive drift theorem where we do not require drift after we have reached the target.

-/

theorem additive_drift2
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 g)
  (int : ∀ t, Integrable (g t) μ)
  (eps_pos : 0 ≤ ε)
  (hitting_time_integrable : Integrable ((fun (a : Ω) =>  ↑(hitting g non_positive 0 N a)) : Ω → ℝ) μ) :
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  (∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1)  - (fun _ => ε ))| 𝒢 t] ) →
   ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T ω)) ω ∂μ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by
    intro T not_found_opt c1
    let g' := g_past_zero ε g N
    let T' := hitting g' non_positive 0 N

    have hm : ∀t, 𝒢 t ≤ m0 := by
      exact fun t => Filtration.le 𝒢 t

    have filt : ∀t, 𝒢 t ≤ 𝒢 (succ t) := by
      intro t
      exact 𝒢.mono (Nat.le_succ t)

    have ms0 : ∀ t, Measurable[𝒢 t] (g t) := by
      intro t
      exact stronglyMeasurable_iff_measurable.mp (adap t)

    have same_time : ∀ ω, T' ω = T ω := by
      dsimp only [T, T']
      exact fun ω => (same_hitting_time g ε ω).symm

    have g'_drift : ∀(t:ℕ), 0 ≤ᵐ[μ] μ[(g' t - g' (t+1)  - (fun _ => ε ))| 𝒢 t] := by
      apply drift_g_past_zero g
      exact fun t => c1 t

    have ms0' : ∀ t, Measurable[𝒢 t] (g' t) := by
      exact g_past_zero_meas ε g adap filt N

    have adap' : Adapted 𝒢 g' := by
      rw[Adapted]
      exact fun i => meas_to_strongly_meas (g' i) (ms0' i)

    have int' : ∀ t, Integrable (g' t) μ := by
      apply g_past_zero_int ε g N adap int


    have hitting_time_integrable' : Integrable ((fun ω => (T' ω)) : Ω → ℝ) μ := by
      have same_t : T' = T := by exact funext same_time
      rw[same_t]
      apply hitting_time_integrable

    have g'T : ∫ (ω : Ω), g' 0 ω ∂μ - ∫ (ω : Ω), (g' (T' ω)) ω ∂μ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T' ω)) ω ∂μ) := by
      refine additive_drift fm adap' int' hitting_time_integrable' g'_drift

    calc
      ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T ω)) ω ∂μ
      _ = ∫ (ω : Ω), g' 0 ω ∂μ - ∫ (ω : Ω), (g (T ω)) ω ∂μ := by exact rfl
      _ = ∫ (ω : Ω), g' 0 ω ∂μ - ∫ (ω : Ω), (g' (T ω)) ω ∂μ := by
        simp_all only [T, g']
        simp[g_past_zero_same_at_hitting ε g N]
      _ = ∫ (ω : Ω), g' 0 ω ∂μ - ∫ (ω : Ω), (g' (T' ω)) ω ∂μ := by simp only [same_time]
      _ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T' ω)) ω ∂μ) := by exact g'T
      _ = ε * (∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by simp[same_time]

/- A simple corrolary of the additive drift theorem.

-/

lemma mul_indicator_one (E: Set Ω) (f : Ω → ℝ ): f * (Set.indicator E (1 : Ω → ℝ)) = (Set.indicator E f) := by
  apply funext
  intro ω
  by_cases h : ω ∈ E
  simp[h]
  simp[h]

lemma my_ae_le2 (f f' g: Ω → ℝ) (h : f ≤ᵐ[μ] f'): f + g ≤ᵐ[μ] f' + g := by
  refine EventuallyLE.add_le_add h ?hg
  exact EventuallyLE.refl (ae μ) g

lemma my_ae_ind_mul_pos (A B : Set Ω) (ε p : ℝ) ( eps_pos : 0 < ε ) (p_nonneg : 0 ≤ p) (h : (A.indicator (fun _ => p)) ≤ᶠ[ae μ] μ[A.indicator (B.indicator (1 : Ω → ℝ))|𝒢 t] ) :
  (A.indicator (fun _ => ε * p)) ≤ᶠ[ae μ] (μ[A.indicator (B.indicator fun _ => ε)|𝒢 t]) := by
  calc
    (A.indicator (fun _ => ε * p))
    _ = (fun _ => ε) * (A.indicator (fun _ => p)) := by
      funext ω
      by_cases h : ω ∈ A
      rw[Set.indicator_of_mem]
      simp
      apply Or.inl
      rw[Set.indicator_of_mem]
      exact h
      exact h
      rw[Set.indicator_of_not_mem]
      simp
      apply Or.inr
      exact fun a => False.elim (h a)
      exact h
    _ ≤ᶠ[ae μ] (fun _ => ε) * μ[A.indicator (B.indicator (1 : Ω → ℝ))|𝒢 t] := by
      refine EventuallyLE.mul_le_mul ?hf h ?hg₀ ?hf₀
      apply eventually_of_forall
      intro ω
      exact Preorder.le_refl ((fun x => ε) ω)
      apply eventually_of_forall
      intro ω
      simp
      apply indicator_nonneg
      intro a _
      exact p_nonneg
      apply eventually_of_forall
      intro a
      simp
      apply le_of_lt eps_pos

    _ =ᶠ[ae μ] μ[A.indicator ((B.indicator (fun _ => ε)))|𝒢 t] := by
      have h_eq : A.indicator (B.indicator (fun _ => ε))  = ε • A.indicator (B.indicator (1 : Ω → ℝ)) := by
        ext x
        simp only [Set.indicator_apply, Pi.one_apply, Pi.smul_apply, Algebra.id.smul_eq_mul]
        split_ifs <;> ring
      rw [h_eq]
      have h_smul : μ[ε • A.indicator (B.indicator (1 : Ω → ℝ)) | 𝒢 t] =ᶠ[ae μ] ε • μ[A.indicator (B.indicator (1 : Ω → ℝ)) | 𝒢 t] := by
        exact condexp_smul ε _

      filter_upwards [h_smul] with ω hω
      simp only [Pi.mul_apply, Pi.smul_apply, Algebra.id.smul_eq_mul] at *
      exact hω.symm


lemma my_ae_ind_mul_pos_rev (A B : Set Ω) (ε p : ℝ) ( eps_pos : 0 < ε ) (h : μ[A.indicator (B.indicator (1 : Ω → ℝ))|𝒢 t]  ≤ᶠ[ae μ] (A.indicator (fun _ => p))) :
  (μ[A.indicator (B.indicator fun _ => ε)|𝒢 t]) ≤ᶠ[ae μ]  (A.indicator (fun _ => ε * p)):= by
  calc
    μ[A.indicator ((B.indicator (fun _ => ε)))|𝒢 t]

    _ =ᶠ[ae μ] (fun _ => ε) * μ[A.indicator (B.indicator (1 : Ω → ℝ))|𝒢 t] := by
      apply EventuallyEq.symm
      have h_eq : A.indicator (B.indicator (fun _ => ε))  = ε • A.indicator (B.indicator (1 : Ω → ℝ)) := by
        ext x
        simp only [Set.indicator_apply, Pi.one_apply, Pi.smul_apply, Algebra.id.smul_eq_mul]
        split_ifs <;> ring
      rw [h_eq]
      have h_smul : μ[ε • A.indicator (B.indicator (1 : Ω → ℝ)) | 𝒢 t] =ᶠ[ae μ] ε • μ[A.indicator (B.indicator (1 : Ω → ℝ)) | 𝒢 t] := by
        exact condexp_smul ε _

      filter_upwards [h_smul] with ω hω
      simp only [Pi.mul_apply, Pi.smul_apply, Algebra.id.smul_eq_mul] at *
      exact hω.symm

    _ ≤ᶠ[ae μ] (fun _ => ε) * (A.indicator (fun _ => p)) := by
      refine EventuallyLE.mul_le_mul ?hf h ?hg₀ ?hf₀
      apply eventually_of_forall
      intro ω
      exact Preorder.le_refl ((fun _ => ε) ω)
      apply condexp_nonneg
      apply eventually_of_forall
      intro ω
      simp
      apply indicator_nonneg
      intro a _
      apply indicator_nonneg
      intro b _
      simp
      apply eventually_of_forall
      intro b
      simp
      exact le_of_lt eps_pos

    _ = (A.indicator (fun _ => ε * p)) := by
      funext ω
      by_cases h : ω ∈ A
      rw[Set.indicator_of_mem]
      simp
      apply Or.inl
      exact fun a => False.elim (a h)
      exact h

      rw[Set.indicator_of_not_mem]
      simp
      apply Or.inr
      exact fun a => False.elim (h a)
      exact h



lemma my_ae_le2_sub (f f' g: Ω → ℝ) (h : f ≤ᵐ[μ] f'): f - g ≤ᵐ[μ] f' - g := by
  refine EventuallyLE.add_le_add h ?hg
  exact EventuallyLE.refl (ae μ) fun i => -g i

lemma my_ae_le2b_sub (f g: Ω → ℝ) (h : g' ≤ᵐ[μ] g): f - g ≤ᵐ[μ] f - g' := by
  refine EventuallyLE.add_le_add ?hg ?hg2
  exact EventuallyLE.refl (ae μ) fun i => f i
  apply eventually_sub_nonneg.mp
  have inter : (fun i => -g' i) - (fun i => -g i)  = (fun i => g i) + (fun i => -g' i) := by
    funext i
    simp
    linarith
  rw[inter]
  apply eventually_sub_nonneg.mpr
  simp[h]

theorem simple_additive_drift_cond
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 g)
  (int : ∀ t, Integrable (g t) μ)
  (g_mem : ∀ t, ∀ ω, g t ω ∈ Set.Icc 0 1)
  (eps_pos : 0 < ε)
  (p_nonneg : 0 ≤ p)

  :
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  let p_cond_ (t : ℕ) := (not_found_opt t) (fun _ => p) ≤ᵐ[μ] μ[(not_found_opt t) ({ ω : Ω | g (t+1) ω ≤ g t ω - ε }.indicator (1 : Ω → ℝ) ) | 𝒢 t]
  let q_cond_ (t : ℕ) := μ[(not_found_opt t) ({ ω : Ω | g t ω < g (t+1) ω }.indicator (1 : Ω → ℝ) ) | 𝒢 t] ≤ᵐ[μ] (not_found_opt t) (fun _ => p / 2)
  let r_cond_ (t : ℕ) := μ[(not_found_opt t) ({ ω : Ω | g t ω + ε < g (t+1) ω }.indicator (1 : Ω → ℝ) ) | 𝒢 t] ≤ᵐ[μ] (not_found_opt t) (fun _ => ε * (p / 4))
  (∀ t : ℕ, p_cond_ t ) →
  (∀ t : ℕ, q_cond_ t ) →
  (∀ t : ℕ, r_cond_ t) →
  (∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1)  - (fun _ => ε*(p/4) ))| 𝒢 t] ) := by

    intro T not_found_opt p_cond_ q_cond_ r_cond_ p_cond q_cond r_cond t

    let E1 := { ω : Ω | g (t+1) ω ≤ g t ω - ε }
    let E2 := { ω : Ω | g t ω - ε < g (t+1) ω ∧ g (t+1) ω ≤ g t ω }
    let E3 := { ω : Ω | g t ω < g (t+1) ω ∧ g (t+1) ω ≤ g t ω + ε }
    let E4 := { ω : Ω | g t ω + ε < g (t+1) ω }

    have gm : ∀ s : ℕ, Measurable (g s) := fun s =>
      ((adap s).mono (𝒢.le s)).measurable

    have ms_E1 : MeasurableSet E1 := by
      dsimp [E1]
      exact measurableSet_le (gm (t+1)) ((gm t).sub_const ε)

    /-have ms_E2 : MeasurableSet E2 := by
      dsimp [E2]
      exact (measurableSet_lt ((gm t).sub_const ε) (gm (t+1))).inter
            (measurableSet_le (gm (t+1)) (gm t)) -/

    have ms_E3 : MeasurableSet E3 := by
      dsimp [E3]
      exact (measurableSet_lt (gm t) (gm (t+1))).inter
            (measurableSet_le (gm (t+1)) ((gm t).add_const ε))

    have ms_E4 : MeasurableSet E4 := by
      dsimp [E4]
      exact measurableSet_lt ((gm t).add_const ε) (gm (t+1))

    have hitting_meas : ∀ t, MeasurableSet {ω | t ≤ hitting g non_positive 0 N ω} := by
      intro t
      have h_stop: IsStoppingTime 𝒢 (hitting g non_positive 0 N) := by
        apply hitting_isStoppingTime adap
        dsimp[non_positive]
        apply measurableSet_le
        exact fun ⦃t⦄ a => a
        exact measurable_const

      have h_meas_sub : Measurable[IsStoppingTime.measurableSpace h_stop] (hitting g non_positive 0 N) :=
          IsStoppingTime.measurable h_stop
      have h_le : IsStoppingTime.measurableSpace h_stop ≤ m0 :=
          IsStoppingTime.measurableSpace_le h_stop
      exact h_le {ω | t ≤ hitting g non_positive 0 N ω} (h_meas_sub trivial)

    have union34: E3 ∪ E4 = {ω : Ω | g t ω < g (t+1) ω} := by
      apply Set.ext
      intro ω

      constructor
      intro hω
      by_cases h : ω ∈ E3
      dsimp[E3] at h

      exact h.1
      have h' : ω ∈ E4 := by
        rcases hω with h3 | h4
        · exact absurd h3 h
        · exact h4

      calc
        g t ω ≤ g t ω + ε := by exact (le_add_iff_nonneg_right (g t ω)).mpr (le_of_lt eps_pos)
        _ < g (t+1) ω := by exact h'

      intro hω
      simp at hω
      by_cases h : g (t + 1) ω ≤ g t ω + ε
      apply Set.mem_union_left
      exact mem_sep hω h

      apply Set.mem_union_right
      simp at h
      exact h


    have union12 (ω : Ω) : ω ∈ E1 ∪ E2 ↔ g (t+1) ω ≤ g t ω := by
      constructor
      intro h
      have union12b : ω ∈ E1 ∨ ω ∈ E2 := by exact h

      by_cases h2 : ω ∈ E1

      have h3a: g (t + 1) ω ≤ g t ω - ε := by exact h2
      linarith[h3a,eps_pos]

      have h3b: ω ∈ E2 := by
        simp at h2
        simp[h2] at union12b
        exact union12b

      dsimp[E2] at h3b
      exact h3b.right

      intro h
      by_cases h2 : ω ∈ E1
      exact Or.inl h2

      apply Or.inr
      dsimp[E1] at h2
      have h3: g t ω - ε < g (t+1) ω := by linarith[h2]
      exact And.intro h3 h

    have union12b (ω : Ω) : ω ∉ E1 ∪ E2 ↔ g (t+1) ω > g t ω := by
      simp[union12]

    have disj12 : Disjoint E1 E2 := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      unfold_let E1 at h1
      unfold_let E2 at h2
      simp only [Set.mem_setOf_eq] at h1 h2
      linarith [h2.1]

    have disj34 : Disjoint E3 E4 := by
      rw [Set.disjoint_left]
      intro ω h3 h4
      unfold_let E3 at h3
      unfold_let E4 at h4
      simp only [Set.mem_setOf_eq] at h3 h4
      linarith [h3.2]

    have disj1234 : Disjoint (E1 ∪ E2) (E3 ∪ E4) := by
      rw [Set.disjoint_left]
      intro ω h12 h34
      unfold_let E1 E2 at h12
      unfold_let E3 E4 at h34
      simp only [Set.mem_union, Set.mem_setOf_eq] at h12 h34
      rcases h12 with h | ⟨_, h⟩ <;> rcases h34 with ⟨h', _⟩ | h' <;> linarith

    have union123 (ω : Ω) : ω ∈ E1 ∪ E2 ∪ E3 ↔ g (t+1) ω ≤ g t ω + ε := by
      constructor
      intro h

      by_cases h2 : ω ∈ E1 ∪ E2
      calc
        g (t+1) ω ≤ g t ω := by
          apply (union12 ω).mp
          exact h2
        _ ≤ g t ω + ε := by linarith[eps_pos]

      have h3b: ω ∈ E3 := by
        simp at h2
        simp[h2] at h
        exact h

      dsimp[E3] at h3b
      exact h3b.right

      intro h
      by_cases h2 : ω ∈ E1 ∪ E2
      exact Or.inl h2

      apply Or.inr
      apply And.intro

      apply (union12b ω).mp h2
      exact h

    have union_inds : E1 ∪ E2 ∪ E3 ∪ E4 = Set.univ := by

      refine compl_subset_iff_union.mp ?_
      intro ω
      intro h
      have h': ¬ (g (t+1) ω ≤ g t ω + ε) := by
        exact (iff_false_left h).mp (union123 ω)
      dsimp[E4]
      linarith[h']

    have sum_inds : (Set.indicator E1 (1 : Ω → ℝ)) + (Set.indicator E2 (1 : Ω → ℝ)) + (Set.indicator E3 (1 : Ω → ℝ)) + (Set.indicator E4 (1 : Ω → ℝ)) = (1 : Ω → ℝ):= by
      ext ω
      calc
        (E1.indicator (1 : Ω → ℝ) + E2.indicator (1 : Ω → ℝ) + E3.indicator (1 : Ω → ℝ) + E4.indicator (1 : Ω → ℝ)) ω
        _ = (E1.indicator (1:Ω→ℝ) + E2.indicator (1 : Ω → ℝ)) ω + ((E3.indicator (1 : Ω → ℝ) + E4.indicator (1 : Ω → ℝ))) ω  := by
          field_simp
          linarith
        _ = (E1 ∪ E2).indicator (1 : Ω → ℝ) ω + (E3.indicator (1 : Ω → ℝ) + E4.indicator (1 : Ω → ℝ)) ω := by
          simp
          apply Eq.symm
          rw[Set.indicator_union_of_disjoint]
          exact disj12
        _ = (E1 ∪ E2).indicator (1 : Ω → ℝ) ω + (E3 ∪ E4).indicator (1 : Ω → ℝ) ω := by
          simp
          apply Eq.symm
          rw[Set.indicator_union_of_disjoint]
          exact disj34

        _ = (((E1 ∪ E2) ∪ (E3 ∪ E4)).indicator (1 : Ω → ℝ) ) ω := by

          apply Eq.symm
          rw[Set.indicator_union_of_disjoint disj1234]

        _ = ((E1 ∪ E2 ∪ E3 ∪ E4).indicator (1 : Ω → ℝ) ) ω := by
          rw[Eq.symm (Set.union_assoc (E1 ∪ E2) E3 E4)]

        _ = (Set.univ.indicator (1 : Ω → ℝ)) ω := by rw[union_inds]

        _ = 1 := by simp

    have split_terms : g t - g (t+1) ≥ (Set.indicator E1 (g t - g (t+1))) + (Set.indicator E3 (g t  - g (t+1) )) + (Set.indicator E4 ((g t ) - (g (t+1) ))) := by

      calc
        g t - g (t+1)

        _ = (g t - g (t+1)) * (1 : Ω → ℝ) := by field_simp

        _ = (g t - g (t+1)) * ((Set.indicator E1 (1 : Ω → ℝ)) + (Set.indicator E2 (1 : Ω → ℝ)) + (Set.indicator E3 (1 : Ω → ℝ)) + (Set.indicator E4 (1 : Ω → ℝ))) := by
          rw[sum_inds]

        _ = (g t - g (t+1)) * (Set.indicator E1 (1 : Ω → ℝ)) + (g t - g (t+1)) * (Set.indicator E2 (1 : Ω → ℝ)) + (g t - g (t+1)) * (Set.indicator E3 (1 : Ω → ℝ)) + (g t - g (t+1)) * (Set.indicator E4 (1 : Ω → ℝ)) := by ring_nf

        _ = (Set.indicator E1 (g t - g (t+1))) + (Set.indicator E2 ((g t - g (t+1)))) + Set.indicator E3 ((g t - g (t+1))) + (Set.indicator E4 (g t - g (t+1))) := by
          simp_rw[mul_indicator_one]

        _ ≥ (Set.indicator E1 (g t - g (t+1))) + Set.indicator E3 ((g t - g (t+1))) + (Set.indicator E4 (g t - g (t+1))) := by
          simp
          apply Set.indicator_nonneg
          intro ω h
          dsimp[E2] at h
          simp[h.right]


    have t1_lb : (Set.indicator E1 (g t - g (t+1))) ≥ Set.indicator E1 (fun _ => ε) := by
      intro ω
      by_cases hmem : ω ∈ E1
      simp[hmem]
      --apply le_of_lt
      dsimp[E1] at hmem
      linarith[hmem]

      simp[hmem]

    have t3_lb : (Set.indicator E3 (g t - g (t+1))) ≥ Set.indicator E3 (fun _ => -ε) := by
      intro ω
      by_cases hmem : ω ∈ E3
      simp[hmem]
      --apply le_of_lt
      dsimp[E3] at hmem
      linarith[hmem.right]
      simp[hmem]

    have t4_lb : (Set.indicator E4 (g t - g (t+1))) ≥ Set.indicator E4 (fun _ => -1) := by
      intro ω
      by_cases hmem : ω ∈ E4
      simp[hmem]
      calc
        g (t+1) ω
        _ ≤ 1 := by exact (g_mem (t+1) ω).2
        _ ≤ g t ω + 1 := by linarith[(g_mem t ω).1]

      simp[hmem]

    let terms_lb : g t - g (t+1) ≥ Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) - Set.indicator E4 (fun _ => 1) := by
      calc
        g t - g (t+1)
        _ ≥ (Set.indicator E1 (g t - g (t+1))) + Set.indicator E3 ((g t - g (t+1))) + (Set.indicator E4 (g t - g (t+1))) := by exact split_terms
        _ ≥ Set.indicator E1 (fun _ => ε) + Set.indicator E3 ((g t - g (t+1))) + (Set.indicator E4 (g t - g (t+1))) := by simp[t1_lb]
        _ ≥ Set.indicator E1 (fun _ => ε) + Set.indicator E3 (fun _ => -ε) + (Set.indicator E4 (g t - g (t+1))) := by simp[t3_lb]
        _ ≥ Set.indicator E1 (fun _ => ε) + Set.indicator E3 (fun _ => -ε) + Set.indicator E4 (fun _ => -1) := by simp[t4_lb]
        _ = Set.indicator E1 (fun _ => ε) + Set.indicator E3 (fun _ => -ε) - Set.indicator E4 (fun _ => 1) := by
          funext ω
          by_cases h : ω ∈ E4
          · simp [Set.indicator_of_mem h]; ring
          · simp [Set.indicator_of_not_mem h]

        _ = Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) - Set.indicator E4 (fun _ => 1) := by
          funext ω
          by_cases h : ω ∈ E3
          · simp [Set.indicator_of_mem h]; ring
          · simp [Set.indicator_of_not_mem h]


    let int_not_found (c : ℝ) : Integrable (not_found_opt t fun _ => c) μ := by
      refine Integrable.indicator ?hf.hf.hf.h ?hf.hf.hf.hs
      exact integrable_const c
      apply hitting_meas1
      exact adap

    let ae_bound : (not_found_opt t) (fun _ => ε * p) - (not_found_opt t) (fun _ => ε * (p / 2)) - (not_found_opt t) (fun _ => ε * (p / 4))
     ≤ᵐ[μ] μ[(not_found_opt t) (E1.indicator (fun _ => ε ) ) | 𝒢 t]
         - μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t]
         - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t] := by
      calc
        (not_found_opt t) (fun _ => ε * p) - (not_found_opt t) (fun _ => ε * (p / 2)) - (not_found_opt t) (fun _ => ε * (p / 4))
        _ = (not_found_opt t) (fun _ => ε * p) - ((not_found_opt t) (fun _ => ε * (p / 2)) + (not_found_opt t) (fun _ => ε * (p / 4))) := by apply sub_sub

        _ ≤ᵐ[μ] μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - ((not_found_opt t) (fun _ => ε * (p / 2)) + (not_found_opt t) (fun _ => ε * (p / 4))) := by
          apply my_ae_le2
          apply my_ae_ind_mul_pos
          apply eps_pos
          apply p_nonneg
          exact p_cond t

        _ = (μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - (not_found_opt t) (fun _ => ε * (p / 2))) - (not_found_opt t) (fun _ => ε * (p / 4)) := by
          apply sub_add_eq_sub_sub

        _ ≤ᵐ[μ] (μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - (not_found_opt t) (fun _ => ε * (p / 2))) - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t] := by
          apply my_ae_le2b_sub
          exact r_cond t

        _ = (μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) - (not_found_opt t) (fun _ => ε * (p / 2))  := by
          apply sub_right_comm

        _ ≤ᵐ[μ] (μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) - μ[(not_found_opt t) ((E3∪E4).indicator (fun _ => ε) ) | 𝒢 t] := by
          apply my_ae_le2b_sub
          rw[union34]
          apply my_ae_ind_mul_pos_rev _ {ω | g t ω < g (t + 1) ω} ε (p/2) eps_pos
          --apply my_ae_ind_mul_pos

          apply q_cond t

        _ ≤ᵐ[μ] (μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) - μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t] := by
          apply my_ae_le2b_sub
          apply condexp_mono
          apply Integrable.indicator
          dsimp[T]
          apply Integrable.indicator
          apply integrable_const
          exact ms_E3

          dsimp[T]
          exact hitting_meas (t + 1)

          apply Integrable.indicator
          apply Integrable.indicator
          apply integrable_const

          apply MeasurableSet.union
          exact ms_E3
          exact ms_E4


          exact hitting_meas (t + 1)

          apply eventually_of_forall
          intro ω
          apply indicator_le_indicator
          by_cases h : ω ∈ E3
          have h' : ω ∈ E3 ∪ E4 := by simp[h]
          rw[Set.indicator_of_mem h]
          rw[Set.indicator_of_mem h']

          rw[Set.indicator_of_not_mem h]
          apply Set.indicator_nonneg
          intro a _
          apply le_of_lt eps_pos


        _ = μ[(not_found_opt t) (E1.indicator (fun _ => ε) ) | 𝒢 t]  - μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t] := by
          apply sub_right_comm




    calc

      (0 : Ω → ℝ) = (not_found_opt t) (fun _ => ε * p) - (not_found_opt t) (fun _ => ε * (p / 2)) - (not_found_opt t) (fun _ => ε * (p / 4)) - (not_found_opt t) (fun _ => ε * (p / 4)) := by
        funext ω
        dsimp[not_found_opt]
        by_cases h : T ω ≥ t + 1
        simp[h]
        linarith
        simp[h]

      _ = ((not_found_opt t) (fun _ => ε * p) - (not_found_opt t) (fun _ => ε * (p / 2)) - (not_found_opt t) (fun _ => ε * (p / 4))) - (not_found_opt t) (fun _ => ε * (p / 4)) := by simp

      _ ≤ᵐ[μ] (μ[(not_found_opt t) (E1.indicator (fun _ => ε ) ) | 𝒢 t] - μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) - (not_found_opt t) (fun _ => ε * (p / 4)):= by
        apply my_ae_le2_sub
        exact ae_bound

      _ = (μ[(not_found_opt t) (E1.indicator (fun _ => ε ) ) | 𝒢 t] - μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t]) - (μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t] + (not_found_opt t) (fun _ => ε * (p / 4))):= by
        have my_simp (a b c d : Ω → ℝ) : (a - b - c) - d = (a-b) - (c + d) := by exact sub_sub (a - b) c d
        --funext ω
        --simp_rw[Pi.add_apply]
        apply my_simp (μ[(not_found_opt t) (E1.indicator (fun _ => ε ) ) | 𝒢 t]) (μ[(not_found_opt t) (E3.indicator (fun _ => ε) ) | 𝒢 t]) (μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) ((not_found_opt t) (fun _ => ε * (p / 4)))


      _ ≤ᵐ[μ] μ[(not_found_opt t) (Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) )| 𝒢 t] - (μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t] + (not_found_opt t) (fun _ => ε * (p / 4))) := by
        apply my_ae_le2_sub
        apply EventuallyEq.le
        apply EventuallyEq.symm
        have h_dist : not_found_opt t ((E1.indicator fun _ => ε) - E3.indicator fun _ => ε)
            = not_found_opt t (E1.indicator fun _ => ε) - not_found_opt t (E3.indicator fun _ => ε) := by
          ext ω
          simp_rw [Pi.sub_apply]
          dsimp[not_found_opt]
          by_cases  h :  T ω ≥ t + 1
          simp[h]
          simp[h]
        rw[h_dist]
        refine condexp_sub ?h.h.H.hf ?h.h.H.hg
        refine IntegrableOn.integrable_indicator ?h.h.H.hf.h (hitting_meas (t + 1))

        refine IntegrableOn.indicator ?h.h.H.hf.h.h ?h.h.H.hf.h.ht
        apply integrable_const
        refine StronglyMeasurable.measurableSet_le ?h.h.H.hf.h.ht.hf ?h.h.H.hf.h.ht.hg
        exact Adapted.stronglyMeasurable adap
        refine StronglyMeasurable.add_const ?h.h.H.hf.h.ht.hg.hf (-ε)
        exact Adapted.stronglyMeasurable adap
        apply Integrable.indicator
        refine IntegrableOn.integrable_indicator ?h.h.H.hg.h.h ?h.h.H.hg.h.hs
        apply integrable_const
        exact ms_E3

        dsimp[T]
        exact hitting_meas (t + 1)

      _ = (μ[(not_found_opt t) (Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) )| 𝒢 t] - μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t]) - (not_found_opt t) (fun _ => ε * (p / 4)) := by
        have my_simp (a b c : Ω → ℝ) : a - (b+c) = (a-b) - c := by exact sub_add_eq_sub_sub a b c
        apply my_simp --_ (μ[(not_found_opt t) (E4.indicator (1 : Ω → ℝ) ) | 𝒢 t])

      _ ≤ᵐ[μ] μ[(not_found_opt t) (Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) -  Set.indicator E4 (fun _ => 1)  )| 𝒢 t] - (not_found_opt t) ((fun _ => ε*(p/4) )) := by
        apply my_ae_le2_sub
        apply EventuallyEq.le
        apply EventuallyEq.symm
        have h_dist : not_found_opt t ((Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) )) - (not_found_opt t) (E4.indicator (1 : Ω → ℝ) )
            = (not_found_opt t) (Set.indicator E1 (fun _ => ε) - Set.indicator E3 (fun _ => ε) -  Set.indicator E4 (fun _ => 1)  ) := by
          ext ω
          simp_rw [Pi.sub_apply]
          dsimp[not_found_opt]
          by_cases  h :  T ω ≥ t + 1
          simp[h]
          exact rfl
          simp[h]
        rw[h_dist.symm]
        apply condexp_sub
        apply Integrable.indicator
        apply Integrable.sub
        apply Integrable.indicator
        apply integrable_const

        exact ms_E1

        apply Integrable.indicator
        apply integrable_const
        exact ms_E3

        exact hitting_meas (t + 1)

        apply Integrable.indicator
        apply Integrable.indicator
        apply integrable_const
        exact ms_E4

        exact hitting_meas (t + 1)

      _ ≤ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1))| 𝒢 t] - (not_found_opt t) ((fun _ => ε*(p/4) )) := by
        apply my_ae_le2_sub
        apply condexp_mono

        apply Integrable.indicator
        apply Integrable.sub
        apply Integrable.sub
        apply Integrable.indicator
        apply integrable_const
        exact ms_E1

        apply Integrable.indicator
        apply integrable_const
        exact ms_E3

        apply Integrable.indicator
        apply integrable_const
        exact ms_E4

        exact hitting_meas (t + 1)

        apply Integrable.indicator
        apply Integrable.sub
        exact int t
        exact int (t+1)

        exact hitting_meas (t + 1)


        apply eventually_of_forall
        intro ω
        dsimp[not_found_opt]
        by_cases h :  T ω ≥ t + 1
        rw[Set.indicator_of_mem]
        rw[Set.indicator_of_mem]
        rw[ge_iff_le] at terms_lb
        apply terms_lb
        exact h
        exact h

        rw[Set.indicator_of_not_mem]
        rw[Set.indicator_of_not_mem]
        exact h
        exact h

      _ = μ[(not_found_opt t) (g t - g (t+1))| 𝒢 t] - μ[(not_found_opt t) ((fun _ => ε*(p/4) ))| 𝒢 t] := by
        --haveI := fm
        have h_stop : IsStoppingTime 𝒢 T := by
          apply hitting_isStoppingTime adap
          dsimp [non_positive]
          apply measurableSet_le
          exact fun ⦃t⦄ a => a
          exact measurable_const
        have hset : MeasurableSet[𝒢 t] { ω | T ω ≥ t+1 } := by
          have hcompl : { ω : Ω | T ω ≥ t+1 } = { ω : Ω | T ω ≤ t }ᶜ := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_compl_iff, ge_iff_le, not_le,
              Nat.add_one_le_iff]
          rw [hcompl]
          exact (h_stop t).compl
        have hY_meas : StronglyMeasurable[𝒢 t] ((not_found_opt t) (fun _ => ε*(p/4))) :=
          stronglyMeasurable_const.indicator hset

        have hY : μ[(not_found_opt t) (fun _ => ε*(p/4)) | 𝒢 t] = (not_found_opt t) (fun _ => ε*(p/4)) :=
          condexp_of_stronglyMeasurable (𝒢.le t) hY_meas (int_not_found _)
        rw[hY]

      _ =ᵐ[μ] μ[(not_found_opt t) (g t - g (t+1))- (not_found_opt t) ((fun _ => ε*(p/4) ))| 𝒢 t]  := by
        have hX_int : Integrable ((not_found_opt t) (g t - g (t+1))) μ := by
          apply Integrable.indicator
          exact Integrable.sub (int t) (int (t+1))
          exact hitting_meas (t+1)
        apply (condexp_sub hX_int (int_not_found _)).symm

      _ = μ[(not_found_opt t) (g t - g (t+1)  - (fun _ => ε*(p/4) ))| 𝒢 t] := by
        apply congr_arg
        funext ω
        dsimp[not_found_opt]
        by_cases h :  T ω ≥ t + 1

        rw[Set.indicator_of_mem]
        rw[Set.indicator_of_mem]
        rw[Set.indicator_of_mem]
        exact rfl
        exact h
        exact h
        exact h

        rw[Set.indicator_of_not_mem]
        rw[Set.indicator_of_not_mem]
        rw[Set.indicator_of_not_mem]
        linarith
        exact h
        exact h
        exact h





/- Multiplicative drift analysis.

-/

theorem multiplicative_drift
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (delta_pos : 0 ≤ δ)
  (x_min_pos : 0 < x_min)
  (h_x_min : ∀ t, ∀ ω, 0 < f t ω → x_min ≤ f t ω)
  (h_f_nonneg : ∀ t ω, 0 ≤ f t ω)
  (hitting_time_integrable : Integrable ((fun (a : Ω) =>  ↑(hitting f non_positive 0 N a)) : Ω → ℝ) μ) :
  let T := hitting f non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  (∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) ((fun _ => (1-δ)) * (f t) - f (t+1)  )| 𝒢 t] ) →
   ∫ (ω : Ω), (Real.log (1 + f 0 ω)) ∂μ - ∫ (ω : Ω), (Real.log (1 + f (T ω) ω)) ∂μ ≥ (δ * x_min / (1+x_min))*(∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by
    intro T not_found_opt c1
    let g t ω := Real.log (1 + f t ω)
    let T' ω := hitting g non_positive 0 N ω
    let not_found_opt' (t : ℕ) : (Ω → ℝ) → Ω → ℝ := Set.indicator { ω : Ω | T' ω ≥ t+1}
    let ε := δ * (x_min / (1 + x_min))
    have same_runtime : ∀ ω, T' ω = T ω := by
      intro ω
      have hiff : ∀ t, f t ω ∈ non_positive ↔ g t ω ∈ non_positive := by
        intro t
        have hg_nonneg : 0 ≤ g t ω := by
          dsimp [g]
          exact Real.log_nonneg (by linarith [h_f_nonneg t ω])
        dsimp [g, non_positive]
        constructor
        · intro hf
          have h0 : f t ω = 0 := le_antisymm hf (h_f_nonneg t ω)
          simp [h0]
        · intro hg
          have hg0 : Real.log (1 + f t ω) = 0 := le_antisymm hg hg_nonneg
          rcases Real.log_eq_zero.mp hg0 with h | h | h
          · linarith [h_f_nonneg t ω]
          · linarith
          · linarith [h_f_nonneg t ω]
      have hex : (∃ j ∈ Set.Icc 0 N, f j ω ∈ non_positive) ↔
          (∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive) := by
        constructor
        · rintro ⟨j, hj, hfj⟩; exact ⟨j, hj, (hiff j).mp hfj⟩
        · rintro ⟨j, hj, hgj⟩; exact ⟨j, hj, (hiff j).mpr hgj⟩
      have hset : Set.Icc 0 N ∩ {i : ℕ | f i ω ∈ non_positive}
          = Set.Icc 0 N ∩ {i : ℕ | g i ω ∈ non_positive} := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        exact and_congr_right (fun _ => hiff t)
      dsimp [T', T]
      unfold hitting
      rw [← hex]
      by_cases h : ∃ j ∈ Set.Icc 0 N, f j ω ∈ non_positive
      · simp only [if_pos h, hset]
      · simp only [if_neg h]



    have same_not_found_opt (h : Ω → ℝ) : ∀ t ω, (not_found_opt' t) h ω = (not_found_opt t) h ω := by
      dsimp[not_found_opt']
      simp[same_runtime]

    have adap_g : Adapted 𝒢 g := by
      dsimp[g]
      intro t
      simp
      refine meas_to_strongly_meas (fun ω => (1 + f t ω).log) ?fm
      refine Measurable.log ?fm.hf
      refine Measurable.add ?fm.hf.hf ?fm.hf.hg
      exact measurable_const
      exact stronglyMeasurable_iff_measurable.mp (adap t)


    have int_g : ∀ t, Integrable (g t) μ := by
      intro t
      dsimp[g]
      apply Integrable.mono (int t)
      · exact (Real.measurable_log.comp (measurable_const.add measurable_id)).comp_aemeasurable
          (int t).1.aemeasurable |>.aestronglyMeasurable
      · filter_upwards with ω
        have h1 : (0:ℝ) ≤ f t ω := h_f_nonneg t ω
        have hlog_nonneg : 0 ≤ Real.log (1 + f t ω) := Real.log_nonneg (by linarith)
        have hlog_le : Real.log (1 + f t ω) ≤ f t ω := by
          have := Real.log_le_sub_one_of_pos (x := 1 + f t ω) (by linarith)
          linarith
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, abs_of_nonneg h1]
        exact hlog_le




    have eps_pos : 0 ≤ ε := by
      dsimp[ε]
      apply mul_nonneg
      exact delta_pos
      refine div_nonneg ?hb.ha ?hb.hb
      exact le_of_lt x_min_pos
      refine Left.add_nonneg ?hb.hb.ha ?hb.hb.hb
      exact zero_le_one' ℝ
      exact le_of_lt x_min_pos

    have hitting_time_integrable' : Integrable ((fun (a : Ω) =>  ↑(hitting g non_positive 0 N a)) : Ω → ℝ) μ := by
      have heq : (fun (a : Ω) => (↑(hitting g non_positive 0 N a) : ℝ))
          = (fun (a : Ω) => (↑(hitting f non_positive 0 N a) : ℝ)) := by
        funext a
        congr 1
        exact same_runtime a
      rw [heq]
      exact hitting_time_integrable

    have rewrite_drift1 (t : ℕ) (ω : Ω) : g t ω - g (t+1) ω - (fun _ => ε ) ω = Real.log (1 + f t ω) - Real.log (1 + f (t+1) ω) - (fun _ => δ * (x_min / (1 + x_min)) ) ω := by
      exact rfl

    have rewrite_drift2 (t : ℕ) (ω : Ω) (not_found1 : 0 < f t ω) : Real.log (1 + f t ω) - Real.log (1 + f (t+1) ω) - (fun _ => δ * (x_min / (1 + x_min)) ) ω ≥ (f t ω - f (t+1) ω ) / (1 + f t ω) - (fun _ => δ * (x_min / (1 + x_min)) ) ω := by
      simp
      apply log_one_add_diff_ge
      apply le_of_lt not_found1
      apply h_f_nonneg

    have rewrite_drift3 (t : ℕ) (ω : Ω) (not_found1 : 0 < f t ω) : (f t ω - f (t+1) ω ) / (1 + f t ω) - (fun _ => δ * (x_min / (1 + x_min)) ) ω ≥ (f t ω - f (t+1) ω ) / (1 + f t ω) - (fun _ => δ * (f t ω / (1 + f t ω)) ) ω := by
      refine tsub_le_tsub ?hab ?hcd
      apply Preorder.le_refl
      beta_reduce
      apply mul_le_mul_of_nonneg_left
      have hx : x_min ≤ f t ω := by
        apply h_x_min t ω
        exact not_found1
      have hmono : x_min / (x_min + 1) ≤ f t ω / (f t ω + 1) := by
        apply x_div_x_plus_one_monotone (Set.mem_Ioi.mpr x_min_pos) (Set.mem_Ioi.mpr not_found1) hx

      have hrev (x : ℝ): x + 1 = 1 + x := by ring
      rw[hrev (f t ω)] at hmono
      rw[hrev x_min] at hmono
      exact hmono
      exact delta_pos

    have rewrite_drift4 (t : ℕ) (ω : Ω)  : (f t ω - f (t+1) ω ) / (1 + f t ω) - (fun _ => δ * (f t ω / (1 + f t ω)) ) ω  = ((1-δ) * (f t ω) - (f (t+1) ω )) / (1 + f t ω) := by
      beta_reduce
      ring_nf

    have rewrite_drift5 (t : ℕ) (ω : Ω) (not_found1 : 0 < f t ω) : g t ω - g (t+1) ω - (fun _ => ε ) ω ≥ ((1-δ) * (f t ω) - (f (t+1) ω )) / (1 + f t ω) := by
      rw[rewrite_drift1 t ω, ← rewrite_drift4 t ω]
      exact (rewrite_drift3 t ω not_found1).trans (rewrite_drift2 t ω not_found1)

    have rewrite_drift6 (t : ℕ) (ω : Ω) :
        (not_found_opt' t) (g t - g (t+1) - (fun _ => ε)) ω ≥
          (not_found_opt' t) ((fun _ => 1-δ) * (f t) - (f (t+1))) ω * (1 / (1 + f t ω)) := by
      by_cases h : ω ∈ { ω : Ω | T' ω ≥ t+1 }
      · have hTω : t < T ω := by
          have h' : t + 1 ≤ T' ω := h
          rw [same_runtime ω] at h'
          omega
        have not_found1 : 0 < f t ω := by
          have hmem := not_mem_of_lt_hitting hTω (Nat.zero_le t)
          simp only [non_positive, Set.mem_setOf_eq, not_le] at hmem
          exact hmem
        dsimp [not_found_opt']
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, mul_one_div]
        exact rewrite_drift5 t ω not_found1
      · dsimp [not_found_opt']
        rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h]
        simp

    have T_meas: Measurable T := by
      dsimp[T]
      have hT_stopping : IsStoppingTime 𝒢 (hitting f non_positive 0 N) :=
          my_runtime_is_stopping_time adap
      apply measurable_of_Iic
      intro i
      exact 𝒢.le i _ (hT_stopping.measurableSet_le i)

    have drift_g : ∀ t: ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt' t) (g t - g (t+1) - (fun _ => ε ))| 𝒢 t] := by
      intro t
      set X : Ω → ℝ := (not_found_opt t) ((fun _ => 1-δ) * (f t) - (f (t+1))) with hX_def
      set w : Ω → ℝ := fun ω => 1 / (1 + f t ω) with hw_def
      have hw_nonneg : ∀ ω, 0 ≤ w ω := by
        intro ω
        dsimp [w]
        have := h_f_nonneg t ω
        positivity
      have hw_meas : StronglyMeasurable[𝒢 t] w := by
        refine meas_to_strongly_meas w ?fm2
        dsimp[w]
        refine Measurable.const_div ?fm2.hf 1
        refine Measurable.add ?fm2.hf.hf ?fm2.hf.hg
        exact measurable_const
        exact stronglyMeasurable_iff_measurable.mp (adap t)

      have hX_int : Integrable X μ := by
        dsimp [X]
        refine Integrable.indicator ?h3 ?hs
        refine sub ?h3.hf (int (t + 1))
        exact const_mul' (int t) (1 - δ)
        refine measurableSet_le ?hs.hf4 ?hs.hg
        exact measurable_const
        exact T_meas

      have hwX_int : Integrable (w * X) μ := by
        have hw_meas' : AEStronglyMeasurable w μ :=
          (hw_meas.mono (𝒢.le t)).aestronglyMeasurable
        have hw_bound : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ 1 := by
          filter_upwards with ω
          have h0 : (0:ℝ) ≤ f t ω := h_f_nonneg t ω
          dsimp [w]
          rw [abs_of_pos (by positivity), div_le_one (by linarith)]
          linarith
        exact Integrable.bdd_mul' hX_int hw_meas' hw_bound

      have hLHS_int : Integrable ((not_found_opt' t) (g t - g (t+1) - (fun _ => ε))) μ := by
        apply Integrable.indicator
        refine sub ?h.hf ?h.hg
        exact sub (int_g t) (int_g (t + 1))
        exact integrable_const ε
        refine measurableSet_le ?hs.hf ?hs.hg2

        exact measurable_const
        rw [funext same_runtime]
        exact T_meas



      have hpt : w * X ≤ᵐ[μ] (not_found_opt' t) (g t - g (t+1) - (fun _ => ε)) := by
        filter_upwards with ω
        rw [Pi.mul_apply, mul_comm, hX_def, ← same_not_found_opt ((fun _ => 1-δ) * (f t) - (f (t+1))) t ω]
        exact rewrite_drift6 t ω
      have hpull : μ[w * X | 𝒢 t] =ᵐ[μ] w * μ[X | 𝒢 t] :=
        condexp_stronglyMeasurable_mul hw_meas hwX_int hX_int
      have hmono : μ[w * X | 𝒢 t] ≤ᵐ[μ] μ[(not_found_opt' t) (g t - g (t+1) - (fun _ => ε)) | 𝒢 t] :=
        condexp_mono hwX_int hLHS_int hpt
      filter_upwards [c1 t, hpull, hmono] with ω hc hpull_ω hmono_ω
      simp only [Pi.mul_apply, Pi.zero_apply] at hpull_ω hc ⊢
      have hprod_nonneg : 0 ≤ w ω * (μ[X | 𝒢 t]) ω := mul_nonneg (hw_nonneg ω) hc
      linarith [hpull_ω, hmono_ω, hprod_nonneg]


    have hitting_g : ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T' ω)) ω ∂μ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T' ω)) ω ∂μ) := by
      apply additive_drift2 fm adap_g int_g eps_pos hitting_time_integrable' drift_g


    calc
      ∫ (ω : Ω), (Real.log (1 + f 0 ω)) ∂μ - ∫ (ω : Ω), (Real.log (1 + f (T ω) ω)) ∂μ
      _ =  ∫ (ω : Ω), g 0 ω ∂μ - ∫ (ω : Ω), (g (T' ω)) ω ∂μ := by simp[same_runtime]
      _ ≥ ε * (∫ (ω : Ω), (fun ω => ↑(T' ω)) ω ∂μ) := by exact hitting_g
      _ = (δ * x_min / (1+x_min))*(∫ (ω : Ω), (fun ω => ↑(T ω)) ω ∂μ) := by
        simp[same_runtime]
        left
        unfold_let ε
        ring

-- As a corollary to the multiplicative drift theorem above, we prove a parameterised version that can
-- be tailored to the process by choosing an appropriate parameter c.

theorem multiplicative_drift_normalised
  (fm : IsFiniteMeasure μ)
  (adap : Adapted 𝒢 f)
  (int : ∀ t, Integrable (f t) μ)
  (delta_pos : 0 < δ)
  (x_min_pos : 0 < x_min)
  (c_mem : 0 < c)
  (h_x_min : ∀ t, ∀ ω, 0 < f t ω → x_min ≤ f t ω)
  (h_f_nonneg : ∀ t ω, 0 ≤ f t ω)
  (hitting_time_integrable : Integrable ((fun (a : Ω) =>  ↑(hitting f non_positive 0 N a)) : Ω → ℝ) μ) :
  let T := hitting f non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1}
  (∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt t) ((fun _ => (1-δ)) * (f t) - f (t+1)  )| 𝒢 t] ) →
  ∫ (ω : Ω), ↑(T ω) ∂μ ≤ (1/δ) * (1 + c / x_min) * ∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ := by
    intro T not_found_opt
    intro drift_assumption
    let g (t : ℕ) (ω : Ω) := (f t ω) / c
    let T' := hitting g non_positive 0 N
    let not_found_opt' (t : ℕ) : (Ω → ℝ) → Ω → ℝ := Set.indicator { ω : Ω | T' ω ≥ t+1 }

    have same_mem_nonneg (t : ℕ) (ω : Ω) : f t ω ∈ non_positive ↔ f t ω / c ∈ non_positive := by
      unfold non_positive
      constructor

      intro h
      have h2: (f t ω) / c ≤ (0 / c) := by
        refine div_le_div_of_nonneg_right h ?hc
        linarith[c_mem]
      have h3: 0 / c = 0 := by simp
      rw[h3] at h2
      exact h2

      intro h
      have h1: (f t ω)/ c ≤ 0 := h
      have h2: ((f t ω) / c) * c ≤ 0 * c := by
        apply mul_le_mul h1
        linarith
        apply le_of_lt c_mem
        exact Preorder.le_refl 0
      calc
        f t ω = f t ω * 1 := by linarith
        _ = (f t ω) * (c / c) := by
          rw [div_self]
          exact Ne.symm (_root_.ne_of_lt c_mem)
        _ = ((f t ω) / c) * c := by field_simp
        _ ≤ 0 * c := h2
        _ = 0 := by field_simp

    have same_hitting : T' = T := by
      dsimp[T,T',g]
      unfold hitting
      funext ω
      simp_rw[same_mem_nonneg]

    have adap' : Adapted 𝒢 g := by
      dsimp[g]
      unfold Adapted
      intro t
      exact StronglyMeasurable.mul_const (adap t) c⁻¹

    have int' : ∀ t, Integrable (g t) μ := by
      dsimp[g]
      exact fun t => div_const (int t) c

    have x_min_pos' : 0 < x_min / c := by
      apply div_pos x_min_pos c_mem

    have h_x_min' : ∀ t, ∀ ω, 0 < g t ω → (x_min / c) ≤ g t ω := by
      dsimp[g]
      intro t ω h
      apply div_le_div
      exact h_f_nonneg t ω
      apply h_x_min
      have hf : 0 < f t ω := by simpa using (lt_div_iff c_mem).mp h
      exact hf
      exact (div_pos_iff_of_pos_left x_min_pos).mp x_min_pos'
      exact Preorder.le_refl c

    have h_f_nonneg' : ∀ t ω, 0 ≤ g t ω := by
      intro t ω
      dsimp[g]
      apply div_nonneg
      exact h_f_nonneg t ω
      apply le_of_lt c_mem

    have hitting_time_integrable' : Integrable ((fun (a : Ω) =>  ↑(hitting g non_positive 0 N a)) : Ω → ℝ) μ := by
      have heq : (fun (a : Ω) => (↑(hitting g non_positive 0 N a) : ℝ))
               = (fun (a : Ω) => (↑(hitting f non_positive 0 N a) : ℝ)) := by
        funext a
        congr 1
        exact congrFun same_hitting a
      rw [heq]
      exact hitting_time_integrable

    have drift_assumption' : ∀ t : ℕ, 0 ≤ᵐ[μ] μ[(not_found_opt' t) (fun ω => (1-δ) * (g t ω) - g (t+1) ω  )| 𝒢 t] := by
      intro t

      calc
        0 ≤ᵐ[μ] ((fun _ => 1/c) * μ[(not_found_opt t) (fun ω => (1-δ) * (f t ω) - f (t+1) ω  )| 𝒢 t]) := by
          refine EventuallyLE.mul_nonneg ?hf ?hg
          refine Germ.coe_le.mp ?hf.a
          filter_upwards
          intro ω
          simp
          apply le_of_lt c_mem
          exact drift_assumption t

        _ =ᵐ[μ] μ[(fun _ => 1/c) * ((not_found_opt t) (fun ω => (1-δ) * (f t ω) - (f (t+1) ω)  ))| 𝒢 t] := by
          apply (condexp_smul (1/c) _).symm

        _ =ᵐ[μ] μ[((not_found_opt t) (fun ω => (1-δ) * (f t ω)/c - (f (t+1) ω)/c  ))| 𝒢 t] := by
          have eqfun : (fun _ => 1/c) * ((not_found_opt t) (fun ω => (1-δ) * (f t ω) - (f (t+1) ω)  )) =
                        ((not_found_opt t) (fun ω => (1-δ) * (f t ω)/c - (f (t+1) ω)/c  )) := by
                          funext ω
                          unfold_let not_found_opt
                          by_cases h : ω ∈ { ω : Ω | T ω ≥ t+1 }
                          · simp only [Pi.mul_apply, Set.indicator_of_mem h]; ring
                          · simp only [Pi.mul_apply, Set.indicator_of_not_mem h]; ring
          rw [eqfun]

        _ = μ[(not_found_opt' t) (fun ω => (1-δ) * (g t ω) - (g (t+1) ω)  )| 𝒢 t] := by
          have eqfun : ((not_found_opt t) (fun ω => (1-δ) * (f t ω)/c - (f (t+1) ω)/c  )) =
                       (not_found_opt' t) (fun ω => (1-δ) * (g t ω) - (g (t+1) ω)  ) := by
                        funext ω
                        unfold_let not_found_opt not_found_opt' g
                        simp only [same_hitting, Set.indicator_apply]
                        split
                        ring
                        rfl
          rw[eqfun]

    have expected_T'_bound : ∫ (ω : Ω), (Real.log (1 + (g 0 ω))) ∂μ - ∫ (ω : Ω), (Real.log (1 + (g (T' ω) ω))) ∂μ ≥ (δ * (x_min/c) / (1+(x_min/c)))*(∫ (ω : Ω), (fun ω => ↑(T' ω)) ω ∂μ) := by
      apply multiplicative_drift fm adap' int' (le_of_lt delta_pos) x_min_pos' h_x_min' h_f_nonneg' hitting_time_integrable'
      apply drift_assumption'
    rw[same_hitting] at expected_T'_bound
    dsimp[g] at expected_T'_bound
    have nonneg_term : 0 ≤ ∫ (ω : Ω), (1 + f (T ω) ω / c).log ∂μ := by
      refine integral_nonneg ?hf3
      refine Pi.le_def.mpr ?hf.ab
      intro ω
      apply Real.log_nonneg
      simp
      apply div_nonneg
      exact h_f_nonneg (T ω) ω
      apply le_of_lt c_mem
    have bound0 : ∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ ≥ (δ * ((x_min ) / (c + x_min ))) * ∫ (ω : Ω), ↑(T ω) ∂μ := by
      calc
        ∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ
        _ ≥ ∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ - ∫ (ω : Ω), (1 + f (T ω) ω / c).log ∂μ := by linarith[nonneg_term]
        _ ≥ δ * (x_min / c) / (1 + x_min / c) * ∫ (ω : Ω), ↑(T ω) ∂μ := by exact expected_T'_bound
        _ = δ * ((x_min / c) / (1 + x_min / c)) * ∫ (ω : Ω), ↑(T ω) ∂μ := by field_simp
        _ = (δ * ((x_min ) / (c + x_min ))) * ∫ (ω : Ω), ↑(T ω) ∂μ := by
          have hc : c ≠ 0 := by exact Ne.symm (_root_.ne_of_lt c_mem)
          have hcx : c + x_min ≠ 0 := (by linarith [c_mem] : (0:ℝ) < c + x_min).ne'
          field_simp
    have bound0b :  (∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ) / (δ * ((x_min ) / (c + x_min ))) ≥  ∫ (ω : Ω), ↑(T ω) ∂μ := by
      have hK : 0 < δ * (x_min / (c + x_min)) :=
        mul_pos delta_pos (div_pos x_min_pos (by linarith [c_mem]))
      rw [ge_iff_le, le_div_iff hK]
      linarith [bound0]
    have hcoeff : (1/δ) * (1 + c/x_min) * (∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ)
        = (∫ (ω : Ω), (1 + f 0 ω / c).log ∂μ) / (δ * ((x_min ) / (c + x_min ))) := by
      have hδ : δ ≠ 0 := delta_pos.ne'
      have hx : x_min ≠ 0 := x_min_pos.ne'
      field_simp
      ring
    rw [hcoeff]
    exact bound0b


/-
Untruncated hitting times.

Mathlib's `hitting u s n N` is truncated at `N`: it equals `N` when the process
does not enter `s` during `[n, N]`.  The results below lift a bound on the
expectation of the truncated hitting time, uniform in `N`, to the untruncated
hitting time by the monotone convergence theorem.
-/

-- The first time `j ≥ n` at which `u j ω ∈ s`, or `⊤` if there is no such time.
def untruncated_hitting {β : Type*} (u : ℕ → Ω → β) (s : Set β) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if h : ∃ j, n ≤ j ∧ u j ω ∈ s then (Nat.find h : ℝ≥0∞) else ⊤

-- The truncated hitting times converge to the untruncated one.
lemma iSup_hitting_eq_untruncated_hitting {β : Type*} (u : ℕ → Ω → β) (s : Set β) (n : ℕ) (ω : Ω) :
  ⨆ N : ℕ, ((hitting u s n N ω : ℕ) : ℝ≥0∞) = untruncated_hitting u s n ω := by
    unfold untruncated_hitting
    split_ifs with h
    · apply le_antisymm
      · apply iSup_le
        intro N
        have h_le : hitting u s n N ω ≤ Nat.find h := by
          rcases le_or_lt (Nat.find h) N with hN | hN
          · exact hitting_le_of_mem (Nat.find_spec h).1 hN (Nat.find_spec h).2
          · exact (hitting_le ω).trans hN.le
        exact_mod_cast h_le
      · have h_eq : hitting u s n (Nat.find h) ω = Nat.find h := by
          apply le_antisymm (hitting_le ω)
          apply Nat.find_min'
          have h_exists : ∃ j ∈ Set.Icc n (Nat.find h), u j ω ∈ s :=
            ⟨Nat.find h, ⟨(Nat.find_spec h).1, le_rfl⟩, (Nat.find_spec h).2⟩
          exact ⟨le_hitting (Nat.find_spec h).1 ω, hitting_mem_set h_exists⟩
        calc
          (Nat.find h : ℝ≥0∞)
          _ = ((hitting u s n (Nat.find h) ω : ℕ) : ℝ≥0∞) := by rw [h_eq]
          _ ≤ ⨆ N : ℕ, ((hitting u s n N ω : ℕ) : ℝ≥0∞) :=
            le_iSup (fun N : ℕ => ((hitting u s n N ω : ℕ) : ℝ≥0∞)) (Nat.find h)
    · have h_end : ∀ N : ℕ, hitting u s n N ω = N := by
        intro N
        have h_none : ¬ ∃ j ∈ Set.Icc n N, u j ω ∈ s :=
          fun ⟨j, hj, hjs⟩ => h ⟨j, hj.1, hjs⟩
        simp only [hitting, if_neg h_none]
      simp only [h_end]
      exact ENNReal.iSup_natCast

lemma measurable_untruncated_hitting {β : Type*} (u : ℕ → Ω → β) (s : Set β) (n : ℕ)
  (hmeas : ∀ N : ℕ, Measurable (hitting u s n N)) :
  Measurable (untruncated_hitting u s n) := by
    have h_sup : untruncated_hitting u s n = fun ω => ⨆ N : ℕ, ((hitting u s n N ω : ℕ) : ℝ≥0∞) := by
      funext ω
      exact (iSup_hitting_eq_untruncated_hitting u s n ω).symm
    rw [h_sup]
    exact measurable_iSup (fun N => measurable_from_nat.comp (hmeas N))

-- The truncated hitting times of an adapted process are measurable.
lemma measurable_hitting_of_adapted {β : Type*} [TopologicalSpace β] [PseudoMetrizableSpace β]
  [MeasurableSpace β] [BorelSpace β] {u : ℕ → Ω → β} {s : Set β}
  (adap : Adapted 𝒢 u) (hs : MeasurableSet s) (n N : ℕ) :
  Measurable (hitting u s n N) :=
    ((hitting_isStoppingTime adap hs).measurable_of_le (fun ω => hitting_le ω)).mono (𝒢.le N) le_rfl

/-
Monotone convergence for hitting times: if the expected truncated hitting time
is at most `C` for every truncation point `N`, then so is the expected
untruncated hitting time.
-/
theorem lintegral_untruncated_hitting_le {β : Type*} [IsFiniteMeasure μ]
  (u : ℕ → Ω → β) (s : Set β) (n : ℕ) (C : ℝ)
  (hmeas : ∀ N : ℕ, Measurable (hitting u s n N))
  (hbound : ∀ N : ℕ, ∫ ω, ((hitting u s n N ω : ℕ) : ℝ) ∂μ ≤ C) :
  ∫⁻ ω, untruncated_hitting u s n ω ∂μ ≤ ENNReal.ofReal C := by
    have h_sup : untruncated_hitting u s n = fun ω => ⨆ N : ℕ, ((hitting u s n N ω : ℕ) : ℝ≥0∞) := by
      funext ω
      exact (iSup_hitting_eq_untruncated_hitting u s n ω).symm
    rw [h_sup, lintegral_iSup]
    · apply iSup_le
      intro N
      have h_int : Integrable (fun ω => ((hitting u s n N ω : ℕ) : ℝ)) μ := by
        apply Integrable.mono' (integrable_const (N : ℝ))
        · exact (measurable_from_nat.comp (hmeas N)).aestronglyMeasurable
        · apply Filter.eventually_of_forall
          intro ω
          rw [Real.norm_eq_abs, Nat.abs_cast]
          exact_mod_cast (hitting_le ω : hitting u s n N ω ≤ N)
      calc
        ∫⁻ ω, ((hitting u s n N ω : ℕ) : ℝ≥0∞) ∂μ
        _ = ∫⁻ ω, ENNReal.ofReal ((hitting u s n N ω : ℕ) : ℝ) ∂μ := by
          simp only [ENNReal.ofReal_natCast]
        _ = ENNReal.ofReal (∫ ω, ((hitting u s n N ω : ℕ) : ℝ) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal h_int
            (Filter.eventually_of_forall fun ω => Nat.cast_nonneg _)).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hbound N)
    · intro N
      exact measurable_from_nat.comp (hmeas N)
    · intro N₁ N₂ hN ω
      show ((hitting u s n N₁ ω : ℕ) : ℝ≥0∞) ≤ ((hitting u s n N₂ ω : ℕ) : ℝ≥0∞)
      exact_mod_cast (hitting_mono hN : hitting u s n N₁ ω ≤ hitting u s n N₂ ω)

-- Under the same assumptions, the process enters `s` almost surely.
lemma ae_exists_hit_of_integral_hitting_le {β : Type*} [IsFiniteMeasure μ]
  (u : ℕ → Ω → β) (s : Set β) (n : ℕ) (C : ℝ)
  (hmeas : ∀ N : ℕ, Measurable (hitting u s n N))
  (hbound : ∀ N : ℕ, ∫ ω, ((hitting u s n N ω : ℕ) : ℝ) ∂μ ≤ C) :
  ∀ᵐ ω ∂μ, ∃ j, n ≤ j ∧ u j ω ∈ s := by
    have h_fin : ∫⁻ ω, untruncated_hitting u s n ω ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_untruncated_hitting_le u s n C hmeas hbound)
    filter_upwards [ae_lt_top (measurable_untruncated_hitting u s n hmeas) h_fin] with ω hω
    by_contra h
    simp [untruncated_hitting, h] at hω

/-
The same bound for the real-valued expectation.  The untruncated hitting time
is finite almost surely, so the value of `toReal` at `⊤` does not matter.
-/
theorem integral_untruncated_hitting_le {β : Type*} [IsFiniteMeasure μ]
  (u : ℕ → Ω → β) (s : Set β) (n : ℕ) (C : ℝ)
  (hmeas : ∀ N : ℕ, Measurable (hitting u s n N))
  (hbound : ∀ N : ℕ, ∫ ω, ((hitting u s n N ω : ℕ) : ℝ) ∂μ ≤ C) :
  ∫ ω, (untruncated_hitting u s n ω).toReal ∂μ ≤ C := by
    have C_nonneg : 0 ≤ C :=
      (integral_nonneg (fun ω => Nat.cast_nonneg (hitting u s n 0 ω))).trans (hbound 0)
    have h_meas := measurable_untruncated_hitting u s n hmeas
    have h_bound := lintegral_untruncated_hitting_le u s n C hmeas hbound
    have h_fin : ∀ᵐ ω ∂μ, untruncated_hitting u s n ω < ⊤ :=
      ae_lt_top h_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_bound)
    rw [integral_toReal h_meas.aemeasurable h_fin]
    exact ENNReal.toReal_le_of_le_ofReal C_nonneg h_bound

/-
Corollary of `additive_drift2` for the untruncated hitting time (Theorem 1
with a = 0 and an unconditional expectation).  For a non-negative process
whose drift is at least ε > 0 before it hits 0, the expected hitting time
of 0 is at most E[Z_0]/ε.  The drift condition is stated on the event
{t < T} = {ω | ∀ s ≤ t, 0 < g s ω}, where T is the untruncated hitting time.
-/
theorem additive_drift_untruncated [IsFiniteMeasure μ]
  {g : ℕ → Ω → ℝ} {ε : ℝ}
  (adap : Adapted 𝒢 g)
  (int : ∀ t, Integrable (g t) μ)
  (nonneg : ∀ t ω, 0 ≤ g t ω)
  (eps_pos : 0 < ε)
  (drift : ∀ t : ℕ,
    0 ≤ᵐ[μ] μ[Set.indicator {ω | ∀ s ≤ t, 0 < g s ω} (g t - g (t+1) - fun _ => ε) | 𝒢 t]) :
  ∫ ω, (untruncated_hitting g non_positive 0 ω).toReal ∂μ ≤ (∫ ω, g 0 ω ∂μ) / ε := by
    have hs : MeasurableSet non_positive := measurableSet_Iic
    have hmeas : ∀ N, Measurable (hitting g non_positive 0 N) :=
      fun N => measurable_hitting_of_adapted adap hs 0 N
    apply integral_untruncated_hitting_le g non_positive 0 _ hmeas
    intro N
    -- The drift condition on {t < T} implies the one on {t < min(T, N)}.
    have drift_N : ∀ t : ℕ, 0 ≤ᵐ[μ]
        μ[Set.indicator {ω | hitting g non_positive 0 N ω ≥ t+1} (g t - g (t+1) - fun _ => ε) | 𝒢 t] := by
      intro t
      by_cases htN : t < N
      · have heq : {ω | hitting g non_positive 0 N ω ≥ t+1} = {ω | ∀ s ≤ t, 0 < g s ω} := by
          ext ω
          simp only [Set.mem_setOf_eq]
          constructor
          · intro h s hst
            by_contra hneg
            push_neg at hneg
            have : hitting g non_positive 0 N ω ≤ s :=
              hitting_le_of_mem (Nat.zero_le s) (by omega) hneg
            omega
          · intro h
            by_contra hlt
            push_neg at hlt
            have hex : ∃ j ∈ Set.Icc 0 N, g j ω ∈ non_positive := by
              by_contra hne
              have : hitting g non_positive 0 N ω = N := by simp only [hitting, if_neg hne]
              omega
            have hmem : g (hitting g non_positive 0 N ω) ω ≤ 0 := hitting_mem_set hex
            have := h (hitting g non_positive 0 N ω) (by omega)
            linarith
        rw [heq]
        exact drift t
      · have hzero : Set.indicator {ω | hitting g non_positive 0 N ω ≥ t+1}
            (g t - g (t+1) - fun _ => ε) = 0 := by
          ext ω
          apply Set.indicator_of_not_mem
          simp only [Set.mem_setOf_eq, not_le]
          have : hitting g non_positive 0 N ω ≤ N := hitting_le ω
          omega
        rw [hzero, condexp_zero]
    -- The capped hitting time is bounded, hence integrable.
    have hti : Integrable (fun ω => ((hitting g non_positive 0 N ω : ℕ) : ℝ)) μ := by
      apply Integrable.mono' (integrable_const (N : ℝ))
      · exact (measurable_from_nat.comp (hmeas N)).aestronglyMeasurable
      · apply Filter.eventually_of_forall
        intro ω
        rw [Real.norm_eq_abs, Nat.abs_cast]
        exact_mod_cast (hitting_le ω : hitting g non_positive 0 N ω ≤ N)
    have key := additive_drift2 (μ := μ) (𝒢 := 𝒢) (g := g) (ε := ε) (N := N)
      inferInstance adap int eps_pos.le hti drift_N
    have hnn : 0 ≤ ∫ ω, g (hitting g non_positive 0 N ω) ω ∂μ :=
      integral_nonneg (fun ω => nonneg _ ω)
    simp only at key
    rw [le_div_iff eps_pos]
    linarith [mul_comm ε (∫ ω, ((hitting g non_positive 0 N ω : ℕ) : ℝ) ∂μ)]

end
