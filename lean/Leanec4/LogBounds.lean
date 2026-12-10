-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
Upper and lower bounds for the logarithm.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic -- For Fin.val, Fin.mk, Fin.lt_iff_val_lt, etc.
import Mathlib.Data.Fintype.Basic -- For Fin
--import Mathlib.Data.Finset.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Interval.Finset.Basic -- For Finset.Ioo, Finset.Ioc on ordered types
--import Mathlib.Order.Fin.Interval -- For LocallyFiniteOrder (Fin n)
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.Interval.Finset.Fin -- For LocallyFiniteOrder (Fin n)

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential -- For Real.exp

set_option maxHeartbeats 0

open Classical -- For by_cases
open Finset    -- For Ioo, Ioc, mem_Ioo, mem_Ioc, ext_iff etc.
open Fin       -- For val, mk, succ, etc. without prefix
open Real

lemma log_upper_bound (x : ℝ) (x_range : x ∈ Set.Ici 0) : log (1+x) ≤ (x/2)*(2+x)/(1+x) := by

  let f (x : ℝ) := (x/2)*(2+x)
  let f' (x : ℝ) := (1/2)*(2+x) +(x/2)*1
  let g (x : ℝ) := (1+x)
  let g' (x : ℝ) := (1 : ℝ)

  let h (x : ℝ) := (f x)/(g x) - log (1+x)
  let h' (x : ℝ) := ((f' x) * (g x) - (f x) * (g' x))/(g x)^2 - 1 / (1+x)

  have one_plus_x_ne_zero : ∀ x ∈ Set.Ici (0 : ℝ), 1 + x ≠ (0 : ℝ):= by
    intro x x_mem
    apply ne_of_gt
    calc
      0 < (1 : ℝ) := by exact Real.zero_lt_one
      _ ≤ 1 + x := by
        simp
        exact x_mem

  have one_plus_x_ne_zero_int : ∀ x ∈ interior (Set.Ici (0:ℝ)), 1 + x ≠ 0 := by
    intro x x_assm
    apply one_plus_x_ne_zero
    exact interior_subset x_assm

  have alt1 (x:ℝ) (x_range : x ∈ Set.Ici 0) : 1/(1+x) = (1+x)/(1+x)^2 := by
    refine (div_eq_div_iff ?_ ?_).mpr ?_
    exact one_plus_x_ne_zero x x_range
    exact pow_ne_zero 2 (one_plus_x_ne_zero x x_range)
    simp
    exact pow_two (1 + x)
  have alt2 (x : ℝ) : x ^ 2 / (2 * (1 + x) ^ 2) = ((1/2) * x ^ 2) / (1 + x) ^ 2 := by
    calc
      x ^ 2 / (2 * (1 + x) ^ 2)
      _ = x^2 * (1 / (2 * (1 + x) ^ 2)) := by ring
      _ = x^2 * (1 / (1 + x) ^ 2) * (1/2) := by
        simp
        exact Eq.symm (Mathlib.Tactic.Ring.mul_pf_left x 2 rfl)
      _ = (1/2) * x ^ 2 / (1 + x) ^ 2 := by ring


  have alt_h' (x : ℝ) (x_range : x ∈ Set.Ici 0) : h' x = x^2 / (2*(1+x)^2) := by
    unfold_let h'
    unfold_let g
    beta_reduce

    rw[alt1]
    rw[alt2]
    rw[← sub_div]
    refine (div_left_inj' ?_).mpr ?_
    refine pow_ne_zero 2 ?_
    apply one_plus_x_ne_zero
    exact x_range

    unfold_let f'
    unfold_let f

    unfold_let g'

    field_simp
    calc
      (2 + x + x) * (1 + x) - x * (2 + x) - 2 * (1 + x)
      _ = 2*(1 + x) * (1 + x) - x * (2 + x) - 2 * (1 + x) := by ring
      _ = 2*(1 + x)+x*2*(1 + x) - x * (2 + x) - 2 * (1 + x) := by ring
      _ = 2 + 2*x + x*2 + 2*x^2 - 2*x - x^2  - 2  - 2* x := by ring
      _ = x^2 := by ring

    exact x_range










  have h_zero : h 0 = 0 := by
    unfold_let h
    unfold_let f
    unfold_let g
    simp





  have h_cont : ContinuousOn h (Set.Ici 0) := by
    unfold_let h
    refine ContinuousOn.add ?_ ?_
    refine ContinuousOn.div₀ ?_ ?_ ?_
    refine ContinuousOn.mul ?_ ?_
    refine ContinuousOn.div₀ ?_ ?_ ?_
    exact continuousOn_id' (Set.Ici 0)
    exact continuousOn_const
    exact fun x a => Ne.symm (NeZero.ne' 2)
    apply ContinuousOn.add
    exact continuousOn_const
    exact continuousOn_id' (Set.Ici 0)
    apply ContinuousOn.add
    exact continuousOn_const
    exact continuousOn_id' (Set.Ici 0)
    apply one_plus_x_ne_zero
    apply ContinuousOn.neg
    apply ContinuousOn.log
    apply ContinuousOn.add
    exact continuousOn_const
    exact continuousOn_id' (Set.Ici 0)
    apply one_plus_x_ne_zero

  have f_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := by
    unfold_let f
    refine DifferentiableOn.mul ?_ ?_
    refine DifferentiableOn.mul ?_ ?_
    refine Differentiable.differentiableOn ?_
    exact differentiable_id'
    exact differentiableOn_const 2⁻¹
    apply DifferentiableOn.add
    exact differentiableOn_const 2
    refine Differentiable.differentiableOn ?_
    exact differentiable_id'

  have g_diff : DifferentiableOn ℝ g (interior (Set.Ici 0)) := by
    unfold_let g
    apply DifferentiableOn.add
    exact differentiableOn_const 1
    refine Differentiable.differentiableOn ?_
    exact differentiable_id'

  have h_diff : DifferentiableOn ℝ h (interior (Set.Ici 0)) := by
    unfold_let h
    apply DifferentiableOn.sub
    exact DifferentiableOn.div f_diff g_diff one_plus_x_ne_zero_int
    refine DifferentiableOn.log ?_ ?_
    apply DifferentiableOn.add
    exact differentiableOn_const 1
    refine Differentiable.differentiableOn ?_
    exact differentiable_id'
    apply one_plus_x_ne_zero_int

  have f_has_deriv (y : ℝ) : HasDerivAt f (f' y) y := by
    unfold_let f
    unfold_let f'
    apply HasDerivAt.mul
    refine HasDerivAt.div_const ?_ 2
    exact hasDerivAt_id' y
    apply HasDerivAt.const_add
    exact hasDerivAt_id' y

  have g_has_deriv (y : ℝ)  : HasDerivAt g (g' y) y := by
    unfold_let g
    unfold_let g'
    apply HasDerivAt.const_add
    exact hasDerivAt_id' y

  have h_has_deriv (y : ℝ)  (y_range: y ∈ interior (Set.Ici 0)) : HasDerivAt h (h' y) y := by
    unfold_let h
    unfold_let h'
    refine HasDerivAt.sub ?_ ?_
    refine HasDerivAt.div ?_ ?_ (one_plus_x_ne_zero_int y y_range)
    apply f_has_deriv
    apply g_has_deriv
    exact HasDerivAt.log (g_has_deriv y) (one_plus_x_ne_zero_int y y_range)

  have h_deriv (y : ℝ) (y_range : y ∈ interior (Set.Ici 0)) : 0 ≤ deriv h y := by
    have y_pos : 0 ≤ y := by
      exact interior_subset y_range

    rw[(h_has_deriv y y_range).deriv]
    rw[alt_h']
    by_cases y_is_zero : y = 0
    case pos =>
      rw[y_is_zero]
      simp
    case neg =>
      have y_pos : 0 < y := by
        exact lt_of_le_of_ne y_pos fun a => y_is_zero (id (Eq.symm a))
      apply le_of_lt
      apply div_pos
      exact sq_pos_of_pos y_pos
      refine Left.mul_pos ?_ ?_
      exact zero_lt_two
      apply pow_two_pos_of_ne_zero
      apply one_plus_x_ne_zero
      exact le_of_lt y_pos
    exact y_pos

  have h_monoone : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg ?_ ?_ ?_ ?_
    exact convex_Ici 0
    exact h_cont
    exact h_diff
    exact h_deriv

  apply le_of_sub_nonneg
  change (0 ≤ h x)
  calc
    0 = h 0 := by exact Eq.symm h_zero
    _ ≤ h x := by
      apply h_monoone
      exact Set.left_mem_Ici
      exact x_range
      exact x_range

-- Utility functions

lemma my_deriv_square (x : ℝ) : HasDerivAt (fun x => x ^ 2) (2 * x) x := by
  convert hasDerivAt_pow 2 x
  simp

lemma my_deriv_inv_log (x : ℝ) (x_nonneg : 0 ≤ x): HasDerivAt (fun x => log (1+x)) (1/(1+x)) x := by
  refine HasDerivAt.log ?_ ?_
  change (HasDerivAt (fun x => 1 + x) 1 x)
  apply HasDerivAt.const_add
  exact hasDerivAt_id' x
  apply ne_of_gt
  exact Right.add_pos_of_pos_of_nonneg zero_lt_one x_nonneg


lemma my_deriv_inv2 (x : ℝ) (x_pos : 0 < x) :
  HasDerivAt (fun x => 1/(x*(x+1))) (-(2*x+1) / (x*(x+1))^2) x := by
  have alt_expr (z : ℝ) : z *(z+1) = z^2+z := by linarith
  have diff_denom : HasDerivAt (fun x :ℝ => x*(x+1)) (2*x+1) x := by
    conv =>
      arg 1
      intro x
      rw[alt_expr x]
    refine HasDerivAt.add ?_ ?_
    exact my_deriv_square x

    exact hasDerivAt_id' x

  have alt_fun: (fun x : ℝ => 1/(x*(x+1))) = (fun x : ℝ => x*(x+1))⁻¹ := by
    refine funext ?_
    intro x
    simp
  rw[alt_fun]
  apply HasDerivAt.inv diff_denom
  apply ne_of_gt
  refine mul_pos ?_ ?_
  exact x_pos
  linarith[x_pos]

lemma my_deriv_a_2nd_term (x : ℝ) (x_pos : 0 < x) :
  HasDerivAt (fun x => log (1+x) / x^2) ((1 / (1 + x) * x ^ 2 - log (1 + x) * (2 * x)) / (x ^ 2) ^ 2) x := by
  apply HasDerivAt.div (my_deriv_inv_log x ?_) (my_deriv_square x)
  apply ne_of_gt
  exact sq_pos_of_pos x_pos
  exact le_of_lt x_pos

-- This proof follows the simple proof in https://www.jstor.org/stable/3615890
-- rather than Topsoe.

lemma log_lower_bound (x : ℝ) (x_pos : 0 < x) : x / (1+x/2) ≤ log (1+x) := by

  let f (x : ℝ) := log (1+x) - x / (1+x/2)
  let f' (x : ℝ) := 1 / (1+x) - 1 / (1+x/2)^2

  have one_plus_x_half_pos (x :ℝ) (x_pos : 0 < x): 0 < 1 + x/2 := by
    refine Right.add_pos_of_pos_of_nonneg ?_ ?_
    exact zero_lt_one
    refine div_nonneg ?_ ?_
    exact le_of_lt x_pos
    exact zero_le_two

  have oneplus_x_half_ne_zero (x : ℝ) (x_pos : 0 < x) : 0 ≠ 1+x/2 := by
    exact ne_of_lt (one_plus_x_half_pos x x_pos)

  let trivial_square (y : ℝ): y ^ 2 = y * y := by
    exact pow_two y

  let trivial_square2 (y : ℝ) : (1/y)^2 = 1/y^2 := by
    exact one_div_pow y 2

  let alt_term (y : ℝ) (y_pos : 0 < y) : (y ^ 2)⁻¹ = (1 / y)*(1/y) := by
    calc
      (y ^ 2)⁻¹
      _ = 1/(y ^ 2) := by exact inv_eq_one_div (y ^ 2)
      _ = 1/(y*y) := by rw[trivial_square y]
      _ = (1/y)*(1/y) := by exact div_mul_eq_div_mul_one_div 1 y y

  have alt_term2 (y : ℝ) (y_not_zero : y ≠ 0 ) : y⁻¹ = y/y^2 := by
    calc
      y⁻¹
      _ = 1/y := by exact inv_eq_one_div y

      _ = 1 * (1/y) := by exact div_eq_mul_one_div 1 y

      _ = (y/y)*(1/y) := by
        refine (mul_left_inj' ?_).mpr ?_
        exact one_div_ne_zero y_not_zero
        exact Eq.symm (CommGroupWithZero.mul_inv_cancel y y_not_zero)

      _ = y/y^2 := by ring

  let alt_term3 (b c : ℝ): (1+b)/c = 1/c + b/c := by
    exact add_div 1 b c

  let alt_term4 (x : ℝ): x / 2 / (1 + x / 2) ^ 2 = x / (2 * (1 + x / 2) ^ 2) := by
    exact div_div x 2 ((1 + x / 2) ^ 2)

  let alt_f'_term (x : ℝ) (x_pos : 0 < x) : 1 / (1+x/2)^2 = 1/(1 + x/2) - x/(2*(1 + x/2)^2) := by
    simp
    rw[alt_term (1+x/2)]
    rw[alt_term2 (1 + x / 2)]
    rw[(trivial_square (1 / (1 + x / 2))).symm]
    rw[trivial_square2 (1 + x / 2)]
    rw[alt_term3 (x/2) ((1 + x / 2) ^ 2)]
    rw[alt_term4]
    simp
    exact ne_of_gt (one_plus_x_half_pos x x_pos)
    exact (one_plus_x_half_pos x x_pos)

  have trivial3 (a b c : ℝ) : (a-b)/c = a/c - b/c := by exact sub_div a b c
  have alt_f'_term2 (z : ℝ) (z_pos : 0 < z) : (1 / (1 + z / 2) - z / (2 * (1 + z / 2) ^ 2)) =  ((1 * (1 + z / 2) - z * (1 / 2)) / (1 + z / 2) ^ 2) := by
    simp
    rw[trivial3]

    rw[(alt_term2 (1 + z / 2) ?_).symm]
    simp
    exact Eq.symm (ext_cauchy (congrArg cauchy (alt_term4 z)))

    exact fun a => oneplus_x_half_ne_zero z z_pos (id (Eq.symm a))

  have f1_deriv (z:ℝ): HasDerivAt (fun x => x) 1 z := by exact hasDerivAt_id' z

  have f2_deriv (z : ℝ) : HasDerivAt (fun x => 1 + x / 2) (1/2) z := by
    refine HasDerivAt.const_add 1 ?_
    exact HasDerivAt.div_const (f1_deriv z) 2

  have f_deriv (z:ℝ) (z_pos : 0 < z) : HasDerivAt f (f' z) z := by
    have z_nonneg : 0 ≤ z := by exact le_of_lt z_pos
    refine HasDerivAt.sub ?_ ?_
    exact my_deriv_inv_log z z_nonneg
    rw[alt_f'_term z z_pos]
    rw[alt_f'_term2 z z_pos]
    apply HasDerivAt.div (f1_deriv z) (f2_deriv z)
    exact fun a => oneplus_x_half_ne_zero z z_pos (id (Eq.symm a))

  have f'_pos (z : ℝ) (z_pos : 0 ≤ z) : 0 ≤ f' z := by
    unfold_let f'
    simp
    by_cases hz_pos : 0 < z
    case pos =>

      have alt_expr : (1 + z / 2) ^ 2 = 1 + z + (z/2)^2 := by ring
      rw[alt_expr]
      simp
      refine inv_le_inv_of_le ?_ ?_
      refine Right.add_pos' ?_ ?_
      exact Real.zero_lt_one
      exact hz_pos
      simp
      positivity
    case neg =>
      have z_zero0 : z ≤ 0 := by
        exact le_of_not_gt hz_pos
      have z_zero : z = 0 := by
        refine abs_nonpos_iff.mp ?_
        refine abs_le'.mpr ?_
        simp
        constructor
        exact z_zero0
        exact z_pos
      rw[z_zero]
      simp

  have f_monotone : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg ?_ ?_ ?_ ?_
    --refine MonotoneOn_of_deriv_pos ?_ ?_ ?_
    exact convex_Ici 0
    unfold_let f
    refine ContinuousOn.add ?_ ?_
    refine ContinuousOn.log ?_ ?_
    intro y y_assm

    apply ContinuousWithinAt.add
    exact continuousWithinAt_const
    exact continuousWithinAt_id

    intro x x_assm
    apply ne_of_gt
    calc
      0 < 1 := by exact Real.zero_lt_one
      _ ≤ 1 + x := by
        simp
        exact x_assm

    refine ContinuousOn.neg ?_
    refine ContinuousOn.div ?_ ?_ ?_
    exact continuousOn_id' (Set.Ici 0)
    refine ContinuousOn.add ?_ ?_
    exact continuousOn_const
    refine ContinuousOn.div_const ?_ 2
    exact continuousOn_id' (Set.Ici 0)

    intro x x_assm
    apply ne_of_gt
    calc
      0 < 1 := by exact Real.zero_lt_one
      _ ≤ 1 + x/2 := by
        simp
        refine div_nonneg x_assm ?_
        exact zero_le_two

    intro x x_assm
    unfold_let f

    refine DifferentiableWithinAt.add ?_ ?_
    refine DifferentiableWithinAt.log ?_ ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    refine Differentiable.differentiableAt ?_
    refine differentiableOn_univ.mp ?_
    refine Differentiable.differentiableOn ?_
    change Differentiable ℝ (fun x => 1 + x)
    apply Differentiable.add
    exact differentiable_const 1
    exact differentiable_id'


    have interior_subset : (interior (Set.Ici (0:ℝ))) ⊆ Set.Ici 0 := by exact interior_subset
    have x_nonneg : 0 ≤ x := by
      exact interior_subset x_assm

    apply ne_of_gt
    calc
      0 < 1 := by exact Real.zero_lt_one
      _ ≤ 1 + x := by
        simp
        exact x_nonneg

    refine differentiableWithinAt_neg_iff.mpr ?_
    refine DifferentiableWithinAt.mul ?_ ?_
    exact differentiableWithinAt_id
    refine DifferentiableWithinAt.inv ?_ ?_
    refine DifferentiableWithinAt.add ?_ ?_
    exact differentiableWithinAt_const 1
    refine DifferentiableWithinAt.mul_const ?_ 2⁻¹
    exact differentiableWithinAt_id


    apply ne_of_gt
    calc
      0 < 1 := by exact Real.zero_lt_one
      _ ≤ 1 + x/2 := by
        simp
        refine div_nonneg ?_ ?_
        apply (interior_subset x_assm)
        exact zero_le_two

    intro y y_assm
    have y_assm2: y ∈ Set.Ioi 0 := by
      rw[interior_Ici] at y_assm
      exact y_assm

    have y_pos : 0 < y := by
      exact y_assm2
    rw[HasDerivAt.deriv (f_deriv y ?_)]

    apply f'_pos
    apply (le_of_lt y_pos)
    exact y_pos


  have f_zero : 0 = f 0 := by
    unfold_let f
    simp

  apply le_of_sub_nonneg

  change 0 ≤ f x

  calc
    0 = f 0 := by exact f_zero
    _ ≤ f x := by
      apply f_monotone
      exact Set.left_mem_Ici
      exact Set.mem_Ici_of_Ioi x_pos
      exact le_of_lt x_pos


lemma my_distr2 (a b c : ℝ) : (a+b)*c = a*c + b*c := by apply right_distrib a b c

lemma my_distr3 (a b c d : ℝ): (a+b)*c*d = (a*c+b*c)*d := by ring
lemma my_cancel_num (a b c : ℝ) (h : b = c) : a/b = a/c := by
  exact congrArg (HDiv.hDiv a) h


lemma my_self_div (a : ℝ) (a_neq_zero : a ≠ 0): a/a = 1 := by
  exact (div_eq_one_iff_eq a_neq_zero).mpr rfl

lemma my_cancel_denom1 (a b c : ℝ) (a_pos : 0 < a) (b_pos : 0 < b): (c / (a * b)) * a = c/b := by
  have a_ne_zero : a ≠ 0:= by
    apply ne_of_gt
    exact a_pos
  calc
    (c / (a * b)) * a
    _ = (c/b) * (1/a) * a := by ring
    _ =  (c/b) * (a/a) := by ring
    _ =  (c/b) * 1 := by rw[my_self_div a a_ne_zero]
    _ = c/b := by apply mul_one



lemma my_cancel_pow (b : ℝ) (b_neq_zero : b ≠ 0) :  b/(b^2) = 1/b := by
  refine (div_eq_div_iff ?_ ?_).mpr ?_
  exact pow_ne_zero 2 b_neq_zero
  exact b_neq_zero
  simp
  exact Eq.symm (pow_two b)
lemma my_same_num (a b c : ℝ) (h : b = c) : a/b = a/c := by exact congrArg (HDiv.hDiv a) h
lemma my_cancel_pow2 (b : ℝ) (b_ne_zero : b ≠ 0) : (c/(d*b^2))*b = c/(d*b) := by
  calc
    (c/(d*b^2))*b = (c*b)/(d*b^2) := by ring
    _ = (c/d)*(b/b^2) := by exact mul_div_mul_comm c b d (b ^ 2)
    _ = (c/d)*(1/b) := by
      rw[my_cancel_pow b b_ne_zero]
    _ = c/(d*b) := by ring


lemma my_mul_div (a b c : ℝ) (a_ne_zero : a ≠ 0) : b/c = (b*a)/(c*a) := by
  calc
    b/c = (b/c) * 1 := by exact Eq.symm (mul_one (b / c))
    _ = (b/c) * (a/a) := by
      rw[my_self_div]
      exact a_ne_zero
    _ = (b*a)/(c*a) := by ring


lemma my_elim_sub (a b c : ℝ) (h : a = b): a - c = b - c := by
  exact congrFun (congrArg HSub.hSub h) c
lemma my_elim_add (a b c : ℝ) (h : a = b) : c - a = c - b := by
  exact congrArg (HSub.hSub c) h

lemma ge_of_le (a b : ℝ) (h : a ≤ b) : b ≥ a := by exact h

lemma my_common_denom_sub (a b c d : ℝ) (b_ne_zero : b ≠ 0) (d_ne_zero : d ≠ 0) : a/b - c/d = (a*d-b*c)/(b*d) := by
  exact div_sub_div a c b_ne_zero d_ne_zero


lemma my_cancel_denom2 (a b : ℝ) (b_ne_zero : b ≠ 0): (a/b^2)*b = a /b := by
  calc
    (a/b^2) * b = (a*b)/b^2 := by exact div_mul_eq_mul_div a (b ^ 2) b
    _ = a * (b/b^2) := by exact mul_div_assoc a b (b ^ 2)
    _ = a * (1/ b) := by
      rw[my_cancel_pow]
      exact b_ne_zero
    _ = a/b := by exact mul_one_div a b

lemma my_mul_div2 (a b c d : ℝ) : (a/b)*(c/d) = (a*c)/(b*d) := by exact div_mul_div_comm a b c d

lemma my_div_left_mul (a b c : ℝ) (a_pos : 0 < a) (h : b ≤ c / a): a * b ≤ c := by
  exact (le_div_iff' a_pos).mp h

lemma my_mem_interior_ioc (a b : ℝ) (h : x ∈ interior (Set.Ioc a b)): x ∈ (Set.Ioc a b) := by
  exact interior_subset h

lemma my_mem_interior_ioi (h : x ∈ interior (Set.Ioi 0)) : 0 < x := by
  exact interior_subset h

lemma supplementary_lemma21 (x z : ℝ) (z_pos : 0 < z) (x_nonneg : 0 ≤ x) :
  let a (z : ℝ) := 1/(z*(z+1)) - (log (1+z)) / z^2
  let b (z : ℝ) := (2 * log (1+z)) / z - 1/(z+1)
  x * (b z + (a z) * x) ≤ log ( 1 + x ) := by

  intro a b
  have z_ne_zero : z ≠ 0 := by
    exact Ne.symm (ne_of_lt z_pos)
  have z_mul_self_inv : z * z⁻¹ = 1 := by
    refine mul_inv_cancel ?_
    exact z_ne_zero

  let h (x : ℝ) := log (1+x) / x - b z - a z * x

  have alt_expr: ((z + 1)⁻¹ * z⁻¹ - log (1 + z) / z ^ 2) * z  = (z + 1)⁻¹  - log (1 + z) / z := by
    ring_nf
    simp
    calc
      z * (1 + z)⁻¹ * z⁻¹ - z * (z ^ 2)⁻¹ * log (1 + z)
      _ = (z * z⁻¹) * (1 + z)⁻¹  - z * (z ^ 2)⁻¹ * log (1 + z) := by
        ring
      _ = (z * z⁻¹) * (1 + z)⁻¹  - z⁻¹ * log (1 + z) := by
        simp
        left
        refine (eq_inv_mul_iff_mul_eq₀ ?_).mp ?_
        exact z_ne_zero
        ring
      _ = 1 * (1 + z)⁻¹  - z⁻¹ * log (1 + z) := by
        rw[z_mul_self_inv]
      _ = (1 + z)⁻¹  - (log (1 + z)) / z := by
        ring
    simp
    ring

  have hz_is_zero : h z = 0 := by
    calc
      h z

      _ = log (1+z) / z - b z - a z * z := by exact rfl

      _ = log (1+z) / z - ((2 * log (1+z)) / z - 1/(z+1)) - (1/(z*(z+1)) - (log (1+z)) / z^2) * z := by dsimp[a,b]

      _ = log (1+z) / z - ((2 * log (1+z)) / z - 1/(z+1)) - (1/((z+1)) - (log (1+z)) / z) := by
        refine sub_eq_sub_iff_sub_eq_sub.mp ?_
        simp
        rw[alt_expr]
        simp

      _ = 0 := by ring


  by_cases x_is_zero : x = 0
  case pos =>
    apply le_of_eq
    calc
      x * (b z + (a z) * x)
      _ = 0 * (b z + (a z) * 0) := by rw[x_is_zero]
      _ = 0 := by exact zero_mul (b z + a z * 0)
      _ = log 1 := by exact Eq.symm log_one
      _ = log (1 + x) := by
        apply congr
        exact rfl
        simp
        exact x_is_zero

  case neg =>

    have x_pos : 0 < x := by
      exact lt_of_le_of_ne x_nonneg fun a => x_is_zero (id (Eq.symm a))

    have one_plus_x_gt_zero (x: ℝ) (x_nonneg : 0 ≤ x): 0 < 1 + x := by
      calc
        0 < 1 := by exact Real.zero_lt_one
        _ ≤ 1 + x := by
          simp
          exact x_nonneg

    have one_plus_x_half_gt_zero (x: ℝ) (x_nonneg : 0 ≤ x) : 0 < 1 + x/2 := by
      calc
        0 < 1 := by exact Real.zero_lt_one
        _ ≤ 1 + x/2 := by
          simp
          exact div_nonneg x_nonneg zero_le_two

    have one_plus_x_ne_zero (x: ℝ) (x_nonneg : 0 ≤ x) : 1+x ≠ 0 := by
      apply ne_of_gt (one_plus_x_gt_zero x x_nonneg)

    have a_deriv (x : ℝ) (x_pos : 0 < x) : HasDerivAt a ((-(2*x+1) / (x*(x+1))^2) - (((1 / (1 + x) * x ^ 2 - log (1 + x) * (2 * x)) / (x ^ 2) ^ 2))) x := by
      unfold_let a
      refine HasDerivAt.sub ?_ ?_
      exact my_deriv_inv2 x x_pos
      exact my_deriv_a_2nd_term x x_pos


    have a_deriv_pos (x : ℝ) (x_pos : 0 < x) : 0 ≤ deriv a x := by
      rw[(a_deriv x x_pos).deriv]
      rw[(sub_div (1 / (1 + x) * x ^ 2) (log (1 + x) * (2 * x)) ( (x ^ 2) ^ 2))]

      have x_nonneg : 0 ≤ x := by exact le_of_lt x_pos
      have one_plus_x_gt_zero : 0 < 1 + x := by
        calc
          0 < 1 := by exact Real.zero_lt_one
          _ ≤ 1 + x := by
            simp
            exact x_nonneg

      have x_ne_zero : x ≠ 0 := by exact Ne.symm (ne_of_lt x_pos)

      have s1 : (1 + x)⁻¹ * x ^ 2 / (x ^ 2) ^ 2 = 1 / (x^2 * (1 + x)) := by
        calc
          (1 + x)⁻¹ * x ^ 2 / (x ^ 2) ^ 2
          _ = (1 + x)⁻¹ * (x ^ 2 / (x ^ 2) ^ 2) := by ring
          _ = (1 + x)⁻¹ * (1 / x ^ 2) := by
            rw[my_cancel_pow]
            apply ne_of_gt
            exact sq_pos_of_pos x_pos
          _ = 1 / (x^2 * (1 + x)) := by
            simp

      have s2 : log (1 + x) * (2 * x) / (x ^ 2) ^ 2 = (2 * log (1 + x)) / x^3 := by
        calc
          log (1 + x) * (2 * x) / (x ^ 2) ^ 2
          _ = log (1 + x) * (2 * x) / (x ^ 4) := by ring
          _ = log (1 + x) * 2 * (x / x ^ 4) := by ring
          _ = log (1 + x) * 2 * (x / (x*x ^ 3)) := by
            simp
            left
            ring
          _ = log (1 + x) * 2 * (1 / x ^ 3) := by
            simp
            left
            exact div_mul_cancel_left₀ x_ne_zero (x ^ 3)

          _ = (2 * log (1 + x)) / x^3 := by ring

      have s3 : (-1 + -(2 * x)) / (x * (x + 1)) ^ 2 = -(1 + 2*x) / (x^2 * (1 + x)^2) := by
        simp
        ring

      simp
      rw[s1,s2,s3]



      have my_trivial_le_trans (a b c : ℝ) (h1 : c ≤ b) (h2 : a ≤ c) : a ≤ b := by
        exact Preorder.le_trans a c b h2 h1

      have inter : 2 * (x/(1+x/2)) / x ^ 3 ≤ 2 * log (1 + x) / x ^ 3 := by
        refine (div_le_div_right (pow_pos x_pos 3)).mpr ?_
        exact mul_le_mul_of_nonneg_left (log_lower_bound x x_pos) zero_le_two

      refine tsub_le_iff_left.mp ?_

      apply my_trivial_le_trans
      exact inter
      simp
      refine (mul_inv_le_iff ?_).mpr ?_
      exact sq_pos_of_pos x_pos

      refine (inv_pos_le_iff_one_le_mul' ?_).mpr ?_
      exact one_plus_x_gt_zero

      have inter2b: 2 * (x / (1 + x / 2)) / x ^ 3 =  2 / (x^2 * (1 + x / 2)) := by
        calc
          2 * (x / (1 + x / 2)) / x ^ 3
          _ = (2 / (1 + x / 2)) * (x / x ^ 3) := by ring
          _ = (2 / (1 + x / 2)) * (x / (x * x ^ 2)) := by
            simp
            left
            ring
          _ = (2 / (1 + x / 2)) * (1 / (x ^ 2)) := by
            simp
            left
            exact div_mul_cancel_left₀ x_ne_zero (x ^ 2)

          _ = (2 * 1)/ ((1 + x / 2)*x^2) := by

            apply my_mul_div2 2 (1 + x / 2) 1 (x ^ 2)

          _ =  2 / (x^2 * (1 + x / 2)) := by ring

      rw[inter2b]

      have reorder : (1 + x) * (x ^ 2 * (2 / (x ^ 2 * (1 + x / 2)) + (-(2 * x) + -1) / (x ^ 2 * (1 + x) ^ 2)))
          = (2 / (x ^ 2 * (1 + x / 2)) + (-(2 * x) + -1) / (x ^ 2 * (1 + x) ^ 2)) * x ^ 2 * (1 + x) := by
        ring
      rw[reorder]

      rw[my_distr3]

      rw[my_cancel_denom1 (x^2) (1 + x / 2) 2]
      rw[my_cancel_denom1 (x^2)]
      have inter2c : (2 / (1 + x / 2) + (-(2 * x) + -1) / (1 + x) ^ 2) = (2 / (1 + x / 2) - (1+2*x) / (1 + x) ^ 2) := by
        ring
      rw[inter2c]
      have inter2d: (2 / (1 + x / 2) - (1+2*x) / (1 + x) ^ 2) = (2 * (1 + x) ^ 2 - (1 + x / 2)*(1+2*x)) /  ((1 + x / 2) * (1 + x) ^ 2 ) := by
        apply my_common_denom_sub 2 (1 + x / 2) (1+2*x) ((1 + x) ^ 2)
        apply ne_of_gt
        exact one_plus_x_half_gt_zero x x_nonneg
        apply ne_of_gt
        exact sq_pos_of_pos one_plus_x_gt_zero
      rw[inter2d]


      calc
        (2 * (1 + x) ^ 2 - (1 + x / 2) * (1 + 2 * x)) / ((1 + x / 2) * (1 + x) ^ 2) * (1 + x)

        _ = (2 * (1 + x) ^ 2 - (1 + x / 2) * (1 + 2 * x)) / ((1 + x / 2) * (1 + x)) := by
          apply my_cancel_pow2
          exact one_plus_x_ne_zero x x_nonneg

        _ = (1+3*x/2+x^2) / ((1 + x / 2) * (1 + x)) := by
          ring

        _ ≥ (1+3*x/2+x^2/2) / ((1 + x / 2) * (1 + x)) := by
          apply div_le_div_of_nonneg_right
          nlinarith [sq_nonneg x]
          exact le_of_lt (mul_pos (one_plus_x_half_gt_zero x x_nonneg) one_plus_x_gt_zero)

        _ = ((1 + x / 2) * (1 + x)) / ((1 + x / 2) * (1 + x)) := by
          ring

        _ = 1 := by
          apply my_self_div
          apply ne_of_gt
          apply mul_pos
          exact one_plus_x_half_gt_zero x x_nonneg

          exact one_plus_x_gt_zero

      exact sq_pos_of_pos x_pos
      exact sq_pos_of_pos one_plus_x_gt_zero
      exact sq_pos_of_pos x_pos
      exact one_plus_x_half_gt_zero x x_nonneg



    have a_monotone: MonotoneOn a (Set.Ioi 0) := by

      refine monotoneOn_of_deriv_nonneg ?_ ?_ ?_ ?_
      exact convex_Ioi 0
      unfold_let a
      refine ContinuousOn.add ?_ ?_
      refine ContinuousOn.mul ?_ ?_
      exact continuousOn_const
      refine ContinuousOn.inv₀ ?_ ?_
      refine ContinuousOn.mul ?_ ?_
      exact continuousOn_id' (Set.Ioi 0)
      refine ContinuousOn.add ?_ ?_
      exact continuousOn_id' (Set.Ioi 0)
      exact continuousOn_const

      intro x1 x1_assm
      apply ne_of_gt
      apply mul_pos
      apply x1_assm
      calc
        0 < 1 := by exact Real.zero_lt_one
        _ ≤ 1 + x1 := by
          simp
          exact le_of_lt (Set.mem_Ioi.mp x1_assm)
        _ = x1 + 1 := by exact add_comm 1 x1

      refine ContinuousOn.neg ?_
      refine ContinuousOn.mul ?_ ?_
      refine ContinuousOn.log ?_ ?_
      apply ContinuousOn.add
      exact continuousOn_const
      exact continuousOn_id' (Set.Ioi 0)

      intro x2 x2_assm

      apply ne_of_gt
      have x2_pos : 0 < x2 := by exact x2_assm
      have one_plus_x2_pos : 0 < 1 + x2 := by
        calc
          0 < 1 := by exact Real.zero_lt_one
          _ < 1 + x2 := by
            simp
            exact x2_pos

      exact one_plus_x2_pos

      refine ContinuousOn.inv₀ ?_ ?_
      exact continuousOn_pow 2

      intro x3 x3_assm
      apply ne_of_gt
      exact sq_pos_of_pos x3_assm

      unfold_let a
      apply DifferentiableOn.sub
      refine DifferentiableOn.div ?_ ?_ ?_
      exact differentiableOn_const 1
      refine DifferentiableOn.mul ?_ ?_
      refine Differentiable.differentiableOn ?_
      exact differentiable_id'
      apply DifferentiableOn.add
      refine Differentiable.differentiableOn ?_
      exact differentiable_id'
      exact differentiableOn_const 1

      intro x6 x6_assm
      have x6_interior : interior (Set.Ioi 0) ⊆ (Set.Ioi (0 : ℝ)) := by exact interior_subset
      have x6_mem : x6 ∈ Set.Ioi 0 := by
        exact x6_interior x6_assm
      apply ne_of_gt
      apply mul_pos
      apply x6_mem
      calc
        (0 :ℝ) < (1 : ℝ) := by exact Real.zero_lt_one
        _ ≤ 1 + x6 := by
          simp
          apply le_of_lt
          exact x6_interior x6_assm
        _ = x6 + 1 := by apply add_comm

      refine DifferentiableOn.div ?_ ?_ ?_
      refine DifferentiableOn.log ?_ ?_
      apply DifferentiableOn.add
      exact differentiableOn_const 1
      refine Differentiable.differentiableOn ?_
      exact differentiable_id'

      intro x4 x4_assm
      have x4_interior : interior (Set.Ioi 0) ⊆ (Set.Ioi (0 : ℝ)) := by exact interior_subset
      have x4_mem : x4 ∈ (Set.Ioi 0)  := by
        exact x4_interior x4_assm
      apply ne_of_gt
      calc
        (0 :ℝ) < (1 : ℝ) := by exact Real.zero_lt_one
        _ ≤ 1 + x4 := by
          simp
          apply le_of_lt
          exact x4_interior x4_assm
      exact differentiableOn_pow 2
      refine fun x5 a5 => ?_

      have x5_pos : 0 < x5 := by
        exact interior_subset a5
      apply ne_of_gt
      exact sq_pos_of_pos x5_pos

      intro x7 x7_assm
      have x7_interior : interior (Set.Ioi 0) ⊆ (Set.Ioi (0 : ℝ)) := by exact interior_subset
      have x7_mem : x7 ∈ Set.Ioi 0 := by
        exact x7_interior x7_assm

      apply a_deriv_pos
      exact x7_mem



    have h_deriv (x : ℝ) (x_pos : 0 < x) : HasDerivAt h (a x - a z) x := by
      unfold_let h
      have x_ne_zero : x ≠ 0 := by
        exact Ne.symm (ne_of_lt x_pos)
      have x_nonneg : 0 ≤ x := by
        exact le_of_lt x_pos
      refine HasDerivAt.sub ?_ ?_
      refine HasDerivAt.sub_const ?_ (b z)
      unfold_let a
      beta_reduce
      have hc : HasDerivAt (fun x => log (1+x)) (1/(1+x)) x := by
        apply my_deriv_inv_log x x_nonneg

      have hd : HasDerivAt (fun x => x) 1 x := by
        exact hasDerivAt_id' x
      have hx : (fun x => x) x ≠ 0 := by
        apply ne_of_gt
        exact x_pos
      have f_rewrite : (fun x => log (1 + x)) / (fun x => x) = (fun x => log (1 + x) /  x) := by exact rfl

      have e_rewrite : ((1 / (1 + x) * x - log (1 + x) * 1) / x ^ 2) =  (1 / (x * (x + 1)) - log (1 + x) / x ^ 2) := by
        simp
        calc
          ((1 + x)⁻¹ * x - log (1 + x)) / x ^ 2

          _ = (1 + x)⁻¹ * x / x ^ 2 - log (1 + x) / x ^ 2 := by
            exact sub_div ((1 + x)⁻¹ * x) (log (1 + x)) (x ^ 2)

          _ = (1 + x)⁻¹ * (x / x ^ 2) - log (1 + x) / x ^ 2 := by
            simp
            exact mul_div_assoc (1 + x)⁻¹ x (x ^ 2)

          _ = (1 + x)⁻¹ * (1 / x) - log (1 + x) / x ^ 2 := by
            simp
            left
            refine (div_eq_iff_mul_eq ?_).mpr ?_
            exact pow_ne_zero 2 x_ne_zero
            refine (inv_mul_eq_iff_eq_mul₀ x_ne_zero).mpr ?_
            exact sq x

          _ = (x + 1)⁻¹ * x⁻¹ - log (1 + x) / x ^ 2 := by
            simp
            left
            exact add_comm 1 x

      rw[f_rewrite.symm]
      rw[e_rewrite.symm]
      apply HasDerivAt.div hc hd hx

      change (HasDerivAt (fun x => (a z) * x) (a z) x)

      have intermediary : HasDerivAt (fun y => a z * y) (a z * 1) x := by
        apply HasDerivAt.const_mul (a z) (hasDerivAt_id' x)
      simp at intermediary
      exact intermediary


    -- Rewrite the expression so that it amounts to showing that h x is non-negative.
    apply my_div_left_mul
    exact x_pos
    rw[← sub_nonneg]
    rw [sub_add_eq_sub_sub]
    change 0 ≤ h x

    -- We distinguish between two cases
    by_cases x_le_z : x ≤ z

    case pos =>

      have h_deriv_nonneg (x : ℝ) (x_mem_ioc : x ∈ Set.Ioc 0 z) : 0 ≥ deriv h x := by
        have h_ax_az : a x ≤ a z := by
          by_cases x_eq_z : x = z
          case pos =>
            rw[x_eq_z]
          case neg =>
            apply a_monotone
            exact Set.mem_of_mem_inter_left x_mem_ioc
            exact z_pos
            apply le_of_lt
            refine lt_of_le_of_ne' ?_ fun a => x_eq_z (id (Eq.symm a))
            exact x_mem_ioc.right

        calc
          0 ≥ a x - a z := by
            exact tsub_nonpos.mpr h_ax_az
          _ = deriv h x := by
            simp[(h_deriv x x_mem_ioc.left).deriv]

      have h_decr : AntitoneOn h (Set.Ioc 0 z) := by
        refine antitoneOn_of_deriv_nonpos ?_ ?_ ?_ ?_
        exact convex_Ioc 0 z
        intro y y_interior
        have y_pos : 0 < y := by
          exact y_interior.left
        have one_plus_y_ne_zero : 1 + y ≠ 0 := by
          apply ne_of_gt
          calc
            0 < 1 := by exact Real.zero_lt_one
            _ ≤ 1 + y := by
              simp
              exact le_of_lt y_pos

        -- Checking monotonicity properties of h.
        dsimp[h]
        refine ContinuousWithinAt.add ?_ ?_
        refine ContinuousWithinAt.add ?_ ?_
        refine ContinuousWithinAt.mul ?_ ?_
        refine ContinuousWithinAt.log ?_ ?_
        refine ContinuousAt.continuousWithinAt ?_
        refine Continuous.continuousAt ?_
        exact continuous_add_left 1
        exact one_plus_y_ne_zero

        refine ContinuousAt.continuousWithinAt ?_
        refine continuousAt_inv₀ ?_
        exact Ne.symm (ne_of_lt y_pos)
        dsimp[b]
        exact continuousWithinAt_const
        dsimp[a]
        refine ContinuousWithinAt.neg ?_

        dsimp[h]
        refine ContinuousAt.continuousWithinAt ?_
        refine Continuous.continuousAt ?_

        exact continuous_mul_left (1 / (z * (z + 1)) - log (1 + z) / z ^ 2)

        dsimp[h]

        apply DifferentiableOn.sub

        apply DifferentiableOn.sub
        apply DifferentiableOn.mul
        refine DifferentiableOn.log ?_ ?_
        refine Differentiable.differentiableOn ?_
        refine differentiableOn_univ.mp ?_
        refine differentiableOn_univ.mpr ?_
        apply Differentiable.add
        exact differentiable_const 1
        exact differentiable_id'

        intro x x_assm
        have x_assm_int : interior (Set.Ioc 0 z) ⊆ (Set.Ioc 0 z) := by exact interior_subset
        have x_assm2: x ∈ (Set.Ioc 0 z) := by exact x_assm_int x_assm
        apply ne_of_gt
        calc
          0 < (1 :ℝ) := by apply Real.zero_lt_one
          _ ≤ 1 + x := by
            simp
            apply le_of_lt
            exact x_assm2.left

        apply DifferentiableOn.inv
        refine Differentiable.differentiableOn ?_
        exact differentiable_id'

        intro x x_in_interior
        apply ne_of_gt
        apply (my_mem_interior_ioc 0 z x_in_interior).left

        unfold_let b
        exact differentiableOn_const (2 * log (1 + z) / z - 1 / (z + 1))

        dsimp[a]
        apply DifferentiableOn.mul
        exact differentiableOn_const (1 / (z * (z + 1)) - log (1 + z) / z ^ 2)
        refine Differentiable.differentiableOn ?_
        exact differentiable_id'

        intro x x_in_interior
        have x_in_ioc : x ∈ (Set.Ioc 0 z) := by
          exact my_mem_interior_ioc 0 z x_in_interior

        apply h_deriv_nonneg
        exact x_in_ioc



      have x_in_ioc : x ∈ (Set.Ioc 0 z) := by
        refine Set.mem_Ioc.mpr ?_
        constructor
        exact x_pos
        exact x_le_z

      calc
        0 = h z := by exact id (Eq.symm hz_is_zero)
        _ ≤ h x := by
          apply h_decr x_in_ioc
          exact Set.right_mem_Ioc.mpr z_pos
          exact x_le_z


    case neg =>

      have h_ax_az (x : ℝ) (z_le_x : z ≤ x) (x_pos : 0 < x) : a x ≥ a z := by
          by_cases x_eq_z : x = z
          case pos =>
            rw[x_eq_z]
          case neg =>
            apply a_monotone
            exact z_pos
            exact x_pos
            exact z_le_x


      have h_deriv_nonneg (x : ℝ) (z_le_x : z ≤ x) : 0 ≤ deriv h x := by
        calc
          0 ≤ a x - a z := by
            refine ge_of_le 0 (a x - a z) ?_
            refine sub_nonneg_of_le ?_
            refine h_ax_az x z_le_x ?_
            exact gt_of_ge_of_gt z_le_x z_pos
            --exact sub_nonneg_of_ge (h_ax_az x z_le_x)
          _ = deriv h x := by
            refine Eq.symm (HasDerivAt.deriv (h_deriv x ?_))
            exact gt_of_ge_of_gt z_le_x z_pos

      have h_incr : MonotoneOn h (Set.Ici z) := by
        refine monotoneOn_of_deriv_nonneg ?_ ?_ ?_ ?_
        exact convex_Ici z
        have hc: ContinuousOn h (Set.Ici z) := by
          unfold_let h
          refine ContinuousOn.add ?_ ?_
          refine ContinuousOn.add ?_ ?_
          refine ContinuousOn.div₀ ?_ ?_ ?_
          apply ContinuousOn.log
          apply ContinuousOn.add
          exact continuousOn_const
          exact continuousOn_id' (Set.Ici z)
          intro x2 x2_ssm
          apply ne_of_gt
          calc
            (0 : ℝ) < (1 : ℝ) := by exact Real.zero_lt_one
            _ < 1 + z := by
              simp
              exact z_pos
            _ ≤ 1 + x2 := by
              simp
              exact x2_ssm
          exact continuousOn_id' (Set.Ici z)
          intro x3 x3_assm
          apply ne_of_gt
          calc
            0 < z := by exact z_pos
            _ ≤ x3 := by exact x3_assm
          apply ContinuousOn.neg
          unfold_let b
          exact continuousOn_const
          apply ContinuousOn.neg
          apply ContinuousOn.mul
          exact continuousOn_const
          exact continuousOn_id' (Set.Ici z)

        exact hc

        have hdiff: DifferentiableOn ℝ h (interior (Set.Ici z)) := by
          unfold_let h
          refine DifferentiableOn.add ?_ ?_
          refine DifferentiableOn.sub ?_ ?_
          apply DifferentiableOn.div
          apply DifferentiableOn.log
          apply DifferentiableOn.add
          exact differentiableOn_const 1
          refine Differentiable.differentiableOn ?_
          exact differentiable_id'
          intro x2 x2_assm
          apply ne_of_gt
          calc
            0 < 1 := by exact Real.zero_lt_one
            _ < 1 + z := by
              simp
              exact z_pos
            _ ≤ 1 + x2 := by
              simp
              exact interior_subset x2_assm
          refine Differentiable.differentiableOn ?_
          exact differentiable_id'
          intro x2 x2_assm
          apply ne_of_gt
          calc
            0 < z := by exact z_pos
            _ ≤ x2 := by exact interior_subset x2_assm
          exact differentiableOn_const (b z)
          apply DifferentiableOn.neg
          apply DifferentiableOn.mul
          exact differentiableOn_const (a z)
          refine Differentiable.differentiableOn ?_
          exact differentiable_id'

        exact hdiff

        intro x3 x3_assm
        have z_lt_x3 : z ≤ x3 := by exact interior_subset x3_assm
        apply h_deriv_nonneg x3 z_lt_x3

      calc
        0 = h z := by exact id (Eq.symm hz_is_zero)
        _ ≤ h x := by
          apply h_incr
          exact Set.left_mem_Ici
          refine Set.mem_Ici.mpr ?_
          exact le_of_not_ge x_le_z
          exact le_of_not_ge x_le_z


lemma x_div_x_plus_one_monotone : MonotoneOn (fun x => x / (x + 1)) (Set.Ioi (0:ℝ)) := by
  unfold MonotoneOn
  intro x1 x2 x1_assm x2_assm x1_le_x2
  beta_reduce
  calc
    x1 / (x1 + 1)
    _ = 1 / ((x1+1)/x1) := by
      exact Eq.symm (one_div_div (x1 + 1) x1)
    _ = 1 / (1+1/x1) := by
      refine Eq.symm (my_cancel_num 1 (1 + 1 / x1) ((x1 + 1) / x1) ?h)
      refine one_add_div ?h.h
      exact Ne.symm (ne_of_lt x2)
    _ ≤ 1 / (1+1/x1_assm) := by
      apply one_div_le_one_div_of_le
      refine Right.add_pos_of_pos_of_nonneg ?ha.ha ?ha.hb
      exact Real.zero_lt_one
      refine one_div_nonneg.mpr ?ha.hb.a
      exact le_of_lt x2_assm
      refine add_le_add ?h.h₁ ?h.h₂
      exact Preorder.le_refl 1
      exact one_div_le_one_div_of_le x2 x1_le_x2
    _ = 1 / ((x1_assm+1)/x1_assm) := by
      refine my_same_num 1 (1 + 1 / x1_assm) ((x1_assm + 1) / x1_assm) ?h3
      refine one_add_div ?h3.h
      exact Ne.symm (ne_of_lt x2_assm)
    _ = x1_assm / (x1_assm + 1) := by
      exact one_div_div (x1_assm + 1) x1_assm

lemma log_one_add_diff_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) / (1 + x) ≤ Real.log (1 + x) - Real.log (1 + y) := by
    apply ge_of_le
    calc
      Real.log (1 + x) - Real.log (1 + y)

      _ = -(Real.log (1 + y) - Real.log (1 + x)) := by
        ring

      _ = -(Real.log ((1 + y) / (1 + x))) := by
        refine neg_inj.mpr ?_
        refine Eq.symm (log_div ?hx ?hy)
        apply Ne.symm
        apply ne_of_lt
        linarith
        linarith

      _ ≥ -(((1 + y) / (1 + x)) - 1) := by
        apply neg_le_neg
        refine log_le_sub_one_of_pos ?_
        apply div_pos
        linarith
        linarith

      _ = -(((1 + y) / (1 + x)) - (1+x)/(1+x)) := by
        apply congr_arg Neg.neg
        simp
        refine Eq.symm (my_self_div (1 + x) ?a_neq_zero)
        linarith

      _ = -((1 + y - (1 + x)) / (1 + x)) := by
        apply congr_arg Neg.neg
        exact div_sub_div_same (1 + y) (1 + x) (1 + x)

      _ = (x - y) / (1 + x) := by
        ring
