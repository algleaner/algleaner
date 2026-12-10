-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-

A simple combinatorial optimisation problem for laminate cover.
Some simple combinatorial optimisation problems. The objective is to design problem instances that have not been considered before
in the literature.



-/

import Leanec4.Common

def laminate_cover_instance
  (m : ℕ+)
  (σ : Equiv.Perm (Fin (2*m)))
  (x : Bitstring (2*m)) : ℝ :=
  let n := 2 * m
  let z := bitstring_ofFn (fun i => getBit x (σ i))
  let bitValue (i : Fin n) : ℕ := if getBit z i then 1 else 0
  if ∃ j : Fin m, bitValue j + bitValue (m+j) + bitValue (m+j+1) < (2 : ℕ) then
    onemax x
  else
    2 * n - onemax x

abbrev laminate_cover (m : ℕ+) : FunctionClass (Bitstring (2*m)) where
  indexType := Equiv.Perm (Fin (2*m))
  Instances := { p | p : Equiv.Perm (Fin (2*m)) }
  nonempty := by
    refine Set.nonempty_def.mpr ?_
    use 1
    simp
  F σ := laminate_cover_instance m σ
  measurable := by measurability

lemma laminate_cover_ub (m : ℕ+) :
  let LC := laminate_cover m
  ∀ probInst : LC.Instances,
  ∀ x : Bitstring (2*m),
  LC.F probInst x ≤ 3*m :=
  by
    intro LC probInst x
    obtain ⟨σ, σ_mem⟩ := probInst
    let n := 2 * m
    let z := bitstring_ofFn (fun i => getBit x (σ i))
    let bitValue (i : Fin n) : ℕ := if getBit z i then 1 else 0
    simp [LC, laminate_cover_instance]
    split_ifs with h

    · calc
        onemax x ≤ 2 * m := mod_cast onemax_ub x
        _ ≤ 3 * m := by linarith

    · simp at h

      have s2 : ∀ j : Fin m, bitValue j + bitValue (m+j) ≥ 1 := by
        intro j
        have s2b: bitValue (m+j+1) ≤ 1 := by
          dsimp [bitValue]
          split_ifs
          linarith
          linarith

        calc
          bitValue j + bitValue (m+j) ≥ 2 - bitValue (m+j+1) := by
            exact Nat.sub_le_of_le_add (h j)
          _ ≥ 2 - 1 := by exact Nat.sub_le_sub_left s2b 2
          _ = 1 := by linarith

      have : onemax x ≥ m := by
        simp [onemax, bitValue]
        calc
          onemax x = onemax z := by
            dsimp [onemax, bitValue, z]
            unfold getBit
            simp [bitstring_ofFn]
            apply Finset.sum_equiv σ⁻¹
            intro i
            simp
            intro i _
            simp

          _ = ∑ j : Fin n, bitValue j := by
            dsimp[onemax, bitValue, bool_to_real, n]
            simp [Bool.cond_eq_ite, Nat.cast_sum, Nat.cast_ite]

          _ = (∑ j : Fin m, (bitValue j)) + (∑ j : Fin m, (bitValue (m+j))) := by
            norm_cast
            have hn : (↑n : ℕ) = ↑m + ↑m := by simp [n, PNat.mul_coe, Nat.two_mul]
            rw [show ∑ j : Fin ↑n, bitValue j = ∑ j : Fin (↑m + ↑m), bitValue (Fin.cast hn.symm j) from
              Finset.sum_equiv (finCongr hn) (fun _ => by simp) (fun _ _ => by simp [finCongr]),
              Fin.sum_univ_add]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1 <;>
              apply Fin.ext <;>
              simp only [Fin.coe_cast, Fin.coe_castAdd, Fin.coe_natAdd, Fin.val_natCast] <;>
              exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm

          _ = ∑ j : Fin m, (bitValue j + bitValue (m+j)) := by
            norm_cast
            exact Eq.symm Finset.sum_add_distrib

          _ ≥ ∑ j : Fin m, 1 := by
            norm_cast
            apply Finset.sum_le_sum
            intro j _
            linarith[s2 j]

          _ = m := by simp

      calc
        2 * (2 * ↑↑m) - onemax x
        _ ≤ 4 * m - onemax x := by linarith
        _ ≤ 4 * m - m := by linarith
        _ = 3 * m := by linarith

--lemma bool_to_real_nonneg (b : Bool) : 0 ≤ bool_to_real b := by
--  cases b <;> simp [bool_to_real]

lemma trivial_ineq (a b c : ℝ) (h : b ≤ c) : a - c ≤ a - b := by linarith

lemma laminate_cover_lb (m : ℕ+) :
  let LC := laminate_cover m
  ∀ probInst : LC.Instances,
  ∀ x : Bitstring (2*m),
  LC.F probInst x ≥ 0 := by

  intro LC probInst x
  obtain ⟨σ, σ_mem⟩ := probInst

  simp [LC, laminate_cover_instance]
  split_ifs with h
  · dsimp[onemax]
    have term_pos : ∀ i ∈ Finset.univ, 0 ≤ bool_to_real (getBit x i) := by
      intro i _
      apply bool_to_real_nonneg
    apply Finset.sum_nonneg term_pos
  · calc
      0 ≤ 2 * (2 * ↑↑m) - (2 * ↑↑m) := by
        linarith
      _ ≤ 2 * (2 * ↑↑m) - onemax x := by
        apply trivial_ineq (2 * (2 * ↑↑m)) (onemax x) (2 * ↑↑m)
        norm_cast
        apply onemax_ub x


/-!
## Objective B — maximum independent set in a 2-regular bipartite graph

NAMING: the declarations below are deliberately named `objB_*` rather than after the problem.
They are a BLIND-EVALUATION target for the synthesis pipeline: the model is shown the Lean
preamble, which names the class, so a descriptive identifier would tell it what the objective
is and defeat the point of the test.  This docstring is never shown to the model.

THE PROBLEM.  Put `m := n / 2` and split the coordinates into a left block `a_j := j` and a
right block `b_j := m + j`, for `j < m`.  The graph has an edge from each left vertex to two
consecutive right vertices, cyclically within the right block:

    a_j ~ b_j        and        a_j ~ b_{(j+1) mod m}

so every vertex has degree 2 and the whole graph is a single `2m`-cycle.  A search point selects
the vertices whose bit is set, and we MAXIMISE the size of that selection subject to it being an
independent set.  `objB_guard` is the independence condition, one clause per edge;
`objB_count` is the size of the selection.

    objB_eval = if independent then 2 * m + |selection| else |selection|

The `2 * m` offset makes every feasible point beat every infeasible one: feasible values lie in
`[2m, 3m]` and infeasible ones in `[0, 2m - 2]`, so there is a strict gap of 2 at the feasibility
boundary.  The optimum is `3m`, attained by selecting one whole side (`objB_opt` selects the left
block).  It is NOT unique: the two sides are both maximum independent sets of the cycle, for odd
`n` the ignored coordinate is free, and at `n = 1` the objective is constantly 0.

`objB_class_ub` is tight, and its proof is the matching bound: `{(a_j, b_j)}` is a perfect
matching, and an independent set contains at most one endpoint of each of its `m` edges, so the
selection has size at most `m`.

THE INSTANCE IS THE PERMUTATION, and it is applied to the INDEX: `objB_bit n σ x i` reads
`getBit x (σ i)`, so graph vertex `i` is selected iff the bit of `x` at position `σ i` is set.
The optimal `x` therefore has its bits on `σ '' (left block)`, which coincides with "the first
half of `x`" only when `σ` is the identity.  That relabelling is the hidden structure of an
instance and is exactly what a black-box algorithm cannot see.

PARITY.  `laminate_cover` above is indexed by half the string length, so it is a
`FunctionClass (Bitstring (2*m))` and does not unify with the pipeline's
`FunctionClass (Bitstring n)` — `Potential`'s fields carry no hypothesis on `n`, so the class
has to exist at every size.  This section is indexed by the full length, taking `m := n / 2` and,
when `n` is odd, IGNORING THE LAST COORDINATE: `objB_count` runs over the first `2m` coordinates
and the edge wraparound is mod `m` inside the right block, so coordinate `2m` never influences
the value.  Every lemma below holds at every `n : ℕ+` with no case split on parity.
-/

noncomputable section
open Classical

def objB_half (n : ℕ+) : ℕ := (n : ℕ) / 2

lemma objB_half_two_le (n : ℕ+) : 2 * objB_half n ≤ (n : ℕ) := by dsimp [objB_half]; omega

def objB_bit (n : ℕ+) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) (i : ℕ) : ℕ :=
  if getBit x (σ ⟨i % n, Nat.mod_lt _ n.pos⟩) then 1 else 0

def objB_count (n : ℕ+) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) : ℕ :=
  ∑ j : Fin (objB_half n), (objB_bit n σ x j + objB_bit n σ x (objB_half n + (j : ℕ)))

def objB_guard (n : ℕ+) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) : Prop :=
  ∀ j : Fin (objB_half n),
    objB_bit n σ x j + objB_bit n σ x (objB_half n + (j:ℕ)) ≤ 1 ∧
    objB_bit n σ x j + objB_bit n σ x (objB_half n + ((j:ℕ) + 1) % objB_half n) ≤ 1

def objB_eval (n : ℕ+) (σ : Equiv.Perm (Fin n)) (x : Bitstring n) : ℝ :=
  if objB_guard n σ x then 2 * (objB_half n : ℝ) + (objB_count n σ x : ℝ)
  else (objB_count n σ x : ℝ)

lemma objB_bit_le_one (n : ℕ+) (σ) (x) (i : ℕ) : objB_bit n σ x i ≤ 1 := by
  dsimp [objB_bit]; split_ifs <;> norm_num

lemma objB_count_le (n : ℕ+) (σ) (x) : objB_count n σ x ≤ 2 * objB_half n := by
  dsimp [objB_count]
  calc ∑ j : Fin (objB_half n), (objB_bit n σ x j + objB_bit n σ x (objB_half n + (j:ℕ)))
      ≤ ∑ _j : Fin (objB_half n), 2 := by
        apply Finset.sum_le_sum; intro j _
        have := objB_bit_le_one n σ x (j:ℕ)
        have := objB_bit_le_one n σ x (objB_half n + (j:ℕ))
        omega
    _ = 2 * objB_half n := by simp [mul_comm]

/-- The matching bound: `{(a_j, b_j)}` is a perfect matching, and an independent set takes at
most one endpoint of each of its edges. -/
lemma objB_count_le_half (n : ℕ+) (σ) (x) (h : objB_guard n σ x) :
    objB_count n σ x ≤ objB_half n := by
  dsimp [objB_count]
  calc ∑ j : Fin (objB_half n), (objB_bit n σ x j + objB_bit n σ x (objB_half n + (j:ℕ)))
      ≤ ∑ _j : Fin (objB_half n), 1 := Finset.sum_le_sum (fun j _ => (h j).1)
    _ = objB_half n := by simp

lemma objB_lb (n : ℕ+) (σ) (x) : 0 ≤ objB_eval n σ x := by
  dsimp [objB_eval]; split_ifs <;> positivity

lemma objB_ub (n : ℕ+) (σ) (x) : objB_eval n σ x ≤ 3 * (objB_half n : ℝ) := by
  dsimp [objB_eval]
  have hm : (0:ℝ) ≤ (objB_half n : ℝ) := by positivity
  split_ifs with h
  · have hc : (objB_count n σ x : ℝ) ≤ (objB_half n : ℝ) := by
      exact_mod_cast objB_count_le_half n σ x h
    linarith
  · have hc : (objB_count n σ x : ℝ) ≤ 2 * (objB_half n : ℝ) := by
      exact_mod_cast objB_count_le n σ x
    linarith

/-- A maximiser: select every left-hand vertex, i.e. every graph index `< objB_half n`. -/
def objB_opt (n : ℕ+) (σ : Equiv.Perm (Fin n)) : Bitstring n :=
  bitstring_ofFn (fun p => decide (((σ.symm p : Fin n) : ℕ) < objB_half n))

lemma objB_bit_opt (n : ℕ+) (σ) (i : ℕ) (hi : i < (n:ℕ)) :
    objB_bit n σ (objB_opt n σ) i = if i < objB_half n then 1 else 0 := by
  dsimp [objB_bit, objB_opt]
  rw [getBit_ofFn]
  simp [Equiv.symm_apply_apply, Nat.mod_eq_of_lt hi]

lemma objB_pair_opt (n : ℕ+) (σ) (j : Fin (objB_half n)) :
    objB_bit n σ (objB_opt n σ) (j:ℕ)
      + objB_bit n σ (objB_opt n σ) (objB_half n + (j:ℕ)) = 1 := by
  have hj : (j:ℕ) < objB_half n := j.isLt
  have hMn := objB_half_two_le n
  rw [objB_bit_opt n σ _ (by omega), objB_bit_opt n σ _ (by omega)]
  have h2 : ¬ (objB_half n + (j:ℕ) < objB_half n) := by omega
  simp [hj, h2]

lemma objB_count_opt (n : ℕ+) (σ) : objB_count n σ (objB_opt n σ) = objB_half n := by
  dsimp [objB_count]
  rw [Finset.sum_congr rfl (fun j _ => objB_pair_opt n σ j)]
  simp

lemma objB_guard_opt (n : ℕ+) (σ) : objB_guard n σ (objB_opt n σ) := by
  intro j
  have hj : (j:ℕ) < objB_half n := j.isLt
  have hMn := objB_half_two_le n
  have hm : 0 < objB_half n := by omega
  have hmod : ((j:ℕ) + 1) % objB_half n < objB_half n := Nat.mod_lt _ hm
  refine ⟨by have := objB_pair_opt n σ j; omega, ?_⟩
  rw [objB_bit_opt n σ _ (by omega), objB_bit_opt n σ _ (by omega)]
  have h2 : ¬ (objB_half n + ((j:ℕ) + 1) % objB_half n < objB_half n) := by omega
  simp [hj, h2]

lemma objB_attained (n : ℕ+) (σ) :
    objB_eval n σ (objB_opt n σ) = 3 * (objB_half n : ℝ) := by
  dsimp [objB_eval]
  rw [if_pos (objB_guard_opt n σ), objB_count_opt]
  ring

lemma objB_bit_all_ones (n : ℕ+) (σ) (i : ℕ) :
    objB_bit n σ (all_ones_bitstring n) i = 1 := by
  dsimp [objB_bit]; rw [getBit_all_ones]; simp

/-- All-ones is INFEASIBLE (it takes both endpoints of every matching edge), so it scores its own
weight `2m` — strictly inside `(0, 3m)` whenever `m ≥ 1`. This is the Stage-9d witness. -/
lemma objB_all_ones (n : ℕ+) (σ) (hn : 0 < objB_half n) :
    objB_eval n σ (all_ones_bitstring n) = 2 * (objB_half n : ℝ) := by
  have hcount : objB_count n σ (all_ones_bitstring n) = 2 * objB_half n := by
    dsimp [objB_count]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => by
      rw [objB_bit_all_ones, objB_bit_all_ones])]
    simp [mul_comm]
  have hbad : ¬ objB_guard n σ (all_ones_bitstring n) := by
    intro h
    have := (h ⟨0, hn⟩).1
    rw [objB_bit_all_ones, objB_bit_all_ones] at this
    omega
  dsimp [objB_eval]
  rw [if_neg hbad, hcount]
  push_cast; ring

abbrev objB_class (n : ℕ+) : FunctionClass (Bitstring n) where
  indexType := Equiv.Perm (Fin n)
  Instances := { p | p : Equiv.Perm (Fin n) }
  nonempty := by refine Set.nonempty_def.mpr ?_; use 1; simp
  F σ := objB_eval n σ
  measurable := by measurability

def objB_witness (n : ℕ+) : (objB_class n).Instances := ⟨1, by simp⟩

lemma objB_class_lb (n : ℕ+) (σ : (objB_class n).Instances) (x : Bitstring n) :
    0 ≤ (objB_class n).F σ x := objB_lb n σ.val x

lemma objB_class_ub (n : ℕ+) (σ : (objB_class n).Instances) (x : Bitstring n) :
    (objB_class n).F σ x ≤ 3 * (objB_half n : ℝ) := objB_ub n σ.val x

lemma objB_optimality (n : ℕ+) (σ : (objB_class n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (objB_class n).F σ y ≤ (objB_class n).F σ x)
      ↔ (objB_class n).F σ x = 3 * (objB_half n : ℝ) := by
  constructor
  · intro h
    refine le_antisymm (objB_ub n σ.val x) ?_
    have hy := h (objB_opt n σ.val)
    rwa [show (objB_class n).F σ (objB_opt n σ.val) = 3 * (objB_half n : ℝ) from
      objB_attained n σ.val] at hy
  · intro h y
    rw [h]
    exact objB_ub n σ.val y
