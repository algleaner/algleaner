-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-

Definition of a bitstring data type, and various properties and operations on bitstrings, including mutation.

-/

--import Init.Data.Vector
--import Mathlib.Data.Vector.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Vector.Defs
--import Mathlib.Data.BitVec.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Logic.Function.Basic
--import Mathlib.Data.Fin.Embedding
--import Mathlib.Data.NNReal.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Leanec4.PmfUtil
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.VitaliCaratheodory
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Notation
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Group.Finset -- for Fintype.prod_univ_eq_prod_univ_val
import Mathlib.MeasureTheory.Constructions.Pi
--import Mathlib.MeasureTheory.Function.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Basic
import Mathlib.Probability.Independence.Basic
--import Mathlib.Topology.Instances.List

set_option maxHeartbeats 0

open MeasureTheory ProbabilityTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Std

noncomputable section
open Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1} {m0 : MeasurableSpace Ω}
variable {f : ℕ → Ω → ℝ}
variable {μ : MeasureTheory.Measure Ω}

variable {μ : MeasureTheory.Measure Ω}

-- The basic inequality 1/n ≤ 1 for n ≥ 1.
lemma inv_n_leq_one {n : ℕ} (n_pos :n  ≥ 1) : 1/(n : ℝ≥0∞) ≤ (1 : ℝ≥0∞) := by
  have n_pos': (n : ℝ≥0∞) ≥ 1 := by exact Iff.mpr Nat.one_le_cast n_pos
  refine div_le_of_le_mul ?h
  exact le_mul_of_one_le_right' n_pos'

-- Definition of bitstring type with various operations.

abbrev Bitstring := Vector Bool


def emptyBitstring : Bitstring 0 := Vector.nil  -- Work-around to get the empty vector
-- Vector.cons should be available from Mathlib.Data.Vector.Basic.
-- If it's not found, it indicates a potential environment/build issue.
-- As a workaround, using Vector.append and Vector.cast:
def consBitstring (x : Bool) (xs : Bitstring n) : (Bitstring (Nat.succ n)) :=
  Vector.cons x xs

lemma bitstring_zero_eq_emptyBitstring (x: Bitstring 0) : x = emptyBitstring := by
  dsimp[emptyBitstring]
  exact Vector.eq_nil x

def bitstring_ofFn (f : Fin n → Bool) : Bitstring n := Vector.ofFn f

lemma bitstring_ofFn_congr {n : ℕ} {f g : Fin n → Bool} (h_eq : ∀ i, f i = g i) :
  bitstring_ofFn f = bitstring_ofFn g := by
  have f_eq_g : f = g := by
    exact (Set.eqOn_univ f g).mp fun ⦃x⦄ _ => h_eq x
  rw[f_eq_g]

def tailBitstring (xs :Bitstring n) := Vector.tail xs
def headBitstring (xs : Bitstring (succ n)) := Vector.head xs

-- Operation to get the i-th bit if a bitstring.
def getBit (x : Bitstring n) (i : Fin n) : Bool := Vector.get x i
def setBit (x : Bitstring n) (i : Fin n) (b : Bool) : Bitstring n :=
  Vector.set x i b
def flipBit (x : Bitstring n) (i : Fin n) : Bitstring n :=
  Vector.set x i (¬(Vector.get x i))


lemma getBit_ofFn (f : Fin n → Bool) (i : Fin n) : getBit (bitstring_ofFn f) i = f i := by
  dsimp[bitstring_ofFn,getBit]
  apply Vector.get_ofFn f i

def invBitstring (x : Bitstring n) := bitstring_ofFn (fun i => not (getBit x i))

def flip_bit (x : Bitstring n) (i : Fin n) : Bitstring n :=
  bitstring_ofFn (fun k => if k = i then not (getBit x k) else getBit x k)

lemma bitstring_uneq (x y : Bitstring n) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y := by
  intro xy_eq
  rw[xy_eq] at h
  have contra : ∃ i, getBit y i ≠ getBit y i := by exact h
  rcases contra with ⟨i, hi⟩
  exact hi rfl

-- Two particular bitstrings (all-ones and all-zeros).
def all_ones_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => true)
def all_zeros_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => false)
lemma all_ones_ne_all_zeros (n : ℕ+) : all_ones_bitstring n ≠ all_zeros_bitstring n := by
  apply bitstring_uneq
  use 0
  dsimp[all_ones_bitstring]
  dsimp[all_zeros_bitstring]
  rw[getBit_ofFn,getBit_ofFn]
  simp

-- Basic properties of the all-ones and all-zeros bitstrings.
lemma all_ones_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_ones_bitstring n) i = true := by
  dsimp[all_ones_bitstring]
  apply getBit_ofFn

lemma all_zeros_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_zeros_bitstring n) i = false := by
  dsimp only[all_zeros_bitstring]
  apply getBit_ofFn

/-
lemma headIsFirstBit (xs : Bitstring (succ n)) : headBitstring xs = getBit xs 0 := by
  simp_all only [succ_eq_add_one]
  calc
    headBitstring xs = List.Vector.head xs := by exact rfl
                   _ = List.Vector.get xs 0 := by exact rfl
                   _ = getBit xs 0 := by exact rfl
-/

-- The (finite) set of bitstrings of length n, i.e., {0,1}^n.
def allBitstrings (n : ℕ) : Finset (Bitstring n) :=
  match n with
  | 0 => { emptyBitstring }
  | succ n =>
      (Finset.image (consBitstring false) (allBitstrings n)) ∪
      (Finset.image (consBitstring true) (allBitstrings n))

-- Make sure that Bitstring is a Fintype.
instance : Fintype (Bitstring n) where
  elems := allBitstrings n
  complete := by
    induction n
    case zero =>
      intro x

      dsimp only [allBitstrings]
      simp_all only [Finset.mem_singleton, mem_univ]
      dsimp only [Bitstring] at x
      dsimp only [emptyBitstring]
      exact Vector.eq_nil x

    case succ k ih =>
      intro x
      have x_cdr : Vector.tail x ∈ allBitstrings k := by apply ih
      dsimp only [allBitstrings]

      have head_false : Vector.head x = false → x ∈ image (consBitstring false) (allBitstrings k) ∪ image (consBitstring true) (allBitstrings k) := by
        intro hd_assmpt
        rw[Finset.mem_union]
        left
        refine mem_image.mpr ?h.a
        use Vector.tail x
        constructor
        exact x_cdr
        rw[(Vector.cons_head_tail x).symm]
        dsimp only [consBitstring]
        rw[hd_assmpt]
        simp

      have head_true : ¬ Vector.head x = false → x ∈ image (consBitstring false) (allBitstrings k) ∪ image (consBitstring true) (allBitstrings k) := by
        intro hd_assmpt
        have head_true' : Vector.head x = true := by exact eq_true_of_ne_false hd_assmpt
        rw[Finset.mem_union]
        right
        refine mem_image.mpr ?h.b
        use Vector.tail x
        constructor
        exact x_cdr
        rw[(Vector.cons_head_tail x).symm]
        dsimp only [consBitstring]
        rw[head_true']
        simp

      apply byCases head_false head_true

-- Every bitstring of length n belongs to the set allBitstrings n.
lemma allBitstrings_mem (x : Bitstring n) : x ∈ allBitstrings n := by
  apply Fintype.complete x

instance bitstringsInstMeasurable (n : ℕ) : MeasurableSpace (Bitstring n) :=  ⊤
--instance bitstringsInstDiscreteMeasurable (n : ℕ) : DiscreteMeasurableSpace (Bitstring n) := by
--  exact MeasurableSingletonClass.toDiscreteMeasurableSpace

instance (n : ℕ) : DiscreteMeasurableSpace (Bitstring n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma all_subsets_of_bitstring_are_measurable {n : ℕ} (s : Set (Bitstring n)) : MeasurableSet s := by
  rw [bitstringsInstMeasurable]
  exact MeasurableSpace.measurableSet_top


lemma get_bit_tail (x : Bitstring (n+1)) (i : Fin n) : getBit (tailBitstring x) i = getBit x (Fin.succ i) := by
  dsimp [getBit, tailBitstring]
  rw [Vector.get_tail]
  exact rfl

-- Hamming distance, hamming shell etc.
def hamming_dist (x y : Bitstring n) : Fin (n+1) :=
  let c := Finset.card (Finset.univ.filter (fun i => getBit x i ≠ getBit y i))
  have c_le_n : c ≤ n := by
    exact card_finset_fin_le (Finset.filter (fun i => getBit x i ≠ getBit y i) univ)
    --rw [Fintype.card_fin]
    --apply Finset.card_le_card
    --apply Finset.subset_univ
  have c_lt_n_succ : c < n+1 := by exact Nat.lt_add_one_iff.mpr c_le_n
  Fin.mk c c_lt_n_succ

lemma bitstring_ext_iff (x y : Bitstring n) : (∀ i, getBit x i = getBit y i) ↔ x = y := by
  dsimp[Bitstring,getBit]
  apply Iff.symm
  constructor
  exact fun a i => congrFun (congrArg Vector.get a) i
  exact fun a => Vector.ext a

@[ext]
theorem Bitstring.ext {n : ℕ} (a b : Bitstring n)
    (h : ∀ (i : Fin n), a.get i = b.get i) : a = b := by
  -- Since Bitstring is just a definition, we can use Vector.ext directly
  apply Vector.ext
  exact fun m => h m



lemma ne_invBitstring (n : ℕ+) (x : Bitstring n) : x ≠ invBitstring x := by
  apply bitstring_uneq
  use (0 : Fin n)
  dsimp[invBitstring]
  rw[getBit_ofFn]
  simp

instance {n : ℕ} : MetricSpace (Bitstring n) where

  dist x y := ((hamming_dist x y) : ℝ)
  edist x y := ENNReal.ofReal ((hamming_dist x y) : ℝ)
  edist_dist (x y : Bitstring n) : ENNReal.ofReal ((hamming_dist x y) : ℝ) = ENNReal.ofReal (((hamming_dist x y) : ℝ)) := by
    exact rfl

  dist_comm := by simp[hamming_dist,eq_comm]

  dist_triangle x y z := by
    let c1 := Finset.univ.filter (fun i => getBit x i ≠ getBit z i )
    let c2 := Finset.univ.filter (fun i => getBit x i ≠ getBit y i )
    let c3 := Finset.univ.filter (fun i => getBit y i ≠ getBit z i )
    have u : c1 ⊆ (c2 ∪ c3) := by
      refine Set.setOf_subset.mpr ?_
      intro i h
      change (i ∈ c2 ∪ c3)
      have x_neq_z : getBit x i ≠ getBit z i := by
        dsimp[c1] at h
        simp at h
        exact h

      by_cases y_eq_z : getBit y i = getBit z i

      have x_neq_y : getBit x i ≠ getBit y i := by
        rw[y_eq_z]
        exact x_neq_z
      have h_c2 : i ∈ c2 := by
        dsimp[c2]
        simp[x_neq_y]

      exact mem_union_left c3 h_c2
      refine mem_union_right c2 ?_
      dsimp[c3]
      simp
      exact y_eq_z

    have c_mono : Finset.card c1 ≤ Finset.card (c2 ∪ c3) := by
      apply Finset.card_le_card u
    have c_mono1 : Finset.card (c2 ∪ c3) ≤ Finset.card c2 + Finset.card c3 := by
      exact card_union_le c2 c3
    have c_mono2 : Finset.card c1 ≤ Finset.card c2 + Finset.card c3 := by
      exact Nat.le_trans c_mono c_mono1
    have c_mono3 : (Finset.card c1 : ℝ) ≤ ↑(Finset.card c2  + Finset.card c3 ) := by
      exact cast_le.mpr c_mono2
    have c_mono4 : (Finset.card c1 : ℝ) ≤ (Finset.card c2 : ℝ) + (Finset.card c3 : ℝ) := by
      rw [Nat.cast_add] at c_mono3
      exact c_mono3
    exact c_mono4

  dist_self (x : Bitstring n) : ((hamming_dist x x) : ℝ) = 0 := by
    let c1 := Finset.univ.filter (fun i => getBit x i ≠ getBit x i )
    have c1_empty : c1 = ∅ := by exact filter_eq_empty_iff.mpr fun ⦃x_1⦄ a a => a rfl
    calc
      (Finset.card c1 : ℝ) = (Finset.card ∅ : ℝ) := by rw[c1_empty]
      _ = (0 : ℝ) := by exact cast_eq_zero.mpr rfl
      _ = 0 := by exact rfl

  eq_of_dist_eq_zero {x y : Bitstring n} : ((hamming_dist x y) : ℝ) = 0 → x = y := by
    intro h
    let c1 := Finset.univ.filter (fun i => getBit x i ≠ getBit y i )
    unfold hamming_dist at h
    have c1_empty : c1 = ∅ := by
      dsimp[c1]
      simp at h
      exact h
    have h2: ∀ i, getBit x i = getBit y i := by
      intro i
      have i_not_in_c1 : i ∉ c1 := by
        rw[c1_empty]
        exact not_mem_empty i
      have i_in_not_c1 : i ∈ compl (Finset.univ.filter (fun i => getBit x i ≠ getBit y i )) := by
        exact mem_compl.mpr i_not_in_c1
      have compl_c1 : compl (Finset.univ.filter (fun i => getBit x i ≠ getBit y i )) = Finset.univ.filter (fun i => ¬ (getBit x i ≠ getBit y i) ) := by
        exact compl_filter fun i => getBit x i ≠ getBit y i
      have compl_c2 : compl (Finset.univ.filter (fun i => getBit x i ≠ getBit y i )) = Finset.univ.filter (fun i => (getBit x i = getBit y i) ) := by
        rw[compl_c1]
        refine filter_congr ?H
        intro i'
        exact fun a => not_ne_iff
      have i_in_not_c1_2 : i ∈ (Finset.univ.filter (fun i => (getBit x i = getBit y i) )) := by
        rw[compl_c2] at i_in_not_c1
        exact i_in_not_c1

      rw[Finset.mem_filter] at i_in_not_c1_2
      exact i_in_not_c1_2.2

    apply (bitstring_ext_iff x y).mp h2

lemma hamming_dist_pos_of_ne {n : ℕ} {x y : Bitstring n} (hxy : x ≠ y) : 1 ≤ (hamming_dist x y).val := by
  have unequal_bit : ∃ i, getBit x i ≠ getBit y i := by
    refine not_forall.mp ?_
    rw[bitstring_ext_iff x y]
    exact hxy

  let c := Finset.univ.filter (fun i => getBit x i ≠ getBit y i )
  have c_non_empty : ∃ i, i ∈ c  := by
    let ⟨i, hi⟩ := unequal_bit
    use i
    refine mem_filter.mpr ?h.a
    refine ⟨?h.a.left, hi⟩
    exact mem_univ i
  have card_c_gt_zero : 0 < Finset.card c := by
    exact Finset.card_pos.mpr c_non_empty

  calc
    1 ≤ Finset.card c  := by exact card_c_gt_zero
    _ = (hamming_dist x y) := by exact rfl


instance {n : ℕ} : DiscreteMeasurableSpace (Bitstring n) :=
  ⟨fun _ => by rw [bitstringsInstMeasurable]; exact MeasurableSpace.measurableSet_top⟩

-- The topology on `Bitstring n` is the discrete topology.

instance {n : ℕ} : DiscreteTopology (Bitstring n) := by
    exact discrete_of_t1_of_finite

-- Since `Bitstring n` is a metric space, it is a topological space.
-- The topology is the discrete topology.

instance {n : ℕ} : BorelSpace (Bitstring n) where
  measurable_eq := by
    rw [borel_eq_top_of_discrete, bitstringsInstMeasurable]

lemma trivial_mem {P : Fin n → Prop} {i : Fin n} (h : i ∈ Finset.univ.filter (fun j => P j) ) : P i := by
  rw [Finset.mem_filter] at h
  exact h.2


lemma my_trivial0 (a b : ℕ) (h : a ≤  b) : (a :ℝ) ≤ (b:ℝ) := by exact cast_le.mpr h

lemma my_trivial (a b c : ℕ) (h : a ≤ b + c) : (a : ℝ) ≤ (b : ℝ  ) + (c:ℝ  ) := by
  -- `gcongr` is a powerful tactic for proving inequalities. It applies monotonicity lemmas.
  calc
    (a : ℝ) ≤ ↑(b + c)  := by apply my_trivial0 a (b+c) h
    _ = (b : ℝ) + (c : ℝ) := by rw [Nat.cast_add]


def hamming_shell (r : Fin (n+1)) (x : Bitstring n) : Finset (Bitstring n) :=
  Finset.filter (fun y => hamming_dist x y = r) (allBitstrings n)

-- Definition of xor operation over bitstrings. This will be used to define the mutation operator
-- in the (1+1) EA.
def xorBitstring {n : ℕ} (x y : Bitstring n) : Bitstring n  :=
  bitstring_ofFn (fun k : Fin n => xor (getBit x k) (getBit y k))

def andBitstring {n : ℕ} (x y : Bitstring n) : Bitstring n  :=
  bitstring_ofFn (fun k : Fin n => and (getBit x k) (getBit y k))

def orBitstring {n : ℕ} (x y : Bitstring n) : Bitstring n  :=
  bitstring_ofFn (fun k : Fin n => or (getBit x k) (getBit y k))

def bitstringCompl (x : Bitstring n) : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => not (getBit x i))

lemma my_xor_self (b: Bool) : Bool.xor b b = false := by exact Bool.xor_self b
lemma my_xor_symm (x y : Bool) : Bool.xor x y = Bool.xor y x := by exact Bool.xor_comm x y
lemma my_xor_assoc (x y z : Bool) : Bool.xor (Bool.xor x y) z = Bool.xor x (Bool.xor y z) := by exact Bool.xor_assoc x y z

@[simp]
lemma xor_complement (x : Bitstring n) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n := by

  calc
    xorBitstring (bitstringCompl x) x
    _ = bitstring_ofFn (fun k : Fin n => xor (getBit (bitstringCompl x) k) (getBit x k)) := by exact rfl
    _ = bitstring_ofFn (fun k : Fin n => true) := by
      dsimp[bitstringCompl]
      apply bitstring_ofFn_congr ?h_eq
      intro i
      unfold getBit
      unfold bitstring_ofFn
      simp

    _ = all_ones_bitstring n := by exact rfl

-- xor with itself gives the all-zeros bitstring.
@[simp]
lemma xor_bitstring_self (x : Bitstring n) : xorBitstring x x = all_zeros_bitstring n := by
  calc
    xorBitstring x x
    _ = bitstring_ofFn (fun k : Fin n => Bool.xor (getBit x k) (getBit x k)) := by exact rfl
    _ = bitstring_ofFn (fun _ : Fin n => false) := by
      refine bitstring_ofFn_congr ?h_eq --funext k; simp [my_xor_self]
      exact fun i => my_xor_self (getBit x i)
    _ = all_zeros_bitstring n := by
      dsimp[all_zeros_bitstring]

-- Symmetry of xor over bitstrings.

lemma xor_bitstring_reduce (x y z : Bitstring n) (h: xorBitstring x z = xorBitstring y z) : x = y := by
  by_contra hxy
  have diff_pos : ∃ i, getBit x i ≠ getBit y i := by
    refine not_forall.mp ?_
    rw[bitstring_ext_iff x y]
    exact hxy
  rcases diff_pos with ⟨i, hi⟩
  have xor_diff : getBit (xorBitstring x z) i ≠ getBit (xorBitstring y z) i := by
    calc
      getBit (xorBitstring x z) i
      _ = getBit (bitstring_ofFn (fun k => Bool.xor (getBit x k) (getBit z k))) i := by exact rfl
      _ = xor (getBit x i) (getBit z i) := by exact getBit_ofFn (fun k => (getBit x k).xor (getBit z k)) i
      _ ≠ xor (getBit y i) (getBit z i) := by simp_all only [ne_eq, Bool.bne_right_inj, not_false_eq_true]
      _ = getBit (bitstring_ofFn (fun k => Bool.xor (getBit y k) (getBit z k))) i := by exact  Eq.symm (getBit_ofFn (fun k => (getBit y k).xor (getBit z k)) i)
      _ = getBit (xorBitstring y z) i := by exact rfl
  exact xor_diff (congrFun (congrArg getBit h) i)

lemma xor_bitstring_all_zeros (x : Bitstring n) : xorBitstring x (all_zeros_bitstring n) = x := by
  refine (bitstring_ext_iff (xorBitstring x (all_zeros_bitstring n)) x).mp ?_
  intro i
  dsimp[xorBitstring]
  rw[getBit_ofFn,all_zeros_bitstring]
  rw[getBit_ofFn]
  simp

lemma xor_bitstring_symm (x y : Bitstring n) : xorBitstring x y = xorBitstring y x :=  by
  calc
    xorBitstring x y

    _ = bitstring_ofFn (fun k : Fin n => Bool.xor (getBit x k) (getBit y k)) := by exact rfl

    _ = bitstring_ofFn (fun k : Fin n => Bool.xor (getBit y k) (getBit x k)) := by
      apply bitstring_ofFn_congr
      intro k'
      rw[my_xor_symm (getBit y k') (getBit x k')]

    _ = xorBitstring y x := by exact rfl

-- Associativity of xor over bitstrings.
@[simp]
lemma xor_bitstring_assoc (x y z : Bitstring n) : xorBitstring (xorBitstring x y) z = xorBitstring x (xorBitstring y z) := by
  calc
    xorBitstring (xorBitstring x y) z

    _ = bitstring_ofFn (fun l : Fin n => Bool.xor (getBit (bitstring_ofFn (fun k : Fin n => Bool.xor (getBit x k) (getBit y k))) l) (getBit z l))  := by exact rfl

    _ = bitstring_ofFn (fun l : Fin n => Bool.xor (Bool.xor (getBit x l) (getBit y l)) (getBit z l))  := by
      apply bitstring_ofFn_congr
      intro i
      rw[getBit_ofFn]

    _ = bitstring_ofFn (fun l : Fin n => Bool.xor (getBit x l) (Bool.xor (getBit y l) (getBit z l)) )  := by
      apply bitstring_ofFn_congr
      intro i
      exact my_xor_assoc (getBit x i) (getBit y i) (getBit z i)

    _ = bitstring_ofFn (fun l : Fin n => Bool.xor (getBit x l) (getBit (bitstring_ofFn (fun k : Fin n => Bool.xor (getBit y k) (getBit z k))) l) )  := by
      apply bitstring_ofFn_congr
      intro l
      rw[getBit_ofFn]

    _ = xorBitstring x (xorBitstring y z) := by exact rfl

@[simp]
lemma xor_bitstring_xyx (x y : Bitstring n) : xorBitstring (xorBitstring x y) x = y := by
  rw[xor_bitstring_assoc]
  rw[xor_bitstring_symm]
  rw[xor_bitstring_assoc]
  rw[xor_bitstring_self]
  rw[xor_bitstring_all_zeros]

@[simp]
lemma xor_bitstring_xxy (x y : Bitstring n) : xorBitstring x (xorBitstring x y) = y := by
  rw[xor_bitstring_symm]
  apply xor_bitstring_xyx

@[simp]
lemma xor_bitstring_yxx (x y : Bitstring n) : xorBitstring (xorBitstring y x) x  = y := by
  rw[xor_bitstring_symm y x]
  apply xor_bitstring_xyx

@[simp]
lemma getBit_flipBit_same (x : Bitstring n) (i : Fin n) :
    getBit (flipBit x i) i = ! getBit x i := by
  unfold getBit flipBit
  simp

@[simp]
lemma getBit_flipBit_ne (x : Bitstring n) (i j : Fin n) (h : i ≠ j) :
    getBit (flipBit x i) j = getBit x j := by
  unfold getBit flipBit
  exact get_set_of_ne h (decide ¬Vector.get x i = true)

@[simp]
lemma getBit_xorBitstring (x y : Bitstring n) (i : Fin n) :
    getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i) := by
    unfold xorBitstring
    rw[getBit_ofFn]

@[simp]
lemma getBit_all_ones (n : PNat) (i : Fin n) : getBit (all_ones_bitstring n) i = true := by
  unfold all_ones_bitstring
  rw[getBit_ofFn]

@[simp]
lemma getBit_all_zeros (n : PNat) (i : Fin n) : getBit (all_zeros_bitstring n) i = false := by
  unfold all_zeros_bitstring
  rw[getBit_ofFn]

lemma bitstring_tailFn (n : ℕ) (x : Bitstring n.succ) :
  bitstring_ofFn (fun i => getBit x i.succ) = (tailBitstring x) := by
  apply (bitstring_ext_iff (bitstring_ofFn (fun i => getBit x i.succ)) (tailBitstring x)).mp
  intro i
  simp [getBit, tailBitstring, bitstring_ofFn, Vector.get_tail]

lemma bitstring_ofFn_id : bitstring_ofFn (fun i : Fin n => getBit x i) = x := by
  dsimp only[bitstring_ofFn,getBit]
  induction n
  case zero =>
    rw[bitstring_zero_eq_emptyBitstring x]
    exact rfl
  case succ n _ =>
    calc
      bitstring_ofFn (fun i : Fin (n + 1) => Vector.get x i)
      _ = Vector.cons (Vector.get x 0) (bitstring_ofFn (fun i : Fin n => Vector.get x i.succ)) := by exact rfl
      _ = Vector.cons (getBit x 0) (bitstring_ofFn (fun i : Fin n => Vector.get x i.succ)) := by exact rfl
      _ = Vector.cons (getBit x 0) (bitstring_ofFn (fun i : Fin n => getBit x i.succ)) := by exact rfl
      _ = Vector.cons (getBit x 0) (tailBitstring x) := by
        rw[(bitstring_tailFn n x)]
      _ = Vector.cons (Vector.head x) (Vector.tail x) := by
        dsimp[tailBitstring]
        dsimp[getBit]
        simp
      _ = x := by
        exact cons_head_tail x


-- Taking the xor with the all-zeros bitstring leaves a bitstring unchanged.
@[simp]
lemma xor_all_zeros (x : Bitstring n) : xorBitstring (all_zeros_bitstring n) x = x := by
  calc
    xorBitstring (all_zeros_bitstring n) x
    _ = bitstring_ofFn (fun k : Fin n => Bool.xor (getBit (all_zeros_bitstring n) k) (getBit x k)) := by exact rfl
    _ = bitstring_ofFn (fun k : Fin n => Bool.xor false (getBit x k)) := by
      apply bitstring_ofFn_congr
      intro k'
      rw[all_zeros_bitstring_i]

    _ = bitstring_ofFn (fun k : Fin n => getBit x k) := by
      apply bitstring_ofFn_congr
      intro k'
      exact Bool.false_bne (getBit x k')

    _ = x := by
      apply bitstring_ofFn_id

@[simp]
lemma xor_all_zeros_right (x : Bitstring n) : xorBitstring x (all_zeros_bitstring n) = x := by
  rw[xor_bitstring_symm]
  apply xor_all_zeros


lemma fin_one_is_zero (i : Fin 1) : i=0 := by exact Fin.eq_zero i

lemma xor_i_th_bit (i : Fin n)  : ∀ (x y : Bitstring n), getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i) := by
  intro x y
  calc
    getBit (xorBitstring x y) i
    _ = getBit (bitstring_ofFn (fun k : Fin n => xor (getBit x k) (getBit y k))) i := by exact rfl
    _ = xor (getBit x i) (getBit y i) := by apply getBit_ofFn

-- Given a random bitstring x, return the bernoulli random variable corresponding to the value of the ith bit.

def bitvec_to_bernoulli (x : Ω → Bitstring n) (i : Fin n) : Ω → Bool
  := fun (ω : Ω) => getBit (x ω) i


-- The probability mass function corresponding to the Bernoulli random variable
-- of a mutating a given bit assuming we have n bits.
def mutation_pmf (n : ℕ+) :=
  have n_pos : n ≥ 1 := by simp
  bernoulli (1/(n : ℝ≥0∞)) (inv_n_leq_one n_pos)

def simple_test (p q r : Prop) := p ∧ q ∧ r

lemma apply_simple_test (u v w : Prop) (res : simple_test u v w) : v :=
  And.left (And.right res)

def rand_bits_are_measurable
  (μ : MeasureTheory.Measure Ω)
  (n : ℕ)
  (rand_bits : ℕ → Ω → Bitstring n) : Prop
  := (∀ t, ∀ (i : Fin n),(AEStronglyMeasurable (bitvec_to_bernoulli (rand_bits t) i) μ))

def rand_bits_are_unif
  (μ : MeasureTheory.Measure Ω)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  :=
  (∀ t, ∀ (i : Fin n),
      (bernoulli_has_pmf Ω m0 μ
        (bitvec_to_bernoulli (rand_bits t) i)
        (bernoulli (1/(2 : ℝ≥0∞)) ENNReal.half_le_self : PMF Bool)))

def rand_bits_are_bernoulli
  (μ : MeasureTheory.Measure Ω)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  := (∀ t, ∀ (i : Fin n),
      (bernoulli_has_pmf Ω m0 μ
        (bitvec_to_bernoulli (rand_bits t) i)
        (mutation_pmf n : PMF Bool)))

def rand_bits_are_independent
  (μ : MeasureTheory.Measure Ω)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  := (∀ t, ∀ x : Bitstring n,
       μ {ω | rand_bits t ω = x }  =
       ∏ i, μ {ω | bitvec_to_bernoulli (rand_bits t) i ω = getBit x i} )

-- A sequence of random booleans with a given mutation probability
def mut_prob_generic
  (μ : MeasureTheory.Measure Ω)
  (𝒢 : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  (p : ℝ≥0∞)
  :=
    (Adapted 𝒢 rand_bits) ∧
    (∀ t, ∀ x : Bitstring n, (fun _ => ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal) =ᵐ[μ] μ[{ω | rand_bits (t + 1) ω = x}.indicator 1 | 𝒢 t])

-- An infinite sequence of random floats for each time step t.
def rand_unif2
  (μ : MeasureTheory.Measure Ω)
  (𝒢 : MeasureTheory.Filtration ℕ m0)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=

  -- Measurability: The random sequence at time `t` is `𝒢 t`-measurable.
  (∀ t, StronglyMeasurable[𝒢 t] (rand t)) ∧

  -- Independence and Uniformity: For any finite set of indices `I`, the random variables
  -- `(rand (t+1) ω) i` for `i ∈ I` are jointly independent of `𝒢 t` and i.i.d. uniform on `[0,1]`.
  -- The probability of the joint event is the product of individual probabilities.
  (∀ t, ∀ (I : Finset ℕ), ∀ (p_map : ℕ → Set.Icc (0:ℝ) 1), ∀ (b : ℕ → Bool), (fun _ => ∏ i ∈ I, if b i then (p_map i : ℝ) else 1 - (p_map i : ℝ)) =ᵐ[μ] μ[ (⋂ i ∈ I, if b i then {ω | (rand (t+1) ω) i ≤ p_map i} else {ω | p_map i < (rand (t+1) ω) i}).indicator 1 | 𝒢 t ]) ∧

  (ProbabilityTheory.iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)

def vol : Measure (Set.Icc (0:ℝ) 1) := (volume : Measure ℝ).comap Subtype.val

lemma rand_h_box
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ 𝒢 rand)
  (I : Finset ℕ)
  (t : ℕ)
  (p_map : ℕ → Set.Icc (0:ℝ) 1) -- The threshold for each index
  (b : ℕ → Bool)                -- The direction (true: ≤ p, false: > p)
  :
  -- LHS: The product of probabilities (p or 1-p)
  (fun _ => ∏ i ∈ I, if b i then (p_map i : ℝ) else 1 - (p_map i : ℝ))
  =ᵐ[μ]
  -- RHS: The conditional probability of the intersection of boxes
  μ[ (⋂ i ∈ I, if b i then {ω | (rand (t+1) ω) i ≤ p_map i} else {ω | p_map i < (rand (t+1) ω) i}).indicator (1 : Ω→ℝ) | 𝒢 t ] := by

  -- The Proof is now trivial:
  -- 1. Unpack the definition of rand_unif2
  obtain ⟨_, h_cond_box, _⟩ := rand_h

  -- 2. Apply condition 2 directly
  exact h_cond_box t I p_map b



def rand_bits_of_rand
  (n : ℕ+)
  (p : ℝ≥0∞)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (t : ℕ)
  (ω : Ω)
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if (rand t ω) i ≤ p.toReal then true else false)

@[measurability]
def rand_bits_of_rand2
  (n : ℕ+)
  (p : ℝ≥0∞)
  (rand : (ℕ → Set.Icc (0:ℝ) 1))
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if rand i ≤ p.toReal then true else false)

lemma rand_bits_of_rand2_neq (n : ℕ+) (p q : ℝ≥0∞) (neq : p ≠ q) (p_le_one : p ≤ 1) (q_le_one : q ≤ 1) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
  rand_bits_of_rand2 n p rand ≠ rand_bits_of_rand2 n q rand := by

  have special_case (p q : ℝ≥0∞) (p_lt : p < q) (q_le_one : q ≤ 1): ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
    rand_bits_of_rand2 n p rand ≠ rand_bits_of_rand2 n q rand := by
    let p_real := p.toReal
    let q_real := q.toReal
    have p_real_nonneg : 0 ≤ p_real := by exact toReal_nonneg
    have q_real_nonneg : 0 ≤ q_real := by exact toReal_nonneg

    have q_not_top : q ≠ ⊤ := by
      refine lt_top_iff_ne_top.mp ?_
      calc
        q ≤ 1 := by exact q_le_one
        _ < ⊤ := by exact one_lt_top

    have p_lt_q : p_real < q_real := by
      calc
        p_real = p.toReal := by exact rfl
        _ < q.toReal := by exact toReal_strict_mono q_not_top p_lt
        _ = q_real := by exact rfl

    let r : ℝ := (p_real + q_real) / 2

    have r_lb : p_real < r := by
      dsimp[r]
      calc
        p_real
        _ = p_real/2 + p_real/2 := by linarith
        _ < p_real/2 + q_real/2 := by linarith[p_lt_q]
        _ = (p_real + q_real)/2 := by linarith
        _ = r := by exact rfl

    have r_ub : r ≤ q_real := by
      dsimp[r]
      apply le_of_lt
      calc
        r
        _ = (p_real + q_real)/2 := by exact rfl
        _ = p_real/2 + q_real/2 := by linarith[p_lt_q]
        _ < q_real/2 + q_real/2 := by linarith[p_lt]
        _ = q_real := by linarith
        _ = q.toReal := by exact rfl

    have r_in_unit : 0 ≤ r ∧ r ≤ 1:= by
      constructor
      dsimp[r]
      linarith[p_real_nonneg,q_real_nonneg]
      dsimp[r]
      calc
        (p_real + q_real) / 2
        _ ≤ q_real := by linarith
        _ ≤ 1 := by
          refine toReal_le_of_le_ofReal ?hb ?h
          exact zero_le_one' ℝ
          simp
          apply q_le_one

    use (fun _ => ⟨r, r_in_unit⟩)
    apply bitstring_uneq
    use (1 : Fin n)
    dsimp[rand_bits_of_rand2]
    rw[getBit_ofFn]
    rw[getBit_ofFn]
    rw[if_pos r_ub]
    refine ne_true_of_eq_false ?h.a
    rw[if_neg]
    exact not_le_of_gt r_lb

  by_cases hc : p < q
  exact special_case p q hc q_le_one

  simp at hc
  have hc' : q < p := by exact lt_of_le_of_ne hc (id (Ne.symm neq))

  apply Exists.imp; intro rand; exact Ne.symm
  exact special_case q p hc' p_le_one


def rand_of_bitstring (n : ℕ) (x : Bitstring n) : (ℕ → Set.Icc (0:ℝ) 1) :=
  fun i =>
    if h : i < n then
      let idx := Fin.mk i h
      if getBit x idx then 0 else 1
    else
      0

lemma rand_inverse_general (n:PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) :
  x = rand_bits_of_rand2 n p (rand_of_bitstring n x)
  := by
  have one_ineq : ¬ ((1 :ℝ) ≤ p.toReal) := by
    refine not_le_of_gt ?h
    refine toReal_lt_of_lt_ofReal ?h.h
    simp[p_lt_one]
  ext i
  simp [rand_bits_of_rand2, rand_of_bitstring, getBit_ofFn, i.is_lt]

  norm_num
  by_cases h : getBit x i

  dsimp[bitstring_ofFn]
  simp[get_ofFn]
  rw[h]
  simp[h]
  exact h

  simp at h
  dsimp[bitstring_ofFn]
  simp[h]
  simp[one_ineq]
  exact h

-- For any bitstring, there is a random input vector that produces that bitstring.
lemma rand_inverse (n:PNat) (x : Bitstring n) :
  x = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x)
  := by apply rand_inverse_general n (1/2) (by norm_num) x

lemma rand_inverse' (n : PNat) (x : Bitstring n) :
  rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x) = x := by
  apply Eq.symm
  exact rand_inverse n x

lemma rand_inverse_general' (n : PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) :
  rand_bits_of_rand2 n p (rand_of_bitstring n x) = x := by
  apply Eq.symm
  exact rand_inverse_general n p p_lt_one x



/- Generalisation to per-bit probabilities. -/
@[measurability]
def rand_bits_of_rand2_vec
  (n : ℕ+)
  (ps : Fin n → ENNReal)
  (rand : (ℕ → Set.Icc (0:ℝ) 1))
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if rand i ≤ (ps i).toReal then true else false)

lemma getBit_of_bitstring_ofFn (f : Fin n → Bool) (i : Fin n) : getBit (bitstring_ofFn f) i = f i := by
  dsimp[bitstring_ofFn,getBit]
  exact get_ofFn f i

-- Recovers the scalar sampler when ps is constant.
lemma rand_bits_of_rand2_vec_const (n : ℕ+) (p : ENNReal) (rand) :
    rand_bits_of_rand2_vec n (fun _ => p) rand = rand_bits_of_rand2 n p rand := rfl

-- Helper lemma to prove measurability of functions into Pi-types.
-- This is equivalent to `measurable_pi_fintype` in newer mathlib versions.
lemma measurable_pi_iff_forall_measurable {α ι : Type*} {m : MeasurableSpace α}
    {β : ι → Type*} [Fintype ι] [∀ i, MeasurableSpace (β i)] (f : α → ∀ i, β i) :
    @Measurable _ _ m _ f ↔ ∀ i, @Measurable _ _ m _ (fun a ↦ f a i) := by
  apply measurable_pi_iff

@[measurability]
lemma rand_bits_of_rand2_vec_stronglyMeasurable (n : ℕ+) (ps : Fin n → ENNReal) :
    StronglyMeasurable (rand_bits_of_rand2_vec n ps) := by
  unfold rand_bits_of_rand2_vec
  apply Continuous.comp_stronglyMeasurable (g := bitstring_ofFn) continuous_of_discreteTopology
  apply Measurable.stronglyMeasurable
  apply (measurable_pi_iff_forall_measurable _).mpr
  intro i
  apply Measurable.ite
  · apply measurableSet_le
    · apply Measurable.subtype_val
      apply Measurable.eval
      exact fun ⦃t⦄ a => a
    · exact measurable_const
  · exact measurable_const
  · exact measurable_const

@[measurability]
lemma measurable_rand_bits_of_rand2_vec (n : ℕ+) (ps : Fin n → ENNReal) :
    Measurable (rand_bits_of_rand2_vec n ps) :=
  stronglyMeasurable_iff_measurable.mp (rand_bits_of_rand2_vec_stronglyMeasurable n ps)

/-- Joint measurability of `rand_bits_of_rand2_vec` when both the bias vector and the random
    stream depend measurably on the input.  Use this instead of `measurable_rand_bits_of_rand2_vec`
    when the bias vector comes from a state component (state-dependent sampling). -/
@[measurability]
lemma measurable_rand_bits_of_rand2_vec_joint {α : Type*} [MeasurableSpace α] (n : ℕ+)
    {f : α → Fin n → ENNReal} {g : α → ℕ → Set.Icc (0:ℝ) 1}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => rand_bits_of_rand2_vec n (f a) (g a)) := by
  unfold rand_bits_of_rand2_vec
  apply (Continuous.comp_stronglyMeasurable continuous_of_discreteTopology _).measurable
  apply Measurable.stronglyMeasurable
  apply (measurable_pi_iff_forall_measurable _).mpr
  intro i
  apply Measurable.ite
  · apply measurableSet_le
    · exact ((measurable_pi_apply (i : ℕ)).comp hg).subtype_val
    · exact ENNReal.measurable_toReal.comp ((measurable_pi_apply i).comp hf)
  · exact measurable_const
  · exact measurable_const

/-- The clamped-then-`ENNReal.ofReal` pattern used in bias-update steps is measurable.
    Covers: `if f a > hi then ENNReal.ofReal hi else if f a < lo then ENNReal.ofReal lo
             else ENNReal.ofReal (f a)` for any measurable `f : α → ℝ` and constants `lo hi`. -/
lemma measurable_ENNReal_ofReal_clamp {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (lo hi : ℝ) :
    Measurable (fun a => if f a > hi then ENNReal.ofReal hi
                          else if f a < lo then ENNReal.ofReal lo
                          else ENNReal.ofReal (f a)) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const hf
  · exact measurable_const
  · apply Measurable.ite
    · exact measurableSet_lt hf measurable_const
    · exact measurable_const
    · exact ENNReal.measurable_ofReal.comp hf

-- ── Generic step-measurability building blocks ──────────────────────────────────────────────
-- Design-neutral: each is parameterised over ARBITRARY measurable functions, so they impose no
-- algorithm shape. Compose them (plus the input projections m_nth / measurable_fst/snd) to prove
-- `Measurable (algorithmNEXT_step n)` for any step without hand-rolling the plumbing.

-- Projecting a component out of an `if` that returns a PAIR. After `unfold; dsimp`, a
-- `let (a, b) := if c then (…,…) else (…,…)` selection leaves `a`/`b` as `.1`/`.2` of a stuck
-- `Decidable.rec`, which `Measurable.ite` cannot match; these give the two projections directly.
lemma measurable_ite_fst {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {c : α → Prop} [DecidablePred c] {f g : α → β × γ}
    (hc : MeasurableSet {a | c a}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (if c a then f a else g a).1) :=
  (Measurable.ite hc hf hg).fst

lemma measurable_ite_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {c : α → Prop} [DecidablePred c] {f g : α → β × γ}
    (hc : MeasurableSet {a | c a}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => (if c a then f a else g a).2) :=
  (Measurable.ite hc hf hg).snd

-- A min/max clamp fed into `ENNReal.ofReal` (the common bias-clamp form; complements the
-- if/else-form `measurable_ENNReal_ofReal_clamp` above). Parameterised over the pre-clamp `f`.
lemma measurable_ofReal_clamp {α : Type*} [MeasurableSpace α] (lo hi : ℝ) {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun a => ENNReal.ofReal (min hi (max lo (f a)))) :=
  ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.max hf))

-- Reading a single bit of a Bitstring (finite/discrete domain ⇒ any such map is measurable).
@[measurability]
lemma measurable_getBit {n : PNat} (i : Fin n) :
    Measurable (fun x : Bitstring n => getBit x i) :=
  measurable_discrete (fun x : Bitstring n => getBit x i)
-- ────────────────────────────────────────────────────────────────────────────────────────────

lemma rand_inverse_vec (n : ℕ+) (ps : Fin n → ENNReal)
    (hps : ∀ i, ps i < 1) (x : Bitstring n) :
    rand_bits_of_rand2_vec n ps (rand_of_bitstring n x) = x := by
  ext i
  show getBit (rand_bits_of_rand2_vec n ps (rand_of_bitstring n x)) i = getBit x i
  unfold rand_bits_of_rand2_vec
  rw [getBit_ofFn]
  -- rand_of_bitstring n x i = if (i < n) then (if getBit x ⟨i,_⟩ then 0 else 1) else 0
  -- the dif_pos branch fires since (i : Fin n).is_lt
  simp only [rand_of_bitstring, i.is_lt, dif_pos, Fin.eta]
  by_cases h : getBit x i
  · -- seed = 0, and 0 ≤ (ps i).toReal always holds
    have one_ineq : ((0 : Set.Icc (0:ℝ) 1) : ℝ) ≤ (ps i).toReal := by
      simp [ENNReal.toReal_nonneg]
    simp [h, one_ineq]
  · -- seed = 1, and ¬ (1 ≤ (ps i).toReal) since ps i < 1
    have one_ineq : ¬ (((1 : Set.Icc (0:ℝ) 1) : ℝ) ≤ (ps i).toReal) := by
      refine not_le_of_gt ?_
      refine toReal_lt_of_lt_ofReal ?_
      simp [hps i]
    simp at h
    simp [h, one_ineq]
    exact lt_of_not_ge one_ineq


@[measurability]
lemma rand_bits_of_rand2_stronglyMeasurable (n : ℕ+) (p : ENNReal) :
  StronglyMeasurable (rand_bits_of_rand2 n p) := by
  unfold rand_bits_of_rand2
  apply Continuous.comp_stronglyMeasurable (g := bitstring_ofFn) continuous_of_discreteTopology
  apply Measurable.stronglyMeasurable
  apply (measurable_pi_iff_forall_measurable _).mpr
  intro i
  apply Measurable.ite
  · apply measurableSet_le
    · apply Measurable.subtype_val
      apply Measurable.eval
      exact fun ⦃t⦄ a => a
    · exact measurable_const
  · exact measurable_const
  · exact measurable_const

@[measurability]
lemma measurable_rand_bits_of_rand2 (n : ℕ+) (p : ENNReal) :
  Measurable (rand_bits_of_rand2 n p) := by
  exact stronglyMeasurable_iff_measurable.mp (rand_bits_of_rand2_stronglyMeasurable n p)

lemma rand_bits_of_rand_is_mut_prob_generic
  (μ : MeasureTheory.Measure Ω)
  (𝒢 : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (p : ℝ≥0∞) (p_le_one : p ≤ 1)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ 𝒢 rand) :
  let rand_bits := rand_bits_of_rand n p rand
  mut_prob_generic μ 𝒢 n rand_bits p := by
  intro rand_bits;
  constructor
  · -- prove `Adapted 𝒢 rand_bits`
    intro t
    dsimp [rand_bits, rand_bits_of_rand]
    -- We show strong measurability by composing a continuous function with a strongly measurable one.
    exact Continuous.comp_stronglyMeasurable (g := bitstring_ofFn) continuous_of_discreteTopology
      (by
        -- The inner function is strongly measurable because it's a measurable function into a
        -- second-countable space (finite types are second-countable).
        apply Measurable.stronglyMeasurable
        apply (measurable_pi_iff_forall_measurable (m := (𝒢 t)) _).mpr
        intro i
        -- Each component is an `if-then-else` of measurable components.
        -- We use the ' versions of the theorems to be explicit about the sigma-algebra `𝒢 t`.
        refine @Measurable.ite _ _ _ _ (𝒢 t) _ _ _
          ?ab
          (measurable_const)
          (measurable_const)
        have sm_rand: StronglyMeasurable[(𝒢 t)] (rand t) := by apply h_rand.1 t
        have m_rand: Measurable[(𝒢 t)] (rand t) := by
          exact stronglyMeasurable_iff_measurable.mp sm_rand
        --have m_rand0: Measurable (rand t) := by
        --  exact fun ⦃t_1⦄ a => hm t (rand t ⁻¹' t_1) (m_rand a)
        have h_meas_rand_t_i : Measurable[𝒢 t] (fun a ↦ rand t a i) := by
          exact @Measurable.eval _ _ _ (𝒢 t) _ _ _ m_rand

        apply @measurableSet_le _ _ _ _ _ (𝒢 t) _ _ _ _ _ ?ab.hf (measurable_const)
        exact Measurable.subtype_val h_meas_rand_t_i)

  · -- prove `∀ t, ∀ x, (fun _ => ...) =ᵐ[μ] μ[...]`
    intro t x
    let e := {ω | rand_bits (t + 1) ω = x}
    have p_real_le_one : p.toReal ≤ 1 := by
      refine toReal_le_of_le_ofReal ?hb ?h
      exact zero_le_one' ℝ
      calc
        p ≤ 1 := by exact p_le_one
        _ = ENNReal.ofReal 1 := by exact Eq.symm ofReal_one

    let p_val : Set.Icc (0:ℝ) 1 := ⟨p.toReal, ⟨toReal_nonneg, p_real_le_one⟩⟩
    let I : Finset ℕ := (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩
    let p_map (_:ℕ) := p_val
    -- The function `b` must be of type `ℕ → Bool`. We define it to correctly
    -- use `getBit` which expects an index of type `Fin n`. For i ∈ I, we know i < n.
    let b (i : ℕ) : Bool := if h : i < n then getBit x ⟨i, h⟩ else false

    have h_set_eq : e = ⋂ i : Fin n, if getBit x i then {ω | (rand (t + 1) ω) i ≤ p_val} else {ω | p_val < (rand (t + 1) ω) i} := by
      ext ω
      simp_rw [Set.mem_iInter, e, rand_bits, rand_bits_of_rand, ← bitstring_ext_iff, getBit_ofFn]
      -- The goal is now an equivalence of two `forall` statements.
      -- We can prove it by showing the inner propositions are equivalent for each `i`.
      apply forall_congr'
      intro i
      -- We prove the equivalence by cases on the value of `getBit x i`.
      by_cases h_bit : (getBit x i)
      · -- Case 1: `getBit x i = true`
        simp [h_bit, p_val, decide_eq_true_iff]
        exact ge_iff_le
      · -- Case 2: `getBit x i = false`
        simp [h_bit, p_val, decide_eq_false_iff_not, not_le]
        exact gt_iff_lt
    dsimp[e] at h_set_eq
    rw [h_set_eq]

    have h_indep := h_rand.2.1 t I p_map b

    have h_inter_eq : (⋂ i ∈ I, if b i then {ω | rand (t + 1) ω i ≤ p_val} else {ω | p_val < rand (t + 1) ω i}) = e := by
      ext ω; simp_rw [Set.mem_iInter, e, h_set_eq, Set.mem_iInter]
      simp only [Finset.forall_mem_map]
      rename_i inst_4 μ_1 μ_2
      simp_all only [Function.Embedding.coeFn_mk, Fin.is_lt, ↓reduceDite,mem_univ, true_implies,b]

    rw [h_inter_eq] at h_indep
    convert h_indep using 1
    funext _
    rename_i inst inst_1 inst_2 inst_3 inst_4 μ_1 μ_2 x_1
    simp_all only [succ_eq_add_one, prod_map, Function.Embedding.coeFn_mk, Fin.is_lt, ↓reduceDite, Fin.eta, mem_map,
      mem_univ, true_and, Set.iInter_exists, Set.iInter_iInter_eq', rand_bits, p_val, I, b, e]
    rename_i inst inst_1 inst_2 inst_3 inst_4 μ_1 μ_2
    simp_all only [succ_eq_add_one, prod_map, Function.Embedding.coeFn_mk, Fin.is_lt, ↓reduceDite, Fin.eta, mem_map,
      mem_univ, true_and, Set.iInter_exists, Set.iInter_iInter_eq', rand_bits, p_val, I, b, e]


noncomputable def rand_bits_of_rand_vec_state
  (n : ℕ+) (ps : Ω → (Fin n → ℝ≥0∞)) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (t : ℕ) (ω : Ω) : Bitstring n :=
  bitstring_ofFn (fun i => if (rand t ω) i ≤ (ps ω i).toReal then true else false)

-- The following proof has largely been constructed by Opus 4.8. One of the challenges here is that
-- we are computing the probability of hitting a bitstrings which is itself a random variable. Furthermore,
-- the mutation-probabilities are also random variables.

/-
  BRIDGE from rand_bits_vec_state_dependent_prob to the drift — note the gap:
  the proved lemma gives P(hit ONE designated target(best ω)).  The drift needs
  P(next query IMPROVES the potential), an event = ⋃ over ALL improving strings.

  improving_set      : {x | potential decreases} ⊇ {one specific improving string}  -- the "flip one wrong bit toward z" string
  improving_subset   : {one improving string} ⊆ improving_set                       -- so P(improving_set) ≥ P(that single string)
  single_improve_prob: P(hit the one-bit-improved string) ≥ ε1                       -- = rand_bits_vec_state_dependent_prob (target := improve) + product_lower_bound
  improve_prob       : P(improving_set) ≥ ε1 on not-yet-optimal                      -- via condexp monotonicity over the subset (cf. my_condexp_ineq / my_ind_subset_ineq)
  product_lower_bound: ∏_i (frozen product for the one-bit target) ≥ ε1              -- one improving bit flips w.p. 1/(n+1), other n-1 stay w.p. (1-1/(n+1)); ≥ (1/4)(1/(n+1))
-/

lemma rand_bits_vec_state_dependent_prob
  (n : ℕ+) (t : ℕ)
  (best : Ω → Bitstring n) (hbest : StronglyMeasurable[G t] best)
  (fm : IsFiniteMeasure μ)
  (ps_of : Bitstring n → (Fin n → ℝ≥0∞))
  (hps_le : ∀ b i, ps_of b i ≤ 1)
  (target : Bitstring n → Bitstring n)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (rand_h : rand_unif2 μ G rand) :
  (fun ω => ∏ i, if getBit (target (best ω)) i then (ps_of (best ω) i).toReal else 1 - (ps_of (best ω) i).toReal)
    =ᵐ[μ] condexp (G t) μ ({ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}.indicator 1) :=
  by

  have hbox : ∀ b : Bitstring n,
      {ω | best ω = b} ∩ {ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}
      = {ω | best ω = b} ∩
        (⋂ i : Fin n, if getBit (target b) i
                      then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
                      else {ω | (ps_of b i).toReal < (rand (t+1) ω) i}) := by
    intro b
    ext ω
    constructor
    · rintro ⟨hb, hpat⟩
      refine ⟨hb, ?_⟩
      -- on this cell best ω = b, so rewrite ps_of (best ω) → ps_of b, target (best ω) → target b
      rw [Set.mem_setOf_eq] at hb
      refine Set.mem_iInter.mpr ?h.mp.intro.a
      intro i
      split_ifs with h2
      · rw[← hb]
        simp
        simp at hpat
        dsimp[rand_bits_of_rand_vec_state] at hpat
        rw[← bitstring_ext_iff] at hpat
        have hpat_i : getBit (bitstring_ofFn fun i => if ↑(rand (t + 1) ω ↑i) ≤ (ps_of (best ω) i).toReal then true else false) i = getBit (target (best ω)) i := by
          apply hpat i
        rw[hb] at hpat_i
        rw[h2] at hpat_i
        rw[getBit_ofFn] at hpat_i
        simp at hpat_i
        rw[hb]
        exact hpat_i
      -- now hpat : rand_bits_of_rand_vec_state n (fun _ => ps_of b) ... = target b
      -- unfold and push through bitstring_ext_iff + getBit_ofFn, coordinate-wise
      · rw[← hb]
        simp
        simp at hpat
        rw[← bitstring_ext_iff] at hpat
        have hpat_i : getBit (bitstring_ofFn fun i => if ↑(rand (t + 1) ω ↑i) ≤ (ps_of (best ω) i).toReal then true else false) i = getBit (target (best ω)) i := by
          apply hpat i
        rw[hb] at hpat_i
        simp at h2
        rw[h2] at hpat_i
        rw[getBit_ofFn] at hpat_i
        simp at hpat_i
        rw[hb]
        exact hpat_i
    · intro hbox
      obtain ⟨hb, hbox_i⟩ := hbox
      rw [Set.mem_setOf_eq] at hb
      refine ⟨hb, ?_⟩
      simp only [Set.mem_setOf_eq]
      rw[hb]
      apply (bitstring_ext_iff _ _).mp
      intro i

      rw [Set.mem_iInter] at hbox_i
      have hi := hbox_i i
      dsimp [rand_bits_of_rand_vec_state]
      rw [getBit_ofFn, hb]
      by_cases h : getBit (target b) i = true
      · rw [if_pos h] at hi
        simp only [Set.mem_setOf_eq] at hi
        rw [h, if_pos hi]
      · simp only [Bool.not_eq_true] at h
        rw [if_neg (by simp [h])] at hi
        simp only [Set.mem_setOf_eq] at hi
        rw [h, if_neg (not_le_of_gt hi)]

  have hAsum :
      {ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}.indicator (1 : Ω → ℝ)
      = ∑ b : Bitstring n, ({ω | best ω = b} ∩
          (⋂ i : Fin n, if getBit (target b) i
                        then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
                        else {ω | (ps_of b i).toReal < (rand (t+1) ω) i})).indicator (1 : Ω → ℝ) := by
    ext ω
    -- evaluate the finite sum of indicators at ω: only the cell b = best ω can contribute
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single (best ω)]
    · -- main term: the (best ω)-cell summand equals the LHS indicator at ω
      -- use hbox (best ω) to rewrite the cell∩box back to cell∩A
      have hcell : ω ∈ {ω' | best ω' = best ω} := rfl
      by_cases hA : rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)
      · -- ω ∈ A, so LHS indicator = 1; show cell∩box indicator = 1 too
        have hA' : ω ∈ {ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)} := hA
        rw [Set.indicator_of_mem hA']
        -- ω ∈ cell ∩ box  ⟺  ω ∈ cell ∩ A  (by hbox), and ω ∈ cell ∩ A since ω∈cell and ω∈A
        have : ω ∈ {ω' | best ω' = best ω} ∩
                 (⋂ i : Fin n, if getBit (target (best ω)) i
                   then {ω' | (rand (t+1) ω') i ≤ (ps_of (best ω) i).toReal}
                   else {ω' | (ps_of (best ω) i).toReal < (rand (t+1) ω') i}) := by
          rw [← hbox (best ω)]
          exact ⟨hcell, hA⟩
        rw [Set.indicator_of_mem this]
      · -- ω ∉ A, LHS indicator = 0; show cell∩box indicator = 0
        have hA' : ω ∉ {ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)} := hA
        rw [Set.indicator_of_not_mem hA']
        have : ω ∉ {ω' | best ω' = best ω} ∩
                 (⋂ i : Fin n, if getBit (target (best ω)) i
                   then {ω' | (rand (t+1) ω') i ≤ (ps_of (best ω) i).toReal}
                   else {ω' | (ps_of (best ω) i).toReal < (rand (t+1) ω') i}) := by
          rw [← hbox (best ω)]
          rintro ⟨_, hAmem⟩
          exact hA hAmem

        rw [Set.indicator_of_not_mem this]
        --exact False.elim (hA hA')
    · -- off-diagonal: b ≠ best ω ⇒ ω ∉ cell_b ⇒ indicator = 0
      intro b _ hne
      apply Set.indicator_of_not_mem
      rintro ⟨hcell, _⟩
      rw [Set.mem_setOf_eq] at hcell
      exact hne hcell.symm
    · -- best ω ∈ univ, trivially
      intro h
      exact absurd (Finset.mem_univ (best ω)) h

  rw [hAsum]
  -- push condexp through the finite sum as an a.e. equality
  have sm_rand : StronglyMeasurable[G (t+1)] (rand (t+1)) := rand_h.1 (t+1)
  have m_rand : Measurable[G (t+1)] (rand (t+1)) :=
      stronglyMeasurable_iff_measurable.mp sm_rand
  have m_rand_m0 : Measurable (rand (t+1)) :=
      m_rand.mono (G.le (t+1)) le_rfl
  have h_eval (i : Fin n): Measurable (fun a => rand (t+1) a i) :=
      Measurable.eval m_rand_m0
  have hpush :
      condexp (G t) μ (∑ b : Bitstring n, (({ω | best ω = b} ∩
          (⋂ i : Fin n, if getBit (target b) i
            then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
            else {ω | (ps_of b i).toReal < (rand (t+1) ω) i})).indicator (1 : Ω → ℝ)))
      =ᵐ[μ] ∑ b : Bitstring n, condexp (G t) μ ((({ω | best ω = b} ∩
          (⋂ i : Fin n, if getBit (target b) i
            then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
            else {ω | (ps_of b i).toReal < (rand (t+1) ω) i})).indicator (1 : Ω → ℝ))) := by
    refine condexp_finset_sum ?hf
    intro i _
    apply Integrable.indicator
    apply integrable_const
    refine MeasurableSet.inter ?hf.hs.h₁ ?hf.hs.h₂
    refine measurableSet_eq_fun_of_countable ?hf.hs.h₁.hf ?hf.hs.h₁.hg

    exact (hbest.measurable).mono (G.le t) le_rfl
    apply measurable_const
    apply MeasurableSet.iInter
    intro i
    split_ifs
    · apply measurableSet_le
      measurability
      apply measurable_const

    · apply measurableSet_lt
      apply measurable_const

      exact Measurable.subtype_val (h_eval i)

  -- per-summand: condexp of the cell∩box indicator = indicator(cell) * frozen product

  have hper : ∀ b : Bitstring n,
      condexp (G t) μ (({ω | best ω = b} ∩
          (⋂ i : Fin n, if getBit (target b) i = true
            then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
            else {ω | (ps_of b i).toReal < (rand (t+1) ω) i})).indicator (1 : Ω → ℝ))
      =ᵐ[μ] (fun ω => ({ω | best ω = b}).indicator (1 : Ω → ℝ) ω *
            ∏ i : Fin n, if getBit (target b) i = true then (ps_of b i).toReal
                                                        else 1 - (ps_of b i).toReal) := by
    intro b
    -- abbreviations
    set cell := {ω | best ω = b} with hcell_def
    set box := (⋂ i : Fin n, if getBit (target b) i = true
                  then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
                  else {ω | (ps_of b i).toReal < (rand (t+1) ω) i}) with hbox_def
    -- step 1: indicator of intersection = product of indicators
    rw [Set.inter_indicator_one]
    -- goal: condexp (G t) (cell.indicator 1 * box.indicator 1) =ᵐ cell.indicator 1 * (frozen product)
    -- step 2: cell is G t-measurable ⇒ take it out
    have hcell_meas : MeasurableSet[G t] cell := by
      rw [hcell_def]
      exact (hbest.measurable) (measurableSet_singleton b)
    have hcell_sm : AEStronglyMeasurable' (G t) (cell.indicator (1:Ω→ℝ)) μ := by
      refine StronglyMeasurable.aeStronglyMeasurable' ?_
      exact (stronglyMeasurable_one).indicator hcell_meas
    -- integrability of the product and of the box indicator (finite measure)
    have int_box : Integrable (box.indicator (1:Ω→ℝ)) μ := by
      apply Integrable.indicator (integrable_const 1)
      rw [hbox_def]
      --measurability
      refine MeasurableSet.iInter ?h
      intro b_1
      split_ifs
      refine measurableSet_le ?_ ?_
      apply Measurable.subtype_val
      exact h_eval b_1
      exact measurable_const
      refine measurableSet_lt ?_ ?_
      exact measurable_const
      apply Measurable.subtype_val
      exact h_eval b_1

    have int_prod : Integrable (cell.indicator (1:Ω→ℝ) * box.indicator (1:Ω→ℝ)) μ := by
      apply Integrable.bdd_mul int_box
      · refine AEStronglyMeasurable.indicator ?hm.hfm ?hm.hs
        exact aestronglyMeasurable_one
        exact measurableSet_of_filtration hcell_meas

      · exact ⟨1, fun ω => by simp only [Set.indicator]; split_ifs <;> norm_num⟩
    -- the takeout (your ind_prob_chained step2)
    have htakeout : condexp (G t) μ (cell.indicator (1:Ω→ℝ) * box.indicator (1:Ω→ℝ))
        =ᵐ[μ] cell.indicator (1:Ω→ℝ) * condexp (G t) μ (box.indicator (1:Ω→ℝ)) :=
      condexp_stronglyMeasurable_mul₀ hcell_sm int_prod int_box
    refine htakeout.trans ?_
    -- step 3: condexp (G t) (box.indicator 1) =ᵐ frozen product, via rand_unif2.2.1
    have hbox_prob : condexp (G t) μ (box.indicator (1:Ω→ℝ))
        =ᵐ[μ] (fun _ => ∏ i : Fin n, if getBit (target b) i = true
                  then (ps_of b i).toReal else 1 - (ps_of b i).toReal) := by
      -- package the ENNReal threshold as a Set.Icc 0 1 element (needs ps_of b i ≤ 1)
      set I : Finset ℕ := (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ with hI_def
      set p_map : ℕ → Set.Icc (0:ℝ) 1 := fun k =>
        if h : k < n then ⟨(ps_of b ⟨k,h⟩).toReal, ⟨ENNReal.toReal_nonneg,
            by have := hps_le b ⟨k,h⟩
               exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact this)⟩⟩
        else ⟨0, by norm_num⟩ with hp_map_def
      set b_dir : ℕ → Bool := fun k => if h : k < n then getBit (target b) ⟨k,h⟩ else false with hb_dir_def
      -- the rand_unif2 product clause for this fixed I, p_map, b_dir
      have h_indep := rand_h.2.1 t I p_map b_dir
      -- bridge: box = ⋂ i ∈ I, (box for b_dir/p_map)
      have h_inter_eq :
          box = ⋂ i ∈ I, if b_dir i then {ω | (rand (t+1) ω) i ≤ p_map i}
                                     else {ω | (p_map i : ℝ) < (rand (t+1) ω) i} := by
        rw [hbox_def]
        ext ω
        simp only [Set.mem_iInter, hI_def, hb_dir_def, hp_map_def,
          Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_univ, true_and]
        constructor
        · intro h k hk
          obtain ⟨i, rfl⟩ := hk
          have := h i
          simp only [Fin.is_lt, dif_pos, Fin.eta] at this ⊢
          exact this
        · intro h i
          have := h i.val ⟨i, rfl⟩
          simp only [Fin.is_lt, dif_pos, Fin.eta] at this
          exact this
      -- bridge: the product over I matches the product over Fin n
      have h_prod_eq :
          (fun _ : Ω => ∏ i ∈ I, if b_dir i then (p_map i : ℝ) else 1 - (p_map i : ℝ))
          = (fun _ : Ω => ∏ i : Fin n, if getBit (target b) i = true
                then (ps_of b i).toReal else 1 - (ps_of b i).toReal) := by
        funext _
        rw [hI_def, Finset.prod_map]
        apply Finset.prod_congr rfl
        intro i _
        simp only [Function.Embedding.coeFn_mk, hb_dir_def, hp_map_def, Fin.is_lt, dif_pos, Fin.eta]
      -- assemble
      rw [h_inter_eq]
      rw [← h_prod_eq]
      exact h_indep.symm
      --sorry  -- the rand_unif2.2.1 index-bridge — see below
    -- combine: cell.indicator * condexp(box) =ᵐ cell.indicator * frozen product
    filter_upwards [hbox_prob] with ω hω
    rw [Pi.mul_apply, hω]

  -- reassemble: ∑ b, condexp(cell_b∩box_b) =ᵐ ∑ b, indicator(cell_b) * product_b
  --             and that sum collapses pointwise to product_{best ω}
  calc (fun ω => ∏ i : Fin n, if getBit (target (best ω)) i = true
                  then (ps_of (best ω) i).toReal else 1 - (ps_of (best ω) i).toReal)
    _ =ᵐ[μ] ∑ b : Bitstring n, (fun ω => ({ω | best ω = b}).indicator (1 : Ω → ℝ) ω *
            ∏ i : Fin n, if getBit (target b) i = true then (ps_of b i).toReal
                                                        else 1 - (ps_of b i).toReal) := by
        refine Filter.eventuallyEq_of_mem Filter.univ_mem ?_
        intro ω
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single (best ω)]
        · simp [Set.indicator_of_mem (show ω ∈ {ω' | best ω' = best ω} from rfl)]
        · intro b _ hne
          rw [Set.indicator_of_not_mem (by rw [Set.mem_setOf_eq]; exact fun h => hne h.symm)]
          ring
        · intro h; exact absurd (Finset.mem_univ (best ω)) h
    _ =ᵐ[μ] ∑ b : Bitstring n, condexp (G t) μ (({ω | best ω = b} ∩
            (⋂ i : Fin n, if getBit (target b) i = true
              then {ω | (rand (t+1) ω) i ≤ (ps_of b i).toReal}
              else {ω | (ps_of b i).toReal < (rand (t+1) ω) i})).indicator (1 : Ω → ℝ)) := by
        exact Filter.EventuallyEq.symm (eventuallyEq_sum fun i _ => hper i)


    _ =ᵐ[μ] condexp (G t) μ ({ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}.indicator 1) := by

        rw [hAsum]
        exact hpush.symm

  rw [hAsum]





def mut_prob
  (μ : MeasureTheory.Measure Ω)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  :=
    (∀ t, ∀ (i : Fin n),(AEStronglyMeasurable (bitvec_to_bernoulli (rand_bits t) i) μ)) ∧
    (∀ t, ∀ (i : Fin n),
      (bernoulli_has_pmf Ω m0 μ
        (bitvec_to_bernoulli (rand_bits t) i)
        ((mutation_pmf n) : PMF Bool))) ∧
    (∀ t, ∀ x : Bitstring n,
       μ {ω | rand_bits t ω = x }  =
       ∏ i, μ {ω | bitvec_to_bernoulli (rand_bits t) i ω = getBit x i} )

-- The probability of flipping a given bit.
lemma prob_mutate_bit
  {n : ℕ+}
  (Z : ℕ → Ω → Bitstring n)
  (m2 : mut_prob μ n Z)
  : ∀ t, ∀ j, μ {ω | bitvec_to_bernoulli (Z t) j ω = true} = ((1/n) : ℝ≥0∞) := by
    have n_pos : n ≥ 1 := by simp
    intro t j
    calc
      μ {ω | (bitvec_to_bernoulli (Z t) j) ω = true}
          = (mutation_pmf n).toMeasure {true} := by
              apply (And.left (And.right m2))
        _ = bernoulli (1/(n : ℝ≥0∞)) (inv_n_leq_one n_pos) true := by
              exact toMeasure_apply_singleton (mutation_pmf n) true trivial
        _ = 1/n := by
              exact rfl

-- The probability of not flipping a given bit.
lemma prob_not_mutate_bit
  {n : ℕ+}
  (Z : ℕ → Ω → Bitstring n)
  (m2 : mut_prob μ n Z)
  : ∀ t, ∀ j, μ {ω | bitvec_to_bernoulli (Z t) j ω = false} = ((1-1/n) : ℝ≥0∞) := by
    have n_pos : n ≥ 1 := by simp
    intro t j
    calc
      μ {ω | (bitvec_to_bernoulli (Z t) j) ω = false}
          = (mutation_pmf n).toMeasure {false} := by
              apply (And.left (And.right m2))
        _ = bernoulli (1/(n : ℝ≥0∞)) (inv_n_leq_one n_pos) false := by
              exact toMeasure_apply_singleton (mutation_pmf n) false trivial
        _ = 1-1/n := by
              exact rfl


def bit_i_is_zero (i : Fin n) (x : Bitstring n)  := getBit x i = false

-- The bitstring of length n containing a single 1-bit in position i.
def bitstring_i {n : ℕ+} (i : Fin n) : Bitstring n :=
  bitstring_ofFn (fun k : Fin n => if k=i then true else false)

-- The set of bitstrings containing a 0-bit in position i.
def bitstring_zero_i (i : Fin n) :=
    (Finset.filter (bit_i_is_zero i) univ)

lemma simp_mem_filter (s : Finset β) (a : β) (p : β → Prop) (amem : a ∈ s.filter p) : p a := by
  have h2: a ∈ s.filter p → a ∈ s ∧ p a := by simp
  have h3: a ∈ s ∧ p a := by exact h2 amem
  exact h3.right

lemma simp_mem_filter2 (s : Finset β) (a : β) (p : β → Prop) (c : a ∈ s ∧ p a) : a ∈ s.filter p  := by
  exact Iff.mpr mem_filter c

lemma bitstring_zero_i_h
  (x : Bitstring n)
  (i : Fin n)
  (x_mem : x ∈ bitstring_zero_i i)
  : (bit_i_is_zero i x) := by
    apply simp_mem_filter univ x (bit_i_is_zero i) x_mem

lemma bitstring_zero_i_h2
  (x : Bitstring n)
  (i : Fin n)
  (izero : bit_i_is_zero i x)
  : x ∈ bitstring_zero_i i := by
    have x_mem_univ: x ∈ univ := by simp
    have x_mem0 : x ∈ univ ∧ (bit_i_is_zero i x) := And.intro x_mem_univ izero
    have x_mem2: x ∈ (Finset.filter (bit_i_is_zero i) univ) := by
      apply Iff.mpr mem_filter x_mem0
    exact x_mem2

lemma trivial_bool_impl (b : Bool) (q : Prop) (p : b=false → q) : (¬(b=true)) → q := by
  intro b_ass
  have b_false: b=false := by simp[b_ass]
  apply p
  apply b_false

lemma inv_prod_erase_mul (a b : ℝ≥0∞) (i : Fin n) :
  (∏ x , if x = i then a else b) = (∏ x ∈ erase Finset.univ i, if x = i then a else b) * a := by
    have b1: (∏ x ∈ erase Finset.univ i, if x = i then a else b) * (if i = i then a else b) = (∏ x ∈ Finset.univ, if x = i then a else b) := by
      apply prod_erase_mul Finset.univ (fun x => if x = i then a else b)
      exact mem_univ i
    calc
      (∏ x, if x = i then a else b)
        = (∏ x ∈ erase Finset.univ i, if x = i then a else b) * (if i = i then a else b) := by exact id (Eq.symm b1)
      _ = (∏ x ∈ erase Finset.univ i, if x = i then a else b) * a := by simp


lemma if_lemma (n : ℕ) (a b : ℝ) (i j : Fin n) (j_neq_i : j ∈ erase univ i) :
  (if j=i then a else b) = b := by
    have j_neq_i2:  j ≠ i := by exact ne_of_mem_erase j_neq_i
    calc
      (if j=i then a else b) = (if false then a else b) := by simp[j_neq_i2]
                          _  = b := by simp

lemma if_lemma2 (a b : ℝ≥0∞) (i : Fin n) : (∏ j ∈ erase Finset.univ i, if (j=i) then a else b) = (∏ _j ∈ erase Finset.univ i, b) := by
  have not_i: ∀ j ∈ erase Finset.univ i, (j ≠ i) := by exact fun j a => ne_of_mem_erase a
  --have not_i2: ∀ j ∈ erase Finset.univ i, ¬(j = i) := by exact fun j a => not_i j a
  exact prod_ite_of_false (fun _ => a) (fun _ => b) not_i


lemma a_not_zero (a_pos : a > 0): ¬(a=0) := by exact _root_.ne_of_gt a_pos
lemma b_pow (n : ℕ) (b : ℝ): b ^ (n - 1) = b ^ (↑n - 1) := by exact rfl
lemma b_pow2 (n : ℕ) (a b : ℝ) : b ^ (n - 1)*a = b ^ (↑n - 1) * a := by exact rfl
lemma a_div_a (a : ℝ) (a_not_zero : ¬(a=0)) : a / a = 1 := by exact div_self a_not_zero

lemma if_product_lemma
  (n : ℕ+)
  (a b : ℝ≥0∞) -- (a_pos : a > 0) (b_pos : b > 0)
  (i : Fin n)
  : (∏ j , if (j=i) then a else b) = b^(↑((n:ℕ)-1)) * a := by

  have erase_icc_card: (erase Finset.univ i).card = n-1 := by
    calc (erase Finset.univ i).card
          = Finset.univ.card - 1 := by
            refine card_erase_of_mem ?_
            exact mem_univ i
        _ = n - 1 := by simp

  calc
    (∏ j , if (j=i) then a else b)
         = (∏ j ∈ erase Finset.univ i, if (j=i) then a else b) * a := by
            apply inv_prod_erase_mul a b i

       _ = (∏ _j ∈ erase Finset.univ i, b) * a := by simp[if_lemma2]
       _ = b^((erase Finset.univ i).card) * a := by simp[prod_const]
       _ = b^(↑((n:ℕ)-1)) * a := by
            simp[erase_icc_card]

def test_trivial (p q : Prop) (both: p ∧ q) : q := by exact both.2

-- This is a rather elabrate proof of a simple lemma.--
lemma split_bit_case (i j : Fin n) (f : Ω → Bool) :
    μ { ω | f ω = if (j = i) then true else false } = if (j=i) then μ {ω | f ω = true } else μ {ω | f ω = false } := by

      have case1: (j=i) → μ {ω | f ω = (if (j = i) then true else false) } = if (j=i) then μ {ω | f ω = true } else μ {ω | f ω = false } := by
        intro b_ass
        calc μ {ω | f ω = (if (j = i) then true else false) } = μ {ω | f ω = true } := by simp[b_ass]
                            _ = if (j=i) then μ {ω | f ω = true } else μ {ω | f ω = false } := by simp[b_ass]
      have case2: ¬(j=i) → μ {ω | f ω = (if (j = i) then true else false) } = if (j=i) then μ {ω | f ω = true } else μ {ω | f ω = false } := by
        intro b_ass2
        calc μ {ω | f ω = (if (j = i) then true else false) } = μ {ω | f ω = false } := by simp[b_ass2]
                              _ = if (j=i) then μ {ω | f ω = true } else μ {ω | f ω = false } := by simp[b_ass2]

      apply byCases case1 case2

-- Probability of flipping one specific bit
def p1 (n : ℕ+) : ℝ≥0∞ :=
  (1 - 1/n) ^ ( n-1 : ℕ ) * (1/n)

lemma one_sub_inv_pow_ge_inv_e (n : ℕ+) (hn : 2 ≤ n) : (1 - 1/(n:ℝ)) ^ (n - 1 : ℕ) ≥ Real.exp (-1) := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hb1 : (0:ℝ) < 1 - 1/(n:ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hne : (n:ℝ) - 1 ≠ 0 := by linarith
  have key : Real.log (1 - 1/(n:ℝ)) ≥ -(1/((n:ℝ)-1)) := by
    have hpos : (0:ℝ) < (n:ℝ)/((n:ℝ)-1) := by
      apply div_pos <;> linarith
    have hb := Real.log_le_sub_one_of_pos hpos
    have heq1 : (n:ℝ)/((n:ℝ)-1) - 1 = 1/((n:ℝ)-1) := by
      rw [div_sub_one hne]; ring_nf
    have heq2 : Real.log ((n:ℝ)/((n:ℝ)-1)) = -Real.log (1 - 1/(n:ℝ)) := by
      rw [← Real.log_inv]
      congr 1
      field_simp
    rw [heq2, heq1] at hb
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
    have h1 : 1 ≤ (n:ℕ) := n.one_le
    push_cast [Nat.cast_sub h1]
    ring
  calc (1 - 1/(n:ℝ)) ^ (n - 1 : ℕ)
      = (Real.exp (Real.log (1 - 1/(n:ℝ)))) ^ (n - 1 : ℕ) := by rw [Real.exp_log hb1]
    _ = Real.exp (((n - 1 : ℕ) : ℝ) * Real.log (1 - 1/(n:ℝ))) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (((n:ℝ) - 1) * Real.log (1 - 1/(n:ℝ))) := by rw [hcast]
    _ ≥ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have hn1' : (0:ℝ) ≤ (n:ℝ) - 1 := by linarith
        have step := mul_le_mul_of_nonneg_left key hn1'
        have hcancel : ((n:ℝ)-1) * (-(1/((n:ℝ)-1))) = -1 := by
          field_simp
        linarith [hcancel ▸ step]

lemma p1_lb (n : ℕ+) (hn : 2 ≤ n) : (Real.exp (-1)) * (1 / (n : ℝ)) ≤ ENNReal.toReal (p1 n) := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  unfold p1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hnetop : (1:ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
  have hle : (1/(n:ℝ≥0∞)) ≤ 1 := by
    rw [one_div, ENNReal.inv_le_one]
    exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have hsub : ENNReal.toReal (1 - 1/(n:ℝ≥0∞)) = 1 - 1/(n:ℝ) := by
    rw [ENNReal.toReal_sub_of_le hle hnetop, ENNReal.toReal_div]
    simp
  have hdiv : ENNReal.toReal (1/(n:ℝ≥0∞)) = 1/(n:ℝ) := by
    rw [ENNReal.toReal_div]; simp
  rw [hsub, hdiv]
  have hb0 : (0:ℝ) ≤ 1 - 1/(n:ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  exact mul_le_mul (one_sub_inv_pow_ge_inv_e n hn) le_rfl (by positivity) (pow_nonneg hb0 _)

lemma p1_pos (n : ℕ+) (n_geq_two : 2 ≤ n): 0 < p1 n := by
  unfold p1
  refine ENNReal.mul_pos_iff.mpr ?_
  constructor
  refine ENNReal.pow_pos ?left.a (↑n - 1)
  simp
  exact n_geq_two
  refine ENNReal.div_pos ?right.ha ?right.hb
  exact Ne.symm (zero_ne_one' ℝ≥0∞)
  exact nat_ne_top ↑n

lemma p1_ne_top (n : ℕ+) : p1 n ≠ ⊤ := by
  unfold p1
  apply ENNReal.mul_ne_top
  · apply ENNReal.pow_ne_top
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  · exact (ENNReal.div_lt_top ENNReal.one_ne_top (by exact_mod_cast (n:ℕ+).ne_zero)).ne

-- Probability of flipping every bit
def pn (n : ℕ+) : ℝ≥0∞ :=
  1 / ( (n :  ℝ≥0∞)^(n : ℕ))

def punif_n (n : ℕ+) : ℝ≥0∞ := 2⁻¹ ^ (n : ℕ)

lemma punif_n_ne_top (n : ℕ+) : punif_n n ≠ ⊤ := by
  dsimp[punif_n]
  refine pow_ne_top ?h
  refine inv_ne_top.mpr ?h.a
  exact Ne.symm (NeZero.ne' 2)

lemma punif_n_pos (n : ℕ+) : 0 < punif_n n := by
  dsimp[punif_n]
  refine ENNReal.pow_pos ?_ ↑n
  refine ENNReal.inv_pos.mpr two_ne_top

lemma punif_n_lt_one (n : ℕ+) : punif_n n < 1 := by
  dsimp[punif_n]
  refine (pow_lt_one_iff ?hn).mpr ?_
  exact PNat.ne_zero n
  exact ENNReal.one_half_lt_one

lemma bitstring_value {n : ℕ+} (i j : Fin n) : (getBit (bitstring_i i) j) = if j = i then true else false := by
  calc
    getBit (bitstring_i i) j
        = (getBit (bitstring_ofFn (fun k => if k = i then true else false)) j) := by
            simp[bitstring_i]
      _ = if j = i then true else false := by
            apply getBit_ofFn  --bitstring_get_ofFn (fun k => if k = i then true else false) j

lemma bitstring_diff {n : ℕ+} (i j : Fin n) (diff : j ≠ i): bitstring_i i ≠ bitstring_i j := by
  have diff': getBit (bitstring_i i) i ≠ getBit (bitstring_i j) i := by
    calc
      getBit (bitstring_i i) i
      _ = true := by
        dsimp[bitstring_i]
        rw[getBit_ofFn]
        rw[if_pos]
        exact rfl

      _ ≠ false := by simp
      _ = if i = j then true else false := by exact Eq.symm (if_neg (id (Ne.symm diff)))
      _ = getBit (bitstring_i j) i := by simp[bitstring_value j i]
  exact ne_of_apply_ne (fun {x} => getBit x i) diff'


-- The probability of flipping a specific bit and no other bits is (1/n)*(1-1/n)^(n-1)
lemma prob_mutate_bitstring_single
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  (m2 : mut_prob μ n rand_bits)
  : ∀ t, ∀ i , μ { ω | rand_bits t ω = bitstring_i i } = p1 n := by
    intro t
    intro i
    have c3ca: ∀ j, μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = if (j = i) then true else false}
                    = if (j = i) then μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = true } else
                                      μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = false} := by
      intro j
      apply split_bit_case
    have c3d: ∏ j, μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = if (j = i) then true else false}
            = ∏ j, if j=i then
                      μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = true}
                    else
                      μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = false} := by simp_all only [Bool.if_false_right, Bool.and_true]
    calc
      μ { ω | rand_bits t ω = bitstring_i i }
          = ∏ j , μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = getBit (bitstring_i i) j } := by apply And.right (And.right m2) --c3b
        _ = ∏ j , μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = if (j = i) then true else false} := by simp[bitstring_value]--apply c3c
        _ = ∏ j, if j=i then μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = true} else μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = false} := by apply c3d
        _ = ∏ j, if j=i then ((1/n) : ℝ≥0∞) else μ {ω | bitvec_to_bernoulli (rand_bits t) j ω = false} := by simp[prob_mutate_bit rand_bits m2]
        _ = ∏ j, if j=i then ((1/n) : ℝ≥0∞) else ((1-1/n) : ℝ≥0∞):= by simp[prob_not_mutate_bit rand_bits m2]
        _ = ((1-1/n) : ℝ≥0∞)^(↑(n-1 : ℕ)) * ((1/n) : ℝ≥0∞) := by apply if_product_lemma
        _ = p1 n := by exact rfl

-- Mutation operator.
def mutate {n : ℕ}
  (x : Bitstring n)
  (mut_vect : Bitstring n) :=
  (xorBitstring x mut_vect)

lemma bit_does_not_mutate
  (x : Bitstring n) [MeasurableSpace (Bitstring n)]
  (mut_vect : Bitstring n)
  (bit_i_zero : getBit mut_vect i = false) :
  getBit (mutate x mut_vect) i = getBit x i := by
  calc
    getBit (mutate x mut_vect) i = getBit (xorBitstring x mut_vect) i := by exact rfl
                               _ = xor (getBit x i) (getBit mut_vect i) := by apply xor_i_th_bit
                               _ = xor (getBit x i) false := by simp[bit_i_zero]
                               _ = getBit x i := by simp

lemma bit_mutates
  (x : Bitstring n) [MeasurableSpace (Bitstring n)]
  (mut_vect : Bitstring n)
  (bit_i_one : getBit mut_vect i = true) :
  getBit (mutate x mut_vect) i = not (getBit x i) := by
  calc
    getBit (mutate x mut_vect) i = getBit (xorBitstring x mut_vect) i := by exact rfl
                               _ = xor (getBit x i) (getBit mut_vect i) := by apply xor_i_th_bit
                               _ = xor (getBit x i) true                    := by simp[bit_i_one]
                               _ = not (getBit x i) := by simp

lemma mutate_bitstring_i
  { n : ℕ+ }
  { i : Fin n }
  (x : Bitstring n) [MeasurableSpace (Bitstring n)]  : getBit (mutate x (bitstring_i i)) i = not (getBit x i) := by
  have m: getBit (bitstring_i i) i = true := by simp[bitstring_value i i]
  calc
    getBit (mutate x (bitstring_i i)) i = not (getBit x i) := by apply bit_mutates x (bitstring_i i) m

lemma mutate_bitstring_not_i
  { n : ℕ+ }
  { i j : Fin n }
  (x : Bitstring n)[MeasurableSpace (Bitstring n)]  (diff : j ≠ i) : getBit (mutate x (bitstring_i i)) j = getBit x j := by
  have m: getBit (bitstring_i i) j = false := by
    calc
      getBit (bitstring_i i) j = if j = i then true else false := by simp[bitstring_value i j]
                                 _ = false := by simp[diff]
  calc
    getBit (mutate x (bitstring_i i)) j = getBit x j := by apply bit_does_not_mutate x (bitstring_i i) m


end

--#check @rand_bits_of_rand2
