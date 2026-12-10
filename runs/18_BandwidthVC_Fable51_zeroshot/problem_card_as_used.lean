-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- Problem card for Minimum Vertex Cover on graphs of BOUNDED BANDWIDTH, with the GRADED
(lexicographic) fitness of Kratsch & Neumann.

Run with

  PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=bandwidth_vertex_cover ./goedel-human.sh

A graph on `Fin n` has bandwidth at most `k` if every edge `uv` satisfies `|u - v| ≤ k`. Such a graph
has treewidth (indeed pathwidth) at most `k`, and the path decomposition with bags `{i, …, i+k}` is
KNOWN IN ADVANCE — it does not depend on the hidden instance. This is what lets a black-box algorithm
run an exact 2^(k+1)·n dynamic programme over the learned edge set without ever seeing the instance's
own decomposition.

FITNESS. A search point x is scored by
  F z x = -((n+1) · #(edges of z with no chosen endpoint) + #(chosen vertices)),
i.e. the pair (uncovered edges, size) is minimised LEXICOGRAPHICALLY: one uncovered edge fewer beats
any saving in size, and among points with equally many uncovered edges the smaller one wins. This is
the fitness used in the fixed-parameter analyses of evolutionary algorithms for vertex cover
(Kratsch & Neumann 2013). Covers are exactly the points with value ≥ -n, and on covers F is minus the
size. An earlier version of this card used the two-level fitness
  if isCover then -(onemax x) else onemax x - 2n,
which is FLAT among non-covers apart from size; the graded fitness gives a search heuristic a
gradient towards cover-ness: choosing an endpoint of an uncovered edge strictly improves F.
-/

-- @problem_imports
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- @problem_binding

open SimpleGraph

/-- A vertex cover instance on `n` vertices with bandwidth at most `k`: a graph all of whose edges
join vertices at index distance at most `k`.  The decidability of adjacency is carried as a field so
that `edgeFinset` and the cover check are computable. -/
structure BandwidthInstance (n : PNat) (k : ℕ) where
  G : SimpleGraph (Fin n)
  -- Deliberately an explicit field, not `[decAdj : …]` (see the vertex_cover card for why).
  decAdj : DecidableRel G.Adj
  /-- every edge `uv` has `v ≤ u + k`; by symmetry of `Adj` also `u ≤ v + k`, i.e. `|u - v| ≤ k` -/
  bandwidth_le : ∀ u v : Fin n, G.Adj u v → (v : ℕ) ≤ (u : ℕ) + k

attribute [instance] BandwidthInstance.decAdj

/-- The edgeless graph; witnesses that every class is nonempty. -/
def BandwidthInstance.trivial (n : PNat) (k : ℕ) : BandwidthInstance n k where
  G := ⊥
  decAdj := fun _ _ => isFalse (fun h => h)
  bandwidth_le := fun _ _ h => absurd h id

/-- An edge `e` is covered by `x` if one of its endpoints is chosen. -/
def edgeCovered (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Prop :=
  ∃ v ∈ e, getBit x v = true

instance (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Decidable (edgeCovered n x e) := by
  unfold edgeCovered; infer_instance

/-- The number of edges of the instance with NO chosen endpoint. -/
def uncovered (n : PNat) (k : ℕ) (z : BandwidthInstance n k) (x : Bitstring n) : ℕ :=
  (z.G.edgeFinset.filter (fun e => ¬ edgeCovered n x e)).card

/-- `x` encodes a vertex set (bit `i` set means vertex `i` is chosen); it is a vertex cover if
every edge of the instance has a chosen endpoint. -/
def isCover (n : PNat) (k : ℕ) (z : BandwidthInstance n k) (x : Bitstring n) : Prop :=
  ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true

instance (n : PNat) (k : ℕ) (z : BandwidthInstance n k) (x : Bitstring n) :
    Decidable (isCover n k z x) := by
  unfold isCover; infer_instance

/-- The graded vertex-cover objective: minimise `(uncovered edges, size)` lexicographically, encoded
as the single real `-((n+1)·uncovered + size)`. -/
abbrev bandwidthClass (n : PNat) (k : ℕ) : FunctionClass (Bitstring n) where
  indexType := BandwidthInstance n k
  Instances := Set.univ
  nonempty := ⟨BandwidthInstance.trivial n k, Set.mem_univ _⟩
  F z x := -(((n : ℝ) + 1) * (uncovered n k z x : ℝ) + onemax x)
  measurable := fun _ _ _ => trivial

def trivialInstance (n : PNat) (k : ℕ) : (bandwidthClass n k).Instances :=
  ⟨BandwidthInstance.trivial n k, Set.mem_univ _⟩

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter. The bandwidth bound `k` is supplied as a typeclass so that it
-- stays ARBITRARY: every declaration mentioning `problemClass n`, `problemWitness n` or
-- `bandwidthBound` silently acquires a `[BandwidthBound]` argument and is generic in `k`.
class BandwidthBound where
  k : ℕ

/-- Bound `k` on the bandwidth of the instances of this run. -/
abbrev bandwidthBound [BandwidthBound] : ℕ := BandwidthBound.k

variable [BandwidthBound]
instance : BandwidthBound := ⟨2⟩

abbrev problemClass (n : PNat) := bandwidthClass n bandwidthBound

/-- The edgeless graph (bandwidth 0 ≤ k). -/
def problemWitness (n : PNat) : (problemClass n).Instances :=
  trivialInstance n bandwidthBound

-- ---------------------------------------------------------------------------------------------
-- Facts about `onemax` under single bit flips (not in the library).
-- ---------------------------------------------------------------------------------------------

/-- A bitstring with some bit false has at most `n - 1` ones. -/
lemma onemax_le_sub_one_of_getBit_false {n : PNat} (x : Bitstring n) (v : Fin n)
    (hv : getBit x v = false) : onemax x ≤ (n : ℝ) - 1 := by
  unfold onemax
  have h1 : ∀ i : Fin n, bool_to_real (getBit x i) ≤ 1 := by
    intro i; cases getBit x i <;> simp [bool_to_real]
  have hcard : ((Finset.univ.erase v).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.cast_pred n.pos]
  calc ∑ i : Fin n, bool_to_real (getBit x i)
      = ∑ i ∈ Finset.univ.erase v, bool_to_real (getBit x i) + bool_to_real (getBit x v) := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    _ ≤ ∑ _i ∈ Finset.univ.erase v, (1 : ℝ) + 0 := by
        apply _root_.add_le_add (Finset.sum_le_sum fun i _ => h1 i)
        simp [hv, bool_to_real]
    _ = (n : ℝ) - 1 := by simp [hcard]

/-- `onemax x = 0` exactly for the all-zeros string. -/
lemma onemax_eq_zero_iff {n : PNat} (x : Bitstring n) :
    onemax x = 0 ↔ x = all_zeros_bitstring n := by
  constructor
  · intro h
    apply (bitstring_ext_iff x _).mp
    intro i
    rw [getBit_all_zeros]
    by_contra hi
    have hi' : getBit x i = true := by simpa using hi
    have : (1 : ℝ) ≤ onemax x := by
      unfold onemax
      calc (1 : ℝ) = bool_to_real (getBit x i) := by simp [hi', bool_to_real]
        _ ≤ ∑ j : Fin n, bool_to_real (getBit x j) :=
          Finset.single_le_sum (fun j _ => bool_to_real_nonneg (getBit x j)) (Finset.mem_univ i)
    linarith
  · rintro rfl; exact onemax_all_zeros n

/-- Splitting `onemax` at one position: the other positions are unchanged by `flipBit`. -/
lemma onemax_flipBit_split {n : PNat} (x : Bitstring n) (i : Fin n) :
    onemax (flipBit x i) - onemax x
      = bool_to_real (!getBit x i) - bool_to_real (getBit x i) := by
  unfold onemax
  have h1 := Finset.sum_erase_add Finset.univ
    (fun j => bool_to_real (getBit (flipBit x i) j)) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add Finset.univ
    (fun j => bool_to_real (getBit x j)) (Finset.mem_univ i)
  have hsum : ∑ j ∈ Finset.univ.erase i, bool_to_real (getBit (flipBit x i) j)
      = ∑ j ∈ Finset.univ.erase i, bool_to_real (getBit x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_erase] at hj
    rw [getBit_flipBit_ne x i j (Ne.symm hj.1)]
  rw [← h1, ← h2]
  simp only [hsum, getBit_flipBit_same]
  ring

/-- Flipping a `false` bit adds one to `onemax`. -/
lemma onemax_flipBit_of_false {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1 := by
  have := onemax_flipBit_split x i
  rw [h] at this
  simp [bool_to_real] at this
  linarith

/-- Flipping a `true` bit subtracts one from `onemax`. -/
lemma onemax_flipBit_of_true {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = true) : onemax (flipBit x i) = onemax x - 1 := by
  have := onemax_flipBit_split x i
  rw [h] at this
  simp [bool_to_real] at this
  linarith

section BandwidthFacts

variable (n : PNat) (z : (problemClass n).Instances) (x y : Bitstring n)

-- ---------------------------------------------------------------------------------------------
-- The bandwidth promise.
-- ---------------------------------------------------------------------------------------------

/-- THE BANDWIDTH PROMISE: every edge joins vertices at index distance at most `bandwidthBound`. -/
lemma vc_bandwidth (u v : Fin n) (h : z.val.G.Adj u v) :
    (v : ℕ) ≤ (u : ℕ) + bandwidthBound :=
  z.val.bandwidth_le u v h

lemma vc_bandwidth' (u v : Fin n) (h : z.val.G.Adj u v) :
    (u : ℕ) ≤ (v : ℕ) + bandwidthBound :=
  z.val.bandwidth_le v u h.symm

/-- Pairs further apart than the bandwidth are never edges. -/
lemma vc_no_edge_far (u v : Fin n) (h : (u : ℕ) + bandwidthBound < v) : ¬ z.val.G.Adj u v :=
  fun ha => absurd (z.val.bandwidth_le u v ha) (not_le.mpr h)

/-- Every vertex has at most `2k` neighbours: they lie in the window `[v - k, v + k]` minus `v`. -/
lemma vc_degree_le (v : Fin n) : z.val.G.degree v ≤ 2 * bandwidthBound := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (z.val.G.neighborFinset v).image (fun w : Fin n => (w : ℕ))
      ⊆ (Finset.Icc ((v : ℕ) - bandwidthBound) ((v : ℕ) + bandwidthBound)).erase (v : ℕ) := by
    intro a ha
    rw [Finset.mem_image] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [SimpleGraph.mem_neighborFinset] at hw
    have h1 := vc_bandwidth n z v w hw
    have h2 := vc_bandwidth' n z v w hw
    have h3 : (w : ℕ) ≠ (v : ℕ) := fun h => hw.ne (Fin.ext h).symm
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨h3, by omega, h1⟩
  calc (z.val.G.neighborFinset v).card
      = ((z.val.G.neighborFinset v).image (fun w : Fin n => (w : ℕ))).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ ((Finset.Icc ((v : ℕ) - bandwidthBound) ((v : ℕ) + bandwidthBound)).erase (v : ℕ)).card :=
        Finset.card_le_card hsub
    _ = (Finset.Icc ((v : ℕ) - bandwidthBound) ((v : ℕ) + bandwidthBound)).card - 1 :=
        Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega)
    _ ≤ 2 * bandwidthBound := by rw [Nat.card_Icc]; omega

/-- A bandwidth-`k` graph on `n` vertices has at most `k·n` edges. -/
lemma vc_card_edges_le : z.val.G.edgeFinset.card ≤ bandwidthBound * n := by
  have h := z.val.G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : Fin n, z.val.G.degree v ≤ ∑ _v : Fin n, 2 * bandwidthBound :=
    Finset.sum_le_sum (fun v _ => vc_degree_le n z v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : (n : ℕ) * (2 * bandwidthBound) = 2 * (bandwidthBound * n) := by ring
  omega

-- ---------------------------------------------------------------------------------------------
-- The objective.
-- ---------------------------------------------------------------------------------------------

/-- The objective, unfolded. `bandwidthClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma vc_F_eq : (problemClass n).F z x
    = -(((n : ℝ) + 1) * (uncovered n bandwidthBound z.val x : ℝ) + onemax x) := rfl

/-- No uncovered edge ↔ cover. -/
lemma vc_uncovered_eq_zero_iff :
    uncovered n bandwidthBound z.val x = 0 ↔ isCover n bandwidthBound z.val x := by
  unfold uncovered isCover edgeCovered
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [not_not]

lemma vc_uncovered_pos_of_not_cover (h : ¬ isCover n bandwidthBound z.val x) :
    1 ≤ uncovered n bandwidthBound z.val x := by
  have := (not_iff_not.mpr (vc_uncovered_eq_zero_iff n z x)).mpr h
  omega

/-- Every point has at most `|E|` uncovered edges … -/
lemma vc_uncovered_le_edges : uncovered n bandwidthBound z.val x ≤ z.val.G.edgeFinset.card :=
  Finset.card_filter_le _ _

/-- … and hence at most `k·n`. -/
lemma vc_uncovered_le : uncovered n bandwidthBound z.val x ≤ bandwidthBound * n :=
  le_trans (vc_uncovered_le_edges n z x) (vc_card_edges_le n z)

/-- On a cover the objective is minus the size. -/
lemma vc_F_of_cover (h : isCover n bandwidthBound z.val x) :
    (problemClass n).F z x = -(onemax x) := by
  rw [vc_F_eq, (vc_uncovered_eq_zero_iff n z x).mpr h]; simp

/-- On a non-cover the objective is at most `-(n+1) - size`. -/
lemma vc_F_of_not_cover (h : ¬ isCover n bandwidthBound z.val x) :
    (problemClass n).F z x ≤ -((n : ℝ) + 1) - onemax x := by
  rw [vc_F_eq]
  have h1 : (1 : ℝ) ≤ (uncovered n bandwidthBound z.val x : ℝ) := by
    exact_mod_cast vc_uncovered_pos_of_not_cover n z x h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith

/-- A non-cover has an uncovered edge, hence a vertex with bit `false`. -/
lemma vc_exists_false_of_not_cover (h : ¬ isCover n bandwidthBound z.val x) :
    ∃ v : Fin n, getBit x v = false := by
  unfold isCover at h
  push_neg at h
  obtain ⟨e, _, he⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, by simpa using he u hu⟩

lemma vc_F_ub : (problemClass n).F z x ≤ 0 := by
  rw [vc_F_eq]
  have hu : (0 : ℝ) ≤ (uncovered n bandwidthBound z.val x : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) hu
  linarith [onemax_lb x]

lemma vc_F_lb : -(((n : ℝ) + 1) * (bandwidthBound * n) + n) ≤ (problemClass n).F z x := by
  rw [vc_F_eq]
  have hu : (uncovered n bandwidthBound z.val x : ℝ) ≤ (bandwidthBound : ℝ) * (n : ℝ) := by
    exact_mod_cast vc_uncovered_le n z x
  have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [onemax_ub x]

lemma vc_F_cover_ge (h : isCover n bandwidthBound z.val x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  rw [vc_F_of_cover n z x h]; linarith [onemax_ub x]

lemma vc_F_not_cover_le (h : ¬ isCover n bandwidthBound z.val x) :
    (problemClass n).F z x ≤ -(n : ℝ) - 1 := by
  linarith [vc_F_of_not_cover n z x h, onemax_lb x]

/-- Every cover beats every non-cover, with a gap of at least 1. -/
lemma vc_cover_gt_not_cover (hx : isCover n bandwidthBound z.val x)
    (hy : ¬ isCover n bandwidthBound z.val y) :
    (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
  linarith [vc_F_cover_ge n z x hx, vc_F_not_cover_le n z y hy]

/-- Cover-ness is READABLE OFF THE FITNESS: `x` is a cover iff `F z x ≥ -n`. -/
lemma vc_isCover_iff_F_ge : isCover n bandwidthBound z.val x ↔ -(n : ℝ) ≤ (problemClass n).F z x := by
  constructor
  · exact vc_F_cover_ge n z x
  · intro h
    by_contra hx
    linarith [vc_F_not_cover_le n z x hx]

-- ---------------------------------------------------------------------------------------------
-- The gradient: lexicographic comparison and local progress.
-- ---------------------------------------------------------------------------------------------

/-- Fewer uncovered edges wins OUTRIGHT, whatever the two sizes are. -/
lemma vc_F_lt_of_uncovered_lt
    (h : uncovered n bandwidthBound z.val x < uncovered n bandwidthBound z.val y) :
    (problemClass n).F z y < (problemClass n).F z x := by
  rw [vc_F_eq, vc_F_eq]
  have h1 : (uncovered n bandwidthBound z.val x : ℝ) + 1
      ≤ (uncovered n bandwidthBound z.val y : ℝ) := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [onemax_lb y, onemax_ub x]

/-- Among points with equally many uncovered edges, the smaller one wins. -/
lemma vc_F_lt_of_uncovered_eq_of_onemax_lt
    (hu : uncovered n bandwidthBound z.val x = uncovered n bandwidthBound z.val y)
    (hs : onemax x < onemax y) :
    (problemClass n).F z y < (problemClass n).F z x := by
  rw [vc_F_eq, vc_F_eq, hu]; linarith

/-- Conversely, a fitness-no-worse point has no more uncovered edges. -/
lemma vc_uncovered_le_of_F_le (h : (problemClass n).F z x ≤ (problemClass n).F z y) :
    uncovered n bandwidthBound z.val y ≤ uncovered n bandwidthBound z.val x := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_le.mpr (vc_F_lt_of_uncovered_lt n z x y hc))

/-- Choosing more vertices never uncovers an edge. -/
lemma vc_uncovered_anti (hxy : ∀ i, getBit x i = true → getBit y i = true) :
    uncovered n bandwidthBound z.val y ≤ uncovered n bandwidthBound z.val x := by
  unfold uncovered edgeCovered
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, fun hc => he.2 ?_⟩
  obtain ⟨v, hv, hvx⟩ := hc
  exact ⟨v, hv, hxy v hvx⟩

/-- LOCAL PROGRESS ON A NON-COVER: choosing an endpoint of an uncovered edge strictly reduces the
number of uncovered edges. -/
lemma vc_uncovered_flip_lt (u v : Fin n) (huv : z.val.G.Adj u v)
    (hu : getBit x u = false) (hv : getBit x v = false) :
    uncovered n bandwidthBound z.val (flipBit x u) < uncovered n bandwidthBound z.val x := by
  unfold uncovered edgeCovered
  apply Finset.card_lt_card
  have hsub : z.val.G.edgeFinset.filter (fun e => ¬ ∃ w ∈ e, getBit (flipBit x u) w = true)
      ⊆ z.val.G.edgeFinset.filter (fun e => ¬ ∃ w ∈ e, getBit x w = true) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨he.1, fun hc => he.2 ?_⟩
    obtain ⟨w, hw, hwx⟩ := hc
    refine ⟨w, hw, ?_⟩
    by_cases hwu : w = u
    · subst hwu; rw [hu] at hwx; exact absurd hwx Bool.false_ne_true
    · rw [getBit_flipBit_ne x u w (Ne.symm hwu)]; exact hwx
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨s(u, v), ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huv), ?_⟩
    intro hc
    obtain ⟨w, hw, hwx⟩ := hc
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · rw [hu] at hwx; exact absurd hwx Bool.false_ne_true
    · rw [hv] at hwx; exact absurd hwx Bool.false_ne_true
  · intro hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2 ⟨u, Sym2.mem_mk_left u v, by simp [getBit_flipBit_same, hu]⟩

/-- LOCAL PROGRESS ON A NON-COVER, in fitness terms: choosing an endpoint of an uncovered edge
strictly improves `F`. -/
lemma vc_F_flip_gt_of_uncovered_edge (u v : Fin n) (huv : z.val.G.Adj u v)
    (hu : getBit x u = false) (hv : getBit x v = false) :
    (problemClass n).F z x < (problemClass n).F z (flipBit x u) :=
  vc_F_lt_of_uncovered_lt n z (flipBit x u) x (vc_uncovered_flip_lt n z x u v huv hu hv)

/-- Cover-ness in terms of adjacency (no `Sym2` bookkeeping needed downstream). -/
lemma vc_isCover_iff :
    isCover n bandwidthBound z.val x ↔
      ∀ u v : Fin n, z.val.G.Adj u v → getBit x u = true ∨ getBit x v = true := by
  unfold isCover
  constructor
  · intro h u v huv
    obtain ⟨w, hw, hwx⟩ := h s(u, v) (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huv))
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact Or.inl hwx
    · exact Or.inr hwx
  · intro h e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : z.val.G.Adj a b := (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases h a b hab with ha | hb
      · exact ⟨a, Sym2.mem_mk_left a b, ha⟩
      · exact ⟨b, Sym2.mem_mk_right a b, hb⟩

/-- LOCAL PROGRESS ON A COVER: dropping a chosen vertex all of whose neighbours are chosen keeps a
cover … -/
lemma vc_isCover_flip_of_redundant (hx : isCover n bandwidthBound z.val x) (v : Fin n)
    (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) :
    isCover n bandwidthBound z.val (flipBit x v) := by
  rw [vc_isCover_iff] at hx ⊢
  intro a b hab
  by_cases hav : a = v
  · right
    have hbv : v ≠ b := by rw [← hav]; exact hab.ne
    rw [getBit_flipBit_ne x v b hbv]
    exact hnb b (hav ▸ hab.symm)
  · by_cases hbv : b = v
    · left
      have hav' : v ≠ a := by rw [← hbv]; exact hab.ne.symm
      rw [getBit_flipBit_ne x v a hav']
      exact hnb a (hbv ▸ hab)
    · rw [getBit_flipBit_ne x v a (Ne.symm hav), getBit_flipBit_ne x v b (Ne.symm hbv)]
      exact hx a b hab

/-- … and raises `F` by exactly 1. -/
lemma vc_F_flip_redundant (hx : isCover n bandwidthBound z.val x) (v : Fin n)
    (hv : getBit x v = true) (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) :
    (problemClass n).F z (flipBit x v) = (problemClass n).F z x + 1 := by
  rw [vc_F_of_cover n z _ (vc_isCover_flip_of_redundant n z x hx v hnb), vc_F_of_cover n z x hx,
    onemax_flipBit_of_true x v hv]
  ring

-- ---------------------------------------------------------------------------------------------
-- Extremes and optimality.
-- ---------------------------------------------------------------------------------------------

/-- The all-ones string is a cover of every instance. -/
lemma vc_allOnes_isCover : isCover n bandwidthBound z.val (all_ones_bitstring n) := by
  intro e _
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, hu, getBit_all_ones n u⟩

lemma vc_F_allOnes : (problemClass n).F z (all_ones_bitstring n) = -(n : ℝ) := by
  rw [vc_F_of_cover n z _ (vc_allOnes_isCover n z), onemax_all_ones]

/-- The all-zeros string leaves every edge uncovered. -/
lemma vc_uncovered_allZeros :
    uncovered n bandwidthBound z.val (all_zeros_bitstring n) = z.val.G.edgeFinset.card := by
  unfold uncovered edgeCovered
  congr 1
  apply Finset.filter_true_of_mem
  intro e _ hc
  obtain ⟨w, _, hwx⟩ := hc
  rw [getBit_all_zeros] at hwx
  exact absurd hwx Bool.false_ne_true

lemma vc_F_allZeros :
    (problemClass n).F z (all_zeros_bitstring n)
      = -(((n : ℝ) + 1) * (z.val.G.edgeFinset.card : ℝ)) := by
  rw [vc_F_eq, vc_uncovered_allZeros, onemax_all_zeros]; ring

/-- OPTIMALITY: `x` is fitness-maximal iff it is a vertex cover of minimum size. -/
lemma vc_optimality :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ isCover n bandwidthBound z.val x ∧
          ∀ y : Bitstring n, isCover n bandwidthBound z.val y → onemax x ≤ onemax y := by
  constructor
  · intro h
    have hx : isCover n bandwidthBound z.val x := by
      by_contra hx
      have h1 := h (all_ones_bitstring n)
      rw [vc_F_allOnes] at h1
      linarith [vc_F_not_cover_le n z x hx]
    refine ⟨hx, fun y hy => ?_⟩
    have := h y
    rw [vc_F_of_cover n z x hx, vc_F_of_cover n z y hy] at this
    linarith
  · rintro ⟨hx, hmin⟩ y
    by_cases hy : isCover n bandwidthBound z.val y
    · rw [vc_F_of_cover n z x hx, vc_F_of_cover n z y hy]; linarith [hmin y hy]
    · linarith [vc_cover_gt_not_cover n z x y hx hy]

/-- The optimum value is `-(minimum vertex cover size)`; in particular it is at least `-n`. -/
lemma vc_optimal_ge (hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  have := hopt (all_ones_bitstring n); rwa [vc_F_allOnes] at this

end BandwidthFacts

section WitnessFacts

variable (n : PNat) (x : Bitstring n)

/-- The witness is the edgeless graph: every bitstring is a cover. -/
lemma vc_witness_isCover : isCover n bandwidthBound (problemWitness n).val x := by
  intro e he
  simp [problemWitness, trivialInstance, BandwidthInstance.trivial] at he

lemma vc_witness_F : (problemClass n).F (problemWitness n) x = -(onemax x) :=
  vc_F_of_cover n _ x (vc_witness_isCover n x)

/-- On the witness the optimum is UNIQUE: the all-zeros string, with value 0. -/
lemma vc_witness_optimality :
    (∀ y : Bitstring n, (problemClass n).F (problemWitness n) y ≤ (problemClass n).F (problemWitness n) x)
      ↔ x = all_zeros_bitstring n := by
  constructor
  · intro h
    apply (onemax_eq_zero_iff x).mp
    apply le_antisymm _ (onemax_lb x)
    have := h (all_zeros_bitstring n)
    rw [vc_witness_F, vc_witness_F, onemax_all_zeros] at this
    linarith
  · rintro rfl y
    rw [vc_witness_F, vc_witness_F, onemax_all_zeros]; linarith [onemax_lb y]

/-- A point of intermediate fitness on the witness: one bit set gives value `-1`, strictly between
the optimum `0` and the all-ones value `-n` once `n ≥ 2`. -/
lemma vc_witness_F_flip_zero :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
  rw [vc_witness_F, onemax_flipBit_of_false _ _ (getBit_all_zeros n _), onemax_all_zeros]
  norm_num

end WitnessFacts

-- @problem_facts
-- THIS RUN'S PROBLEM IS MINIMUM VERTEX COVER ON GRAPHS OF BOUNDED BANDWIDTH, WITH A GRADED FITNESS.
-- The hidden instance z is a simple graph on the vertices `Fin n` all of whose edges `uv` satisfy
-- `|u - v| ≤ k` where k = `bandwidthBound`. A search point x : Bitstring n encodes a vertex set
-- (bit i set = vertex i chosen). We maximise, over x,
--   F z x := -((n + 1) * uncovered n bandwidthBound z x + onemax x)          (a real number)
-- where `uncovered n k z x : ℕ := (z.G.edgeFinset.filter (fun e => ¬ edgeCovered n x e)).card` is
-- the number of edges with NO chosen endpoint, `edgeCovered n x e := ∃ v ∈ e, getBit x v = true`,
-- and `onemax x` is the number of chosen vertices. So F minimises the pair
-- (uncovered edges, size) LEXICOGRAPHICALLY: one uncovered edge fewer beats any change in size
-- (since size ≤ n < n + 1), and among points with equally many uncovered edges the smaller wins.
-- `isCover n k z x := ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true` (decidable) holds iff
-- `uncovered = 0`; on covers F is minus the size. The class (`bandwidthClass n k`) has
--   indexType := BandwidthInstance n k         -- fields G, decAdj, bandwidth_le
--   Instances := Set.univ                     -- EVERY such instance qualifies
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   class BandwidthBound where k : ℕ
--   abbrev bandwidthBound [BandwidthBound] : ℕ := BandwidthBound.k
--   variable [BandwidthBound]
--   abbrev problemClass (n : PNat) := bandwidthClass n bandwidthBound
--   def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n bandwidthBound
--
-- THE PARAMETER k = `bandwidthBound`:
--  · k is ARBITRARY. It is a typeclass variable of the preamble, so every declaration you write that
--    mentions `problemClass n`, `problemWitness n` or `bandwidthBound` silently takes a
--    `[BandwidthBound]` argument and must hold for EVERY k. Nothing is known about k's value (it may
--    be 0, in which case there are no edges, or larger than n).
--  · Your declared runtime bound is still a function of n alone, but it MAY mention
--    `bandwidthBound`, e.g. `2 ^ bandwidthBound * n ^ 2`. In the beats-random-search theorem k is
--    fixed before n₀ is chosen, so n₀ may depend on k (a fixed-parameter bound f(k)·poly(n)).
--  · THE PROMISE IS USABLE BY THE ALGORITHM: unlike a hidden tree decomposition, the window
--    structure "edges only between vertices at distance ≤ k" is the SAME for every instance, so the
--    algorithm knows in advance (i) which pairs can be edges — only the ≈ k·n pairs (a, b) with
--    a < b ≤ a + k — and (ii) a path decomposition with bags {i, …, i+k}, over which an exact
--    vertex-cover dynamic programme runs in 2^(k+1)·n time with tables of at most 2^k entries
--    (partial covers of a prefix that agree on the last k vertices are interchangeable).
--  · In a proof about an instance z, the promise is
--      lemma vc_bandwidth  (u v) (h : z.val.G.Adj u v) : (v:ℕ) ≤ u + bandwidthBound
--      lemma vc_bandwidth' (u v) (h : z.val.G.Adj u v) : (u:ℕ) ≤ v + bandwidthBound
--      lemma vc_no_edge_far (u v) (h : (u:ℕ) + bandwidthBound < v) : ¬ z.val.G.Adj u v
--    and its counting consequences are
--      lemma vc_degree_le (v) : z.val.G.degree v ≤ 2 * bandwidthBound
--      lemma vc_card_edges_le : z.val.G.edgeFinset.card ≤ bandwidthBound * n
--      lemma vc_uncovered_le (x) : uncovered n bandwidthBound z.val x ≤ bandwidthBound * n
--    so F takes at most (n + 1) * (bandwidthBound * n + 1) distinct values on any instance.
--  · THE ALGORITHM IS BLACK-BOX: it observes only fitness values `(problemClass n).F z x`. The
--    graph is part of the HIDDEN instance and is available in the ANALYSIS only, never to
--    `query`/`step`. Adjacency is `z.val.G.Adj u v` (symmetric, irreflexive: `.symm`, `.ne`).
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE (all proved in the preamble, stated against `problemClass n`;
-- F abbreviates `(problemClass n).F` throughout this block):
--  · `(problemClass n).F z x` is DEFINITIONALLY `-((n + 1) * uncovered + onemax x)` (`bandwidthClass`
--    and `problemClass` are both `abbrev`s): `rfl` and `show` see through it, and
--      lemma vc_F_eq (n) (z) (x) : F z x = -(((n:ℝ) + 1) * (uncovered n bandwidthBound z.val x : ℝ) + onemax x)
--    is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
--    warning above).
--  · UNCOVERED vs COVER:
--      lemma vc_uncovered_eq_zero_iff : uncovered n bandwidthBound z.val x = 0 ↔ isCover n bandwidthBound z.val x
--      lemma vc_uncovered_pos_of_not_cover (h : ¬ isCover …) : 1 ≤ uncovered n bandwidthBound z.val x
--      lemma vc_uncovered_le_edges : uncovered n bandwidthBound z.val x ≤ z.val.G.edgeFinset.card
--    and the two branches of F:
--      lemma vc_F_of_cover     (h :   isCover n bandwidthBound z.val x) : F z x = -(onemax x)
--      lemma vc_F_of_not_cover (h : ¬ isCover n bandwidthBound z.val x) : F z x ≤ -((n:ℝ) + 1) - onemax x
--  · COVER-NESS WITHOUT Sym2:
--      lemma vc_isCover_iff (n) (z) (x) : isCover n bandwidthBound z.val x ↔
--          ∀ u v : Fin n, z.val.G.Adj u v → getBit x u = true ∨ getBit x v = true
--  · RANGE:  lemma vc_F_ub : F z x ≤ 0
--            lemma vc_F_lb : -(((n:ℝ) + 1) * (bandwidthBound * n) + n) ≤ F z x
--    Covers lie in [-n, 0]:          lemma vc_F_cover_ge      (h : isCover …)   : -n ≤ F z x
--    Non-covers lie below -n - 1:    lemma vc_F_not_cover_le  (h : ¬ isCover …) : F z x ≤ -n - 1
--    and the two regions are separated by at least 1:
--      lemma vc_cover_gt_not_cover (hx : isCover … x) (hy : ¬ isCover … y) : F z y + 1 ≤ F z x
--      lemma vc_isCover_iff_F_ge : isCover n bandwidthBound z.val x ↔ -(n:ℝ) ≤ F z x
--    So the Boolean `decide (F z x < -n)` is exactly "x is NOT a cover", for every x.
--  · THE GRADIENT (this is what distinguishes this fitness from a flat cover/non-cover split):
--      lemma vc_F_lt_of_uncovered_lt (h : uncovered … x < uncovered … y) : F z y < F z x
--        — fewer uncovered edges wins outright, whatever the two sizes;
--      lemma vc_F_lt_of_uncovered_eq_of_onemax_lt (hu : uncovered … x = uncovered … y)
--          (hs : onemax x < onemax y) : F z y < F z x
--        — equal uncovered count: smaller wins;
--      lemma vc_uncovered_le_of_F_le (h : F z x ≤ F z y) : uncovered … y ≤ uncovered … x
--        — accepting a fitness-no-worse point never increases the uncovered count;
--      lemma vc_uncovered_anti (hxy : ∀ i, getBit x i = true → getBit y i = true) :
--          uncovered … y ≤ uncovered … x
--        — choosing more vertices never uncovers an edge.
--  · LOCAL PROGRESS (single bit flips; `flipBit x u` toggles bit u):
--      lemma vc_uncovered_flip_lt (u v) (huv : z.val.G.Adj u v) (hu : getBit x u = false)
--          (hv : getBit x v = false) : uncovered … (flipBit x u) < uncovered … x
--      lemma vc_F_flip_gt_of_uncovered_edge (u v) (huv) (hu) (hv) : F z x < F z (flipBit x u)
--        — on a NON-cover, choosing an endpoint of an uncovered edge strictly improves F, so a
--          non-cover always has an improving 1-bit flip (in fact two, u and v);
--      lemma vc_isCover_flip_of_redundant (hx : isCover … x) (v)
--          (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) : isCover … (flipBit x v)
--      lemma vc_F_flip_redundant (hx : isCover … x) (v) (hv : getBit x v = true) (hnb) :
--          F z (flipBit x v) = F z x + 1
--        — on a COVER, dropping a chosen vertex whose neighbours are all chosen keeps a cover and
--          gains exactly 1. (A cover with no such vertex is a MINIMAL cover, which need not be a
--          MINIMUM one: the fitness landscape among covers has local optima.)
--      lemma onemax_flipBit_of_false (x) (i) (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
--      lemma onemax_flipBit_of_true  (x) (i) (h : getBit x i = true)  : onemax (flipBit x i) = onemax x - 1
--  · EXTREMES: the all-ones string is a cover of every instance, and the worst cover —
--      lemma vc_allOnes_isCover : isCover n bandwidthBound z.val (all_ones_bitstring n)
--      lemma vc_F_allOnes       : F z (all_ones_bitstring n) = -n
--    the all-zeros string leaves every edge uncovered —
--      lemma vc_uncovered_allZeros : uncovered … (all_zeros_bitstring n) = z.val.G.edgeFinset.card
--      lemma vc_F_allZeros         : F z (all_zeros_bitstring n) = -(((n:ℝ) + 1) * z.val.G.edgeFinset.card)
--  · OPTIMALITY: x is fitness-maximal iff it is a MINIMUM vertex cover —
--      lemma vc_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y, F z y ≤ F z x) ↔ isCover n bandwidthBound z.val x ∧
--                               ∀ y, isCover n bandwidthBound z.val y → onemax x ≤ onemax y
--    Its LEFT-hand side is exactly the `is_optimal` condition. The optimum is NOT unique in general
--    and there is no closed form for it; its VALUE is -(minimum cover size), hence
--      lemma vc_optimal_ge (hopt : ∀ y, F z y ≤ F z x) : -n ≤ F z x
--    Phrase correctness as "the query is fitness-maximal"; do not name a particular optimum.
--  · THE WITNESS `problemWitness n` is the EDGELESS graph (bandwidth 0 ≤ k). On it every bitstring
--    is a cover, F is -(onemax), and the optimum IS unique:
--      lemma vc_witness_isCover    (x) : isCover n bandwidthBound (problemWitness n).val x
--      lemma vc_witness_F          (x) : F (problemWitness n) x = -(onemax x)
--      lemma vc_witness_optimality (x) : (∀ y, F (problemWitness n) y ≤ F (problemWitness n) x)
--                                          ↔ x = all_zeros_bitstring n
--  · A POINT OF INTERMEDIATE FITNESS on the witness: one chosen vertex has value -1, strictly
--    between the optimum 0 and the all-ones value -n once n ≥ 2 —
--      lemma vc_witness_F_flip_zero :
--        F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
--  · HELPERS: `onemax_eq_zero_iff (x) : onemax x = 0 ↔ x = all_zeros_bitstring n`,
--    `onemax_le_sub_one_of_getBit_false (x) (v) (hv : getBit x v = false) : onemax x ≤ n - 1`,
--    `vc_exists_false_of_not_cover (h : ¬ isCover …) : ∃ v, getBit x v = false`,
--    `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`,
--    plus the library's `onemax_lb`, `onemax_ub`, `onemax_all_ones`, `onemax_all_zeros`.
