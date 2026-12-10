-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- Problem card for Minimum Vertex Cover on WELL-COVERED graphs, with the GRADED (lexicographic)
fitness of Kratsch & Neumann.

Run with

  PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=well_covered_vertex_cover ./goedel-human.sh

A graph is WELL-COVERED (Plummer 1970) if all its maximal independent sets have the same size;
equivalently, every MINIMAL vertex cover is a MINIMUM one. Unlike the bandwidth and treewidth cards,
the promise here is not a structural parameter of the instance but a PREDICATE ON THE WHOLE CLASS:
`Instances` is the set of well-covered graphs rather than `Set.univ`, and there is no `k`.

WHAT THE PROMISE BUYS. Under the graded fitness
  F z x = -((n+1) · #(edges with no chosen endpoint) + #(chosen vertices))
a search point fails to be optimal for exactly one of two reasons, and the promise closes the
second:
  · x is NOT A COVER — then some edge has both endpoints unchosen, and choosing either endpoint
    strictly reduces the uncovered count, which dominates the objective;
  · x IS A COVER but not of minimum size — then x is not MINIMAL (that is the promise, in
    contrapositive form), so some chosen vertex can be dropped while keeping a cover, and F rises
    by exactly 1.
So on a well-covered instance the single-bit-flip landscape has NO local optima: from every
non-optimal point some one-bit flip strictly improves F. On a general graph the second case fails
— a minimal cover need not be minimum — and that is precisely the gap this class removes. Nothing
else changes: the objective, its range, and its gradient are identical to the bandwidth card's.

THAT LAST SENTENCE IS NOT IN THE SPLICED SECTIONS, AND DELIBERATELY SO. Both halves of it are
supplied as separate facts, but their combination is withheld: "some one-bit flip always improves
F" is a verdict on which search strategy works, and stating it would settle the algorithm design
instead of easing the proof route. Contrast the bandwidth card, which at the same fork tells the
model the opposite — that the landscape among covers HAS local optima — and thereby forces a real
design decision. If a future edit is tempted to add the combined lemma back for convenience, this
is the reason not to. (Only text after the first `-- @<section>` header is spliced, so everything
in this header comment is for human readers.)

RECOGNISING the class is co-NP-hard (Chvátal & Slater; Sanyal & Shah), but that is irrelevant to a
black-box algorithm, which never tests the promise — it only exploits it. An algorithm that is
correct on this class need not, and cannot cheaply, verify that it has been handed a member of it.

COUNTING. With no degree or bandwidth bound, the only edge bound is the trivial one, so the
uncovered count ranges over 0 … n², not 0 … k·n. Any potential normalised by the uncovered count
therefore carries an n² rather than a k·n, which is where the cubic rather than quadratic runtime
bound comes from. The true expected time for a reasonable heuristic is O(n log n); the gap is an
artefact of additive drift, and a multiplicative drift theorem would close it.
-/

-- @problem_imports
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- @problem_binding

open SimpleGraph

/-- A vertex cover instance on `n` vertices.  The decidability of adjacency is carried as a field
so that `edgeFinset` and the cover check are computable. -/
structure WellCoveredInstance (n : PNat) where
  G : SimpleGraph (Fin n)
  -- Deliberately an explicit field, not `[decAdj : …]` (see the vertex_cover card for why).
  decAdj : DecidableRel G.Adj

attribute [instance] WellCoveredInstance.decAdj

/-- An edge `e` is covered by `x` if one of its endpoints is chosen. -/
def edgeCovered (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Prop :=
  ∃ v ∈ e, getBit x v = true

instance (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Decidable (edgeCovered n x e) := by
  unfold edgeCovered; infer_instance

/-- The number of edges of the instance with NO chosen endpoint. -/
def uncovered (n : PNat) (z : WellCoveredInstance n) (x : Bitstring n) : ℕ :=
  (z.G.edgeFinset.filter (fun e => ¬ edgeCovered n x e)).card

/-- `x` encodes a vertex set (bit `i` set means vertex `i` is chosen); it is a vertex cover if
every edge of the instance has a chosen endpoint. -/
def isCover (n : PNat) (z : WellCoveredInstance n) (x : Bitstring n) : Prop :=
  ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true

instance (n : PNat) (z : WellCoveredInstance n) (x : Bitstring n) :
    Decidable (isCover n z x) := by
  unfold isCover; infer_instance

/-- A cover from which no single chosen vertex can be dropped.  For vertex cover this coincides
with inclusion-minimality: covers are upward closed, so if a proper subset of `x` is a cover then
already some single-vertex removal from `x` is. -/
def IsMinimalCover (n : PNat) (z : WellCoveredInstance n) (x : Bitstring n) : Prop :=
  isCover n z x ∧ ∀ v : Fin n, getBit x v = true → ¬ isCover n z (flipBit x v)

/-- THE PROMISE: every minimal cover is minimum.  This is Plummer's well-coveredness, stated on
the cover side rather than the independent-set side. -/
def WellCovered (n : PNat) (z : WellCoveredInstance n) : Prop :=
  ∀ x : Bitstring n, IsMinimalCover n z x → ∀ y : Bitstring n, isCover n z y → onemax x ≤ onemax y

/-- The edgeless graph; witnesses that the class is nonempty. -/
def WellCoveredInstance.trivial (n : PNat) : WellCoveredInstance n where
  G := ⊥
  decAdj := fun _ _ => isFalse (fun h => h)

lemma isCover_trivial (n : PNat) (x : Bitstring n) :
    isCover n (WellCoveredInstance.trivial n) x := by
  intro e he
  simp [WellCoveredInstance.trivial] at he

/-- The edgeless graph is well covered: its only minimal cover is the empty one. -/
lemma trivial_wellCovered (n : PNat) : WellCovered n (WellCoveredInstance.trivial n) := by
  intro x hx y _
  have hzero : x = all_zeros_bitstring n := by
    apply (bitstring_ext_iff x _).mp
    intro i
    rw [getBit_all_zeros]
    by_contra hi
    have hi' : getBit x i = true := by simpa using hi
    exact hx.2 i hi' (isCover_trivial n _)
  rw [hzero, onemax_all_zeros]
  exact onemax_lb y

/-- The graded vertex-cover objective on well-covered graphs: minimise `(uncovered edges, size)`
lexicographically, encoded as the single real `-((n+1)·uncovered + size)`. -/
abbrev wellCoveredClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := WellCoveredInstance n
  Instances := {z | WellCovered n z}
  nonempty := ⟨WellCoveredInstance.trivial n, trivial_wellCovered n⟩
  F z x := -(((n : ℝ) + 1) * (uncovered n z x : ℝ) + onemax x)
  measurable := fun _ _ _ => trivial

def trivialInstance (n : PNat) : (wellCoveredClass n).Instances :=
  ⟨WellCoveredInstance.trivial n, trivial_wellCovered n⟩

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.  Unlike the bandwidth and treewidth cards there is NO extra
-- parameter here — the promise is a predicate cutting out `Instances`, not a number.
abbrev problemClass (n : PNat) := wellCoveredClass n

/-- The edgeless graph. -/
def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n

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

section WellCoveredFacts

variable (n : PNat) (z : (problemClass n).Instances) (x y : Bitstring n)

-- ---------------------------------------------------------------------------------------------
-- The well-covered promise.
-- ---------------------------------------------------------------------------------------------

/-- THE PROMISE, as carried by membership in `Instances`. -/
lemma wc_wellCovered : WellCovered n z.val := z.property

/-- Every minimal cover is minimum. -/
lemma wc_minimal_isMinimum (hx : IsMinimalCover n z.val x) (hy : isCover n z.val y) :
    onemax x ≤ onemax y :=
  z.property x hx y hy

/-- THE PROMISE IN THE FORM THE ANALYSIS USES: a cover that is not of minimum size is not minimal,
so some chosen vertex can be dropped while keeping a cover.  On a general graph this is FALSE. -/
lemma wc_exists_removable_of_not_minimum (hx : isCover n z.val x)
    (hnm : ¬ ∀ y : Bitstring n, isCover n z.val y → onemax x ≤ onemax y) :
    ∃ v : Fin n, getBit x v = true ∧ isCover n z.val (flipBit x v) := by
  by_contra hcon
  push_neg at hcon
  exact hnm (fun y hy => z.property x ⟨hx, fun v hv => hcon v hv⟩ y hy)

-- ---------------------------------------------------------------------------------------------
-- Counting: the trivial edge bound is all there is.
-- ---------------------------------------------------------------------------------------------

lemma wc_degree_le (v : Fin n) : z.val.G.degree v ≤ n := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simpa using Finset.card_le_univ (z.val.G.neighborFinset v)

/-- A graph on `n` vertices has at most `n²` edges. -/
lemma wc_card_edges_le : z.val.G.edgeFinset.card ≤ n * n := by
  have h := z.val.G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : Fin n, z.val.G.degree v ≤ ∑ _v : Fin n, (n : ℕ) :=
    Finset.sum_le_sum (fun v _ => wc_degree_le n z v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : 2 * z.val.G.edgeFinset.card ≤ (n : ℕ) * n := h ▸ h2
  exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) h3

-- ---------------------------------------------------------------------------------------------
-- The objective.
-- ---------------------------------------------------------------------------------------------

/-- The objective, unfolded. `wellCoveredClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma wc_F_eq : (problemClass n).F z x
    = -(((n : ℝ) + 1) * (uncovered n z.val x : ℝ) + onemax x) := rfl

/-- No uncovered edge ↔ cover. -/
lemma wc_uncovered_eq_zero_iff :
    uncovered n z.val x = 0 ↔ isCover n z.val x := by
  unfold uncovered isCover edgeCovered
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [not_not]

lemma wc_uncovered_pos_of_not_cover (h : ¬ isCover n z.val x) :
    1 ≤ uncovered n z.val x := by
  have := (not_iff_not.mpr (wc_uncovered_eq_zero_iff n z x)).mpr h
  omega

/-- Every point has at most `|E|` uncovered edges … -/
lemma wc_uncovered_le_edges : uncovered n z.val x ≤ z.val.G.edgeFinset.card :=
  Finset.card_filter_le _ _

/-- … and hence at most `n²`. -/
lemma wc_uncovered_le : uncovered n z.val x ≤ n * n :=
  le_trans (wc_uncovered_le_edges n z x) (wc_card_edges_le n z)

/-- On a cover the objective is minus the size. -/
lemma wc_F_of_cover (h : isCover n z.val x) :
    (problemClass n).F z x = -(onemax x) := by
  rw [wc_F_eq, (wc_uncovered_eq_zero_iff n z x).mpr h]; simp

/-- On a non-cover the objective is at most `-(n+1) - size`. -/
lemma wc_F_of_not_cover (h : ¬ isCover n z.val x) :
    (problemClass n).F z x ≤ -((n : ℝ) + 1) - onemax x := by
  rw [wc_F_eq]
  have h1 : (1 : ℝ) ≤ (uncovered n z.val x : ℝ) := by
    exact_mod_cast wc_uncovered_pos_of_not_cover n z x h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith

/-- A non-cover has an UNCOVERED EDGE: two adjacent vertices, neither of them chosen. -/
lemma wc_exists_uncovered_edge_of_not_cover (h : ¬ isCover n z.val x) :
    ∃ u v : Fin n, z.val.G.Adj u v ∧ getBit x u = false ∧ getBit x v = false := by
  unfold isCover at h
  push_neg at h
  obtain ⟨e, he, hne⟩ := h
  revert he hne
  induction e using Sym2.ind with
  | _ a b =>
    intro he hne
    refine ⟨a, b, (SimpleGraph.mem_edgeSet _).mp (SimpleGraph.mem_edgeFinset.mp he), ?_, ?_⟩
    · simpa using hne a (Sym2.mem_mk_left a b)
    · simpa using hne b (Sym2.mem_mk_right a b)

/-- A non-cover has a vertex with bit `false`. -/
lemma wc_exists_false_of_not_cover (h : ¬ isCover n z.val x) :
    ∃ v : Fin n, getBit x v = false := by
  obtain ⟨u, _, _, hu, _⟩ := wc_exists_uncovered_edge_of_not_cover n z x h
  exact ⟨u, hu⟩

lemma wc_F_ub : (problemClass n).F z x ≤ 0 := by
  rw [wc_F_eq]
  have hu : (0 : ℝ) ≤ (uncovered n z.val x : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1) hu
  linarith [onemax_lb x]

lemma wc_F_lb : -(((n : ℝ) + 1) * ((n : ℝ) * n) + n) ≤ (problemClass n).F z x := by
  rw [wc_F_eq]
  have hu : (uncovered n z.val x : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast wc_uncovered_le n z x
  have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [onemax_ub x]

lemma wc_F_cover_ge (h : isCover n z.val x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  rw [wc_F_of_cover n z x h]; linarith [onemax_ub x]

lemma wc_F_not_cover_le (h : ¬ isCover n z.val x) :
    (problemClass n).F z x ≤ -(n : ℝ) - 1 := by
  linarith [wc_F_of_not_cover n z x h, onemax_lb x]

/-- Every cover beats every non-cover, with a gap of at least 1. -/
lemma wc_cover_gt_not_cover (hx : isCover n z.val x) (hy : ¬ isCover n z.val y) :
    (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
  linarith [wc_F_cover_ge n z x hx, wc_F_not_cover_le n z y hy]

/-- Cover-ness is READABLE OFF THE FITNESS: `x` is a cover iff `F z x ≥ -n`. -/
lemma wc_isCover_iff_F_ge : isCover n z.val x ↔ -(n : ℝ) ≤ (problemClass n).F z x := by
  constructor
  · exact wc_F_cover_ge n z x
  · intro h
    by_contra hx
    linarith [wc_F_not_cover_le n z x hx]

-- ---------------------------------------------------------------------------------------------
-- The gradient: lexicographic comparison and local progress.
-- ---------------------------------------------------------------------------------------------

/-- Fewer uncovered edges wins OUTRIGHT, whatever the two sizes are. -/
lemma wc_F_lt_of_uncovered_lt (h : uncovered n z.val x < uncovered n z.val y) :
    (problemClass n).F z y < (problemClass n).F z x := by
  rw [wc_F_eq, wc_F_eq]
  have h1 : (uncovered n z.val x : ℝ) + 1 ≤ (uncovered n z.val y : ℝ) := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith [onemax_lb y, onemax_ub x]

/-- Among points with equally many uncovered edges, the smaller one wins. -/
lemma wc_F_lt_of_uncovered_eq_of_onemax_lt
    (hu : uncovered n z.val x = uncovered n z.val y) (hs : onemax x < onemax y) :
    (problemClass n).F z y < (problemClass n).F z x := by
  rw [wc_F_eq, wc_F_eq, hu]; linarith

/-- Conversely, a fitness-no-worse point has no more uncovered edges. -/
lemma wc_uncovered_le_of_F_le (h : (problemClass n).F z x ≤ (problemClass n).F z y) :
    uncovered n z.val y ≤ uncovered n z.val x := by
  by_contra hc
  push_neg at hc
  exact absurd h (not_le.mpr (wc_F_lt_of_uncovered_lt n z x y hc))

/-- Choosing more vertices never uncovers an edge. -/
lemma wc_uncovered_anti (hxy : ∀ i, getBit x i = true → getBit y i = true) :
    uncovered n z.val y ≤ uncovered n z.val x := by
  unfold uncovered edgeCovered
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  refine ⟨he.1, fun hc => he.2 ?_⟩
  obtain ⟨v, hv, hvx⟩ := hc
  exact ⟨v, hv, hxy v hvx⟩

/-- LOCAL PROGRESS ON A NON-COVER: choosing an endpoint of an uncovered edge strictly reduces the
number of uncovered edges. -/
lemma wc_uncovered_flip_lt (u v : Fin n) (huv : z.val.G.Adj u v)
    (hu : getBit x u = false) (hv : getBit x v = false) :
    uncovered n z.val (flipBit x u) < uncovered n z.val x := by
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

/-- LOCAL PROGRESS ON A NON-COVER, in fitness terms. -/
lemma wc_F_flip_gt_of_uncovered_edge (u v : Fin n) (huv : z.val.G.Adj u v)
    (hu : getBit x u = false) (hv : getBit x v = false) :
    (problemClass n).F z x < (problemClass n).F z (flipBit x u) :=
  wc_F_lt_of_uncovered_lt n z (flipBit x u) x (wc_uncovered_flip_lt n z x u v huv hu hv)

/-- Cover-ness in terms of adjacency (no `Sym2` bookkeeping needed downstream). -/
lemma wc_isCover_iff :
    isCover n z.val x ↔
      ∀ u v : Fin n, z.val.G.Adj u v → getBit x u = true ∨ getBit x v = true := by
  unfold isCover
  constructor
  · intro h u v huv
    obtain ⟨w, hw, hwx⟩ :=
      h s(u, v) (SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr huv))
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
lemma wc_isCover_flip_of_redundant (hx : isCover n z.val x) (v : Fin n)
    (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) :
    isCover n z.val (flipBit x v) := by
  rw [wc_isCover_iff] at hx ⊢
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

/-- … and raises `F` by exactly 1.  Stated for any vertex whose removal keeps a cover, which is
what `wc_exists_removable_of_not_minimum` hands you. -/
lemma wc_F_flip_removable (hx : isCover n z.val x) (v : Fin n) (hv : getBit x v = true)
    (hcov : isCover n z.val (flipBit x v)) :
    (problemClass n).F z (flipBit x v) = (problemClass n).F z x + 1 := by
  rw [wc_F_of_cover n z _ hcov, wc_F_of_cover n z x hx, onemax_flipBit_of_true x v hv]
  ring

lemma wc_F_flip_redundant (hx : isCover n z.val x) (v : Fin n) (hv : getBit x v = true)
    (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) :
    (problemClass n).F z (flipBit x v) = (problemClass n).F z x + 1 :=
  wc_F_flip_removable n z x hx v hv (wc_isCover_flip_of_redundant n z x hx v hnb)

-- ---------------------------------------------------------------------------------------------
-- Extremes and optimality.
-- ---------------------------------------------------------------------------------------------

/-- The all-ones string is a cover of every instance. -/
lemma wc_allOnes_isCover : isCover n z.val (all_ones_bitstring n) := by
  intro e _
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, hu, getBit_all_ones n u⟩

lemma wc_F_allOnes : (problemClass n).F z (all_ones_bitstring n) = -(n : ℝ) := by
  rw [wc_F_of_cover n z _ (wc_allOnes_isCover n z), onemax_all_ones]

/-- The all-zeros string leaves every edge uncovered. -/
lemma wc_uncovered_allZeros :
    uncovered n z.val (all_zeros_bitstring n) = z.val.G.edgeFinset.card := by
  unfold uncovered edgeCovered
  congr 1
  apply Finset.filter_true_of_mem
  intro e _ hc
  obtain ⟨w, _, hwx⟩ := hc
  rw [getBit_all_zeros] at hwx
  exact absurd hwx Bool.false_ne_true

lemma wc_F_allZeros :
    (problemClass n).F z (all_zeros_bitstring n)
      = -(((n : ℝ) + 1) * (z.val.G.edgeFinset.card : ℝ)) := by
  rw [wc_F_eq, wc_uncovered_allZeros, onemax_all_zeros]; ring

/-- OPTIMALITY: `x` is fitness-maximal iff it is a vertex cover of minimum size. -/
lemma wc_optimality :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ isCover n z.val x ∧
          ∀ y : Bitstring n, isCover n z.val y → onemax x ≤ onemax y := by
  constructor
  · intro h
    have hx : isCover n z.val x := by
      by_contra hx
      have h1 := h (all_ones_bitstring n)
      rw [wc_F_allOnes] at h1
      linarith [wc_F_not_cover_le n z x hx]
    refine ⟨hx, fun y hy => ?_⟩
    have := h y
    rw [wc_F_of_cover n z x hx, wc_F_of_cover n z y hy] at this
    linarith
  · rintro ⟨hx, hmin⟩ y
    by_cases hy : isCover n z.val y
    · rw [wc_F_of_cover n z x hx, wc_F_of_cover n z y hy]; linarith [hmin y hy]
    · linarith [wc_cover_gt_not_cover n z x y hx hy]

/-- The optimum value is `-(minimum vertex cover size)`; in particular it is at least `-n`. -/
lemma wc_optimal_ge (hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  have := hopt (all_ones_bitstring n); rwa [wc_F_allOnes] at this

-- DELIBERATELY NOT PROVIDED: the combination of the two local-progress facts above into
-- "from every non-optimal point SOME one-bit flip strictly improves F". That statement is true on
-- this class (and false on general graphs), but it is a verdict on which SEARCH STRATEGY works,
-- not a fact about the objective, and handing it over would decide the algorithm design rather
-- than ease the proof route. Its ingredients are all here — `wc_exists_uncovered_edge_of_not_cover`
-- and `wc_F_flip_gt_of_uncovered_edge` for the non-cover case,
-- `wc_exists_removable_of_not_minimum` and `wc_F_flip_removable` for the cover case, and
-- `wc_optimality` to split on — so a design that wants it can assemble it in a few lines.

end WellCoveredFacts

section WitnessFacts

variable (n : PNat) (x : Bitstring n)

/-- The witness is the edgeless graph: every bitstring is a cover. -/
lemma wc_witness_isCover : isCover n (problemWitness n).val x := isCover_trivial n x

lemma wc_witness_F : (problemClass n).F (problemWitness n) x = -(onemax x) :=
  wc_F_of_cover n _ x (wc_witness_isCover n x)

/-- On the witness the optimum is UNIQUE: the all-zeros string, with value 0. -/
lemma wc_witness_optimality :
    (∀ y : Bitstring n, (problemClass n).F (problemWitness n) y
        ≤ (problemClass n).F (problemWitness n) x)
      ↔ x = all_zeros_bitstring n := by
  constructor
  · intro h
    apply (onemax_eq_zero_iff x).mp
    apply le_antisymm _ (onemax_lb x)
    have := h (all_zeros_bitstring n)
    rw [wc_witness_F, wc_witness_F, onemax_all_zeros] at this
    linarith
  · rintro rfl y
    rw [wc_witness_F, wc_witness_F, onemax_all_zeros]; linarith [onemax_lb y]

/-- A point of intermediate fitness on the witness: one bit set gives value `-1`, strictly between
the optimum `0` and the all-ones value `-n` once `n ≥ 2`. -/
lemma wc_witness_F_flip_zero :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
  rw [wc_witness_F, onemax_flipBit_of_false _ _ (getBit_all_zeros n _), onemax_all_zeros]
  norm_num

end WitnessFacts

-- @problem_facts
-- THIS RUN'S PROBLEM IS MINIMUM VERTEX COVER ON WELL-COVERED GRAPHS, WITH A GRADED FITNESS.
-- The hidden instance z is a simple graph on the vertices `Fin n` that is WELL COVERED (Plummer
-- 1970): all its maximal independent sets have the same size, equivalently every MINIMAL vertex
-- cover is a MINIMUM one. A search point x : Bitstring n encodes a vertex set (bit i set = vertex
-- i chosen). We maximise, over x,
--   F z x := -((n + 1) * uncovered n z x + onemax x)                          (a real number)
-- where `uncovered n z x : ℕ := (z.G.edgeFinset.filter (fun e => ¬ edgeCovered n x e)).card` is
-- the number of edges with NO chosen endpoint, `edgeCovered n x e := ∃ v ∈ e, getBit x v = true`,
-- and `onemax x` is the number of chosen vertices. So F minimises the pair
-- (uncovered edges, size) LEXICOGRAPHICALLY: one uncovered edge fewer beats any change in size
-- (since size ≤ n < n + 1), and among points with equally many uncovered edges the smaller wins.
-- `isCover n z x := ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true` (decidable) holds iff
-- `uncovered = 0`; on covers F is minus the size. The class (`wellCoveredClass n`) has
--   indexType := WellCoveredInstance n         -- fields G, decAdj
--   Instances := {z | WellCovered n z}         -- NOT `Set.univ`: see THE PROMISE below
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := wellCoveredClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n
-- There is NO extra parameter and NO extra typeclass: unlike the bandwidth and treewidth cards the
-- promise is a PREDICATE CUTTING OUT `Instances`, not a number, so `n` really is the only argument.
--
-- THE PROMISE — WELL-COVEREDNESS:
--  · It is carried by MEMBERSHIP in `Instances`, so it arrives with the instance rather than as a
--    field: for `z : (problemClass n).Instances`, `z.property : WellCovered n z.val`, where
--      def IsMinimalCover n z x : Prop :=
--        isCover n z x ∧ ∀ v : Fin n, getBit x v = true → ¬ isCover n z (flipBit x v)
--      def WellCovered n z : Prop :=
--        ∀ x, IsMinimalCover n z x → ∀ y, isCover n z y → onemax x ≤ onemax y
--    (`IsMinimalCover` is single-vertex-removal minimality, which for vertex cover is the same as
--    inclusion-minimality: covers are upward closed.) The packaged forms are
--      lemma wc_wellCovered (n) (z) : WellCovered n z.val
--      lemma wc_minimal_isMinimum (x y) (hx : IsMinimalCover n z.val x) (hy : isCover n z.val y) :
--        onemax x ≤ onemax y
--  · THE FORM THE ANALYSIS ACTUALLY USES is the contrapositive — "a cover that is not minimum is
--    not minimal, hence has a droppable vertex":
--      lemma wc_exists_removable_of_not_minimum (x)
--          (hx : isCover n z.val x)
--          (hnm : ¬ ∀ y, isCover n z.val y → onemax x ≤ onemax y) :
--        ∃ v : Fin n, getBit x v = true ∧ isCover n z.val (flipBit x v)
--    ON A GENERAL GRAPH THIS IS FALSE (a minimal cover need not be minimum), and it is the whole
--    content of the class. Everything else about the objective is identical to plain vertex cover.
--  · RECOGNISING the class is co-NP-hard. This costs the ALGORITHM nothing: it is black-box, never
--    tests the promise, and only ever exploits it through the facts above.
--
-- COUNTING. There is no degree or bandwidth bound here, so the only edge bound is the trivial one:
--      lemma wc_degree_le (v) : z.val.G.degree v ≤ n
--      lemma wc_card_edges_le : z.val.G.edgeFinset.card ≤ n * n
--      lemma wc_uncovered_le (x) : uncovered n z.val x ≤ n * n
-- so the uncovered count ranges over 0 … n², not 0 … k·n as in the bandwidth card. F takes at most
-- (n + 1) * (n * n + 1) distinct values on any instance.
--
-- THE ALGORITHM IS BLACK-BOX: it observes only fitness values `(problemClass n).F z x`. The graph
-- is part of the HIDDEN instance and is available in the ANALYSIS only, never to `query`/`step`.
-- Adjacency is `z.val.G.Adj u v` (symmetric, irreflexive: `.symm`, `.ne`).
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE (all proved in the preamble, stated against `problemClass n`;
-- F abbreviates `(problemClass n).F` throughout this block):
--  · `(problemClass n).F z x` is DEFINITIONALLY `-((n + 1) * uncovered + onemax x)`
--    (`wellCoveredClass` and `problemClass` are both `abbrev`s): `rfl` and `show` see through it, and
--      lemma wc_F_eq (n) (z) (x) : F z x = -(((n:ℝ) + 1) * (uncovered n z.val x : ℝ) + onemax x)
--    is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
--    warning above).
--  · UNCOVERED vs COVER:
--      lemma wc_uncovered_eq_zero_iff : uncovered n z.val x = 0 ↔ isCover n z.val x
--      lemma wc_uncovered_pos_of_not_cover (h : ¬ isCover …) : 1 ≤ uncovered n z.val x
--      lemma wc_uncovered_le_edges : uncovered n z.val x ≤ z.val.G.edgeFinset.card
--    and the two branches of F:
--      lemma wc_F_of_cover     (h :   isCover n z.val x) : F z x = -(onemax x)
--      lemma wc_F_of_not_cover (h : ¬ isCover n z.val x) : F z x ≤ -((n:ℝ) + 1) - onemax x
--  · COVER-NESS WITHOUT Sym2:
--      lemma wc_isCover_iff (n) (z) (x) : isCover n z.val x ↔
--          ∀ u v : Fin n, z.val.G.Adj u v → getBit x u = true ∨ getBit x v = true
--  · RANGE:  lemma wc_F_ub : F z x ≤ 0
--            lemma wc_F_lb : -(((n:ℝ) + 1) * (n * n) + n) ≤ F z x
--    Covers lie in [-n, 0]:          lemma wc_F_cover_ge      (h : isCover …)   : -n ≤ F z x
--    Non-covers lie below -n - 1:    lemma wc_F_not_cover_le  (h : ¬ isCover …) : F z x ≤ -n - 1
--    and the two regions are separated by at least 1:
--      lemma wc_cover_gt_not_cover (hx : isCover … x) (hy : ¬ isCover … y) : F z y + 1 ≤ F z x
--      lemma wc_isCover_iff_F_ge : isCover n z.val x ↔ -(n:ℝ) ≤ F z x
--    So the Boolean `decide (F z x < -n)` is exactly "x is NOT a cover", for every x.
--  · THE GRADIENT:
--      lemma wc_F_lt_of_uncovered_lt (h : uncovered … x < uncovered … y) : F z y < F z x
--        — fewer uncovered edges wins outright, whatever the two sizes;
--      lemma wc_F_lt_of_uncovered_eq_of_onemax_lt (hu : uncovered … x = uncovered … y)
--          (hs : onemax x < onemax y) : F z y < F z x
--        — equal uncovered count: smaller wins;
--      lemma wc_uncovered_le_of_F_le (h : F z x ≤ F z y) : uncovered … y ≤ uncovered … x
--        — accepting a fitness-no-worse point never increases the uncovered count;
--      lemma wc_uncovered_anti (hxy : ∀ i, getBit x i = true → getBit y i = true) :
--          uncovered … y ≤ uncovered … x
--        — choosing more vertices never uncovers an edge.
--  · LOCAL PROGRESS (single bit flips; `flipBit x u` toggles bit u):
--      lemma wc_exists_uncovered_edge_of_not_cover (h : ¬ isCover … x) :
--        ∃ u v, z.val.G.Adj u v ∧ getBit x u = false ∧ getBit x v = false
--      lemma wc_uncovered_flip_lt (u v) (huv : z.val.G.Adj u v) (hu : getBit x u = false)
--          (hv : getBit x v = false) : uncovered … (flipBit x u) < uncovered … x
--      lemma wc_F_flip_gt_of_uncovered_edge (u v) (huv) (hu) (hv) : F z x < F z (flipBit x u)
--        — on a NON-cover, choosing an endpoint of an uncovered edge strictly improves F;
--      lemma wc_F_flip_removable (hx : isCover … x) (v) (hv : getBit x v = true)
--          (hcov : isCover n z.val (flipBit x v)) : F z (flipBit x v) = F z x + 1
--        — dropping a vertex whose removal keeps a cover gains exactly 1;
--      lemma wc_isCover_flip_of_redundant (hx : isCover … x) (v)
--          (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) : isCover … (flipBit x v)
--      lemma wc_F_flip_redundant (hx) (v) (hv : getBit x v = true) (hnb) :
--          F z (flipBit x v) = F z x + 1
--        — the same gain from the purely local sufficient condition "all neighbours chosen", which
--          needs no promise. Use whichever of the two is in reach.
--      lemma onemax_flipBit_of_false (x) (i) (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
--      lemma onemax_flipBit_of_true  (x) (i) (h : getBit x i = true)  : onemax (flipBit x i) = onemax x - 1
--  · EXTREMES: the all-ones string is a cover of every instance, and the worst cover —
--      lemma wc_allOnes_isCover : isCover n z.val (all_ones_bitstring n)
--      lemma wc_F_allOnes       : F z (all_ones_bitstring n) = -n
--    the all-zeros string leaves every edge uncovered —
--      lemma wc_uncovered_allZeros : uncovered … (all_zeros_bitstring n) = z.val.G.edgeFinset.card
--      lemma wc_F_allZeros         : F z (all_zeros_bitstring n) = -(((n:ℝ) + 1) * z.val.G.edgeFinset.card)
--  · OPTIMALITY: x is fitness-maximal iff it is a MINIMUM vertex cover —
--      lemma wc_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y, F z y ≤ F z x) ↔ isCover n z.val x ∧
--                               ∀ y, isCover n z.val y → onemax x ≤ onemax y
--    Its LEFT-hand side is exactly the `is_optimal` condition. The optimum is NOT unique in general
--    and there is no closed form for it; its VALUE is -(minimum cover size), hence
--      lemma wc_optimal_ge (hopt : ∀ y, F z y ≤ F z x) : -n ≤ F z x
--    Phrase correctness as "the query is fitness-maximal"; do not name a particular optimum. Note
--    that well-coveredness does NOT make the optimum unique or computable in closed form — it makes
--    the SEARCH easy, not the ANSWER known.
--  · THE WITNESS `problemWitness n` is the EDGELESS graph (well covered: its only minimal cover is
--    the empty one). On it every bitstring is a cover, F is -(onemax), and the optimum IS unique:
--      lemma wc_witness_isCover    (x) : isCover n (problemWitness n).val x
--      lemma wc_witness_F          (x) : F (problemWitness n) x = -(onemax x)
--      lemma wc_witness_optimality (x) : (∀ y, F (problemWitness n) y ≤ F (problemWitness n) x)
--                                          ↔ x = all_zeros_bitstring n
--  · A POINT OF INTERMEDIATE FITNESS on the witness: one chosen vertex has value -1, strictly
--    between the optimum 0 and the all-ones value -n once n ≥ 2 —
--      lemma wc_witness_F_flip_zero :
--        F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
--  · HELPERS: `onemax_eq_zero_iff (x) : onemax x = 0 ↔ x = all_zeros_bitstring n`,
--    `onemax_le_sub_one_of_getBit_false (x) (v) (hv : getBit x v = false) : onemax x ≤ n - 1`,
--    `wc_exists_false_of_not_cover (h : ¬ isCover …) : ∃ v, getBit x v = false`,
--    `isCover_trivial (n) (x) : isCover n (WellCoveredInstance.trivial n) x`,
--    `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`,
--    plus the library's `onemax_lb`, `onemax_ub`, `onemax_all_ones`, `onemax_all_zeros`.
