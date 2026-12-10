-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- Problem card for Vertex Cover

Start as follows


 Run the following command

  PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=vertex_cover ./goedel-human.sh

Read instructions from stdout and respond via stdin to the script followed by END on a single line. Ignore lines starting with [memwatch]. Do not read any local files. Keep on working until the script finishes.



-/


-- @problem_imports
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Combinatorics.SimpleGraph.Finite

-- @problem_binding

open SimpleGraph

/-- The syntax tree of a *nice* tree decomposition, read from the root.  The bags are not stored;
they are computed by `bag`, and `WF` says when the tree is a genuine tree decomposition. -/
inductive NiceTree (V : Type*) : Type _
  | leaf
  | intro (v : V) (T : NiceTree V)
  | forget (v : V) (T : NiceTree V)
  | join (T₁ T₂ : NiceTree V)
  deriving DecidableEq

namespace NiceTree

variable {V : Type*} [DecidableEq V]

/-- The bag at the root. -/
def bag : NiceTree V → Finset V
  | leaf => ∅
  | intro v T => insert v T.bag
  | forget v T => T.bag.erase v
  | join T₁ _ => T₁.bag

/-- Every vertex occurring in some bag of the tree. -/
def seen : NiceTree V → Finset V
  | leaf => ∅
  | intro v T => insert v T.seen
  | forget _ T => T.seen
  | join T₁ T₂ => T₁.seen ∪ T₂.seen

/-- Well-formedness: `forget` only removes a vertex that is present, `intro` never re-introduces
a vertex (this gives the connectivity condition), and the children of a `join` have the same bag
and share vertices only through that bag. -/
def WF : NiceTree V → Prop
  | leaf => True
  | intro v T => v ∉ T.seen ∧ T.WF
  | forget v T => v ∈ T.bag ∧ T.WF
  | join T₁ T₂ => T₁.bag = T₂.bag ∧ T₁.seen ∩ T₂.seen ⊆ T₁.bag ∧ T₁.WF ∧ T₂.WF

def decWF : (T : NiceTree V) → Decidable T.WF
  | leaf => isTrue trivial
  | intro v T => by unfold WF; have := decWF T; infer_instance
  | forget v T => by unfold WF; have := decWF T; infer_instance
  | join T₁ T₂ => by unfold WF; have := decWF T₁; have := decWF T₂; infer_instance

instance : DecidablePred (WF (V := V)) := decWF

/-- Size of the largest bag. -/
def maxBag : NiceTree V → ℕ
  | leaf => 0
  | intro v T => max (insert v T.bag).card T.maxBag
  | forget _ T => T.maxBag
  | join T₁ T₂ => max T₁.maxBag T₂.maxBag

/-- Width: largest bag size minus one. -/
def width (T : NiceTree V) : ℕ := T.maxBag - 1

/-- Size of the decomposition: the number of nodes (bags) in the tree. -/
def size : NiceTree V → ℕ
  | leaf => 1
  | intro _ T => T.size + 1
  | forget _ T => T.size + 1
  | join T₁ T₂ => T₁.size + T₂.size + 1

theorem size_pos (T : NiceTree V) : 0 < T.size := by
  cases T <;> simp [size]

/-- Every vertex is introduced by some node, so the tree has at least as many nodes as
vertices it mentions. -/
theorem seen_card_le_size (T : NiceTree V) : T.seen.card ≤ T.size := by
  induction T with
  | leaf => simp [seen, size]
  | intro v T ih =>
    simp only [seen, size]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
  | forget _ T ih =>
    simp only [seen, size]
    exact ih.trans (Nat.le_succ _)
  | join T₁ T₂ ih₁ ih₂ =>
    simp only [seen, size]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add ih₁ ih₂).trans (Nat.le_succ _))

/-- All pairs `{u, v}` that lie together in some bag. -/
def coveredEdges : NiceTree V → Finset (Sym2 V)
  | leaf => ∅
  | intro v T => T.bag.image (fun u => s(u, v)) ∪ T.coveredEdges
  | forget _ T => T.coveredEdges
  | join T₁ T₂ => T₁.coveredEdges ∪ T₂.coveredEdges

theorem bag_subset_seen (T : NiceTree V) : T.bag ⊆ T.seen := by
  induction T with
  | leaf => exact Finset.Subset.refl _
  | intro v _ ih => exact Finset.insert_subset_insert v ih
  | forget v _ ih => exact (Finset.erase_subset v _).trans ih
  | join _ _ ih₁ _ => exact ih₁.trans Finset.subset_union_left

end NiceTree

/-- A nice tree decomposition of `G`: well-formed, root bag empty, and every edge of `G`
lies in some bag. -/
structure TreeDecomposition {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  tree : NiceTree V
  wf : tree.WF
  root : tree.bag = ∅
  covers : G.edgeFinset ⊆ tree.coveredEdges

namespace TreeDecomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of nodes (bags) in the decomposition. -/
def size (D : TreeDecomposition G) : ℕ := D.tree.size

/-- Width of the decomposition. -/
def width (D : TreeDecomposition G) : ℕ := D.tree.width

end TreeDecomposition


/-- A vertex cover instance on `n` vertices: a graph together with a nice tree decomposition of
width at most `k`.  The decidability of adjacency is carried as a field so that `edgeFinset`
and the cover check are computable. -/
structure VertexCoverInstance (n : PNat) (k : ℕ) where
  G : SimpleGraph (Fin n)
  -- Deliberately an explicit field, not `[decAdj : …]`: in the pipeline preamble
  -- `ProbabilityTheory` is open, and its trailing notation `μ[f|m]` makes a line starting with
  -- `[` continue the previous field's type, giving "unexpected token ':'; expected '|'".
  -- Fields whose type is a class are local instances for later fields regardless of binder style.
  decAdj : DecidableRel G.Adj
  decomp : TreeDecomposition G
  width_le : decomp.width ≤ k

attribute [instance] VertexCoverInstance.decAdj

/-- The edgeless graph with the one-node decomposition; witnesses that every class is nonempty. -/
def VertexCoverInstance.trivial (n : PNat) (k : ℕ) : VertexCoverInstance n k where
  G := ⊥
  decomp :=
    { tree := NiceTree.leaf
      wf := _root_.trivial
      root := rfl
      covers := by simp [SimpleGraph.edgeFinset_bot] }
  width_le := Nat.zero_le k

/-- `x` encodes a vertex set (bit `i` set means vertex `i` is chosen); it is a vertex cover if
every edge of the instance has a chosen endpoint. -/
def isCover (n : PNat) (k : ℕ) (z : VertexCoverInstance n k) (x : Bitstring n) : Prop :=
  ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true

instance (n : PNat) (k : ℕ) (z : VertexCoverInstance n k) (x : Bitstring n) :
    Decidable (isCover n k z x) := by
  unfold isCover; infer_instance

abbrev vertexCoverClass (n : PNat) (k : ℕ) : FunctionClass (Bitstring n) where
  indexType := VertexCoverInstance n k
  Instances := Set.univ
  nonempty := ⟨VertexCoverInstance.trivial n k, Set.mem_univ _⟩
  F z x := if isCover n k z x then -(onemax x) else onemax x-(2*n)
  measurable := fun _ _ _ => trivial

def trivialInstance (n : PNat) (k : ℕ) : (vertexCoverClass n k).Instances := ⟨VertexCoverInstance.trivial n k, Set.mem_univ _⟩

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter. To keep the treewidth bound `k` ARBITRARY rather than
-- pinned, it is supplied as a typeclass: the `variable [TreewidthBound]` below is compiled into
-- the preamble of every stage, so every downstream declaration that mentions `problemClass n`,
-- `problemWitness n` or `treeDecompSize` silently acquires a `[TreewidthBound]` argument and is
-- generic in `k`. Bounds may depend on it (e.g. `2 ^ treeDecompSize * n ^ 2`), and a generic
-- result is instantiated at a concrete width by `@thm ⟨3⟩ …`.
-- (An explicit `variable (k : ℕ)` would break the arity; a `variable {k : ℕ}` would become an
-- implicit argument nothing can infer; a pinned `abbrev treeDecompSize : ℕ := 2` gives one k.)
class TreewidthBound where
  k : ℕ

/-- Bound `k` on the width of the tree decomposition of this run. -/
abbrev treeDecompSize [TreewidthBound] : ℕ := TreewidthBound.k

variable [TreewidthBound]
instance : TreewidthBound := ⟨2⟩

abbrev problemClass (n : PNat) := vertexCoverClass n treeDecompSize

-- The edgeless graph with the one-node decomposition (width 0 ≤ k). `problemClass n` is
-- reducible, so its `Instances` is definitionally `(vertexCoverClass n treeDecompSize).Instances`
-- and `trivialInstance` typechecks as is.
def problemWitness (n : PNat) : (problemClass n).Instances :=
  trivialInstance n treeDecompSize

-- ---------------------------------------------------------------------------------------------
-- Facts about the objective, stated against `problemClass n` so stages can use them directly.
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

section VertexCoverFacts

variable (n : PNat) (z : (problemClass n).Instances) (x y : Bitstring n)

/-- The objective unfolds by `rfl`/`show`; this records the two branches as rewrite rules. -/
lemma vc_F_of_cover (h : isCover n treeDecompSize z.val x) :
    (problemClass n).F z x = -(onemax x) := by
  show (if isCover n treeDecompSize z.val x then -(onemax x) else onemax x - 2 * n) = _
  simp [h]

lemma vc_F_of_not_cover (h : ¬ isCover n treeDecompSize z.val x) :
    (problemClass n).F z x = onemax x - 2 * n := by
  show (if isCover n treeDecompSize z.val x then -(onemax x) else onemax x - 2 * n) = _
  simp [h]

/-- A non-cover has an uncovered edge, hence a vertex with bit `false`. -/
lemma vc_exists_false_of_not_cover (h : ¬ isCover n treeDecompSize z.val x) :
    ∃ v : Fin n, getBit x v = false := by
  unfold isCover at h
  push_neg at h
  obtain ⟨e, _, he⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, by simpa using he u hu⟩

lemma vc_F_ub : (problemClass n).F z x ≤ 0 := by
  by_cases h : isCover n treeDecompSize z.val x
  · rw [vc_F_of_cover n z x h]; linarith [onemax_lb x]
  · rw [vc_F_of_not_cover n z x h]; linarith [onemax_ub x, n.one_le]

lemma vc_F_lb : -(2 * (n : ℝ)) ≤ (problemClass n).F z x := by
  by_cases h : isCover n treeDecompSize z.val x
  · rw [vc_F_of_cover n z x h]; linarith [onemax_ub x]
  · rw [vc_F_of_not_cover n z x h]; linarith [onemax_lb x]

lemma vc_F_cover_ge (h : isCover n treeDecompSize z.val x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  rw [vc_F_of_cover n z x h]; linarith [onemax_ub x]

lemma vc_F_not_cover_le (h : ¬ isCover n treeDecompSize z.val x) :
    (problemClass n).F z x ≤ -(n : ℝ) - 1 := by
  rw [vc_F_of_not_cover n z x h]
  obtain ⟨v, hv⟩ := vc_exists_false_of_not_cover n z x h
  linarith [onemax_le_sub_one_of_getBit_false x v hv]

/-- Every cover beats every non-cover, with a gap of at least 1. -/
lemma vc_cover_gt_not_cover (hx : isCover n treeDecompSize z.val x)
    (hy : ¬ isCover n treeDecompSize z.val y) :
    (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
  linarith [vc_F_cover_ge n z x hx, vc_F_not_cover_le n z y hy]

/-- The all-ones string is a cover of every instance. -/
lemma vc_allOnes_isCover : isCover n treeDecompSize z.val (all_ones_bitstring n) := by
  intro e _
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, hu, getBit_all_ones n u⟩

lemma vc_F_allOnes : (problemClass n).F z (all_ones_bitstring n) = -(n : ℝ) := by
  rw [vc_F_of_cover n z _ (vc_allOnes_isCover n z), onemax_all_ones]

/-- OPTIMALITY: `x` is fitness-maximal iff it is a vertex cover of minimum size. -/
lemma vc_optimality :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ isCover n treeDecompSize z.val x ∧
          ∀ y : Bitstring n, isCover n treeDecompSize z.val y → onemax x ≤ onemax y := by
  constructor
  · intro h
    have hx : isCover n treeDecompSize z.val x := by
      by_contra hx
      have h1 := h (all_ones_bitstring n)
      rw [vc_F_allOnes] at h1
      linarith [vc_F_not_cover_le n z x hx]
    refine ⟨hx, fun y hy => ?_⟩
    have := h y
    rw [vc_F_of_cover n z x hx, vc_F_of_cover n z y hy] at this
    linarith
  · rintro ⟨hx, hmin⟩ y
    by_cases hy : isCover n treeDecompSize z.val y
    · rw [vc_F_of_cover n z x hx, vc_F_of_cover n z y hy]; linarith [hmin y hy]
    · linarith [vc_cover_gt_not_cover n z x y hx hy]

/-- The optimum value is `-(minimum vertex cover size)`; in particular it is at least `-n`. -/
lemma vc_optimal_ge (hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) :
    -(n : ℝ) ≤ (problemClass n).F z x := by
  have := hopt (all_ones_bitstring n); rwa [vc_F_allOnes] at this

end VertexCoverFacts

section WitnessFacts

variable (n : PNat) (x : Bitstring n)

/-- The witness is the edgeless graph: every bitstring is a cover. -/
lemma vc_witness_isCover : isCover n treeDecompSize (problemWitness n).val x := by
  intro e he
  simp [problemWitness, trivialInstance, VertexCoverInstance.trivial] at he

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
  rw [vc_witness_F]
  congr 1
  unfold onemax
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, n.pos⟩ : Fin n))]
  rw [Finset.sum_eq_zero, zero_add]
  · simp [getBit_flipBit_same, getBit_all_zeros, bool_to_real]
  · intro i hi
    rw [Finset.mem_erase] at hi
    rw [getBit_flipBit_ne _ _ _ (Ne.symm hi.1), getBit_all_zeros]
    simp [bool_to_real]

end WitnessFacts

-- @problem_facts
-- THIS RUN'S PROBLEM IS MINIMUM VERTEX COVER ON GRAPHS OF BOUNDED TREEWIDTH. The hidden instance
-- z is a simple graph on the vertices `Fin n` together with a nice tree decomposition of width at
-- most `treeDecompSize`. A search point x : Bitstring n encodes a vertex set (bit i set = vertex i
-- chosen). We maximise, over x,
--   F z x := if isCover n treeDecompSize z x then -(onemax x) else onemax x - 2*n
-- where `isCover n k z x := ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true` (decidable), and
-- `onemax x` is the number of chosen vertices. So a cover scores minus its size, and every
-- non-cover scores strictly below every cover. The class (`vertexCoverClass n k`) has
--   indexType := VertexCoverInstance n k      -- fields G, decomp : TreeDecomposition G, width_le
--   Instances := Set.univ                     -- EVERY such instance qualifies
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   class TreewidthBound where k : ℕ
--   abbrev treeDecompSize [TreewidthBound] : ℕ := TreewidthBound.k
--   variable [TreewidthBound]
--   abbrev problemClass (n : PNat) := vertexCoverClass n treeDecompSize
--   def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n treeDecompSize
--
-- THE PARAMETER k = `treeDecompSize`:
--  · k is ARBITRARY. It is a typeclass variable of the preamble, so every declaration you write that
--    mentions `problemClass n`, `problemWitness n` or `treeDecompSize` silently takes a
--    `[TreewidthBound]` argument and must hold for EVERY k. Nothing is known about k's value.
--  · Your declared runtime bound is still a function of n alone, but it MAY mention
--    `treeDecompSize`, e.g. `2 ^ treeDecompSize * n ^ 2`. In the beats-random-search theorem k is
--    fixed before n₀ is chosen, so n₀ may depend on k (a fixed-parameter bound f(k)·poly(n)).
--  · Inside a proof about an instance z, the width bound is `z.val.width_le :
--    z.val.decomp.width ≤ treeDecompSize`, and the decomposition itself is `z.val.decomp` (a
--    `NiceTree (Fin n)` with `bag`, `seen`, `WF`, `coveredEdges`, `size`, `width`).
--  · THE ALGORITHM IS BLACK-BOX: it observes only fitness values `(problemClass n).F z x`. The graph
--    and its decomposition are part of the HIDDEN instance and are available in the ANALYSIS only,
--    never to `query`/`step`.
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE (all proved in the preamble, stated against `problemClass n`):
--  · `(problemClass n).F z x` is DEFINITIONALLY the `if` above (`vertexCoverClass` and
--    `problemClass` are both `abbrev`s): `rfl` and `show` see through it. In term position write
--    `z.val`, not `↑z` (see the coercion warning above); the two branches are the rewrite rules
--      lemma vc_F_of_cover     (h :   isCover n treeDecompSize z.val x) : F z x = -(onemax x)
--      lemma vc_F_of_not_cover (h : ¬ isCover n treeDecompSize z.val x) : F z x = onemax x - 2*n
--    (F abbreviates `(problemClass n).F` throughout this block.)
--  · RANGE:  lemma vc_F_ub : F z x ≤ 0            lemma vc_F_lb : -(2*n) ≤ F z x
--    Covers lie in [-n, 0]:  lemma vc_F_cover_ge      (h : isCover …)   : -n ≤ F z x
--    Non-covers in [-2n, -n-1]: lemma vc_F_not_cover_le (h : ¬ isCover …) : F z x ≤ -n - 1
--    and the two regions are separated by at least 1:
--      lemma vc_cover_gt_not_cover (hx : isCover … x) (hy : ¬ isCover … y) : F z y + 1 ≤ F z x
--    So any quantity derived from F and normalised by 2n lands in [-1, 0]. This block says what is
--    TRUE of the objective; it does not say what to build from it.
--  · THE ALL-ONES STRING is a cover of every instance, and the worst one:
--      lemma vc_allOnes_isCover : isCover n treeDecompSize z.val (all_ones_bitstring n)
--      lemma vc_F_allOnes       : F z (all_ones_bitstring n) = -n
--  · OPTIMALITY: x is fitness-maximal iff it is a MINIMUM vertex cover —
--      lemma vc_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y, F z y ≤ F z x) ↔ isCover n treeDecompSize z.val x ∧
--                               ∀ y, isCover n treeDecompSize z.val y → onemax x ≤ onemax y
--    Its LEFT-hand side is exactly the `is_optimal` condition. The optimum is NOT unique in general
--    (a graph may have many minimum covers) and there is no closed form for it; its VALUE is
--    -(minimum cover size), hence
--      lemma vc_optimal_ge (hopt : ∀ y, F z y ≤ F z x) : -n ≤ F z x
--    Phrase correctness as "the query is fitness-maximal"; do not name a particular optimum.
--  · THE WITNESS `problemWitness n` is the EDGELESS graph with the one-node decomposition
--    (width 0 ≤ k). On it every bitstring is a cover, F is -(onemax), and the optimum IS unique:
--      lemma vc_witness_isCover    (x) : isCover n treeDecompSize (problemWitness n).val x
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
--    plus the library's `onemax_lb`, `onemax_ub`, `onemax_all_ones`, `onemax_all_zeros`.
