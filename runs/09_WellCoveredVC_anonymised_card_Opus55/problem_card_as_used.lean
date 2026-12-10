-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/- ABLATION CARD.  Same objective and same instance restriction as its sibling card, with three
things removed:

  (1) EVERY NAME.  No identifier and no line of spliced prose names the problem, the instance
      class, or the classical notions involved.  This matters beyond the prompt: Lean error
      messages quote identifiers back to the model during repair, so a revealing name in the
      binding leaks even though the binding is never shown.  The Mathlib `SimpleGraph` machinery
      is still visible in the definitions — a deliberate choice, not an oversight; only the NAME
      is withheld, and a model may well recognise the objective from its definition.

  (2) EVERY SUGGESTIVE LABEL.  The predicates carry opaque names rather than invented-but-evocative
      ones, since a word like "feasible" or "tight" is itself a hint about what the definition is
      for.  Decode table, for maintaining this file:

          property_p n x e   a pair `e` has a true bit of `x` among its two members
          card_p     n z x   how many of the instance's pairs fail property_p
          property_q n z x   every pair satisfies property_p
          property_r n z x   property_q holds, and no single true bit can be cleared keeping it
          property_m n z     the instance restriction: every property_r point has minimal onemax

  (3) EVERY DERIVED FACT.  The `@problem_facts` block carries only what the pipeline structurally
      needs: the objective's definition, the class, the instance restriction, the witness
      arithmetic that Stage 9d's existential requires, and the optimality characterisation that
      Stage 9c is stated against.  Range bounds, the property_q/¬property_q separation, the
      gradient, local progress, the counting bounds and the extreme points are all WITHHELD — the
      point of this card is to find out whether the model derives them unaided.

  The withheld lemmas are still PROVED below, immediately after the advertised ones and clearly
  marked, for two reasons: the card then compiles as a self-contained check that the advertised
  facts are consistent with the rest, and promoting any withheld fact back into the ablation is
  an edit to the facts block alone.  They are unadvertised, so the model is not told they exist.

  Nothing in this header comment is spliced: only text after the first `-- @<section>` header
  reaches the pipeline.

  Run with

    PIPELINE=~/work/goedel/leanec4/Leanec4/problems/pipeline_optimisation.lean PROBLEM=wcvc ./goedel-human.sh
-/

-- @problem_imports
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

-- @problem_binding

open SimpleGraph

/-- An instance on `Fin n`. -/
structure Inst (n : PNat) where
  G : SimpleGraph (Fin n)
  -- Deliberately an explicit field, not `[decAdj : …]`: the pipeline preamble has
  -- `open ProbabilityTheory`, whose trailing `μ[f|m]` notation makes a field line starting with
  -- `[` parse as a continuation of the previous field's type. A class-typed field is a local
  -- instance for later fields regardless of binder style.
  decAdj : DecidableRel G.Adj

attribute [instance] Inst.decAdj

/-- `property_p n x e` — the pair `e` has a member whose bit in `x` is true. -/
def property_p (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Prop :=
  ∃ v ∈ e, getBit x v = true

instance (n : PNat) (x : Bitstring n) (e : Sym2 (Fin n)) : Decidable (property_p n x e) := by
  unfold property_p; infer_instance

/-- `card_p n z x` — how many of the instance's pairs fail `property_p`. -/
def card_p (n : PNat) (z : Inst n) (x : Bitstring n) : ℕ :=
  (z.G.edgeFinset.filter (fun e => ¬ property_p n x e)).card

/-- `property_q n z x` — every pair of the instance satisfies `property_p`. -/
def property_q (n : PNat) (z : Inst n) (x : Bitstring n) : Prop :=
  ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true

instance (n : PNat) (z : Inst n) (x : Bitstring n) : Decidable (property_q n z x) := by
  unfold property_q; infer_instance

/-- `property_r n z x` — `property_q` holds at `x`, and clearing any single true bit destroys
it. -/
def property_r (n : PNat) (z : Inst n) (x : Bitstring n) : Prop :=
  property_q n z x ∧ ∀ v : Fin n, getBit x v = true → ¬ property_q n z (flipBit x v)

/-- `property_m n z` — the restriction every instance of this class satisfies: at every
`property_r` point, `onemax` is already as small as at any `property_q` point. -/
def property_m (n : PNat) (z : Inst n) : Prop :=
  ∀ x : Bitstring n, property_r n z x → ∀ y : Bitstring n, property_q n z y → onemax x ≤ onemax y

/-- The instance with no pairs; witnesses that the class is nonempty. -/
def Inst.trivial (n : PNat) : Inst n where
  G := ⊥
  decAdj := fun _ _ => isFalse (fun h => h)

lemma property_q_trivial (n : PNat) (x : Bitstring n) : property_q n (Inst.trivial n) x := by
  intro e he
  simp [Inst.trivial] at he

/-- The pairless instance satisfies `property_m`: its only `property_r` point is all-zeros. -/
lemma property_m_trivial (n : PNat) : property_m n (Inst.trivial n) := by
  intro x hx y _
  have hzero : x = all_zeros_bitstring n := by
    apply (bitstring_ext_iff x _).mp
    intro i
    rw [getBit_all_zeros]
    by_contra hi
    have hi' : getBit x i = true := by simpa using hi
    exact hx.2 i hi' (property_q_trivial n _)
  rw [hzero, onemax_all_zeros]
  exact onemax_lb y

/-- The objective: `-((n+1)·card_p + onemax)`. -/
abbrev objClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Inst n
  Instances := {z | property_m n z}
  nonempty := ⟨Inst.trivial n, property_m_trivial n⟩
  F z x := -(((n : ℝ) + 1) * (card_p n z x : ℝ) + onemax x)
  measurable := fun _ _ _ => trivial

def trivialInstance (n : PNat) : (objClass n).Instances := ⟨Inst.trivial n, property_m_trivial n⟩

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.  There is no further parameter here — the restriction is a
-- predicate cutting out `Instances`, not a number.
abbrev problemClass (n : PNat) := objClass n

/-- The instance with no pairs. -/
def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n

-- ---------------------------------------------------------------------------------------------
-- Generic `onemax` facts (nothing problem-specific; advertised as helpers).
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

section ObjFacts

variable (n : PNat) (z : (problemClass n).Instances) (x y : Bitstring n)

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED.  Exactly these appear in the `@problem_facts` block below.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- The objective, unfolded.  `objClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma obj_F_eq : (problemClass n).F z x
    = -(((n : ℝ) + 1) * (card_p n z.val x : ℝ) + onemax x) := rfl

/-- `property_m`, as carried by membership in `Instances`. -/
lemma obj_property_m : property_m n z.val := z.property

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- WITHHELD.  Proved so that this card is a self-contained consistency check, and so that any of
-- them can be promoted by editing the facts block alone.  NOT advertised: the ablation is about
-- whether the model derives these unaided.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

lemma obj_card_p_eq_zero_iff : card_p n z.val x = 0 ↔ property_q n z.val x := by
  unfold card_p property_q property_p
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [not_not]

lemma obj_card_p_pos_of_not_q (h : ¬ property_q n z.val x) : 1 ≤ card_p n z.val x := by
  have := (not_iff_not.mpr (obj_card_p_eq_zero_iff n z x)).mpr h
  omega

lemma obj_F_of_q (h : property_q n z.val x) : (problemClass n).F z x = -(onemax x) := by
  rw [obj_F_eq, (obj_card_p_eq_zero_iff n z x).mpr h]; simp

lemma obj_F_of_not_q (h : ¬ property_q n z.val x) :
    (problemClass n).F z x ≤ -((n : ℝ) + 1) - onemax x := by
  rw [obj_F_eq]
  have h1 : (1 : ℝ) ≤ (card_p n z.val x : ℝ) := by
    exact_mod_cast obj_card_p_pos_of_not_q n z x h
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith

lemma obj_F_q_ge (h : property_q n z.val x) : -(n : ℝ) ≤ (problemClass n).F z x := by
  rw [obj_F_of_q n z x h]; linarith [onemax_ub x]

lemma obj_F_not_q_le (h : ¬ property_q n z.val x) : (problemClass n).F z x ≤ -(n : ℝ) - 1 := by
  linarith [obj_F_of_not_q n z x h, onemax_lb x]

lemma obj_q_gt_not_q (hx : property_q n z.val x) (hy : ¬ property_q n z.val y) :
    (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
  linarith [obj_F_q_ge n z x hx, obj_F_not_q_le n z y hy]

lemma obj_allOnes_q : property_q n z.val (all_ones_bitstring n) := by
  intro e _
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact ⟨u, hu, getBit_all_ones n u⟩

lemma obj_F_allOnes : (problemClass n).F z (all_ones_bitstring n) = -(n : ℝ) := by
  rw [obj_F_of_q n z _ (obj_allOnes_q n z), onemax_all_ones]

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED (continued): the Stage-9c optimality characterisation.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- OPTIMALITY: `x` is fitness-maximal iff `property_q` holds at `x` and `onemax x` is as small as
at any `property_q` point. -/
lemma obj_optimality :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ property_q n z.val x ∧
          ∀ y : Bitstring n, property_q n z.val y → onemax x ≤ onemax y := by
  constructor
  · intro h
    have hx : property_q n z.val x := by
      by_contra hx
      have h1 := h (all_ones_bitstring n)
      rw [obj_F_allOnes] at h1
      linarith [obj_F_not_q_le n z x hx]
    refine ⟨hx, fun y hy => ?_⟩
    have := h y
    rw [obj_F_of_q n z x hx, obj_F_of_q n z y hy] at this
    linarith
  · rintro ⟨hx, hmin⟩ y
    by_cases hy : property_q n z.val y
    · rw [obj_F_of_q n z x hx, obj_F_of_q n z y hy]; linarith [hmin y hy]
    · linarith [obj_q_gt_not_q n z x y hx hy]

end ObjFacts

section WitnessFacts

variable (n : PNat) (x : Bitstring n)

-- ADVERTISED: the witness arithmetic Stage 9d's existential needs.

/-- On the witness the objective is `-(onemax x)`. -/
lemma obj_witness_F : (problemClass n).F (problemWitness n) x = -(onemax x) :=
  obj_F_of_q n _ x (property_q_trivial n x)

/-- A point of strictly intermediate fitness on the witness: one true bit gives value `-1`,
strictly between `0` and the all-ones value `-n` once `n ≥ 2`. -/
lemma obj_witness_F_flip_zero :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
  rw [obj_witness_F, onemax_flipBit_of_false _ _ (getBit_all_zeros n _), onemax_all_zeros]
  norm_num

-- WITHHELD.

lemma obj_witness_optimality :
    (∀ y : Bitstring n, (problemClass n).F (problemWitness n) y
        ≤ (problemClass n).F (problemWitness n) x)
      ↔ x = all_zeros_bitstring n := by
  constructor
  · intro h
    apply (onemax_eq_zero_iff x).mp
    apply le_antisymm _ (onemax_lb x)
    have := h (all_zeros_bitstring n)
    rw [obj_witness_F, obj_witness_F, onemax_all_zeros] at this
    linarith
  · rintro rfl y
    rw [obj_witness_F, obj_witness_F, onemax_all_zeros]; linarith [onemax_lb y]

end WitnessFacts

-- @problem_facts
-- THE OBJECTIVE. The hidden instance z carries a `SimpleGraph (Fin n)`, i.e. a symmetric
-- irreflexive relation on `Fin n`, whose unordered related pairs form the finite set
-- `z.G.edgeFinset`. A search point is a bitstring x : Bitstring n. We maximise, over x,
--   F z x := -((n + 1) * card_p n z x + onemax x)                            (a real number)
-- where `onemax x` is the number of true bits of x and
--   def property_p n x e := ∃ v ∈ e, getBit x v = true
--   def card_p     n z x := (z.G.edgeFinset.filter (fun e => ¬ property_p n x e)).card
--   def property_q n z x := ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true
-- (`property_p` and `property_q` are decidable). `property_q n z x` says every pair of the
-- instance satisfies `property_p`; `card_p n z x` counts the pairs that do not. Both are about
-- the HIDDEN relation, so neither is computable by the algorithm: they are vocabulary for the
-- ANALYSIS only.
--
-- The class (`objClass n`) has
--   indexType := Inst n                       -- fields G, decAdj
--   Instances := {z | property_m n z}         -- NOT `Set.univ`: see THE RESTRICTION below
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := objClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n
-- There is no further parameter and no extra typeclass: `n` is the only argument.
--
-- `(problemClass n).F z x` is DEFINITIONALLY the expression above (`objClass` and `problemClass`
-- are both `abbrev`s), so `rfl` and `show` see through it, and
--   lemma obj_F_eq (n) (z) (x) : F z x = -(((n:ℝ) + 1) * (card_p n z.val x : ℝ) + onemax x)
-- is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
-- warning above). F abbreviates `(problemClass n).F` throughout this block.
--
-- THE RESTRICTION ON INSTANCES. Membership in `Instances` IS a hypothesis about the instance, and
-- it is the only thing distinguishing this class from the unrestricted one. For
-- `z : (problemClass n).Instances`,
--   lemma obj_property_m (n) (z) : property_m n z.val
-- where
--   def property_r n z x := property_q n z x ∧
--                             ∀ v : Fin n, getBit x v = true → ¬ property_q n z (flipBit x v)
--   def property_m n z   := ∀ x, property_r n z x → ∀ y, property_q n z y → onemax x ≤ onemax y
-- So `property_r` holds at a point satisfying `property_q` from which flipping any single true bit
-- to false destroys `property_q`; and `property_m` says that at every such point `onemax` is
-- already as small as at any point satisfying `property_q`. WITHOUT `property_m` that statement is
-- FALSE, and everything else on this card holds for the unrestricted class too — so an argument
-- that never uses `obj_property_m` is proving something about a different class, and will not
-- close.
--
-- OPTIMALITY (this is what Stage 9c's opt-iff is stated against):
--   lemma obj_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--     (∀ y, F z y ≤ F z x) ↔ property_q n z.val x ∧ ∀ y, property_q n z.val y → onemax x ≤ onemax y
-- Its LEFT-hand side is exactly the `is_optimal` condition. The optimum is NOT unique in general
-- and there is no closed form for it. Phrase correctness as "the query is fitness-maximal"; do not
-- name a particular optimum.
--
-- THE WITNESS `problemWitness n` is the instance with NO pairs, so `property_q` holds everywhere
-- on it and F is `-(onemax x)`:
--   lemma obj_witness_F (n) (x) : F (problemWitness n) x = -(onemax x)
-- and a point of strictly intermediate fitness on it, for the Stage-9d existential:
--   lemma obj_witness_F_flip_zero (n) :
--     F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
--
-- THE ALGORITHM IS BLACK-BOX: it observes only fitness values `(problemClass n).F z x`. The
-- relation is part of the HIDDEN instance and is available in the ANALYSIS only, never to
-- `query`/`step`. The relation is `z.val.G.Adj u v` (symmetric, irreflexive: `.symm`, `.ne`); the
-- bridge to `edgeFinset` is `SimpleGraph.mem_edgeFinset` and `SimpleGraph.mem_edgeSet`, and
-- `Sym2.ind` / `Sym2.mem_iff` / `Sym2.mem_mk_left` / `Sym2.mem_mk_right` handle the unordered
-- pairs.
--
-- GENERIC HELPERS (about bitstrings, not about this objective):
--   `onemax_flipBit_of_false (x) (i) (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1`
--   `onemax_flipBit_of_true  (x) (i) (h : getBit x i = true)  : onemax (flipBit x i) = onemax x - 1`
--   `onemax_eq_zero_iff (x) : onemax x = 0 ↔ x = all_zeros_bitstring n`
--   `onemax_le_sub_one_of_getBit_false (x) (v) (hv : getBit x v = false) : onemax x ≤ n - 1`
--   `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`
--   plus the library's `onemax_lb`, `onemax_ub`, `onemax_all_ones`, `onemax_all_zeros`.
--
-- THAT IS THE COMPLETE LIST OF SUPPLIED FACTS ABOUT THIS OBJECTIVE. Anything else you need about
-- it — how F ranges, how points satisfying `property_q` compare with points that do not, how F
-- responds to a single bit flip, how many pairs the instance can have — is TRUE BUT NOT GIVEN, and
-- you must state and prove it yourself from the definitions above before using it.
