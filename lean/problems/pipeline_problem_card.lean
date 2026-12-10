-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

/-
  CARD WRITER — pipeline_problem_card.lean
  (Human-readable index; not sent to the model.)

  WHAT THIS PIPELINE DOES. It turns a description of an optimisation problem in plain English into
  a problem card: the Lean definitions and facts that the algorithm-design pipelines
  (pipeline_optimisation_v2.lean, …) take as input. Nothing about algorithms happens here.

      English description  ──►  P0 ProblemDesign  ──►  P1 DefineProblem  ──►  P2 ProblemFacts  ──►  card

    Stage P0  ProblemDesign   prose   the model reads the description and commits to a formalisation:
                                      instance, admissible set, objective, witness, and a clause-by-
                                      clause account of where each sentence of the description went.
                                      Nothing checks this text; it is saved in the card for the person
                                      who reviews it.
    Stage P1  DefineProblem   Lean    five definitions with fixed names: ProblemIndex,
                                      problemInstanceSet, problemF, problemClass, problemWitness.
                                      Pinned `rfl` guards check that problemClass is assembled from
                                      the three before it.
    Stage P2  ProblemFacts    Lean    five theorems. Four rule out a degenerate formalisation (a
                                      constant objective, one bitstring optimal for every instance,
                                      a class with effectively one instance); the fifth is the
                                      intermediate-fitness fact that Stage 9d of the design pipeline
                                      needs. Their statements are pinned.

  HOW IT IS RUN. Use write_card.sh at the top of the repository:

      MODEL=<model> ./write_card.sh my_problem.txt

  It wraps the text file in an input card (English in @problem_facts, empty @problem_binding), runs
  this file with the ordinary driver, and then has pipeline/write_card.py assemble
  lean/problems/cards/my_problem.lean and check with Lean that the card fits the preamble of
  pipeline_optimisation_v2.lean. After that, PROBLEM=my_problem ./run.sh designs an algorithm for it.

  WHAT IS AND IS NOT GUARANTEED. Lean checks that the definitions are well-typed, that the five
  theorems hold for them, and that the card compiles where the design pipeline will put it. Lean
  cannot check that the definitions say what the English text meant. That is the reviewer's job:
  read the card before you use it. Every runtime bound proved later holds relative to the card.

  WHERE THE PIECES COME FROM. The Lean context (imports, options, opens, variables) is the one
  pipeline_optimisation_v2.lean compiles a card in, so that what type-checks here type-checks
  there. The three stages are the problem-formalisation stages of a longer pipeline that formalises
  the problem and designs the algorithm in one run.

  NOTES FOR EDITING.
   · The driver replaces the strings NEXT and PREV (upper case) in every prompt by generation
     numbers. Keep them out of the prompt text below, also as parts of longer upper-case words.
   · The driver reads these @stage keys: name, problem_name, expected_defs, expected_thms,
     names_to_replace, select, handoff, global_prompt. Other keys are ignored.
   · Extraction is by name: only declarations listed in expected_defs / expected_thms are carried
     from one stage to the next.
   · write_card.py reads three bracketed regions of this file: "[card prelude: …]" and the two
     "[guards: …]" blocks.
-/

/- @global_prompt

You are formalising an optimisation problem in Lean 4 with Mathlib, so that an algorithm-design
pipeline can later be run on it. You are given a description of the problem in English, in THE
PROBLEM block at the end of this prompt. Over three stages you
  P0  commit, in prose, to a formalisation;
  P1  write it as five Lean definitions;
  P2  prove five facts about it, which rule out a degenerate formalisation.
No algorithm is designed in this pipeline. What you produce becomes a "problem card": the trusted
statement of the problem. A person will read it before it is used, and every guarantee proved
afterwards holds relative to it. A faithful formalisation that is awkward is acceptable. A
convenient one that describes a different problem is not.

THE SETTING YOUR FORMALISATION MUST FIT.
 · SEARCH SPACE. A candidate solution is a bitstring `x : Bitstring n`, where `n : PNat` is the
   problem size. If the solutions of the English problem are not naturally n bits, choosing the
   encoding is part of your job, and you must say what strings outside the encoding are worth.
 · INSTANCES. The problem is a CLASS of objective functions, one per instance. Whatever the
   English text leaves free (weights, a graph, a hidden target) is instance data. A search
   algorithm never sees the instance: it queries points x and observes only their objective
   values. This is black-box optimisation.
 · OBJECTIVE. A total, real-valued `F z x`, which is MAXIMISED. A minimisation must be negated.
 · RUNTIME. The cost of a search algorithm is the number of points it queries until it queries
   one that is fitness-maximal for the hidden instance. You do not analyse this here, but it is
   why the facts of Stage P2 matter.

WHAT USES YOUR DEFINITIONS AFTERWARDS. The algorithm-design pipeline has a model design a search
algorithm for `problemClass` and prove a bound on its expected runtime. Three of its stages are
mentioned in the tasks below, because your definitions must not make them impossible:
   Stage 9c   proves that a potential function is zero exactly when the current query is
              fitness-maximal, that is, when `∀ y, F z y ≤ F z x`;
   Stage 9d   exhibits a search point of strictly intermediate fitness on `problemWitness n`;
   Stage 10f  proves that the potential decreases in expectation, from facts about how F
              responds to a change of x.
Those proofs will be about YOUR definitions, with nothing else to lean on. Weigh provability when
you choose between two faithful formalisations, and never by making the problem easier.

──────────────────────────────────────────────────────────────────────────────
AVAILABLE API (Leanec4.Common, Leanec4.OnePlusOne, Leanec4.RandomSearch; the signatures are
those of the actual build)
──────────────────────────────────────────────────────────────────────────────
def Bitstring (n) := Vector Bool n
def getBit (x : Bitstring n) (i : Fin n) : Bool
def setBit (x : Bitstring n) (i : Fin n) (b : Bool) : Bitstring n
def flipBit (x : Bitstring n) (i : Fin n) : Bitstring n
def bitstring_ofFn (f : Fin n → Bool) : Bitstring n
def all_ones_bitstring (n : ℕ) : Bitstring n
def all_zeros_bitstring (n : ℕ) : Bitstring n
lemma getBit_ofFn (n : PNat) (g : Fin n → Bool) (i) : getBit (bitstring_ofFn g) i = g i
  -- NAMING: this is `getBit_ofFn`. `Vector.getElem_ofFn` does NOT exist. For a raw Vector use
  -- `Vector.get_ofFn`; for a Bitstring use `getBit_ofFn`.
lemma getBit_all_ones  (n : PNat) (i)    : getBit (all_ones_bitstring n) i = true
lemma getBit_all_zeros (n : PNat) (i)    : getBit (all_zeros_bitstring n) i = false
lemma getBit_flipBit_same (x) (i)        : getBit (flipBit x i) i = ¬ getBit x i
lemma getBit_flipBit_ne   (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j
lemma all_ones_ne_all_zeros (n : ℕ+) : all_ones_bitstring n ≠ all_zeros_bitstring n
lemma bitstring_uneq (x y) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y
def xorBitstring (x y) : Bitstring n
lemma getBit_xorBitstring (x y) (i)      : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)
-- Use the bit-level lemmas above instead of `decide` on a symbolic n.

def bool_to_real (b : Bool) : ℝ := cond b (1:ℝ) (0:ℝ)
def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)   -- number of ones
lemma onemax_lb (x : Bitstring n) : 0 ≤ onemax x
lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
lemma onemax_all_ones  (n : ℕ+) : onemax (all_ones_bitstring n) = n
lemma onemax_all_zeros (n : ℕ+) : onemax (all_zeros_bitstring n) = 0
-- Five more facts about `onemax` are proved in the preamble of this file. They are copied into
-- the problem card, so you and every later proof may use them:
lemma onemax_le_sub_one_of_getBit_false {n : PNat} (x : Bitstring n) (v : Fin n)
    (hv : getBit x v = false) : onemax x ≤ (n : ℝ) - 1
lemma onemax_eq_zero_iff {n : PNat} (x : Bitstring n) : onemax x = 0 ↔ x = all_zeros_bitstring n
lemma onemax_flipBit_split {n : PNat} (x : Bitstring n) (i : Fin n) :
    onemax (flipBit x i) - onemax x = bool_to_real (!getBit x i) - bool_to_real (getBit x i)
lemma onemax_flipBit_of_false {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
lemma onemax_flipBit_of_true {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = true) : onemax (flipBit x i) = onemax x - 1
-- `onemax` is listed because counting ones is a common ingredient. It is NOT the objective, and a
-- formalisation that reduces a different problem to it is degenerate (see Stage P2).

-- THE PROBLEM CLASS. The declaration below is the real one (Leanec4.Common), not a paraphrase:
structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType  : Type
  Instances  : Set indexType             -- a SET of indices, NOT a type
  nonempty   : Instances.Nonempty
  F          : ↑Instances → X → ℝ
  measurable : ∀ i : ↑Instances, Measurable (F i)
-- ⚠ `z : (problemClass n).Instances` is an element of a coerced SET, that is, of a SUBTYPE. It is
--   not itself a value of `indexType`. Write `z.val` (which PRINTS as `↑z`) wherever the
--   underlying index is expected. Goals mentioning z will display `↑z`; that coercion is correct
--   and must not be "fixed". `↑z` only elaborates where the expected type is already known; where
--   it is not, the failure shows up as a whnf TIMEOUT instead of a type error, and writing
--   `z.val` makes it disappear.
-- ⚠ There is no `Nonempty` INSTANCE for this subtype: nonemptiness is the `.nonempty` FIELD. To
--   have a concrete instance, use `problemWitness n`.

-- THE CONTEXT YOUR LEAN IS COMPILED IN. The file is inside `noncomputable section` with
-- `open Classical`, and has `open MeasureTheory BigOperators ENNReal TopologicalSpace
-- MeasureTheory.Measure Vector` and `open ENNReal PMF Nat Finset Filter` in effect. So `∑` and
-- `Finset` names are available unqualified, and a short name of your own may clash with one of
-- these namespaces: keep to the five names of the slate below.

-- ╔═════════════════════════════════════════════════════════════════════════════════════════════╗
-- ║ THE PROBLEM — the only problem-specific block in this prompt.                                ║
-- ║ The block below is PROSE, NOT LEAN, and `problemClass` DOES NOT YET EXIST. You formalise     ║
-- ║ the problem yourself, at Stages P0–P2.                                                       ║
-- ╚═════════════════════════════════════════════════════════════════════════════════════════════╝
--
-- THE NAME SLATE YOU MUST PRODUCE (Stage P1 emits these; nothing else survives extraction, so do
-- not introduce top-level names outside this list):
--   ProblemIndex        (n : PNat) : Type          -- what one instance of the problem IS
--   problemInstanceSet  (n : PNat) : Set (ProblemIndex n)   -- which instances the class admits
--   problemF            (n : PNat) : ProblemIndex n → Bitstring n → ℝ   -- the objective
--   problemClass        (n : PNat) : FunctionClass (Bitstring n)        -- MUST be an `abbrev`
--   problemWitness      (n : PNat) : (problemClass n).Instances
-- `problemClass` is assembled from the three before it and MUST be an `abbrev`, so that
-- `rfl`/`simp`/`show` see through it: later proofs depend on that and pay a heavy proof tax
-- otherwise. Its `nonempty` and `measurable` fields are yours to discharge; with `Bitstring n`
-- carrying the ⊤ σ-algebra, `measurable := fun _ _ _ => trivial` is the usual answer.
--
-- WHAT THE DESIGN PIPELINE WILL ASSUME ABOUT YOUR FORMALISATION. Nothing beyond the five theorems
-- Stage P2 asks you to prove. No later stage knows your F's range, its gradient, or how it
-- responds to a bit flip; a later proof that needs such a fact has to state and prove it from
-- your definitions. Choosing a formalisation whose facts are painful to prove is a real cost, so
-- weigh provability at Stage P0. But do NOT weigh it by making the problem easier than the English
-- text says. That is what the Stage-P2 non-triviality obligations exist to catch.
--
-- THE ENGLISH DESCRIPTION OF THE PROBLEM FOLLOWS.
-- @problem_facts_begin
-- A company has a list of n candidate projects and must decide which of them to carry out.
--
-- Each project has a net profit: the money it brings in minus what it costs. The net profit of a
-- project can be positive or negative, but it is never exactly zero. The net profits are fixed
-- numbers, one per project, and they differ from one company to the other.
--
-- A plan says, for every project, whether it is carried out or not. The total profit of a plan is
-- the sum of the net profits of the projects that are carried out. A plan that carries out no
-- project has total profit zero.
--
-- The goal is to find a plan with the largest possible total profit.
--
-- The net profits are not known in advance. The only way to learn about them is to propose a plan
-- and be told its total profit.
-- @problem_facts_end
-/

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
-- @problem_imports_begin
-- (onemax needs no import of its own: onemax_class comes in via Leanec4.RandomSearch. A problem
--  defined in its own module adds the import here, via its card's @problem_imports section.)
-- @problem_imports_end
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Tactic
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Constructions.Prod.Basic

-- File-scope budget raised off the aesop default (the value that previously appeared in timeouts).
-- Heavy runtime lemmas (Stages 10–11) additionally carry their own `set_option maxHeartbeats … in`.
set_option maxHeartbeats 1600000

-- Typeclass RESOLUTION has its own size budget, which `maxHeartbeats` above does NOT govern (same
-- trap as aesop's private heartbeat budget, cookbook item C8). At the default (128), instance
-- search fails on the Stage-7/8 state-space obligations for any state that mixes a [LEARNED] Pi
-- component with the standard tuple — e.g. `(Fin n → ENNReal) × (Bitstring n × Bool × Bitstring n
-- × ℝ)`, the design job 6280762 was carrying. MEASURED on that exact type: every FACTOR resolves
-- (`Pi.borelSpace` for the vector, `Prod.borelSpace` for the tail) and the explicit term
-- `Prod.borelSpace` elaborates fine, but `by infer_instance` on the whole product reports
-- "failed to synthesize BorelSpace (AlgNEXTState n)" — a misleading error, since nothing is
-- missing, the search just exceeds maxSize. Threshold is between 128 and 192; 400 leaves headroom
-- and was verified to resolve all five instance fields for both that state and a wider
-- two-Pi/five-slot state. Raise further (and see synthInstance.maxHeartbeats, also separate) if a
-- future design's state grows again.
set_option synthInstance.maxSize 400

open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

variable {Ω : Type u_1} [Nontrivial Ω]
variable {m0 : MeasurableSpace Ω}
variable {μ : MeasureTheory.Measure Ω}
variable {G : MeasureTheory.Filtration ℕ m0}
variable {N : ℕ}

-- Generation-0 alias. Stage 10b of every generation names its good-draw probability
-- `pGoodNEXT`, and Stage 10c compares against `pGoodPREV`. At t = 1 the predecessor is random
-- search, whose constant the library calls `p0` (Leanec4.RandomSearch); this alias gives it the
-- uniform name. (Using `pPREV` instead broke at t = 2: `p1` resolves to the unrelated
-- `Mutation.p1 : ℕ+ → ℝ≥0∞`, so the Stage-10c statement did not typecheck.)
noncomputable abbrev pGood0 (n : ℕ+) : ℝ := p0 n



-- =========================================================================
-- PROBLEM BINDING
-- =========================================================================
-- Empty in this pipeline: `problemClass`, `problemWitness` and what they are built from are written
-- by the model at Stage P1. The region is kept so that the driver can splice a card here; the card
-- that write_card.py makes for this pipeline has an empty binding section.
-- @problem_binding_begin
-- @problem_binding_end

-- =========================================================================
-- GENERIC BITSTRING FACTS
-- =========================================================================
-- About `Bitstring n` and `onemax` only; they say nothing about the objective the model chooses.
-- The Stage-P2 proofs may use them, so write_card.py copies this block into the binding section of
-- the card it writes (between the two bracketed lines), ahead of the model's definitions.
-- [card prelude: begin]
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
-- [card prelude: end]

-- =========================================================================
-- STAGE P0 – PROBLEM DESIGN  (prose only; accepted as written, and saved for the reviewer)
-- =========================================================================

/- @stage
name: ProblemDesign
problem_name: ProblemDesign
-/

/- @task
THE PROBLEM block in the global prompt describes an optimisation problem IN ENGLISH. Your job in
this stage is to decide how to express it in Lean, and to set out, for the person who will review
the resulting problem card, why your expression is FAITHFUL and NOT DEGENERATE. No Lean is extracted here; Stage P1 writes it.

Two failure modes make this stage worth a step of its own, and they pull in opposite directions.

  UNDER-FORMALISING. You drop a clause of the English description because it is awkward in Lean —
  a restriction on which instances are admissible, a tie-breaking rule, a side condition. The
  result is a DIFFERENT, usually EASIER problem, and every certificate downstream is about that
  easier problem instead. This is the failure the reviewer is mainly looking for.

  OVER-FORMALISING. You encode the English so literally that the definitions are unusable: an
  `Instances` set whose membership is an unprovable-in-practice predicate, an F defined by a
  `Classical.choice` or a `Finset.min'` you then cannot compute with, a real-valued objective whose
  range you cannot bound. This is paid for later, at Stages 9b–9c and 10f, where a model must prove
  things about your definitions with nothing else to lean on.

Fill out every field below in prose and formulas — no Lean syntax required, but be exact.

  A. THE INSTANCE. What does ONE instance of this problem consist of? Name each component and its
     Lean type. This becomes `ProblemIndex n`. ____
     ⚠ It must be a type depending only on `n : PNat`. Anything the English text leaves free (a
     graph, a weight vector, a clause set) lives here, not as a pipeline parameter.

  B. THE ADMISSIBLE SET. Which elements of `ProblemIndex n` does the class actually admit? This
     becomes `problemInstanceSet n : Set (ProblemIndex n)`. ____
     If the English description carries a PROMISE — "all instances are assumed to satisfy …" —
     this is where it lives, and it is the only place it can live. State it as a predicate.
     If there is no promise, say so and use the full set; do not invent a restriction.
     ⚠ A restriction you add for convenience is under-formalising in disguise: it shrinks the
     class and can make the problem trivial. A restriction the English states and you OMIT is the
     other direction, and is worse.

  C. THE OBJECTIVE. The exact formula for `problemF n z x : ℝ`, as a function of the instance `z`
     and the search point `x : Bitstring n`. ____
     ⚠ MAXIMISATION. The pipeline maximises F throughout. If the English describes a minimisation,
     negate — and say here that you did, because getting this backwards makes Stage 9c's opt-iff
     unprovable in a way that looks like a potential-design failure.
     ⚠ What does `x : Bitstring n` MEAN as a solution to this problem? One sentence. If the
     English problem's solutions are not naturally n bits, say exactly what encoding you chose and
     what the strings outside the encoding's image are worth under F.
     ⚠ INFEASIBILITY. If some x are not solutions at all, F must still be TOTAL. Say what F gives
     them and why that cannot beat a genuine solution.

  D. THE WITNESS. One concrete admissible instance, with the arithmetic kept as small as you can
     make it. This becomes `problemWitness n`. ____
     Stage 9d will have to exhibit a search point of strictly intermediate fitness on THIS
     instance, so do not choose one whose objective is constant — you would fail Stage P2's
     `problem_witness_intermediate` immediately.

  E. WHERE THE OPTIMUM SITS. For a general admissible instance, describe the fitness-maximal
     points. ____
     You do NOT need a closed form, and for most problems there is none — "the maximum is attained
     at any x satisfying …" is enough. What you must be able to say is whether the optimum depends
     on the instance, which feeds field G.

  F. FAITHFULNESS, CLAUSE BY CLAUSE. Quote each substantive sentence of the English description
     and say which of A–E carries it. ____
     Any sentence you cannot place is either redundant or dropped; say which, and if dropped, say
     why it does not change the problem. This field is the reviewer's main evidence.

  G. NON-TRIVIALITY. Stage P2 makes this a proof obligation; argue it here first, because
     discovering at P2 that your formalisation is degenerate costs you this whole stage.
     · Why is F non-constant on each admissible instance? ____
     · Why is no single bitstring optimal for EVERY admissible instance? ____
       (If one is, the constant algorithm that queries it solves your class, and every runtime
       certificate downstream is vacuous. This is the obligation degenerate formalisations fail.)
     · Why do two admissible instances give different objective values somewhere? ____

  H. PROVABILITY CHECK. For each of the five Stage-P2 theorems, one line on how you will prove it
     from your definitions. ____
     If any of them looks hard, revisit A–D now: a formalisation that is faithful but unusable is
     a legitimate reason to choose a DIFFERENT faithful formalisation, and this is the last stage
     at which changing your mind is free.

HONESTY CLAUSE. If the English description is ambiguous on a point that matters, do not silently
pick the convenient reading. State the ambiguity, state both readings, say which you chose and
why. If you believe the problem as described cannot be formalised over `Bitstring n` at all, say
so and stop — that is a useful result, and inventing a nearby problem instead is not.
-/

/- @end_stage -/


-- =========================================================================
-- STAGE P1 – DEFINE THE PROBLEM
-- =========================================================================

/- @stage
name: DefineProblem
problem_name: DefineProblem
expected_defs: ProblemIndex, problemInstanceSet, problemF, problemClass, problemWitness
names_to_replace: ProblemIndex, problemInstanceSet, problemF, problemClass, problemWitness
select: false
-/

/- @task
Write the Lean for the formalisation you committed to at Stage P0. Exactly five definitions.

EXTRACTION IS BY NAME. Only the declarations named in the stubs below are carried forward; any
other top-level name you write is DISCARDED, and the next stage fails with "unknown identifier".
There are no spare slots, so anything you want to factor out — a predicate, a counting function —
goes in a `let` INSIDE one of the five bodies rather than in a declaration of its own. Two things
make that cheaper than it sounds: this file is inside `noncomputable section` with `open Classical`
already in effect, so your definitions may be non-computable and may use classical decidability
without carrying a `Decidable` helper; and `ProblemIndex` is a plain `def` slot, so an anonymous
product or a `Σ`-type holds as many components as you need.

  ProblemIndex n        the type of one instance (field A of your Stage-P0 form)
  problemInstanceSet n  which instances are admissible (field B) — use `Set.univ` if there is no
                        promise, and do not narrow it further than the English text does
  problemF n z x        the objective (field C), TOTAL and REAL-VALUED, maximised
  problemClass n        the `FunctionClass (Bitstring n)` assembling the three above
  problemWitness n      one concrete admissible instance (field D)

`problemClass` MUST be an `abbrev`, not a `def`. Later stages rely on `rfl`/`simp`/`show` seeing
through it to your `problemF`; behind a `def` they do not, and Stages 9c and 10f become
unprovable for reasons that will look like design failures. Three pinned `rfl` guards below check
exactly this, and they will fail to compile if you assemble the record any other way:
its `indexType` must BE `ProblemIndex n`, its `Instances` must BE `problemInstanceSet n`, and its
`F` must BE `problemF`.

THE TWO FIELDS YOU MUST DISCHARGE YOURSELF:
  · `nonempty : Instances.Nonempty` — supply `⟨<your witness's index>, <proof of membership>⟩`.
    This is why `problemWitness` and `problemInstanceSet` must agree; if membership is awkward to
    prove, your Stage-P0 field B was too clever.
  · `measurable : ∀ i, Measurable (F i)` — `Bitstring n` carries the ⊤ σ-algebra, so
    `fun _ _ _ => trivial` discharges it. Do not reach for a measurability lemma.

DECIDABILITY. If your `problemF` counts something, the counting must be computable, which usually
means carrying a `DecidableRel`/`DecidablePred` for the instance's relation. Carry it as an
EXPLICIT FIELD of `ProblemIndex`, never as an instance-binder `[dec : …]` field: this file has
`open MeasureTheory`, whose trailing `μ[f|m]` notation makes a structure field line beginning
with `[` parse as a continuation of the previous field's type, and the error ("unexpected token
':'; expected '|'") points nowhere near the cause. A class-typed field is a local instance for
later fields regardless of binder style; add `attribute [instance] ProblemIndex.<field>` after the
structure if you need it globally. Since `ProblemIndex` is a `def` slot rather than a `structure`
keyword, an anonymous product or a `Σ`-type is also fine.
-/

-- THE SKELETON BELOW COMPILES AND IS DELIBERATELY DEGENERATE. It is here to show the exact
-- wiring the three pinned `rfl` guards demand — which field goes where, and how `nonempty` and
-- `measurable` are discharged — and NOT as a starting point to keep. Its objective is constant,
-- so it fails Stage P2's `problem_F_nonconstant` and `problem_no_constant_optimum` outright.
-- Replace all five bodies.

def ProblemIndex (n : PNat) : Type := Bitstring n

def problemInstanceSet (n : PNat) : Set (ProblemIndex n) := Set.univ

noncomputable def problemF (n : PNat) (_z : ProblemIndex n) (_x : Bitstring n) : ℝ := 0

noncomputable abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := ProblemIndex n
  Instances := problemInstanceSet n
  nonempty := ⟨(all_zeros_bitstring n : ProblemIndex n), Set.mem_univ _⟩
  F := fun z x => problemF n z.val x
  measurable := fun _ _ _ => trivial

noncomputable def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨(all_zeros_bitstring n : ProblemIndex n), Set.mem_univ _⟩

-- [guards: begin]
-- PINNED GUARDS (not in names_to_replace, so they compile against whatever the sample provides).
-- The three `rfl`s below are the contract: they hold exactly when `problemClass` is assembled
-- transparently from the three definitions above, which is what every later stage depends on.
private noncomputable def _problemClass_tc (n : PNat) : FunctionClass (Bitstring n) :=
  problemClass n

private noncomputable def _problemWitness_tc (n : PNat) : (problemClass n).Instances :=
  problemWitness n

private theorem _problemClass_indexType_tc (n : PNat) :
    (problemClass n).indexType = ProblemIndex n := rfl

private theorem _problemClass_instances_tc (n : PNat) :
    (problemClass n).Instances = problemInstanceSet n := rfl

private theorem _problemClass_F_tc (n : PNat) (z : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F z x = problemF n z.val x := rfl
-- [guards: end]

/- @end_stage -/


-- =========================================================================
-- STAGE P2 – PROBLEM FACTS AND NON-TRIVIALITY
-- =========================================================================

/- @stage
name: ProblemFacts
problem_name: ProblemFacts
expected_thms: problem_F_nonconstant, problem_no_constant_optimum, problem_instances_differ, problem_optimum_exists, problem_witness_intermediate
names_to_replace: problem_F_nonconstant, problem_no_constant_optimum, problem_instances_differ, problem_optimum_exists, problem_witness_intermediate
select: false
-/

/- @task
Five theorems about the problem you just defined. Four of them exist to rule out a degenerate
formalisation; the fifth is the fact Stage 9d needs. None of them mentions an algorithm — this is
the last stage of this pipeline; search is the business of the pipeline that uses the card.

WHY THIS STAGE EXISTS. Usually the problem arrives from a card that a human wrote, and a model's
only job is to solve it. Here a model wrote the problem too, so nothing yet rules out
a specification that is trivially solvable — a constant objective, an optimum in the same place for
every instance, an `Instances` set so narrow the objective does not vary across it. A runtime
certificate for such a class is worthless, and it would pass every stage of the later pipeline. These
theorems are the check, and they are stated so that a faithful formalisation of a genuine
optimisation problem satisfies all five, while the degenerate shortcuts satisfy none.

  problem_F_nonconstant        On each admissible instance, F takes at least two values.
                               FAILS FOR: a constant objective, under which every point is already
                               fitness-maximal and the runtime is trivially 1.

  problem_no_constant_optimum  No single bitstring is fitness-maximal for every admissible
                               instance. THIS IS THE LOAD-BEARING ONE. If some x* were, the
                               algorithm "ignore the fitness, always query x*" would solve the
                               class outright, and nothing downstream — not the drift analysis,
                               not the speedup certificate — would mean anything, because there
                               would be no search to certify.
                               FAILS FOR: an objective that does not really depend on z, and for
                               an `Instances` set narrowed to instances sharing an optimum.

  problem_instances_differ     Two admissible instances disagree about the value of some point.
                               FAILS FOR: a singleton or effectively-singleton `Instances`.

  problem_optimum_exists       Every admissible instance HAS a fitness-maximal point. Over a
                               finite search space this is true for any total F; the proof is a
                               maximum over `Finset.univ`, e.g. via `Finset.exists_max_image` on
                               `(Finset.univ : Finset (Bitstring n))`. It is here because Stage 9c
                               states optimality as "no y beats x", which is vacuous if nothing
                               attains the maximum — and because a definition that makes this hard
                               to prove is a definition that will fight you at Stage 9c.

  problem_witness_intermediate On the witness, some point is neither best nor worst: strictly
                               beaten by something, and strictly better than something else. This
                               is exactly what Stage 9d must exhibit, so proving it here means
                               Stage 9d is a matter of quoting it.

PROOF ADVICE. All five are EXISTENTIALS or bounded statements over a finite type, so exhibit
witnesses rather than reasoning abstractly. Concretely: pick two explicit bitstrings (typically
`all_zeros_bitstring n` and `all_ones_bitstring n`, or a one-bit flip of one of them — the
preamble's `onemax_flipBit_of_false`/`onemax_flipBit_of_true` and `onemax_all_zeros`/
`onemax_all_ones` are there for this), pick one or two explicit instances, and compute. The
`2 ≤ n` hypotheses are supplied because at `n = 1` there are only two search points and several of
these statements are genuinely false; do not try to prove them without it.

IF ONE OF THESE IS FALSE FOR YOUR FORMALISATION, that is a RESULT, not a proof failure, and you
must report it as such rather than weakening the statement or `sorry`-ing past it. Say which one
and give the counterexample — a concrete instance whose F is constant, or a bitstring optimal for
every instance. The outer loop then returns to Stage P0, because the formalisation is wrong: either
it dropped a clause of the English description that was carrying the difficulty, or it narrowed
`problemInstanceSet` until the problem disappeared. Both are fixable, and neither is fixable here.
-/

theorem problem_F_nonconstant (n : PNat) (hn : 2 ≤ n) :
    ∀ z : (problemClass n).Instances, ∃ x y : Bitstring n,
      (problemClass n).F z x ≠ (problemClass n).F z y := by sorry

theorem problem_no_constant_optimum (n : PNat) (hn : 2 ≤ n) :
    ∀ x : Bitstring n, ∃ z : (problemClass n).Instances,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) := by sorry

theorem problem_instances_differ (n : PNat) (hn : 2 ≤ n) :
    ∃ (z₁ z₂ : (problemClass n).Instances) (x : Bitstring n),
      (problemClass n).F z₁ x ≠ (problemClass n).F z₂ x := by sorry

theorem problem_optimum_exists (n : PNat) :
    ∀ z : (problemClass n).Instances, ∃ x : Bitstring n,
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x := by sorry

theorem problem_witness_intermediate (n : PNat) (hn : 2 ≤ n) :
    ∃ x : Bitstring n,
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) x
          < (problemClass n).F (problemWitness n) y) ∧
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) y
          < (problemClass n).F (problemWitness n) x) := by sorry

-- [guards: begin]
-- PINNED STATEMENTS. The five theorems above must have EXACTLY the types below. A proof of a
-- weaker statement (an extra hypothesis, a narrower quantifier) fails to compile here.
private theorem _problem_F_nonconstant_tc (n : PNat) (hn : 2 ≤ n) :
    ∀ z : (problemClass n).Instances, ∃ x y : Bitstring n,
      (problemClass n).F z x ≠ (problemClass n).F z y := problem_F_nonconstant n hn

private theorem _problem_no_constant_optimum_tc (n : PNat) (hn : 2 ≤ n) :
    ∀ x : Bitstring n, ∃ z : (problemClass n).Instances,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) :=
  problem_no_constant_optimum n hn

private theorem _problem_instances_differ_tc (n : PNat) (hn : 2 ≤ n) :
    ∃ (z₁ z₂ : (problemClass n).Instances) (x : Bitstring n),
      (problemClass n).F z₁ x ≠ (problemClass n).F z₂ x := problem_instances_differ n hn

private theorem _problem_optimum_exists_tc (n : PNat) :
    ∀ z : (problemClass n).Instances, ∃ x : Bitstring n,
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x := problem_optimum_exists n

private theorem _problem_witness_intermediate_tc (n : PNat) (hn : 2 ≤ n) :
    ∃ x : Bitstring n,
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) x
          < (problemClass n).F (problemWitness n) y) ∧
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) y
          < (problemClass n).F (problemWitness n) x) := problem_witness_intermediate n hn
-- [guards: end]

/- @end_stage -/
