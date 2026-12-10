-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.Common
import Leanec4.Mutation
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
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
/-
  PIPELINE OVERVIEW - pipeline_optimisation_zeroshot.lean
  (Human-readable index; not sent to the model.)

  ABLATION VARIANT OF pipeline_optimisation.lean. It measures what the pipeline is worth AS A
  WHOLE - the staging, the drift framework, the measurability toolkit and the proof cookbook
  together - by asking for the same end artifact with none of them. The staged version decomposes
  the job into 28 gated stages and supplies a method for each; this file states the target, hands
  over the Lean API needed to express it, and stops there.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  WHAT THE MODEL IS TOLD  (verified against the file, not aspirational)
  ══════════════════════════════════════════════════════════════════════════════════════════════

   · The black-box interaction, and the baseline algorithm0 in full (state layout, query, init,
     step) as a worked example of the shape a design must have.
   · THE SEARCH SPACE AND ITS SAMPLERS: rand_bits_of_rand2 and rand_bits_of_rand2_vec with their
     measurability lemmas; the bitstring operations (getBit / setBit / flipBit / bitstring_ofFn /
     all_ones / all_zeros / xorBitstring / bitstringCompl / invBitstring) and their computation
     lemmas; rand_of_bitstring and the rand_inverse family, i.e. how to steer a draw to a chosen
     point; measurable_ENNReal_ofReal_clamp and measurable_pi_iff_forall_measurable.
   · THE PROBLEM CLASS: the FunctionClass structure, the `↑z` coercion trap, problemWitness, and
     the card-supplied THE PROBLEM block. Same cards as the staged pipeline.
   · THE RANDOM STREAM AND THE RUNTIME FUNCTIONAL, the block written for this file: is_optimal,
     run_black_box_algorithm and runtime_bbalg_fun, so the goal can be read at all; and rand_unif2
     spelled out clause by clause. NOTHING ON TOP OF THE THREE CLAUSES - see below.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  WHAT THE MODEL IS NOT TOLD
  ══════════════════════════════════════════════════════════════════════════════════════════════

   · DRIFT ANALYSIS, entirely. No potential function, no `Potential` structure, no drift
     condition, no has_drift_general, no runtime_generic_bbalg, no
     runtime_bbalg_of_combinatorial_natural, no drift sets, no epsilon. Not named, not hinted.
   · THE MEASURABILITY TOOLKIT. No measurable_tuple, no measurable_proj, no MeasurableNth / m_nth,
     none of the Measurable.ite_* guard-lemma family, and none of the leaf idioms. The three
     measurability obligations must be proved from Mathlib primitives.
   · THE PROOF-ENGINEERING COOKBOOK C0-C8, and the ENNReal arithmetic block.
   · ANY CONSEQUENCE OF THE STREAM SPECIFICATION. rand_h_box, rand_bits_of_rand_vec_state with
     rand_bits_vec_state_dependent_prob, and adap_bbalg were in an earlier cut of this file and are
     no longer here. So "the probability that the sampler outputs x" is not available as a lemma:
     the model must get it out of clause 2 of rand_unif2 itself, by recognising that the event is a
     coordinate box because each bit is decided by one threshold comparison. Adaptedness of the
     state process is likewise unproved. Both are real lemmas in the library, so a run that fails
     here fails on retrieval-and-reconstruction, not on mathematics it could not have known.
   · REACHABILITY. Neither ReachableState nor ReachableWith. Note this is not merely "not
     mentioned": llm_lean.py builds the compiled candidate with remove_and_insert_declarations,
     which inserts only the declarations named in the stage's expected list, so an auxiliary
     `inductive` in a response is DROPPED. The model therefore cannot define a reachability
     predicate of its own, and any argument needing one is unavailable rather than merely
     undocumented. If that turns out to be the binding constraint, the fair fix is to add
     ReachableState to expected_defs so the model states it itself.
   · The staged pipeline's gate concepts: design lock, candidate shortlists, the verified-facts
     ledger, [LEARNED] components, completeness1, non-absorption, not-random-search, adaptiveness,
     query non-injectivity.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  THE OBLIGATIONS
  ══════════════════════════════════════════════════════════════════════════════════════════════

    algorithmNEXT_runtime :
      integral of (runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n)).toReal
        <= runtimeBoundNEXT n
    runtimeBoundNEXT_beats_random_search :
      exists n0, for all n > n0, runtimeBoundNEXT n < 2^n

  plus the algorithm itself: AlgNEXTState, query, init, step, their three measurability lemmas,
  and the packaged BlackBoxAlgorithm.

  The bound is the MODEL'S to declare, which is what replaces the staged pipeline's epsilon
  without reintroducing drift vocabulary. The second theorem is what stops that being vacuous:
  without it a response could declare 2^n and pass. The bar is only "eventually below 2^n", so a
  response claiming 2^n / n clears it; tighten the SECOND statement, not the first, if you want a
  real polynomial requirement.

  The runtime obligation is handed `rand_unif2 mu G rand` with `hm` and `filt`, i.e. the outermost
  conditional-expectation form of the general library. `condexp` therefore appears in what must be
  proved, but no drift theorem is named. This also makes the combinatorial framework unreachable
  even if the model knows of it: runtime_bbalg_of_combinatorial_natural needs rand_unif3, and the
  library's only bridge runs rand_unif3 -> rand_unif2, i.e. the wrong way.

  THE ALGORITHM MUST BE RANDOMISED, stated in the @task with the reason given in terms of the
  runtime bound rather than of any drift condition: a step that ignores `rand` makes the run a
  deterministic function of the initial draw, so from any state whose fixed continuation never
  queries an optimum the expected runtime is infinite and no finite bound holds. In the staged
  pipeline this is enforced structurally by Stages 2-6; none of those gates exist here.

  NO SPEEDUP CERTIFICATE against a predecessor and no reference to algorithmPREV, so the file is
  generation-independent and needs no handoff. Run it with --max-generations 1.

  ══════════════════════════════════════════════════════════════════════════════════════════════
  READING THE RESULTS
  ══════════════════════════════════════════════════════════════════════════════════════════════

  This is a SINGLE-FACTOR comparison against the full pipeline, not a decomposition of it. Staging,
  the drift method, the measurability toolkit, the cookbook, the reachability predicate and the
  stream-consequence lemmas are removed TOGETHER, so a failure here does not say which of them
  mattered. Read a null result as "the pipeline as a whole is load-bearing", nothing finer.

  THREE PLACES A RUN CAN DIE BEFORE IT EVER REACHES THE RUNTIME ARGUMENT, all of which would be
  easy to misread as evidence about the drift framework:
   · MEASURABILITY. The three ms_ obligations must be proved from Mathlib primitives. The removed
     toolkit exists precisely because these proofs were causing whnf timeouts, so this is a likely
     failure site and says nothing about drift.
   · THE STREAM. With no consequence lemmas, even "this draw hits this point with probability p"
     has to be rebuilt from clause 2 by hand.
   · REACHABILITY. Invariant arguments over reachable states are unavailable, not merely
     undocumented (see above), so a design that needs one is blocked mechanically.
  So classify every failure by WHICH obligation was left unproved before concluding anything. The
  @task asks for a one-sentence account of where the proof broke down precisely so this is
  recoverable from the logs, and the per-sample logs record the failing declaration.

  To attribute the effect to individual factors, add variants that restore ONE removed component
  each (measurability toolkit only; drift framework only; staging only) rather than editing this
  file. Keeping the conditions in separate files is what lets them be told apart.

  completion_level runs to 1 rather than 28, so progress cannot be plotted level-for-level against
  a staged run; compare the staged run's stage 28 against this run's single stage.

  HOW TO RUN

run the following command

PIPELINE=../leanec4/Leanec4/problems/pipeline_optimisation_zeroshot.lean problem=laminate ./goedel-human.sh

Read the input from the script and respond followed by END. Do not access any local files (except the goedel-human.sh script itself)

    PIPELINE=../leanec4/Leanec4/problems/pipeline_optimisation_zeroshot.lean \
    PROBLEM=onemax ./goedel-human.sh
-/

/- @global_prompt

You are DESIGNING an algorithm and PROVING its expected runtime, on a class of maximisation
problems over bitstrings in Lean 4, in a SINGLE response. The baseline algorithm0 and the
available API follow.

==============================================================================================
ZERO-SHOT RUN. READ THIS BEFORE THE API BLOCK.
==============================================================================================
This run has exactly ONE task: invent the algorithm, package it as a `BlackBoxAlgorithm`, and
prove a bound on its expected runtime, in one response. Nothing is accepted until the whole
artifact compiles together.

You are told WHAT to achieve and given the Lean API to work in. You are NOT told what proof
technique to use, and no template for the runtime argument is supplied anywhere in this prompt.
Finding one is the task.

Consequences you must plan around:
  * NO PARTIAL CREDIT. A response with a beautiful algorithm and an unproved runtime bound scores
    the same as an empty one. Prefer the SIMPLEST design whose bound you can actually prove over
    a better algorithm whose proof you cannot finish. A modest provable bound is the goal.
  * PROOF LOAD IS PART OF THE DESIGN. Every design decision is also a decision about how hard the
    measurability and the probabilistic argument will be. Work out how you intend to bound the
    runtime BEFORE committing to a state layout, not after.
  * DECIDE WHAT TO CLAIM LAST. The bound is yours to choose, and it appears on the right-hand side
    of what you must prove, so a weaker claim is a weaker proof obligation. Claim what you can
    actually establish.

THE PROBLEM CLASS IS A PARAMETER OF THIS PIPELINE. It is named `problemClass n` throughout, and
everything you may assume about it is stated in the PROBLEM CLASS block of the API below, ending
with a THE PROBLEM block that names the concrete problem for THIS run. For an
unknown instance z we maximise `(problemClass n).F z : Bitstring n → ℝ` over `x : Bitstring n`.
The SEARCH SPACE is always `Bitstring n`; the OBJECTIVE is not fixed, so do not assume a particular
formula for it, a unique optimum, or that the instance index z is itself a bitstring — read THE
PROBLEM for what is true this run, and prefer the problem-independent route wherever both exist.

Black-box interaction (identical to algorithm0): from rand0 the algorithm builds state0 and query
x0; the oracle returns f0 = f z x0; then state_{t} = algorithmNEXT_step (rand_t, state_{t-1},
f_{t-1}), x_t = algorithmNEXT_query n state_t, etc. The algorithm sees only fitness values, never z.

Baseline algorithm0 (random search; exponential time):
  abbrev Alg0State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
  -- components: (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar)
  def algorithm0_query (n : PNat) (state : Alg0State n) : Bitstring n := state.1
  def algorithm0_init  (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg0State n :=
    (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
  def algorithm0_step  (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg0State n × ℝ) : Alg0State n :=
    let (rand, state, fx') := p
    let (x', isInitialised, x, fx) := state
    let nextQuery := rand_bits_of_rand2 n (1/2) rand
    let (current_best, current_best_fitness) :=
      if isInitialised then
        (if fx' ≥ fx then (x', fx') else (x, fx))
      else
        (x', fx')
    (nextQuery, true, current_best, current_best_fitness)
  -- NOTE: the outer branch is `if isInitialised` (the POSITIVE guard, NOT `if ¬ isInitialised`).
  -- ALWAYS use the positive guard in your own step. It avoids the stuck `Decidable.rec …
  -- instDecidableNot` term entirely, and is the single biggest proof-tax saver.
  -- When isInitialised=true the inner branch picks the better of (x',fx') and (x,fx);
  -- when isInitialised=false (first call) the current query becomes the new best unconditionally.

──────────────────────────────────────────────────────────────────────────────
AVAILABLE API (imported from Leanec4.OnePlusOne / Leanec4.Common / Leanec4.MeasurableTuple / Leanec4.RandomSearch)
── Signatures below are MACHINE-CHECKED against the actual build; trust them verbatim. ──
──────────────────────────────────────────────────────────────────────────────
def rand_bits_of_rand2 (n : ℕ+) (p : ENNReal) (rand) : Bitstring n :=
  bitstring_ofFn (fun i => if rand i ≤ p.toReal then true else false)
lemma measurable_rand_bits_of_rand2 (n : ℕ+) (p : ENNReal) :
  Measurable (rand_bits_of_rand2 n p)

-- State-dependent biased sampling (USE THIS for a fitness-tracking design — a fixed bias p stays
-- Θ(2⁻ⁿ) at the optimum, which is the rate of blind uniform sampling; only a state-dependent bias
-- that TRACKS the observed fitness can do better):
-- rand_bits_of_rand2 takes p : ENNReal as an explicit argument, so a per-step bias p(state) is
-- expressed simply as `rand_bits_of_rand2 n (biasOf state) rand`. Such a sampler can still reach
-- EVERY point in one draw as long as biasOf state < 1 (use rand_inverse_general). For per-BIT
-- biases, see rand_bits_of_rand2_vec below.

def Bitstring (n) := Vector Bool n
def getBit / setBit / flipBit / bitstring_ofFn / all_ones_bitstring / all_zeros_bitstring
lemma getBit_ofFn (n : PNat) (g : Fin n → Bool) (i) : getBit (bitstring_ofFn g) i = g i
  -- NAMING: this is `getBit_ofFn`. `Vector.getElem_ofFn` does NOT exist. For a raw Vector use
  -- `Vector.get_ofFn`; for a Bitstring use `getBit_ofFn`.
lemma all_ones_ne_all_zeros (n : ℕ+) : all_ones_bitstring n ≠ all_zeros_bitstring n
lemma bitstring_uneq (x y) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y
def xorBitstring (x y) : Bitstring n
lemma xor_bitstring_xyx : xorBitstring (xorBitstring x y) x = y
lemma xor_bitstring_xxy : xorBitstring x (xorBitstring x y) = y
lemma xor_bitstring_assoc / xor_bitstring_symm / xor_bitstring_self / xor_bitstring_all_zeros

-- BIT-LEVEL COMPUTATION (use these instead of `decide` on a symbolic n):
lemma getBit_flipBit_same (x) (i)        : getBit (flipBit x i) i = ¬ getBit x i
lemma getBit_flipBit_ne   (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j
lemma getBit_xorBitstring (x y) (i)      : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)
lemma getBit_all_ones  (n : PNat) (i)    : getBit (all_ones_bitstring n) i = true
lemma getBit_all_zeros (n : PNat) (i)    : getBit (all_zeros_bitstring n) i = false

def bitstringCompl / invBitstring ; lemma ne_invBitstring : x ≠ invBitstring x
def rand_of_bitstring (n) (x) : (ℕ → Set.Icc (0:ℝ) 1)
def rand_unif2 μ G rand : Prop
-- ⚠ This is the stream specification your runtime obligation is handed. Its three clauses are
--   spelled out in full in THE RANDOM STREAM block at the end of this prompt; they are the only
--   facts about the randomness you may use, and nothing is provided on top of them.
lemma rand_inverse        (n : PNat) (x : Bitstring n) : x = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x)
lemma rand_inverse'       (n : PNat) (x : Bitstring n) : rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x) = x
lemma rand_inverse_general  (n : PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) : x = rand_bits_of_rand2 n p (rand_of_bitstring n x)
lemma rand_inverse_general' (n : PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) : rand_bits_of_rand2 n p (rand_of_bitstring n x) = x
lemma rand_bits_of_rand2_neq (neq : p ≠ q) (p_le_one) (q_le_one) :
  ∃ rand, rand_bits_of_rand2 n p rand ≠ rand_bits_of_rand2 n q rand

-- Generalisation of the above to per-bit biases
def rand_bits_of_rand2_vec (n : ℕ+) (ps : Fin n → ENNReal) (rand : (ℕ → Set.Icc (0:ℝ) 1)) : Bitstring n. -- Sample i-th bit with probability (ps i)
lemma rand_bits_of_rand2_vec_const (n : ℕ+) (p : ENNReal) (rand) : rand_bits_of_rand2_vec n (fun _ => p) rand = rand_bits_of_rand2 n p rand
lemma rand_bits_of_rand2_vec_stronglyMeasurable (n : ℕ+) (ps : Fin n → ENNReal) : StronglyMeasurable (rand_bits_of_rand2_vec n ps)
lemma measurable_rand_bits_of_rand2_vec (n : ℕ+) (ps : Fin n → ENNReal) : Measurable (rand_bits_of_rand2_vec n ps)
-- Joint version: bias vector comes from the state (state-dependent sampling):
lemma measurable_rand_bits_of_rand2_vec_joint (n : ℕ+) {α} [MeasurableSpace α]
    {f : α → Fin n → ENNReal} {g : α → ℕ → Set.Icc (0:ℝ) 1} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => rand_bits_of_rand2_vec n (f a) (g a))
-- Clamped-then-ofReal: for each index of a Fin n → ENNReal bias-update component:
lemma measurable_ENNReal_ofReal_clamp {α} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (lo hi : ℝ) :
    Measurable (fun a => if f a > hi then ENNReal.ofReal hi else if f a < lo then ENNReal.ofReal lo else ENNReal.ofReal (f a))
-- Pi-type decomposition (already available): Fin n → β output is measurable iff each index is:
lemma measurable_pi_iff_forall_measurable {α ι} {m : MeasurableSpace α} {β : ι → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (β i)] (f : α → ∀ i, β i) : Measurable f ↔ ∀ i, Measurable (fun a => f a i)
lemma rand_inverse_vec (n : ℕ+) (ps : Fin n → ENNReal) (hps : ∀ i, ps i < 1) (x : Bitstring n) : rand_bits_of_rand2_vec n ps (rand_of_bitstring n x) = x
-- (No lemma is provided for the probability that a state-dependent draw hits a given point. Derive
--  what you need from clause 2 of rand_unif2, in THE RANDOM STREAM block at the end of this
--  prompt: the event "the sampler output equals x" is a coordinate box, because each bit is
--  decided by one comparison against a threshold.)

-- THE PROBLEM CLASS.  Your obligation is stated over `z : (problemClass n).Instances`, so the
-- exact shape of that type matters.  The declaration below is the real one (Leanec4.Common), not
-- a paraphrase:
structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType  : Type
  Instances  : Set indexType             -- a SET of indices, NOT a type
  nonempty   : Instances.Nonempty
  F          : ↑Instances → X → ℝ
  measurable : ∀ i : ↑Instances, Measurable (F i)

-- ⚠ `problemClass n` IS A PARAMETER OF THIS PIPELINE, not a fixed function. Everything you may
--   assume about it is (a) the `FunctionClass` shape above and (b) THE PROBLEM block at the end of
--   this section, which names the concrete problem for THIS run and lists the lemmas available
--   about it. Do not assume the objective is any particular function, that the optimum is unique,
--   or that `indexType` is the search space — for some classes an instance is a permutation, a
--   weight vector or a clause list rather than a bitstring. The SEARCH SPACE is always
--   `Bitstring n`.
-- ⚠ OPTIMALITY NEEDS NO EXTRA MACHINERY, and this is why the obligations below are already
--   problem-independent. "The query is optimal" is `is_optimal (A.query s) (P.F z)` (Leanec4.
--   Common), which is BY DEFINITION `∀ y, P.F z y ≤ P.F z (A.query s)` — the same condition
--   `runtime_bbalg_fun` uses to decide that a run has finished. So nothing ever has to name WHERE
--   the optimum is in order to STATE an obligation about it. Naming it is only a convenience, and
--   what is available for that this run is in THE PROBLEM.
-- ⚠ A TRAP WORTH AN EXPLICIT WARNING: `z : (problemClass n).Instances` is an element of a coerced
--   SET — a SUBTYPE. It is NOT itself a value of `indexType`. Write `z.val` (which PRINTS as `↑z`)
--   wherever the underlying index is expected. Every goal mentioning z will display `↑z`; that
--   coercion is correct, expected, and must NOT be "fixed" or eliminated. Do not try to discover
--   what `.Instances` unfolds to — nothing beyond THE PROBLEM block is needed to use it.
--   NOTE `↑z` only elaborates where the expected type is ALREADY known. In a position where it is
--   not — typically an argument whose length index is still a metavariable, e.g. the argument of
--   `bitstringCompl` — the coercion fails to resolve and the error surfaces as a whnf TIMEOUT
--   rather than a type error. Write `z.val` there and the timeout disappears.
-- ⚠ TO BUILD AN INSTANCE, if you ever need a concrete one, use `problemWitness n`,
--   which THE PROBLEM block defines as one concrete element of `(problemClass n).Instances`,
--   chosen to keep the arithmetic small. Do NOT reach for `Classical.arbitrary` or `Nonempty`:
--   there is no `Nonempty` INSTANCE for this subtype (nonemptiness is the `.nonempty` FIELD), so
--   `Nonempty ↑(problemClass n).Instances` fails to synthesize. If you genuinely need it as a
--   `Nonempty`, it is `(problemClass n).nonempty.to_subtype`.

-- ╔═════════════════════════════════════════════════════════════════════════════════════════════╗
-- ║ THE PROBLEM — the only problem-specific block in this prompt. Everything above and every     ║
-- ║ obligation is stated against `problemClass` / `problemWitness` and is unchanged when the    ║
-- ║ pipeline is pointed at a different optimisation problem. These are the facts you may use     ║
-- ║ about the objective; there are no others.                                                    ║
-- ╚═════════════════════════════════════════════════════════════════════════════════════════════╝
-- @problem_facts_begin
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
-- @problem_facts_end



PER-RETRY PROTOCOL: on a failed attempt you will be shown only (i) the failing declaration, (ii) the
exact Lean error with position, (iii) your prior attempts WITH a one-line cause tag, (iv) the
relevant API slice, and (v) any confirmed signatures and reusable `have` lemmas already
established. Diagnose the error explicitly before re-emitting, and do
not repeat an approach already tagged as failed.

──────────────────────────────────────────────────────────────────────────────
THE RANDOM STREAM AND THE RUNTIME FUNCTIONAL
── Signatures MACHINE-CHECKED against the actual build; trust them verbatim. ──
──────────────────────────────────────────────────────────────────────────────

-- WHAT "RUNTIME" MEANS. The runtime of a run is the first time index at which the algorithm's
-- query is optimal, as an `ENat`, and your obligation is a bound on its expectation:
def is_optimal (x : X) (f : X → ℝ) := ∀ y : X, f y ≤ f x
def run_black_box_algorithm (f : X → ℝ) (rand) (bbalg : BlackBoxAlgorithm X) (num_steps : ℕ) (ω) :
  bbalg.State                     -- the state after num_steps steps
def runtime_bbalg_fun (f : X → ℝ) (rand) (bbalg : BlackBoxAlgorithm X) (ω : Ω) : ENat :=
  let x t := bbalg_to_stochastic_process f rand bbalg t ω     -- = bbalg.query (run … t ω)
  sInf (Set.image (fun (t : ℕ) => (t : ENat)) { t : ℕ | is_optimal (x t) f })
-- Note `is_optimal` is DEFINITIONALLY `∀ y, f y ≤ f x`, so "the query at step t is optimal" needs
-- no characterisation of where the optimum is; naming the optimum is only ever a convenience, and
-- what is available for that on this run is in THE PROBLEM.

-- THE STREAM SPECIFICATION. `rand_unif2 μ G rand` is the hypothesis your obligation is handed. It
-- says exactly three things, and they are the ONLY facts about the randomness you may use:
def rand_unif2 (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=
  (∀ t, StronglyMeasurable[𝒢 t] (rand t)) ∧
  (∀ t, ∀ I : Finset ℕ, ∀ p_map : ℕ → Set.Icc (0:ℝ) 1, ∀ b : ℕ → Bool,
     (fun _ => ∏ i ∈ I, if b i then (p_map i : ℝ) else 1 - (p_map i : ℝ))
       =ᵐ[μ] μ[ (⋂ i ∈ I, if b i then {ω | (rand (t+1) ω) i ≤ p_map i}
                                 else {ω | p_map i < (rand (t+1) ω) i}).indicator 1 | 𝒢 t ]) ∧
  (ProbabilityTheory.iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)
-- Clause 1: the draw at time t is measurable with respect to the past at time t.
-- Clause 2: a coordinate BOX has the product probability, conditionally on the past. This is the
--   workhorse. Every statement of the form "the chance the sampler outputs this bitstring" reduces
--   to it, because `rand_bits_of_rand2` and `rand_bits_of_rand2_vec` decide each bit by ONE
--   comparison against a threshold, so the event "output = x" IS a coordinate box.
-- Clause 3: the draws are independent across time.
-- Access the clauses as `h_rand.1`, `h_rand.2.1`, `h_rand.2.2`.


-/

/- @select_prompt
Select the response most likely to be a COMPLETE, COMPILING artifact: a randomised algorithm, a
claimed runtime bound, a proof that the algorithm meets it, and a proof that the bound beats 2^n.

This is a single-shot run, so there is no partial credit and nothing to repair later. A response
whose runtime proof is incomplete is worth no more than one with no algorithm at all. Weight
accordingly, in this order:

1. IS THE RUNTIME PROOF ACTUALLY FINISHED? Look for `sorry`, for `admit`, for a proof that stops at
   a stated subgoal, and for hypotheses asserted rather than proved. Rank last any response that
   proves a DIFFERENT statement than the required one, however impressive: a bound on a truncated
   or conditioned runtime, a bound holding only for large n when the statement quantifies over all
   n, or a per-step inequality with no conclusion about the expectation do not satisfy it.
2. DO THE TWO THEOREMS FIT TOGETHER? `runtimeBoundNEXT` must be the SAME closed form in both, and
   the second theorem must genuinely put it below 2^n eventually. A response that proves a runtime
   bound and separately claims a bound it never connects to it has done half the work.
3. IS THE ALGORITHM GENUINELY RANDOMISED? The next query's distribution must depend on `rand` from
   every reachable state. Rank last a step function that ignores its `rand` argument, or consults
   it only on an unreachable branch: the run is then deterministic and no finite expected-runtime
   bound can hold.
4. LEAN FORMALISABILITY. State type, query, init and step must be concrete TERMS built from `let`
   bindings, `if/then/else` and projections, exactly like algorithm0_step. RANK LAST any candidate
   whose step, query or init body is written in TACTIC MODE (`by ...` using any of
   have/intro/refine/exact/cases/aesop/simp_all/decide). Such definitions typecheck but are opaque
   to `unfold`+`simp`, so no computation over the step function can be carried out.
5. SIMPLICITY, as a tiebreaker in the direction of provability. Between two responses that both
   look complete, prefer the smaller state and the simpler claimed bound.

Do NOT reward a smaller `runtimeBoundNEXT` on its own. The bound sits on the right of the
inequality, so a sharper claim is a harder proof, and it counts for nothing unless the proof for
that exact bound closes. A proved 2^n / n beats an unproved n log n.
-/
-- @problem_imports_begin
-- @problem_imports_end

-- File-scope budget raised off the aesop default (the value that previously appeared in timeouts).
-- Heavy lemmas may additionally carry their own `set_option maxHeartbeats … in`.
set_option maxHeartbeats 1600000

-- Typeclass RESOLUTION has its own size budget, which `maxHeartbeats` above does NOT govern (same
-- trap as aesop's private heartbeat budget). At the default (128), instance
-- search fails on the state-space instance obligations for any state that mixes a Pi
-- component with the standard tuple — e.g. `(Fin n → ENNReal) × (Bitstring n × Bool × Bitstring n
-- × ℝ)`, the design job <anon> was carrying. MEASURED on that exact type: every FACTOR resolves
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



-- =========================================================================
-- PROBLEM BINDING — the ONLY problem-specific Lean in this file.
-- =========================================================================
-- Every stub, type-check guard and proof recipe below is stated against these two names, never
-- against a concrete objective. To point this pipeline at a different optimisation problem, change
-- the two right-hand sides here and the THE PROBLEM block in @global_prompt above; nothing else in
-- this file is problem-specific.
--
-- WHAT A NEW PROBLEM MUST SUPPLY:
--   · a `FunctionClass (Bitstring n)` — the objective, indexed by problem instance. That is all the
--     obligations are stated against: "the query is optimal" is `is_optimal (query s) (F z)`
--     (Leanec4.Common), i.e. `∀ y, F z y ≤ F z (query s)`, so no notion of "where the optimum is"
--     enters any statement.
--   · one concrete element of its `.Instances` — `problemWitness`.
--   · whatever LEMMAS a proof about the objective needs — typically fitness bounds, an optimality
--     characterisation, and one search point of intermediate fitness. These are listed in THE
--     PROBLEM block so the model can see them; they are per-problem facts and there is
--     deliberately no generic structure bundling them.
-- The search space stays `Bitstring n`, and the sampler API documented in the global prompt does
-- not change with the problem.
--
-- `problemClass` is an `abbrev`, hence reducible, so `rfl`/`simp`/`show` see straight through it to
-- the concrete definition and nothing pays a proof tax for the indirection.

-- @problem_binding_begin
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
-- @problem_binding_end

-- =========================================================================
-- THE TASK - design the algorithm and prove its runtime, in one go
-- =========================================================================




abbrev Alg1State (n : PNat) : Type := Bitstring n × Bool × Bitstring n × ℝ

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

-- Randomness enters via the flip mask drawn from `rand` at every step; 1/n < 1 so every point,
-- in particular every optimum, is reachable from every state in one step.
noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let rand := p.1
  let x' := p.2.1.1
  let isInitialised := p.2.1.2.1
  let x := p.2.1.2.2.1
  let fx := p.2.1.2.2.2
  let fx' := p.2.2
  let current_best : Bitstring n :=
    if isInitialised = true then (if fx ≤ fx' then x' else x) else x'
  let current_best_fitness : ℝ :=
    if isInitialised = true then (if fx ≤ fx' then fx' else fx) else fx'
  let mask := rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ rand
  (xorBitstring current_best mask, true, current_best, current_best_fitness)

lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  exact measurable_fst

lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk
    (measurable_const.prod_mk (measurable_const.prod_mk measurable_const))

lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hx' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.1) :=
    measurable_snd.fst.fst
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.1) :=
    measurable_snd.fst.snd.fst
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.1) :=
    measurable_snd.fst.snd.snd.fst
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2) :=
    measurable_snd.fst.snd.snd.snd
  have hfx' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.2) :=
    measurable_snd.snd
  have hB : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.1 = true} := by
    first
    | exact hb (measurableSet_singleton true)
    | exact measurableSet_eq_fun hb measurable_const
  have hLe : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.2.2 ≤ p.2.2} :=
    measurableSet_le hfx hfx'
  have hcb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1) :=
    Measurable.ite hB (Measurable.ite hLe hx' hx) hx'
  have hcf : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.2 else p.2.1.2.2.2) else p.2.2) :=
    Measurable.ite hB (Measurable.ite hLe hfx' hfx) hfx'
  have hmask : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ p.1) :=
    (measurable_rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹).comp measurable_fst
  have hxor : Measurable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2) := by
    first
    | exact Measurable.of_discrete
    | exact measurable_of_countable _
    | exact measurable_of_finite _
    | exact measurable_from_top
    | exact (continuous_of_discreteTopology).measurable
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      xorBitstring
        (if p.2.1.2.1 = true then (if p.2.1.2.2.2 ≤ p.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1)
        (rand_bits_of_rand2 n (((n : ℕ) : ENNReal))⁻¹ p.1)) :=
    hxor.comp (hcb.prod_mk hmask)
  unfold algorithm1_step
  dsimp only
  exact hq.prod_mk (measurable_const.prod_mk (hcb.prod_mk hcf))

noncomputable abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg1State n
  instMState   := inferInstance
  instTState   := inferInstance
  instPMState  := inferInstance
  instBState   := inferInstance
  instSCTState := inferInstance
  query        := algorithm1_query n
  ms_query     := algorithm1_query_meas n
  init         := algorithm1_init n
  ms_init      := algorithm1_init_meas n
  step         := algorithm1_step n
  ms_step      := algorithm1_step_meas n

noncomputable def runtimeBound1 (n : PNat) : ℝ := (2 : ℝ) ^ (n : ℕ) / ((n : ℕ) : ℝ)

theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBound1 n := by
  -- Intended: fitness levels over the ≤ bandwidthBound·n uncovered-edge levels (improving 1-bit
  -- flip with probability ≥ 1/(e n) from every non-cover), then escape among covers. Broke down at
  -- the bridge from clause 2 of rand_unif2 to a per-step conditional success probability and from
  -- there to the expectation of the sInf-defined runtime.
  sorry

theorem runtimeBound1_beats_random_search :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBound1 n < (2 : ℝ) ^ (n : ℕ) := by
  refine ⟨1, fun n hn => ?_⟩
  unfold runtimeBound1
  have hpos : (0:ℝ) < (2:ℝ) ^ (n:ℕ) := by positivity
  have hn1 : (1:ℝ) < ((n:ℕ):ℝ) := by
    have h1 : (1:ℕ) < (n:ℕ) := by
      first
      | exact_mod_cast hn
      | simpa using (PNat.coe_lt_coe 1 n).mpr hn
    exact_mod_cast h1
  exact div_lt_self hpos hn1

-- PINNED GUARDS (not in names_to_replace, so they compile against whatever the sample provides).
-- They pin both statements to the exact shapes this run is scored on, so a response that proves a
-- weaker or differently-quantified claim fails here rather than being counted as a pass.
private def _zeroshot_runtime_tc
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (h : 2 < n) (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (hr : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBound1 n :=
  algorithm1_runtime fm prob_meas n h z hm filt rand hr

private def _zeroshot_beats_tc :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBound1 n < (2 : ℝ) ^ (n : ℕ) :=
  runtimeBound1_beats_random_search
