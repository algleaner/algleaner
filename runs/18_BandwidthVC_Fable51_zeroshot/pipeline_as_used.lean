-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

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
-- THIS RUN'S PROBLEM IS ONEMAX. For an unknown z : Bitstring n we maximise, over x : Bitstring n,
--   def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)
--   abbrev onemax_class (n : ℕ+) : FunctionClass (Bitstring n) where
--     indexType := Bitstring n
--     Instances := allBitstrings n         -- ALL bitstrings of length n qualify
--     F z x     := onemax (xorBitstring x ↑z)
--     -- (`nonempty` and `measurable` are discharged in the library; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := onemax_class n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE:
--  · `(problemClass n).F z x` is DEFINITIONALLY `onemax (xorBitstring x ↑z)` (`onemax_class` is an
--    `abbrev`, hence reducible, and so is `problemClass`): BOTH `rfl` AND
--    `simp [problemClass, onemax_class]` close that equation. `show` also works, and is what you
--    want when a `rw` cannot see through the projection.
--  · RANGE:  lemma onemax_lb (x : Bitstring n) : 0 ≤ onemax x
--            lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
--    So `(problemClass n).F z x ∈ [0, n]` for every x, and the fitness GAP of a query is its number
--    of wrong bits. So any quantity you derive from the objective and normalise by n lands in
--    [0,1]. This block says what is TRUE of the objective; it does not say what to build from it.
--  · OPTIMALITY: the optimum is UNIQUE and is `bitstringCompl ↑z` —
--      lemma onemax_class_optimality (n : ℕ+) (z : (problemClass n).Instances) (x : Bitstring n) :
--        (∀ y : Bitstring n, ((problemClass n).F z) y ≤ ((problemClass n).F z) x)
--          ↔ x = bitstringCompl ↑z
--    Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any
--    statement about the query being optimal into an equation between bitstrings in one step.
--    Write `bitstringCompl z.val`, not `bitstringCompl ↑z`, in TERM position (see the coercion
--    warning above) — the length index is a metavariable there and the bare `↑z` will hang.
--    ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--      lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--      argument needs a single named optimum does not survive a change of problem, so prefer a
--      zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--  · A POINT OF INTERMEDIATE FITNESS: any query at Hamming distance 1 from the optimum has n − 1,
--    strictly between 0 and n once n ≥ 2.
--    `flipBit (bitstringCompl z.val) i` for a concrete `i : Fin n` is such a point, with
--    `i = ⟨0, n.pos⟩`; evaluate it with getBit_flipBit_same / getBit_flipBit_ne and the
--    xor_bitstring_* lemmas.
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
import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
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
abbrev problemClass (n : PNat) := onemax_class n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
-- @problem_binding_end

-- =========================================================================
-- THE TASK - design the algorithm and prove its runtime, in one go
-- =========================================================================

/- @stage
name: ZeroShotAlgorithm
problem_name: ZeroShotAlgorithm
expected_defs: AlgNEXTState, algorithmNEXT_query, algorithmNEXT_init, algorithmNEXT_step,
               algorithmNEXT, runtimeBoundNEXT
expected_thms: algorithmNEXT_query_meas, algorithmNEXT_init_meas, algorithmNEXT_step_meas,
               algorithmNEXT_runtime, runtimeBoundNEXT_beats_random_search
names_to_replace: AlgNEXTState, algorithmNEXT_query, algorithmNEXT_init, algorithmNEXT_step,
                  algorithmNEXT, runtimeBoundNEXT, algorithmNEXT_query_meas,
                  algorithmNEXT_init_meas, algorithmNEXT_step_meas, algorithmNEXT_runtime,
                  runtimeBoundNEXT_beats_random_search
select: true
-/

/- @task
Design a randomised black-box optimisation algorithm for `problemClass n`, and PROVE a bound on its
expected runtime that beats blind uniform sampling. Everything below is due in THIS response.

WHAT TO EMIT, in this order (the stubs at the end of this prompt give the exact signatures):

  1. AlgNEXTState n            the state type. A nested product of `Bitstring n`, `Bool`, `ℝ` and,
                               if your design needs one, a `Fin n → ENNReal` component. Keep it as
                               small as the design allows: every component is something the
                               measurability proofs and the runtime argument must carry.
  2. algorithmNEXT_query n     State → Bitstring n. Reads a stored component; no `rand` here.
  3. algorithmNEXT_init n      rand → State.
  4. algorithmNEXT_step n      (rand, state, fitness) → State.
  5. the three measurability lemmas, for query, init and step.
  6. algorithmNEXT n           the packaged `BlackBoxAlgorithm (Bitstring n)`. Supply the five
                               instance fields (`Prod.instMeasurableSpace`, `instTopologicalSpaceProd`,
                               `pseudoMetrizableSpace_prod`, `Prod.borelSpace`,
                               `instSecondCountableTopologyProd`, and their Pi counterparts, all
                               resolve for the state shapes above) and the three `ms_` fields from
                               the lemmas of item 5.
  7. runtimeBoundNEXT n        YOUR claimed bound on the expected runtime, as a closed form in n.
  8. algorithmNEXT_runtime     the proof that the algorithm meets it.
  9. runtimeBoundNEXT_beats_random_search
                               the proof that your bound is eventually below 2^n.

THE ALGORITHM MUST BE RANDOMISED. `algorithmNEXT_step` must use its `rand` argument so that the
next query's DISTRIBUTION genuinely depends on it, from every state the algorithm can reach. A step
function that ignores `rand`, or that consults it only on a branch no reachable state takes, makes
the whole run a deterministic function of the initial draw; its query sequence is then fixed, and
from any state whose fixed continuation never queries an optimum the expected runtime is infinite,
so no finite bound holds. Say in one sentence, alongside your definitions, WHERE the randomness
enters the state and why the algorithm can reach an optimum from every state it can be in.

THE TWO OBLIGATIONS.

  algorithmNEXT_runtime :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBoundNEXT n

  runtimeBoundNEXT_beats_random_search :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBoundNEXT n < (2 : ℝ) ^ (n : ℕ)

`runtime_bbalg_fun` is defined in THE RANDOM STREAM block at the end of the global prompt: it is
the first time index at which the algorithm's query is optimal. So the first obligation says the
expected number of steps to reach an optimum is at most your bound, for EVERY instance z of the
problem class, and the second says the bound is asymptotically better than blind uniform sampling,
which needs about 2^n queries to hit a single target.

You choose `runtimeBoundNEXT` yourself, and it appears on the RIGHT of the inequality you must
prove, so a weaker claim is a weaker obligation. The only constraint is the second theorem: the
bound has to beat 2^n eventually. Claim the weakest bound that still clears that bar and that you
can actually prove; a proved 2^n / n is worth more here than an unproved n log n.

WHAT YOU ARE GIVEN, and what you are not. The global prompt above documents the search space and
its samplers, the problem class and THE PROBLEM block, and the random stream specification
`rand_unif2 μ G rand` with the lemmas that turn its box clause into the probability of a sampler
output. That is all of it: what is written above is the entire toolkit, and no theorem in it will
hand you the bound. In particular the three measurability obligations must be discharged from
Mathlib primitives, the probability of a given draw must be derived from clause 2 of the stream
specification, and the route from a per-step probabilistic statement about your own step function
to a bound on the expectation of `runtime_bbalg_fun` is yours to construct. Budget your response
accordingly: the runtime proof is the hard part, and the measurability obligations are not free
either.

IF YOU CANNOT CLOSE THE RUNTIME PROOF, still emit the best complete set of definitions you have,
put `sorry` ONLY on `algorithmNEXT_runtime`, and state in one or two sentences what your intended
argument was and exactly where it broke down. That is strictly more useful than an abandoned
response, and it is the datum this run is collecting.
-/

abbrev AlgNEXTState (n : PNat) : Type := by sorry

noncomputable def algorithmNEXT_query (n : PNat) (state : AlgNEXTState n) : Bitstring n := by sorry

def algorithmNEXT_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : AlgNEXTState n := by sorry

noncomputable def algorithmNEXT_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × AlgNEXTState n × ℝ) : AlgNEXTState n := by sorry

lemma algorithmNEXT_query_meas (n : PNat) : Measurable (algorithmNEXT_query n) := by sorry

lemma algorithmNEXT_init_meas (n : PNat) : Measurable (algorithmNEXT_init n) := by sorry

lemma algorithmNEXT_step_meas (n : PNat) : Measurable (algorithmNEXT_step n) := by sorry

noncomputable abbrev algorithmNEXT (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := AlgNEXTState n
  instMState   := sorry
  instTState   := sorry
  instPMState  := sorry
  instBState   := sorry
  instSCTState := sorry
  query        := algorithmNEXT_query n
  ms_query     := sorry
  init         := algorithmNEXT_init n
  ms_init      := sorry
  step         := algorithmNEXT_step n
  ms_step      := sorry

noncomputable def runtimeBoundNEXT (n : PNat) : ℝ := sorry

set_option maxHeartbeats 3200000 in
theorem algorithmNEXT_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBoundNEXT n := by
  sorry

theorem runtimeBoundNEXT_beats_random_search :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBoundNEXT n < (2 : ℝ) ^ (n : ℕ) := by
  sorry

-- PINNED GUARDS (not in names_to_replace, so they compile against whatever the sample provides).
-- They pin both statements to the exact shapes this run is scored on, so a response that proves a
-- weaker or differently-quantified claim fails here rather than being counted as a pass.
private def _zeroshot_runtime_tc
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (h : 2 < n) (z : (problemClass n).Instances)
    (hm : ∀ t, G t ≤ m0) (filt : ∀ t, G t ≤ G (succ t))
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (hr : rand_unif2 μ G rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω : ENNReal).toReal) ∂μ
      ≤ runtimeBoundNEXT n :=
  algorithmNEXT_runtime fm prob_meas n h z hm filt rand hr

private def _zeroshot_beats_tc :
    ∃ n0 : PNat, ∀ n : PNat, n0 < n → runtimeBoundNEXT n < (2 : ℝ) ^ (n : ℕ) :=
  runtimeBoundNEXT_beats_random_search

/- @end_stage -/
