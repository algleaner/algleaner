-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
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
  PIPELINE OVERVIEW — pipeline_claude_opus_48_split_v9.lean
  (Human-readable index; not sent to the model.)

  Key: [I] = informal stage (prose only, uses informal model, multi-sample + selection)
       [F] = formal stage (Lean proof/definition, uses formal model)
       [F*] = formal stage with candidate selection enabled (select: true)
       [F-] = formal stage without candidate selection (select: false)
       (c: N) = wandb completion_level after passing this stage (N stages completed total)

  ══════════════════════════════════════════════════════════════════════════════
  v9 CHANGE FROM v8 — DE-SPECIALISING THE PROPERTY STAGES
  ══════════════════════════════════════════════════════════════════════════════

  Diagnosed on run pleasant-elevator-712 (job <anon>): the run spent its entire 24h wall-clock
  without passing Stage 2, 0/256 on all 32 Completeness1 rounds across 6 Stage-0 redesigns, all
  of which produced the byte-identical state type. Two causes were in this file.

   (1) THE STAGE-2 RECIPE WAS WRITTEN FOR ONE STATE LAYOUT. Every concrete line named the bias as
       `state.2.2.1`, and the layout it described — (q, isInit, ps, bf), bias BEFORE fitness — was
       the opposite of what Stage 0/1 actually generated. Models added a level for the extra field
       and landed on `state.2.2.2.1`, which is the ℝ fitness: 293 of 322 "function expected at"
       errors were exactly those two projections. v9 removes projection-counting from the recipe.
       The bias is now recovered by UNIFICATION (`apply rand_inverse_vec` rather than `rw` with the
       term spelled out), and fields are reached by `obtain` rather than by chains of `.2`.

   (2) THE RECIPE ASSUMED AN EDA, AND PROVED THE WRONG TERM. It required `induction hreach` on
       `state`'s bias, but after the query reduction the goal is about the CLAMPED OUTPUT of the
       step, so for a clamped design the bound is one `min_le_*` line and reachability is not
       needed at all. It also assumed the query IS the sampler output, which is false for any
       mutation-based design ((1+1)-EA, GA): there the witness seed is the mask carrying the
       parent to the target, not the target itself. v9 reframes Stage 2 as an INVERSION problem —
       "make `rand ↦ query (step (rand, state, f))` surjective, then invert it" — with a small
       table of seed choices per query shape, an explicit NOT-SURJECTIVE row (RLS, k-bit flip,
       pure crossover) so a doomed design is recognised in one sentence, and a CASE A / CASE B
       split that reaches for reachability only when the bias is genuinely state-carried.
       Stage 3 (NonAbsorbing) and the bias_lt_one ledger entry follow the same skeleton.

   (3) STAGE 0 STATED A FAMILY, NOT A SPECIFICATION. Its "GUARANTEEING completeness1" block
       prescribed `rand_bits_of_rand2 n (biasOf state) rand`, and gate clause (d) demanded that the
       step update a bias AND the sampler read it — wording that rejects any design whose adaptation
       lives somewhere other than the sampler's parameters, a mutation-of-an-adaptive-parent design
       included. Together with the [LEARNED]-as-bias-vector vocabulary this is the likeliest reason
       all six redesigns in 712 returned the same state type. v9 replaces the prescription with a
       DESIGN SPACE block stating five formal obligations O1–O5 — onto-in-rand, non-degenerate,
       non-uniform, fitness-driven, and the drift condition — and names ε·p as THE design objective
       with runtime 4/(ε·p). No algorithm family is mentioned anywhere in it. Gate (d) now tests
       whether the query DISTRIBUTION depends on a state component updated from f, wherever on the
       path that dependence sits. [LEARNED] keeps its name (28 downstream stages use the tag) but is
       redefined family-neutrally.

  KNOWN LIMIT, NOW STATED IN THE PROMPT RATHER THAN IMPLIED: `jump_mass` in
  `runtime_bbalg_of_combinatorial_natural` is unguarded over states — from EVERY reachable state,
  one step must reach the optimum with probability ≥ pj > 0, which is where integrability of the
  hitting time comes from. So a design that resolves coordinates incrementally and never draws
  outside the unresolved set cannot be certified by this framework however good its true runtime
  (a one-bit-flip step reaches the optimum with probability 0 whenever ≥ 2 coordinates are open).
  O1 is the cheap design-time proxy for that. The DESIGN SPACE block says so outright and gives the
  constructive workaround — let the bookkeeping WEIGHT a full-support draw rather than RESTRICT it —
  so the idea survives even though the literal implementation does not. Lifting the restriction
  would require a different runtime theorem, not a different prompt.

  Nothing outside Stages 0/2/3, the biasOf API note and two stale EDA asides changes; no stage list
  or completion_level numbering is affected.

  ══════════════════════════════════════════════════════════════════════════════
  v8 CHANGE FROM v7 — THE COMBINATORIAL DRIFT REFACTOR
  ══════════════════════════════════════════════════════════════════════════════

  v7's Stage 10d asked for ONE monolithic theorem, `algorithmNEXT_onemax_class_drift`,
  stated with `condexp (G t) μ`, `hitting g non_positive 0 N`, `Set.indicator`, `≤ᵐ[μ]`,
  `rand_unif2 μ G rand`, and the filtration bookkeeping `hm`/`filt`. It is the ONLY stage in
  the pipeline where the formal model meets measure theory proper; every other stage is
  definitional or function-measurability. It is also the stage the v7 runs reach and die on.

  v8 replaces it with `runtime_bbalg_of_combinatorial_natural` (Leanec4.CombinatorialRuntime),
  whose obligations are (a) POINTWISE statements about ONE application of `algorithmNEXT_step`,
  and (b) UNCONDITIONAL probabilities of explicitly-described sets of draws. `condexp`,
  `hitting`, `Set.indicator`, `≤ᵐ[μ]`, `G`, `hm` and `filt` disappear from every model-facing
  statement; `rand_unif2` is replaced by the filtration-free `rand_unif3`.

  Stage 10d fissions into Stages 10d–10j. THREE consequences worth knowing before reading on:

   (1) FAILURE LOCALISATION. A failed v7 Stage 10d had two indistinguishable causes: the drift
       statement was TRUE but unprovable by the model, or it was FALSE because the Stage-0/10a
       design does not achieve εNEXT. Nothing before 10d ruled out the second. In v8 the two
       separate: a failure at 10f (`improves`) or 10h (`p_mass`) means the DESIGN is wrong and
       the outer loop should restart from Stage 0; a failure at 10e (measurability) or 10j
       (assembly) means it is a PROOF problem at a fixed, correct design.

   (2) THE RUNTIME BOUND IS NOW PROVED, NOT JUST THE DRIFT. v7 stopped at a drift inequality
       plus a separate ε-comparison "speedup certificate". Stage 10j now discharges
         ∫ ω, (runtime_bbalg_fun … ω).toReal ∂μ ≤ 4 / (εNEXT n * pGoodNEXT n)
       directly. That needs one thing v7 never asked for: a JUMP set with a positive probability
       of landing on the optimum in one step (Stages 10d/10g/10i), which is what makes the
       hitting time integrable.

   (3) THERE ARE NOW TWO DRIFT CONSTANTS, NOT ONE. v7's `has_drift_general` bundled everything
       into εNEXT. The combinatorial framework's drift is ε·(p/4): ε is the potential DROP on a
       good draw, p is a lower bound on the PROBABILITY of a good draw. So Stage 10b defines
       εNEXT AND pGoodNEXT, and the speedup certificate compares PRODUCTS, not ε alone:

         driftNEXT_beats_driftPREV :
           ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
             (1 + δ) * (εPREV n * pPREV n) < εNEXT n * pGoodNEXT n

       DIRECTION MATTERS: the (1+δ) multiplies the PREVIOUS product. With it on the NEXT side
       the lemma is satisfied by an algorithm that is WORSE than its predecessor (take
       εNEXT·pGoodNEXT = 0.9·εPREV·pPREV and δ > 1/9), and certifies nothing.
       For iteration 1, algorithmPREV is random search: εPREV n = 1, pPREV n = 2⁻ⁿ, so the
       product is 2⁻ⁿ — numerically identical to v7's `εPREV n`, so the first iteration's
       certificate is the same inequality v7 asked for, restated.

  HARNESS CHANGES REQUIRED FOR v8 (outside this file):
    • Leanec4/CombinatorialRuntime.lean gained three lemmas (see GAP 1 below); rebuild its olean
      before the first v8 run.
    • the ledger/injection must now supply `pPREV` alongside `εPREV` (both `PNat → ℝ`);
      for iteration 1 use `εPREV n = 1`, `pPREV n = (punif_n n).toReal`.
    • `names_to_replace` for the 0→1 rename now covers the drift-set and drift-constant names
      listed in each stage block below.

  ══════════════════════════════════════════════════════════════════════════════
  TWO LIBRARY GAPS FOUND WHILE BUILDING v8 — BOTH NOW CLOSED
  ══════════════════════════════════════════════════════════════════════════════

  GAP 1 (RESOLVED — lemma added to Leanec4/CombinatorialRuntime.lean). The build previously
  provided the draw probability for the SCALAR sampler only, while the Stage-0 design lock steers
  every candidate toward the PER-BIT `rand_bits_of_rand2_vec` (a constant scalar bias cannot beat
  2⁻ⁿ). Stage 10h was therefore unprovable for exactly the designs this pipeline is built to
  produce. The missing lemma is now proved, alongside its ENNReal form and a nonnegativity helper:
      prob_rand_bits_vec_of_unif3       (μ-valued, = ENNReal.ofReal (∏ …))
      prob_rand_bits_vec_of_unif3_toReal (.toReal form — the one the mass obligations use)
      prod_rate_vec_nonneg               (per-bit form of prod_rate_nonneg)
  All three are in the COMBINATORIAL API block of @global_prompt below. Both sampler families are
  now first-class at Stages 10h/10i, so there is no MISSING-API stop condition left in the pipeline.

  GAP 2 (RESOLVED IN THIS FILE). The pointwise obligations quantify over
  `ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`, whereas Stages 2–6 prove their
  invariants (e.g. `bias_lt_one`) for `ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) s`.
  There was no bridge between the two anywhere in the build. v8 adds one to the preamble:
      reachableState_of_reachableWith (f) (A) (h : ReachableWith f A s) : ReachableState A.init A.step s
  (`ReachableWith` fixes the fitness fed to `step` to the TRUE fitness, so it is a sub-relation of
  `ReachableState`, which allows any fitness — the induction is two lines.) Stages 10f–10i must
  route every reachability invariant through it; the stage tasks say so explicitly.

  ══════════════════════════════════════════════════════════════════════════════
  DESIGN NOTES CARRIED INTO v8 (why the obligations look the way they do)
  ══════════════════════════════════════════════════════════════════════════════

  • `jump_mass` has NO `0 < g s` guard, unlike `p_mass`/`q_mass`/`r_mass`. The bound must hold at
    EVERY state, including already-optimal ones. Consequence for the DESIGN, not just the proof:
    the Jump set must be chosen so its probability does not depend on the state. Stage 0 now
    requires this explicitly; Stage 10i restates it.
  • `Worsen = ∅` and `BigWorsen = ∅` make Stages 10g/10h cheap, and are available exactly when the
    potential cannot increase. This is NOT required of a design: Stage 10a step 4 DETERMINES which
    case holds and, if the potential can increase, asks for genuine sets plus their mass bounds.
    Both routes are first-class. What the `≤ p/2` bound on `Worsen` really says is that improving
    draws must be at least twice as likely as worsening ones — a property of the step rule worth
    checking at design time, but not one the pipeline constrains a design to obtain by elitism.
    Note also that `Worsen` may be any SUPERSET of the increasing draws, so a coarse set with a
    computable mass is preferable to an exact one.
  • `Potential.ub` forces g ∈ [0,1], so εNEXT ≤ 1 always, and a per-step drop of "one bit" on a
    normalised potential is εNEXT ≈ 1/n, not 1.
  • THE DRIFT CONSTANTS ARE NOT FIXED AT DESIGN TIME. v7 made Stage 0 commit to a closed-form
    εNEXT and froze it through `must_match_stage0`. That is backwards under the fission: εNEXT is
    the guaranteed one-step drop of a potential that does not exist until Stage 9b, of an algorithm
    that does not exist until Stage 1, and pGoodNEXT is a worst-case probability over reachable states
    that cannot be enumerated until both do. v8 therefore asks Stage 0 for a QUALITATIVE drift
    story only, and introduces εNEXT/pGoodNEXT/pjNEXT for the first time at Stage 10a. The one thing
    Stage 0 still gates on is structural and genuinely knowable then: whether the sampling
    distribution depends on a state component the step updates from the observed fitness.

  ══════════════════════════════════════════════════════════════════════════════
  v8.1 CHANGE — STAGE 9b FISSIONS INTO 9b / 9c / 9d
  ══════════════════════════════════════════════════════════════════════════════

  v7.1 merged the definition and all its property proofs into ONE stage because define-only
  gating had twice accepted a g whose zero set was determined by bestSoFar instead of the query,
  and the downstream opt stage then failed 0/256 × 6 rounds. That merge cured the wrong-candidate
  problem but made the stage all-or-nothing: a single response had to produce a definition and
  three (later four) proofs, and a failure anywhere discarded a possibly-good g together with
  every proof already found.

  v8.1 splits it by what a failure MEANS, the same principle that drove the 10d fission:

    9b DefinePotential    [F*]  g + nonneg + ub. The bounds are the proofs that hold BY
                                CONSTRUCTION for a correctly clamped/normalised g, so they cost
                                almost nothing and they gate exactly the property a definition
                                either has or does not. Tournament selection stays HERE — this is
                                the only Stage-9 stage that chooses between candidates.
    9c PotentialOpt       [F-]  fun_opt. Fail-fast design-killer, run before the mechanical
                                stages spend compute: a false direction means the ZERO SET is
                                wrong, i.e. the design is wrong, and the outer loop returns to 9a.
    9d PotentialFineGrained [F-] fine_grained. Independent of 9c and cheap, but it rejects a
                                whole class of g (0/1 indicators) that 9b and 9c both accept.

  The zero-set requirement has NOT moved out of 9b: the WHAT-THE-OPT-IFF-FORCES section is still
  there as a binding constraint on the DEFINITION (that is where the failure is caused), and 9b
  must state its zero-set argument in prose. 9c proves it. Retaining the constraint at 9b is what
  keeps this split from re-opening the v7.1 failure mode.

  Guards move with their lemmas: _potentialNEXT_fun_tc / _pot_nonneg_tc / _pot_ub_tc stay at 9b,
  _pot_opt_tc goes to 9c, _pot_fine_grained_tc to 9d. Later Stage-9 stages need no instance block
  of their own — 9b's private instances accumulate into the context, as they already did for
  measurability.

  HARNESS: two extra stages, so completion_level runs to 28 rather than 26, and the Stage-9
  letters after 9b all shift by two (measurability 9c → 9e, packaging 9d → 9f).

  ══════════════════════════════════════════════════════════════════════════════
  STAGE LIST
  ══════════════════════════════════════════════════════════════════════════════

  Stages 0 – 9f follow v7 except for two things: the Stage-9b fission described above, and the
  removal of every Stage-0 numeric commitment. The Stage-0 SPEEDUP block is replaced by a
  QUALITATIVE drift-story block (no closed forms, no sets, no elitism requirement), gate clause (d)
  becomes the structural state-dependence check, and the "frozen εNEXT" clauses in the Stage-9a
  checklist (R4) and in @select_prompt are dropped since no constant exists before Stage 10a — a
  closed form quoted at Stage 0 would fix a number against a potential (9b) and an algorithm (1)
  that do not exist yet, and Stage 10a is not bound by it. Descriptions reproduced below.

  Stage 0   DesignLock              [I]  (c: 1)   Model commits to a concrete algorithm design:
                                          state layout, query, init, step, and a QUALITATIVE drift
                                          story (what the potential should measure, which [LEARNED]
                                          component drives it, why that beats uniform sampling). No
                                          numeric constants and no draw sets are committed here —
                                          they arrive at Stage 10a. v9 states the design space as
                                          five formal obligations (O1–O5) rather than by example,
                                          so no algorithm family is privileged; ε·p is named as the
                                          design objective. The gate checks internal
                                          consistency and that the design is not a fixed-bias
                                          dead-end.

  Stage 1   ConstructAlgorithmComponents  [F*]  (c: 2)  Implements AlgNEXTState,
                                          algorithmNEXT_query, algorithmNEXT_init, and
                                          algorithmNEXT_step in Lean, exactly matching the
                                          Stage-0 design lock.

  Stage 1c  StepMeasurability       [F-]  (c: 3)   Proves algorithmNEXT_step is measurable.

  Stage 2   Completeness1           [F-]  (c: 4)   Full one-step reachability from any REACHABLE
                                          state to ANY target bitstring.

  Stage 3   NonAbsorbing            [F-]  (c: 5)   Two seeds give two next queries.

  Stage 4   NotRandomSearch         [F-]  (c: 6)   Next query differs from the uniform sample.

  Stage 5   Adaptiveness            [F-]  (c: 7)   Fitness changes the next state.

  Stage 6   QueryNonInjectivity     [F-]  (c: 8)   Query is not injective.

  Stage 7   AlgorithmInfrastructure [F-]  (c: 9)   The five type-class instances.

  Stage 7a  InitMeasurability       [F-]  (c: 10)  algorithmNEXT_init is measurable.

  Stage 7b  QueryMeasurability      [F-]  (c: 11)  algorithmNEXT_query is measurable.

  Stage 8   ConstructAlgorithmStructure  [F*]  (c: 12)  Packages the BlackBoxAlgorithm record.

  Stage 9a  PotentialDesign         [I]   (c: 13)  Ranked shortlist of candidate potentials.

  Stage 9b  DefinePotential         [F*]  (c: 14)  potentialNEXT_fun + nonneg + ub. The
                                          definition and the two bounds that hold BY
                                          CONSTRUCTION — a candidate whose clamp/normalisation
                                          does not give [0,1] never reaches the property stages.

  Stage 9c  PotentialOpt            [F-]  (c: 15)  potentialNEXT_fun_opt — the design-killer.
                                          First property stage because a wrong zero set means the
                                          DESIGN is wrong (outer loop → 9a), not the proof.

  Stage 9d  PotentialFineGrained    [F-]  (c: 16)  potentialNEXT_fine_grained — the R5
                                          anti-indicator gate: g must take a value strictly
                                          inside (0,1) somewhere. A 0/1 potential passes
                                          9b and 9c trivially and has zero drift at Stage 10f.

  Stage 9e  PotentialMeasurability  [F-]  (c: 17)  potentialNEXT_measurable.

  Stage 9f  ConstructPotentialStructure [F-] (c: 18)  Packages the Potential record.

  ── v8 REPLACES v7's 10a–10d WITH 10a–10j ────────────────────────────────────

  Stage 10a DriftDesign             [I]   (c: 19)  Informal, and the FIRST stage at which any
                                          drift constant is named. Works out εNEXT, pGoodNEXT, pjNEXT
                                          AND the four draw sets Good/Worsen/BigWorsen/Jump, the
                                          one-step argument for each pointwise obligation, and the
                                          probability computation for each mass obligation — all
                                          against an algorithm and a potential that now exist. This
                                          is the stage that decides whether the DESIGN can work;
                                          everything after it is transcription.

  Stage 10b DefineDriftConstants    [F*]  (c: 20)  Lean definitions of εNEXT, pGoodNEXT, pjNEXT.

  Stage 10c DriftConstantProperties [F-]  (c: 21)  epsNEXT_pos, pGoodNEXT_pos, pjNEXT_pos,
                                          pjNEXT_lt_one, and driftNEXT_beats_driftPREV (the
                                          asymptotic-speedup certificate, on the PRODUCT).

  Stage 10d DefineDriftSets         [F*]  (c: 22)  Lean definitions of GoodNEXT, WorsenNEXT,
                                          BigWorsenNEXT, JumpNEXT as sets of draws, indexed by
                                          the algorithm's own state.

  Stage 10e DriftSetMeasurability   [F-]  (c: 23)  The four graph-measurability obligations.
                                          Mechanical: three known idioms, one per set shape.

  Stage 10f PositiveDrift           [F-]  (c: 24)  GoodNEXT_improves — THE mathematical heart.
                                          A pointwise statement about one call to
                                          algorithmNEXT_step. No measure theory.

  Stage 10g NegativeDriftAndJump    [F-]  (c: 25)  WorsenNEXT_worsens, BigWorsenNEXT_bigworsens
                                          (one-liners if Stage 10a found the potential
                                          non-increasing; a short contrapositive otherwise), and
                                          JumpNEXT_jumps.

  Stage 10h DriftSetMass            [F-]  (c: 26)  GoodNEXT_mass, WorsenNEXT_mass,
                                          BigWorsenNEXT_mass (trivial when the set is ∅, otherwise
                                          the GoodNEXT_mass recipe with the bound reversed).

  Stage 10i JumpMass                [F-]  (c: 27)  JumpNEXT_mass — the obligation with NO
                                          positivity guard. Separate stage because that
                                          asymmetry is the one most likely to be missed.

  Stage 10j RuntimeBound            [F-]  (c: 28)  Assembles everything into
                                          algorithmNEXT_runtime via
                                          runtime_bbalg_of_combinatorial_natural. Every argument
                                          is a named artifact from 10b–10i; no new mathematics.
                                          Pipeline complete when c = 28.
-/

/- @global_prompt

You are formally verifying properties of algorithmNEXT on the onemax problem class in Lean 4.
The algorithm definitions are fixed for this iteration; your task is to prove the property stated
in each @task block. The baseline algorithm0, available API, and proof cookbook follow.

For maximising onemax: for an unknown z : Bitstring n we maximise (f z) where
  def f (z x : Bitstring n) := onemax (xorBitstring x z)
  def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)
  lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
  lemma onemax_lb ( x : Bitstring n) : 0 ≤ onemax x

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
  -- instDecidableNot` term entirely (see C1) and is the single biggest proof-tax saver.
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
-- Θ(2⁻ⁿ) at the optimum and cannot prove Stage 10d; only a state-dependent bias that TRACKS fitness
-- can beat 2⁻ⁿ while still satisfying completeness1):
-- rand_bits_of_rand2 takes p : ENNReal as an explicit argument, so a per-step bias p(state) is
-- expressed simply as `rand_bits_of_rand2 n (biasOf state) rand`. completeness1 still holds for any
-- such p as long as biasOf state < 1 (use rand_inverse_general). For per-BIT biases, see
-- rand_bits_of_rand2_vec below.
-- NOTE: `biasOf`/`biasVecOf` are NOT real lemmas or definitions — they do not exist in the imported
-- API. They are placeholder names for whatever YOUR OWN state type uses to carry its bias.
-- Wherever `biasOf state` / `biasVecOf state` appears below, substitute your own field; do not try
-- to `exact` or `apply` them as if they were declared elsewhere. PREFER destructuring to counting
-- projections: `obtain ⟨q, isInit, best, fbest, ps⟩ := state` gives you `ps` by name, whereas
-- hand-written `state.2.2.1` chains are the single most common source of "function expected at …"
-- errors in the property stages. (The exception is a goal you must `induction hreach` on, where
-- `state` has to stay a bare variable — see Stage 2 CASE B.)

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
-- ⚠ v8: rand_unif2 is the FILTRATION-CONDITIONAL stream spec, used by Stages 1c–9d only. The drift
--   stages (10d–10j) take the filtration-free `rand_unif3` instead — see the COMBINATORIAL RUNTIME
--   FRAMEWORK block below. Do not mix them: a Stage-10 goal never mentions G, hm or filt.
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
-- (`rand_bits_vec_state_dependent_prob` existed here in v8. It is a CONDITIONAL EXPECTATION
--  under rand_unif2 — exactly the machinery the combinatorial framework removed — and no stage
--  uses it. Listing it made the API block the last place `condexp` and `rand_unif2` appeared in
--  model-facing text, inviting the reasoning v8 was built to avoid. For the probability of a
--  state-dependent draw, use prob_rand_bits_of_unif3_toReal / prob_rand_bits_vec_of_unif3_toReal
--  in the COMBINATORIAL RUNTIME FRAMEWORK block below.)

-- For PROPERTY STAGES quantifying over `∀ state` that need an invariant only true for states the
-- algorithm can actually reach (e.g. a per-step bias staying < 1 — see GUARANTEEING completeness1
-- below): quantify over reachable states only, using ReachableState (defined generically from
-- whatever init/step functions YOUR design has, with no assumption about the state's shape):
inductive ReachableState {S : Type*}
    (init : (ℕ → Set.Icc (0:ℝ) 1) → S) (step : (ℕ → Set.Icc (0:ℝ) 1) × S × ℝ → S) : S → Prop
  | base (rand : ℕ → Set.Icc (0:ℝ) 1) : ReachableState init step (init rand)
  | next {state : S} (rand : ℕ → Set.Icc (0:ℝ) 1) (f : ℝ) :
      ReachableState init step state → ReachableState init step (step (rand, state, f))
-- Usage: `ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state`. Discharge by
-- `induction hreach` — the `base` case is one concrete value (from init); the `next` case need
-- only show your invariant survives one application of `step` (typically one line from a clamp
-- in your update formula). No reasoning about unconstrained/adversarial states is ever needed.

-- THE PROBLEM CLASS.  Stages 9b–9f and 10d–10j all state their obligations over
-- `z : (onemax_class n).Instances`, so the exact shape of that type matters.  Both declarations
-- below are the real ones (Leanec4.Common / Leanec4.RandomSearch), not a paraphrase:
structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType  : Type
  Instances  : Set indexType             -- a SET of indices, NOT a type
  nonempty   : Instances.Nonempty
  F          : ↑Instances → X → ℝ
  measurable : ∀ i : ↑Instances, Measurable (F i)

abbrev onemax_class (n : ℕ+) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n           -- ALL bitstrings of length n qualify
  F z x     := onemax (xorBitstring x ↑z)
  -- (`nonempty` and `measurable` are discharged in the library; you never supply them.)

-- ⚠ THE TRAP THAT COSTS WHOLE STAGES: `z : (onemax_class n).Instances` is an element of a coerced
--   SET — the subtype `↑(allBitstrings n)`.  It is NOT a `Bitstring n`.  Write `z.val` (which
--   PRINTS as `↑z`) wherever a bitstring is expected: `xorBitstring x ↑z`, `bitstringCompl ↑z`.
--   Every goal mentioning z will display `↑z`; that coercion is correct, expected, and must NOT be
--   "fixed" or eliminated.  Do not try to discover what `.Instances` unfolds to — it is the line
--   `Instances := allBitstrings n` above, and nothing else is needed to use it.
--   `(onemax_class n).F z x` is DEFINITIONALLY `onemax (xorBitstring x ↑z)` (`onemax_class` is an
--   `abbrev`, hence reducible): BOTH `rfl` AND `simp [onemax_class]` close that equation.
-- ⚠ TO BUILD AN INSTANCE (Stage 9d must exhibit a concrete witness), pair any bitstring with its
--   membership proof:
--       (⟨all_zeros_bitstring n, allBitstrings_mem _⟩ : (onemax_class n).Instances)
--   using `allBitstrings_mem (x : Bitstring n) : x ∈ allBitstrings n`.  EVERY bitstring is a valid
--   instance, so pick whichever keeps the arithmetic smallest.
--   Do NOT reach for `Classical.arbitrary` or `Nonempty`: there is no `Nonempty` INSTANCE for this
--   subtype (nonemptiness is the `.nonempty` FIELD), so `Nonempty ↑(onemax_class n).Instances`
--   fails to synthesize.  If you genuinely need it as a `Nonempty`, it is
--   `(onemax_class n).nonempty.to_subtype`.

lemma onemax_class_optimality (n : ℕ+) (z : (onemax_class n).Instances) (x : Bitstring n) :
  (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl ↑z
-- WORKED EXAMPLE of the entire Stage-9b/9c pattern — the baseline's own potential, in
-- Leanec4.RandomSearch, which you may read as a template:
--   potential0_fun n z state := if (algorithm0 n).query state = bitstringCompl ↑z then 0 else 1
--   potential0_fun_opt       -- the Stage-9c opt-iff, proved from onemax_class_optimality in ~8 lines
class MeasurableNth ... ; def m_nth (k) : Measurable proj

-- MEASURABILITY TOOLKIT (Leanec4.MeasurableTuple, imported via RandomSearch; design-neutral):
--   measurable_proj  : tactic — closes `Measurable (fun p => p.2.1.2.2.1)` at ANY depth/layout.
--   measurable_tuple : tactic — ONE-SHOT for tuple-structured step/init/potential functions.
--     Repeatedly peels literal pairs, `if`s (all guard shapes below), projections, real arithmetic
--     (+ - * / neg max min), Finset sums/products (∑ i, … / ∏ i, …), the ENNReal bridges
--     (.toReal / ENNReal.ofReal), Bool ops (! && ||), `Sum.elim`, and it splits `Fin n → _`
--     components index-wise — BUT ONLY on the goal it runs on directly. A `Fin n → _`
--     [LEARNED] bias-update lambda that appears LATER, inside a leaf goal produced by a `refine`
--     (e.g. the `hf` argument below), is NOT split automatically — re-invoke `measurable_tuple`
--     on that subgoal (see idiom 2 below).
--     It STOPS at "real" leaves (sampler calls, pi-component reads at an index, getBit reads).
--     Close each remaining leaf with `refine` + `?_` holes + measurable_proj — NEVER with
--     `exact … (by measurable_proj)`: the by-blocks can elaborate before unification pins their
--     types, mis-assign the metavariables, and whnf-storm. The four leaf idioms:
--       exact (measurable_rand_bits_of_rand2 n p).comp measurable_fst          -- fixed-bias sampler
--       (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> measurable_tuple <;> measurable_proj)
--                          -- state-dependent-bias sampler (the extra `measurable_tuple` index-splits
--                          -- the `Fin n → ENNReal` bias-update lambda fed to `hf`; omitting it leaves
--                          -- that whole lambda as one unsolved goal)
--       (refine (measurable_pi_apply _).comp ?_; measurable_proj)    -- pi-component read at an index
--       (refine (measurable_getBit _).comp ?_ <;> measurable_proj)
--                          -- getBit of a plain state field (COMMON — e.g. `getBit x_best i` where
--                          -- x_best is a stored bitstring). If instead your bias update reads getBit
--                          -- of a bitstring resampled earlier in the SAME step (RARER), use
--                          -- (refine ((measurable_getBit _).comp
--                          --   (measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)) <;> measurable_proj)
--                          -- instead — the two idioms are not interchangeable.
--   ⚠ SYNTAX: measurable_proj and measurable_tuple are TACTICS, not terms. Write them BARE
--     wherever a tactic is expected — on their own line, after `<;>`, or as the direct argument
--     to `any_goals (…)` / `all_goals (…)`. `by measurable_proj` is a TERM (a proof object); it
--     is only legal where Lean expects a term, e.g. filling an explicit hypothesis argument like
--     `foo (hf := by measurable_proj)`. Writing `any_goals (by measurable_proj)` or
--     `all_goals (by measurable_proj)` is a PARSE ERROR (`unexpected token 'by'; expected '{' or
--     tactic`) — `any_goals`/`all_goals` take a tactic argument, and `(by measurable_proj)` is a
--     term, not a tactic. Concretely:
--       any_goals (refine foo ?_ ?_ <;> measurable_proj)   -- RIGHT (bare tactic after <;>)
--       any_goals (by measurable_proj)                     -- WRONG (parse error, do not write)
--       all_goals measurable_proj                          -- RIGHT (bare tactic)
--       all_goals (by measurable_proj)                     -- WRONG (parse error, do not write)
--   Guard lemmas behind measurable_tuple (also usable directly with `apply` if you need one leaf):
--     Measurable.ite_bool / .ite_bool_false            (guard `b = true` / `b = false`, b : Bool)
--     Measurable.ite_le / .ite_lt / .ite_ge / .ite_gt  (guard compares two ℝ terms)
--     Measurable.ite_eq_real / .ite_ne_real            (guard `f = g` / `f ≠ g` on ℝ)
--     Measurable.ite_eq_countable / .ite_ne_countable  (guard equates Bool/ℕ/Fin k/Bitstring n terms)
--   COVERAGE CONTRACT (same style rules as Stage 0/1): guards must be ATOMIC — one comparison per
--     `if`; conjunctions become nested ifs; no `dite`; no `if ¬ …` (C0/C1); branch on Bool with
--     `if`, never `match`; encode variants as Bool-tag × payload, not Sum/Option. A learned
--     `Fin n → ENNReal` bias-update component is intentionally LEFT AS A LEAF: close it with
--     `apply (measurable_pi_iff_forall_measurable _).mpr; intro i` and the clamp lemmas
--     (measurable_ENNReal_ofReal_clamp, Measurable.add/.mul, ENNReal.measurable_ofReal).

-- ENNReal arithmetic (n : PNat throughout):
-- These four need NO extra hypothesis:
lemma one_div_succ_lt_one  (n) : (1:ENNReal) / (n+1) < 1
lemma one_div_succ_toReal  (n) : ((1:ENNReal) / (n+1)).toReal = 1 / ((n:ℝ)+1)
lemma one_div_succ_lt_half (n) (h : 2 < n) : ((1:ENNReal) / (n+1)).toReal < 1/2
lemma one_div_succ_ne_half (n) (h : 2 < n) : (1:ENNReal) / (n+1) ≠ 1/2
-- These four all require (h : 2 < n) — they give 1/n, NOT 1/(n+1):
lemma one_div_lt_one  (n) (h : 2 < n) : (1:ENNReal) / n < 1
lemma one_div_toReal  (n)             : ((1:ENNReal) / n).toReal = 1 / (n:ℝ)
lemma one_div_lt_half (n) (h : 2 < n) : ((1:ENNReal) / n).toReal < 1/2
lemma one_div_ne_half (n) (h : 2 < n) : (1:ENNReal) / n ≠ 1/2
lemma enn_real_ratio_lt_one (h : a < b) : ((a:ENNReal)/b) < 1
lemma enn_real_ratio_not_top (h : a < b) : ((a:ENNReal)/b) ≠ ⊤
-- For a CLAMPED real bias of the form `ENNReal.ofReal r` (e.g. r ∈ [0.15, 0.85] from an SGD clamp),
-- prove `< 1` with the Mathlib lemma `ENNReal.ofReal_lt_one : ENNReal.ofReal r < 1 ↔ r < 1`:
--   `exact ENNReal.ofReal_lt_one.mpr (by norm_num)`   -- e.g. for the 0.85 clamp bound
-- WARNING: the lemma is `ENNReal.ofReal_lt_one` (no `_iff` suffix). `ENNReal.ofReal_lt_one_iff`,
-- `ENNReal.ofReal_lt_coe`, etc. do NOT exist — do not `exact`/`rw` them.
-- NOTE: one_div_lt_one gives (1:ENNReal)/(n:ENNReal) < 1 for n:PNat with 2<n. It does NOT
-- give a closed-form `1/3 < 1`. For a literal bias like 1/3, prove `(1/3:ENNReal) < 1` directly:
--   `by rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)`
-- and `((1/3:ENNReal)).toReal = (1/3:ℝ)` by `by rw [ENNReal.toReal_div]; simp`.

──────────────────────────────────────────────────────────────────────────────
PROOF-ENGINEERING COOKBOOK (mechanical; design-neutral — these remove tax, not search freedom)
──────────────────────────────────────────────────────────────────────────────
C0 (PREFERRED, makes C1 unnecessary). Write your selection logic with the POSITIVE guard
    `if isInitialised then … else …`, matching algorithm0. Do this and the stuck-`Decidable.rec`
    problem below never occurs. Only read C1 if you have a NEGATED guard you cannot remove.
C1 (only if you used `if ¬ b`). `if ¬ b then t else e` elaborates to a STUCK
    `Decidable.rec … instDecidableNot` that `rfl`, `decide`, plain `norm_num`, and a fresh
    `cases (instDecidableNot …)` all fail to pierce. FIX: rewrite with `if_not_bool` FIRST, turning
    it into `if b = true then e else t` whose branches are concrete; then `simp`/`split` works.
    BETTER: just rewrite the definition to the positive guard (C0) and delete the problem.
    lemma if_not_bool {α} (b : Bool) (t e : α) : (if ¬ b = true then t else e) = (if b = true then e else t)
C2. NEVER use `decide` / `native_decide` on any goal mentioning a symbolic `n : PNat` (getBit,
    flipBit, xorBitstring, ofFn, Vector.get over length ↑n). It fails with "expected type must not
    contain free or meta variables". Use the getBit_* lemmas + `simp` instead.
    NAMING: the correct lemma is `getBit_ofFn` (NOT `Vector.getElem_ofFn` — that name does not
    exist). For raw Vector use `Vector.get_ofFn`; for Bitstring use `getBit_ofFn`.
C3. `rand_inverse_general` takes ALL FOUR explicit arguments: `rand_inverse_general n p p_lt_one x`.
    It reads `x = rand_bits_of_rand2 n p (rand_of_bitstring n x)`.
    The prime variant `rand_inverse_general' n p p_lt_one x` gives the same equality flipped.
    To rewrite a `rand_bits_of_rand2 n p (rand_of_bitstring n x)` subterm to `x`, apply
    `rand_inverse_general' n p p_lt_one x` (or rewrite with `(rand_inverse_general n p p_lt_one x).symm`).
    For per-bit biases use `rand_inverse_vec n ps (fun i => …) x`.
C4. To show two tuples differ, lift a component inequality:
    `exact ne_of_apply_ne (fun s => s.2.2.2) (by …)` (or the appropriate projection). For a Bool
    flag use `congrArg (fun s => s.2.1) h` then `Bool.noConfusion`; for a real component use
    `congrArg (fun s => s.2.2.2) h` then `norm_num`. Do not expect `simp` alone to crack tuple
    disequality.
C5. `Fin n` membership obligations: `have h : 2 < (n:ℕ) := n_gt_two` then `omega` (PNat `<` casts
    to ℕ `<`); for plain positivity use `n.pos`.
C6. A no-op `simp only []` after `unfold` often forces the let-bindings to unfold enough for the
    subsequent tactic to see the `if`/projection.
C7 (query-level reductions). `query` reads `state.1` (= nextQuery), which is INDEPENDENT of the
    selection `if`. So to reduce `query (step …)`, establish a `have hq : query (step …) =
    rand_bits_of_rand2 n p rand := by unfold …; simp only []`, then `rw [hq]` and finish with C3.
    The two-step `have hq` + `rw` is more robust than a direct `exact (rand_inverse_general …).symm`,
    which can fail to match the post-`simp` goal.
C8 (measurability — DO NOT use bare `measurability`/`aesop` on the whole step). `aesop` has a FIXED
    internal heartbeat budget that `set_option maxHeartbeats` does NOT raise; on a nested-`if`
    product it times out regardless. Use the `measurable_tuple` one-shot tactic (see the
    MEASURABILITY TOOLKIT in the API above and the Stage-1c template): it peels the whole
    tuple/if/projection structure and leaves only sampler/read leaves, closed in typed
    `any_goals (refine … ?_ … <;> measurable_proj)` passes — see Stage 1c for the verified
    idioms and the two leaf-writing rules. `measurability` is fine only on small
    leaf subgoals (single projections, constants, `measurableSet_le`).

PER-RETRY PROTOCOL: when a stage fails, you will be shown only (i) the failing declaration, (ii) the
exact Lean error with position, (iii) your prior attempts WITH a one-line cause tag, (iv) the
relevant API slice, and (v) the VERIFIED-FACTS LEDGER carried from earlier stages of THIS iteration
(confirmed signatures and reusable `have` lemmas — e.g. `hlt : (biasOf …) < 1`). Diagnose the error
explicitly before re-emitting. Do not repeat a tagged-failed approach, and do not re-derive a fact
already in the ledger.

──────────────────────────────────────────────────────────────────────────────
COMBINATORIAL RUNTIME FRAMEWORK  (Leanec4.CombinatorialRuntime — Stages 10d–10j)
── Signatures MACHINE-CHECKED against the actual build; trust them verbatim. ──
──────────────────────────────────────────────────────────────────────────────
The runtime bound is NOT proved by reasoning about conditional expectations. It is proved by
supplying, to ONE theorem, a list of statements each of which is either (a) POINTWISE — about a
single application of `algorithmNEXT_step` to a single draw — or (b) an UNCONDITIONAL probability
of one explicitly-described set of draws. There is no `condexp`, no `hitting`, no `Set.indicator`,
no `≤ᵐ[μ]`, and no filtration anywhere in what you must prove.

-- THE RANDOM STREAM (filtration-free; replaces rand_unif2 everywhere in Stages 10d–10j):
def rand_unif3 (μ : Measure Ω) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=
  (∀ t, StronglyMeasurable (rand t))                                   -- h_rand.1
  ∧ (iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)          -- h_rand.2.1
  ∧ (∀ (t : ℕ) (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool),   -- h_rand.2.2
       μ {ω | rand t ω ∈ randBox I p b}
         = ENNReal.ofReal (∏ i ∈ I, if b i then (p i : ℝ) else 1 - (p i : ℝ)))
def randBox (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  ⋂ i ∈ I, if b i then {u | u i ≤ p i} else {u | p i < u i}
lemma measurableSet_randBox (I) (p) (b) : MeasurableSet (randBox I p b)

-- REACHABILITY. The pointwise obligations hand you `ReachableWith`, NOT `ReachableState`:
inductive ReachableWith {X} [MeasurableSpace X] (f : X → ℝ) (A : BlackBoxAlgorithm X) : A.State → Prop
  | base (rand) : ReachableWith f A (A.init rand)
  | next {s} (rand) : ReachableWith f A s → ReachableWith f A (A.step (rand, s, f (A.query s)))
-- ReachableWith pins the fitness fed to `step` to the TRUE fitness; ReachableState allows any.
-- So ReachableWith ⊆ ReachableState, and the bridge below lets you reuse EVERY Stage-2..6
-- invariant (bias_lt_one, etc.) inside Stages 10f–10i. USE IT — do not re-prove invariants:
lemma reachableState_of_reachableWith {X} [MeasurableSpace X]
    (f : X → ℝ) (A : BlackBoxAlgorithm X) {s : A.State}
    (h : ReachableWith f A s) : ReachableState A.init A.step s
-- Typical use inside a 10f/10g proof, where `hreach : ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`:
--   have hrs : ReachableState (algorithmNEXT n).init (algorithmNEXT n).step s :=
--     reachableState_of_reachableWith _ _ hreach
--   -- (algorithmNEXT n).init and .step are `algorithmNEXT_init n` / `algorithmNEXT_step n` by rfl,
--   -- so a Stage-2 lemma stated with the latter applies directly, possibly after `dsimp [algorithmNEXT]`.

-- DRAW PROBABILITIES available under rand_unif3. SCALAR sampler first, per-bit sampler below;
-- both families are supported, so pick the pair matching your Stage-1 step function:
lemma prob_rand_bits_of_unif3 (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
    (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}
      = ENNReal.ofReal (∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal)
lemma prob_rand_bits_of_unif3_toReal (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
    (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}).toReal
      = ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal
lemma prob_rand_bits_half_of_unif3 (n : ℕ+) (rand) (h : rand_unif3 μ rand) (t) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x} = punif_n n
lemma prob_rand_bits_half_of_unif3_toReal (n : ℕ+) (rand) (h : rand_unif3 μ rand) (t) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x}).toReal = (1/2:ℝ)^(n:ℕ)
-- PER-BIT (state-dependent / learned) rate vector — the same three shapes. USE THESE when your
-- step samples with `rand_bits_of_rand2_vec n (biasVecOf s) rand`:
lemma prob_rand_bits_vec_of_unif3 (n : ℕ+) (ps : Fin n → ℝ≥0∞)
    (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
    (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}
      = ENNReal.ofReal (∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal)
lemma prob_rand_bits_vec_of_unif3_toReal (n : ℕ+) (ps : Fin n → ℝ≥0∞)
    (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
    (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
    (μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}).toReal
      = ∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal
lemma prod_rate_vec_nonneg (n : ℕ+) (cs : Fin n → ℝ) (hcs : ∀ i, cs i ∈ Set.Icc (0:ℝ) 1)
    (x : Bitstring n) : (0:ℝ) ≤ ∏ i : Fin n, (if getBit x i then cs i else 1 - cs i)
-- The `hps` side condition is per-index `(ps i).toReal ∈ Set.Icc 0 1`. Both halves come from your
-- Stage-2 clamp: the upper from the `bias_lt_one` ledger entry via `le_of_lt`, the lower from
-- `ENNReal.toReal_nonneg` (free). Supply it as `fun i => ⟨ENNReal.toReal_nonneg, …⟩`.

-- THE ASSEMBLY THEOREM (Stage 10j calls this; you never unfold it):
theorem runtime_bbalg_of_combinatorial_natural
  {X} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (hf : ∀ t, StronglyMeasurable (rand t))                    -- h_rand.1
  (hindep : iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)   -- h_rand.2.1
  (P : FunctionClass X) (i : P.Instances)
  (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
  (ε p : ℝ) (eps_pos : 0 < ε) (p_pos : 0 < p)
  (Good Worsen BigWorsen Jump : bbalg.State → Set (ℕ → Set.Icc (0:ℝ) 1))
  (hGood      : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
  (hWorsen    : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
  (hBigWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
  (hJump      : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump q.1})
  (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u ∈ Good s,
      potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
  (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) → u ∈ Worsen s)
  (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
      potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) → u ∈ BigWorsen s)
  (jumps : ∀ s, ReachableWith (P.F i) bbalg s → ∀ u ∈ Jump s,
      potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) = 0)
  (pj : ℝ) (pj_pos : 0 < pj) (pj_lt_one : pj < 1)
  (p_mass : ∀ t, ∀ s, 0 < potential.g i s → p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
  (q_mass : ∀ t, ∀ s, 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
  (jump_mass : ∀ t, ∀ s, pj ≤ (μ {ω | rand (t+1) ω ∈ Jump s}).toReal)
  : ∫ ω, ((runtime_bbalg_fun (P.F i) rand bbalg ω : ENNReal).toReal) ∂μ ≤ 4 / (ε*p)

-- FOUR FACTS ABOUT THAT SIGNATURE THAT DECIDE YOUR DESIGN (do not guess these):
--  F1. ONE ε and ONE p serve ALL non-optimal states. `p_mass` demands `p ≤ μ(Good s)` for EVERY
--      s with g s > 0, so p is the MINIMUM over states, not a typical value. Likewise ε is the
--      WORST-CASE one-step drop. Designing for the average case fails here.
--  F2. `jump_mass` has NO `0 < g s` guard — unlike p_mass/q_mass/r_mass. It must hold at EVERY
--      state, optimal ones included. Choose `Jump s` so its PROBABILITY does not depend on s
--      (e.g. "the draw that produces one fixed bitstring"); a Jump set whose mass varies with s
--      makes this obligation false at the states where the mass is smallest.
--  F3. `worsens`/`bigworsens` are CONTRAPOSITIVES: you must show that ANY draw which increases
--      the potential lies in `Worsen s`. There are two ways to satisfy them, and BOTH are normal:
--        • `Worsen s = ∅` — available exactly when the potential can never increase from a
--          reachable non-optimal state. A selection rule that keeps the better of (new, stored)
--          gives this, and the proof is one `absurd` line.
--        • a NON-EMPTY `Worsen s` — a combinatorially described set containing every
--          potential-increasing draw, discharged at the mass stage by `μ(Worsen s) ≤ p/2`.
--      The second is the general case and is what a design that resamples freely, or that updates
--      a learned model in a way that can regress, will need. The real content of the `≤ p/2` bound
--      is that IMPROVING draws must be at least twice as likely as worsening ones — a property of
--      the step rule, checked at Stage 10a. Note the asymmetry that makes this easier than it
--      looks: `Worsen` may be any SUPERSET of the increasing draws, so a coarse, easily-described
--      set with a computable mass is preferable to the exact one.
--  F4. `Potential.ub` forces g ∈ [0,1]. A normalised potential drops by about 1/n per improving
--      step, so εNEXT ≈ 1/n — NOT 1. The bound is 4/(ε·p); with ε ≈ 1/n and p ≈ 1/n it is ≈ 4n².

-- MEASURABILITY OF A DRAW SET (Stage 10e). The obligation is measurability of a SUBSET of
-- `State × draws`, not of a function, so `measurable_tuple` does not apply. Exactly three idioms
-- cover every set shape this pipeline produces:
--   (i) EMPTY set (a negative set Stage 10a determined to be empty):
--         exact MeasurableSet.const False
--   (ii) STATE-INDEPENDENT set cut out by `sampler draw = <constant bitstring>`:
--         exact ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
--           (measurableSet_singleton c)
--       (`Measurable f` IS `∀ s, MeasurableSet s → MeasurableSet (f ⁻¹' s)`, and `f ⁻¹' {c}` is
--        definitionally `{q | f q = c}` — so you APPLY the measurability fact to the singleton.
--        `MeasurableSet {c}` is free: Bitstring n carries the ⊤ σ-algebra.)
--   (iii) STATE-DEPENDENT set cut out by `sampler draw = <function of the state>`:
--         exact measurableSet_eq_fun_of_countable <measurable in the draw> <measurable in the state>
--       e.g. `measurableSet_eq_fun_of_countable ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
--             ((measurable_from_top (f := fun s => targetOf s)).comp measurable_fst)`.
--       `measurable_from_top` discharges any function OUT OF a Bitstring/finite type.
-- Idiom (ii) is strictly cheaper than (iii); prefer a state-independent set wherever the design
-- allows it (and F2 says the Jump set must be one anyway).
-/

/- @select_prompt
Select the design proposal most likely to lead to a COMPLETE formally-verified Lean 4 proof
that algorithmNEXT is asymptotically faster than algorithmPREV on the onemax problem class.

Weight proposals on the following criteria (in order of importance):
1. DRIFT PLAUSIBILITY (v8: QUALITATIVE at this stage — no constants are committed until Stage 10a,
   because the potential does not exist until Stage 9b). Rank on whether the step rule can make
   progress faster than uniform sampling AT ALL: does the sampler read a state component that the
   step UPDATES from the observed fitness, and is there a stated reason why that concentrates the
   next query toward improvements? Rank last a candidate whose sampling distribution is constant
   or ignores f — near the optimum its improvement probability is Θ(2⁻ⁿ) whatever potential is
   chosen later, so no Stage-9/10 work can rescue it.
   Do NOT reward a candidate for quoting a specific εNEXT or pGoodNEXT here; a number invented before
   the potential exists is noise, and Stage 10a is not bound by it. DO reward a candidate that
   names the state or phase where its own drift argument is weakest — that is the case Stage 10a
   must quantify, and a candidate that has already located it is likelier to survive Stage 10f.
2. COMPLETENESS1 WITNESS: is there a clear one-step witness reducing nextQuery to ANY x?
   Per-bit biases clamped strictly below 1 always work; designs that only reach a restricted
   set in one step fail Stage 2 and should be ranked low.
3. LEAN FORMALISABILITY: are the state type, step function, and potential definition likely
   to produce measurable, composable Lean 4 terms without painful type-class gaps?
   CRITICAL SUB-CRITERION: the step (and query/init) MUST be a concrete TERM — chains of `let`
   bindings and `if/then/else`, exactly like algorithm0_step. RANK LAST any candidate whose
   step/query/init body is written in TACTIC MODE, i.e. as `by …` using ANY of `have`/`intro`/
   `refine`/`refine'`/`exact`/`cases`/`aesop`/`simp_all`/`decide` — a `by intro i; …` used to build
   a `Fin n → ENNReal` bias field is the most common offender, but a `by have … refine' (…)` body is
   just as bad. Such definitions typecheck (so they PASS Stage 1) but are OPAQUE: Stages 2–10
   `unfold`+`simp` cannot reduce them, so completeness1 and every later proof become essentially
   impossible. A `let`/`if`-only term with the SAME logic is ALWAYS strictly better — prefer it even
   if the tactic-mode candidate looks tidier or more explicit.
4. NOVELTY: among equally provable designs, prefer one that differs structurally from the
   previous algorithm (to preserve search diversity across outer iterations).

Among viable candidates, prefer designs with a FITNESS-TRACKING [LEARNED] state component —
designs with a constant, non-adaptive bias provably cannot beat 2⁻ⁿ and should be ranked last even
if the rest of the design is clean. Do NOT prefer a candidate for naming a closed-form εNEXT:
that constant is FIXED AT STAGE 10a, against a potential and an algorithm that do not exist yet at
Stage 0, so a number quoted here is unverifiable and binds nothing.

FOR POTENTIAL-FUNCTION CANDIDATES (Stages 9a/9b), weight instead: R1 OPT-IFF, R2 BOUNDS,
R3 MEASURABILITY STYLE, R4 DRIFT COMPATIBILITY, R5 FINE-GRAINED — the checklist stated in the
Stage-9a task, in that order of importance. Rank last a tactic-mode body, exactly as for
algorithm candidates. Only R1 is restated here, because it decides most matches and because a
formal-stage judge is shown the declarations with comments stripped and so cannot re-read it:

  R1 is provable only if the ZERO SET of g is EXACTLY the optimal-query states. The Stage-9c
  obligation is LITERALLY
      potentialNEXT_fun n z s ≤ 0 ↔ ∀ y, (onemax_class n).F z y ≤ (onemax_class n).F z (query s)
  and by onemax_class_optimality its right-hand side holds iff `algorithmNEXT_query n s` equals
  `bitstringCompl ↑z`. Note it quantifies over EVERY state of the type and every n : ℕ+ — the opt
  lemma gets no `2 < n` hypothesis and no reachability hypothesis.
  MECHANICAL CHECK, apply to both candidates before anything else: find the term that makes g
  vanish, and read the query component off `algorithmNEXT_query` in the declarations shown to you
  — do not assume a tuple depth. If g's zero set is determined by any component OTHER than the one
  the query returns (a best-so-far, a fitness, a learned bias), the iff is FALSE in both directions
  over arbitrary states and the candidate MUST lose, however clean it looks. If g vanishes where
  the query equals z rather than `bitstringCompl ↑z`, it is equally false: onemax(xorBitstring q z)
  is MAXIMAL (= n) at the optimum, so the fitness term must be inverted and normalised — e.g.
  1 − onemax(xorBitstring (query s) z)/n, optionally plus a nonnegative learned term vanishing on
  that same zero set.
-/


-- File-scope budget raised off the aesop default (the value that previously appeared in timeouts).
-- Heavy runtime lemmas (Stages 10–11) additionally carry their own `set_option maxHeartbeats … in`.
set_option maxHeartbeats 1600000

-- Typeclass RESOLUTION has its own size budget, which `maxHeartbeats` above does NOT govern (same
-- trap as aesop's private heartbeat budget, cookbook item C8). At the default (128), instance
-- search fails on the Stage-7/8 state-space obligations for any state that mixes a [LEARNED] Pi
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
-- v8 PREAMBLE ADDITION — the ReachableWith → ReachableState bridge (header GAP 2)
-- =========================================================================
-- The combinatorial drift obligations (Stages 10f–10i) quantify over
-- `ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`, but every invariant proved in
-- Stages 2–6 (`bias_lt_one` above all) is stated for
-- `ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) s`.
-- `ReachableWith` fixes the fitness fed to `step` to the TRUE fitness of the current query, while
-- `ReachableState` allows an arbitrary fitness — so `ReachableWith` is a sub-relation and the
-- conversion is a two-case induction. Without this, Stages 10f–10i would have to re-prove every
-- reachability invariant from scratch.

lemma reachableState_of_reachableWith {X : Type} [MeasurableSpace X]
    (f : X → ℝ) (A : BlackBoxAlgorithm X) {s : A.State}
    (h : ReachableWith f A s) : ReachableState A.init A.step s := by
  induction h with
  | base rand => exact ReachableState.base rand
  | next rand _ ih => exact ReachableState.next rand _ ih

-- =========================================================================
-- STAGE 0 – DESIGN LOCK  (text-only gate; no Lean object extracted; no `sorry` budget)
-- =========================================================================

-- ==================== Stage 0 ====================
-- @design_rationale_start
-- ```lean4
-- /-
-- ════════ DESIGN‑LOCK FORM — algorithm1 (generation 1; parent = algorithm0) ════════
-- 
-- DESIGN BY DELTA
--   0's step rule, in one sentence:
--       Draw a fresh unbiased 1/2 bitstring as the next query, and (positive guard on
--       isInitialised) keep the better of the just‑evaluated query and the stored best.
--   WHERE 0 LOSES ε·p:
--       The draw never reads the state, so D is the uniform product measure at EVERY
--       reachable state.  The state already contains the only fitness information the run
--       has (bestSoFar / bestFitnessSoFar) and the sampler ignores it, so the probability of
--       producing any prescribed improvement is 2⁻ⁿ everywhere — identically at the first
--       step and at a state whose stored best is ONE bit from the optimum.  Because the draw
--       is state‑independent, no graded potential can rescue it either: a graded potential
--       needs the next query to concentrate near a good point, and 0's does not, so 0 is
--       forced onto the 0/1 potential with ε0 = 1, p0 = 2⁻ⁿ.  The endgame state
--       (stored best at Hamming distance 1 from bitstringCompl z) is where the waste is
--       total: information worth a 1/n improving probability is present and unused.
--   THE MINIMAL CHANGE that raises ε·p at exactly that state:
--       Replace the constant scalar bias 1/2 by a per‑bit bias vector ANCHORED at
--       current_best:  ps i = n/(n+1) if getBit current_best i, else 1/(n+1).
--       Equivalently: next query = current_best with each coordinate independently flipped
--       with probability 1/(n+1).  At the endgame state the single needed flip now has
--       probability (1/(n+1))·(n/(n+1))^(n−1) ≈ 1/(e n) instead of 2⁻ⁿ.
--       Nothing else in the algorithm changes.
--   WHAT YOU KEEP UNCHANGED from 0:
--       state tuple (Bitstring × Bool × Bitstring × ℝ) and its meaning; query = state.1;
--       init verbatim (unbiased 1/2 first query, isInitialised = false, all_zeros, 0);
--       the POSITIVE guard `if isInitialised`; the elitist `if fx' ≥ fx` selection.
--       Inherited rather than re‑argued:  O2 (non‑absorbing — same invertible‑sampler
--       argument, scalar → vec), O1 (same rand_of_bitstring inversion, rand_inverse_general'
--       → rand_inverse_vec), P1 (query is still a projection, so still non‑injective),
--       and the Stage‑1c tuple/if skeleton (only the sampler leaf changes).
--       O3 becomes CHEAPER (1/(n+1) ≠ 1/2 by one_div_succ_ne_half).  O4 is newly satisfied.
--   EXPECTED EFFECT on ε·p:
--       2⁻ⁿ  →  ≈ 1/(3n²) at the worst reachable non‑optimal state
--       (ε1 ≈ 1/n from a normalised distance potential, p1 ≈ 1/(e(n+1)) ≥ 1/(3(n+1))),
--       i.e. runtime 4/(ε·p) ≈ 12n² instead of Θ(2ⁿ).
-- 
-- STATE tuple + meaning:
--       (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar)
--         · nextQuery          : Bitstring n — the point the oracle will be asked about next.
--         · isInitialised      : Bool — false only at the init state (positive‑guard flag).
--         · bestSoFar          : Bitstring n  [LEARNED] — the highest‑fitness point evaluated
--               so far; UPDATED FROM f by the `fx' ≥ fx` comparison, and READ BY D as the
--               anchor of the bias vector.  This is the O4 carrier.
--         · bestFitnessSoFar   : ℝ  [LEARNED] — its fitness; updated from f, and the memory
--               that drives the selection (D depends on it through the anchor).
-- 
-- query expression:
--       algorithm1_query n state = state.1
-- 
-- init expression:
--       algorithm1_init n rand = (rand_bits_of_rand2 n (1/2) rand, false,
--                                 all_zeros_bitstring n, 0)          -- identical to 0
-- 
-- step expression for nextQuery (and the selection/update rule):
--       current_best         := if isInitialised then (if fx' ≥ fx then x' else x) else x'
--       current_best_fitness := if isInitialised then (if fx' ≥ fx then fx' else fx) else fx'
--       ps                   := fun i => if getBit current_best i
--                                        then (n : ENNReal)/((n : ENNReal)+1)
--                                        else 1/((n : ENNReal)+1)
--       nextQuery            := rand_bits_of_rand2_vec n ps rand
--       returned state       := (nextQuery, true, current_best, current_best_fitness)
--       (Two separate atomic `if`s instead of one pair‑valued `if`: no projection‑of‑if term
--        for measurable_tuple to peel, guards are `ite_bool` and `ite_ge`.)
-- 
-- P1 non‑injective query — witnessing pair of states:
--       s₁ := ((all_zeros_bitstring n), true, (all_zeros_bitstring n), (0:ℝ))
--       s₂ := ((all_zeros_bitstring n), true, (all_zeros_bitstring n), (1:ℝ))
--       algorithm1_query n s₁ = all_zeros_bitstring n = algorithm1_query n s₂, while s₁ ≠ s₂
--       by C4:  ne_of_apply_ne (fun s => s.2.2.2) (by norm_num).
-- 
-- P2 not‑random‑search:
--       nextQuery = rand_bits_of_rand2_vec n ps rand with ps ≢ 1/2.  Concretely, at the
--       REACHABLE state
--         s₀ := algorithm1_step n (r, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), f)
--       the init query is all_zeros (rand_inverse'), so the isInitialised = false branch sets
--       current_best = all_zeros_bitstring n, hence getBit current_best i = false for all i
--       (getBit_all_zeros) and ps = fun _ => 1/((n:ENNReal)+1).  Then
--         rand_bits_of_rand2_vec n (fun _ => 1/(n+1)) rand
--           = rand_bits_of_rand2 n (1/(n+1)) rand                (rand_bits_of_rand2_vec_const)
--       and 1/(n+1) ≠ 1/2 (one_div_succ_ne_half n n_gt_two), so rand_bits_of_rand2_neq
--       supplies a rand with rand_bits_of_rand2 n (1/(n+1)) rand ≠ rand_bits_of_rand2 n (1/2) rand.
--       More generally the mass of D is concentrated within O(1) Hamming distance of
--       bestSoFar, whereas the 1/2 draw spreads it uniformly.
-- 
-- P3 completeness1 (O1) — nextQuery as a function of rand, and the seed:
--       Q(rand, state, f) = rand_bits_of_rand2_vec n ps rand, where ps is computed FRESH
--       inside the step from current_best.  The draw IS the query, so the seed for an
--       arbitrary target y : Bitstring n is S = y, i.e. rand := rand_of_bitstring n y.
--       Side condition (Stage 2 CASE A — no reachability needed, the bias is built at the
--       point of use):
--         hps : ∀ i, ps i < 1
--           · getBit current_best i = true  branch:  (n:ENNReal)/((n:ENNReal)+1) < 1
--                 by enn_real_ratio_lt_one (n < n+1);
--           · false branch:                 1/((n:ENNReal)+1) < 1  by one_div_succ_lt_one n.
--       Chain (C7 shape):
--         have hq : algorithm1_query n (algorithm1_step n (rand_of_bitstring n y, state, f))
--                     = rand_bits_of_rand2_vec n ps (rand_of_bitstring n y) := by
--               unfold algorithm1_query algorithm1_step; simp only []
--         rw [hq]; exact rand_inverse_vec n ps hps y
--       Every bit can come out either way from any state (both branch values lie strictly
--       between 0 and 1), so D has FULL SUPPORT at every reachable state.
-- 
-- P4 non‑absorbing — for EVERY state and fitness f, two rands with distinct next queries:
--       rand₁ := rand_of_bitstring n (all_zeros_bitstring n)
--       rand₂ := rand_of_bitstring n (all_ones_bitstring n)
--       By the P3 chain (same hps) the two next queries are all_zeros_bitstring n and
--       all_ones_bitstring n, distinct by (all_ones_ne_all_zeros n).  No state ignores rand:
--       ps i ∈ {1/(n+1), n/(n+1)} is never 0 or 1.
-- 
-- P5 adaptive — which fitness comparison changes the next state:
--       `if fx' ≥ fx` (observed fitness of the previously issued query x' against the stored
--       bestFitnessSoFar) selects current_best and current_best_fitness; current_best is the
--       anchor of ps, so the comparison changes D itself, not merely the bookkeeping.
--       Structural O4 trace:  nextQuery ← ps ← current_best ← (fx' ≥ fx) ← f.  ✔
-- 
-- DRIFT STORY (qualitative)
--   what the potential should MEASURE:
--       The normalised Hamming distance to the optimum of the BEST point the run has
--       committed to, counting the query currently pending in the state: in words,
--       "how far the run's best evaluated‑or‑pending point still is from bitstringCompl z,
--       as a fraction of n".  It is ≥ 0, ≤ 1 (Potential.ub, via onemax_lb / onemax_ub),
--       and 0 exactly when the optimum is the pending query or the stored best — i.e.
--       exactly when the optimum has been reached.  Before initialisation the placeholder
--       all_zeros best is not counted, so the isInitialised flag is read too:
--         g z s = (if isInitialised then min (d(nextQuery)) (d(bestSoFar)) else d(nextQuery)) / n,
--         with d(y) = (n:ℝ) − onemax (xorBitstring y ↑z).
--       Both guards are atomic; onemax is a Finset sum of getBit reads, so this is inside
--       measurable_tuple's coverage.
--   which STATE COMPONENT the potential should read:
--       bestSoFar  [LEARNED]  (together with nextQuery, which is drawn from it, and the
--       isInitialised flag).  The potential must read BOTH the anchor and the pending draw:
--       reading the anchor alone makes g independent of rand and p_mass unprovable; reading
--       the pending query alone makes g non‑monotone and q_mass unprovable.
--   update statement — how the [LEARNED] component changes with f each step:
--       bestSoFar ← x' when fx' ≥ fx, else unchanged (and ← x' unconditionally on the first
--       step).  Under ReachableWith the fitness fed to step is the TRUE fitness of the query,
--       so the update is genuinely elitist: d(current_best) = min (d(x')) (d(x)) = n·g(s).
--   drift story:
--       Because selection is elitist, n·g never increases: after the step,
--       g(step(u,s,f)) = min (d(new query)) (n·g(s)) / n ≤ g(s) for EVERY draw u — so the
--       Worsen and BigWorsen sets are EMPTY (F3 first bullet, one `absurd` line each).
--       A non‑optimal state has current_best at distance d_e = n·g(s) ≥ 1, hence at least one
--       wrong coordinate i₀; the draw that keeps all other coordinates and flips i₀ produces
--       a query at distance d_e − 1, dropping g by exactly ε = 1/n.  Under rand_unif3 its
--       mass is, by prob_rand_bits_vec_of_unif3_toReal, exactly
--           (1/(n+1)) · (n/(n+1))^(n−1)  ≈ 1/(e n),
--       the SAME value at every state (each non‑flipped coordinate contributes n/(n+1)
--       whether its anchor bit is true or false), so p is uniform in s as F1 demands.
--       For the jump clause, the draw producing bitstringCompl ↑z outright has mass
--       ∏ᵢ (1/(n+1) or n/(n+1)) ≥ (1/(n+1))ⁿ =: pj > 0 at EVERY state, optimal ones included
--       (F2 satisfied by a uniform lower bound rather than a constant mass).
--       So ε·p ≈ (1/n)·(1/(e n)) ≈ 1/(3n²) at the worst state, against 0's 2⁻ⁿ:
--       per‑step improvement 1/n instead of 2⁻ⁿ, runtime ≈ 12n² instead of Θ(2ⁿ).
--   what could make it FAIL (read this as "WHERE 1 LOSES ε·p"):
--       The certificate is pinned by the ENDGAME state — stored best at Hamming distance 1
--       from bitstringCompl z.  There, exactly one of n coordinates is the right one to flip,
--       so the improving mass is (1/(n+1))·(n/(n+1))^(n−1) ≈ 1/(e n), and since ε and p are
--       worst‑case over all reachable non‑optimal states, that single state sets p1 for the/-
-- ════════ DESIGN‑LOCK FORM — algorithm1 (generation 1; parent = algorithm0) ════════
-- 
-- DESIGN BY DELTA
--   0's step rule, in one sentence:
--       Draw a fresh unbiased 1/2 bitstring as the next query, and (positive guard on
--       isInitialised) keep the better of the just‑evaluated query and the stored best.
--   WHERE 0 LOSES ε·p:
--       The draw never reads the state, so D is the uniform product measure at EVERY
--       reachable state.  The state already contains the only fitness information the run
--       has (bestSoFar / bestFitnessSoFar) and the sampler ignores it, so the probability of
--       producing any prescribed improvement is 2⁻ⁿ everywhere — identically at the first
--       step and at a state whose stored best is ONE bit from the optimum.  Because the draw
--       is state‑independent, no graded potential can rescue it either: a graded potential
--       needs the next query to concentrate near a good point, and 0's does not, so 0 is
--       forced onto the 0/1 potential with ε0 = 1, p0 = 2⁻ⁿ.  The endgame state
--       (stored best at Hamming distance 1 from bitstringCompl z) is where the waste is
--       total: information worth a 1/n improving probability is present and unused.
--   THE MINIMAL CHANGE that raises ε·p at exactly that state:
--       Replace the constant scalar bias 1/2 by a per‑bit bias vector ANCHORED at
--       current_best:  ps i = n/(n+1) if getBit current_best i, else 1/(n+1).
--       Equivalently: next query = current_best with each coordinate independently flipped
--       with probability 1/(n+1).  At the endgame state the single needed flip now has
--       probability (1/(n+1))·(n/(n+1))^(n−1) ≈ 1/(e n) instead of 2⁻ⁿ.
--       Nothing else in the algorithm changes.
--   WHAT YOU KEEP UNCHANGED from 0:
--       state tuple (Bitstring × Bool × Bitstring × ℝ) and its meaning; query = state.1;
--       init verbatim (unbiased 1/2 first query, isInitialised = false, all_zeros, 0);
--       the POSITIVE guard `if isInitialised`; the elitist `if fx' ≥ fx` selection.
--       Inherited rather than re‑argued:  O2 (non‑absorbing — same invertible‑sampler
--       argument, scalar → vec), O1 (same rand_of_bitstring inversion, rand_inverse_general'
--       → rand_inverse_vec), P1 (query is still a projection, so still non‑injective),
--       and the Stage‑1c tuple/if skeleton (only the sampler leaf changes).
--       O3 becomes CHEAPER (1/(n+1) ≠ 1/2 by one_div_succ_ne_half).  O4 is newly satisfied.
--   EXPECTED EFFECT on ε·p:
--       2⁻ⁿ  →  ≈ 1/(3n²) at the worst reachable non‑optimal state
--       (ε1 ≈ 1/n from a normalised distance potential, p1 ≈ 1/(e(n+1)) ≥ 1/(3(n+1))),
--       i.e. runtime 4/(ε·p) ≈ 12n² instead of Θ(2ⁿ).
-- 
-- STATE tuple + meaning:
--       (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar)
--         · nextQuery          : Bitstring n — the point the oracle will be asked about next.
--         · isInitialised      : Bool — false only at the init state (positive‑guard flag).
--         · bestSoFar          : Bitstring n  [LEARNED] — the highest‑fitness point evaluated
--               so far; UPDATED FROM f by the `fx' ≥ fx` comparison, and READ BY D as the
--               anchor of the bias vector.  This is the O4 carrier.
--         · bestFitnessSoFar   : ℝ  [LEARNED] — its fitness; updated from f, and the memory
--               that drives the selection (D depends on it through the anchor).
-- 
-- query expression:
--       algorithm1_query n state = state.1
-- 
-- init expression:
--       algorithm1_init n rand = (rand_bits_of_rand2 n (1/2) rand, false,
--                                 all_zeros_bitstring n, 0)          -- identical to 0
-- 
-- step expression for nextQuery (and the selection/update rule):
--       current_best         := if isInitialised then (if fx' ≥ fx then x' else x) else x'
--       current_best_fitness := if isInitialised then (if fx' ≥ fx then fx' else fx) else fx'
--       ps                   := fun i => if getBit current_best i
--                                        then (n : ENNReal)/((n : ENNReal)+1)
--                                        else 1/((n : ENNReal)+1)
--       nextQuery            := rand_bits_of_rand2_vec n ps rand
--       returned state       := (nextQuery, true, current_best, current_best_fitness)
--       (Two separate atomic `if`s instead of one pair‑valued `if`: no projection‑of‑if term
--        for measurable_tuple to peel, guards are `ite_bool` and `ite_ge`.)
-- 
-- P1 non‑injective query — witnessing pair of states:
--       s₁ := ((all_zeros_bitstring n), true, (all_zeros_bitstring n), (0:ℝ))
--       s₂ := ((all_zeros_bitstring n), true, (all_zeros_bitstring n), (1:ℝ))
--       algorithm1_query n s₁ = all_zeros_bitstring n = algorithm1_query n s₂, while s₁ ≠ s₂
--       by C4:  ne_of_apply_ne (fun s => s.2.2.2) (by norm_num).
-- 
-- P2 not‑random‑search:
--       nextQuery = rand_bits_of_rand2_vec n ps rand with ps ≢ 1/2.  Concretely, at the
--       REACHABLE state
--         s₀ := algorithm1_step n (r, algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), f)
--       the init query is all_zeros (rand_inverse'), so the isInitialised = false branch sets
--       current_best = all_zeros_bitstring n, hence getBit current_best i = false for all i
--       (getBit_all_zeros) and ps = fun _ => 1/((n:ENNReal)+1).  Then
--         rand_bits_of_rand2_vec n (fun _ => 1/(n+1)) rand
--           = rand_bits_of_rand2 n (1/(n+1)) rand                (rand_bits_of_rand2_vec_const)
--       and 1/(n+1) ≠ 1/2 (one_div_succ_ne_half n n_gt_two), so rand_bits_of_rand2_neq
--       supplies a rand with rand_bits_of_rand2 n (1/(n+1)) rand ≠ rand_bits_of_rand2 n (1/2) rand.
--       More generally the mass of D is concentrated within O(1) Hamming distance of
--       bestSoFar, whereas the 1/2 draw spreads it uniformly.
-- 
-- P3 completeness1 (O1) — nextQuery as a function of rand, and the seed:
--       Q(rand, state, f) = rand_bits_of_rand2_vec n ps rand, where ps is computed FRESH
--       inside the step from current_best.  The draw IS the query, so the seed for an
--       arbitrary target y : Bitstring n is S = y, i.e. rand := rand_of_bitstring n y.
--       Side condition (Stage 2 CASE A — no reachability needed, the bias is built at the
--       point of use):
--         hps : ∀ i, ps i < 1
--           · getBit current_best i = true  branch:  (n:ENNReal)/((n:ENNReal)+1) < 1
--                 by enn_real_ratio_lt_one (n < n+1);
--           · false branch:                 1/((n:ENNReal)+1) < 1  by one_div_succ_lt_one n.
--       Chain (C7 shape):
--         have hq : algorithm1_query n (algorithm1_step n (rand_of_bitstring n y, state, f))
--                     = rand_bits_of_rand2_vec n ps (rand_of_bitstring n y) := by
--               unfold algorithm1_query algorithm1_step; simp only []
--         rw [hq]; exact rand_inverse_vec n ps hps y
--       Every bit can come out either way from any state (both branch values lie strictly
--       between 0 and 1), so D has FULL SUPPORT at every reachable state.
-- 
-- P4 non‑absorbing — for EVERY state and fitness f, two rands with distinct next queries:
--       rand₁ := rand_of_bitstring n (all_zeros_bitstring n)
--       rand₂ := rand_of_bitstring n (all_ones_bitstring n)
--       By the P3 chain (same hps) the two next queries are all_zeros_bitstring n and
--       all_ones_bitstring n, distinct by (all_ones_ne_all_zeros n).  No state ignores rand:
--       ps i ∈ {1/(n+1), n/(n+1)} is never 0 or 1.
-- 
-- P5 adaptive — which fitness comparison changes the next state:
--       `if fx' ≥ fx` (observed fitness of the previously issued query x' against the stored
--       bestFitnessSoFar) selects current_best and current_best_fitness; current_best is the
--       anchor of ps, so the comparison changes D itself, not merely the bookkeeping.
--       Structural O4 trace:  nextQuery ← ps ← current_best ← (fx' ≥ fx) ← f.  ✔
-- 
-- DRIFT STORY (qualitative)
--   what the potential should MEASURE:
--       The normalised Hamming distance to the optimum of the BEST point the run has
--       committed to, counting the query currently pending in the state: in words,
--       "how far the run's best evaluated‑or‑pending point still is from bitstringCompl z,
--       as a fraction of n".  It is ≥ 0, ≤ 1 (Potential.ub, via onemax_lb / onemax_ub),
--       and 0 exactly when the optimum is the pending query or the stored best — i.e.
--       exactly when the optimum has been reached.  Before initialisation the placeholder
--       all_zeros best is not counted, so the isInitialised flag is read too:
--         g z s = (if isInitialised then min (d(nextQuery)) (d(bestSoFar)) else d(nextQuery)) / n,
--         with d(y) = (n:ℝ) − onemax (xorBitstring y ↑z).
--       Both guards are atomic; onemax is a Finset sum of getBit reads, so this is inside
--       measurable_tuple's coverage.
--   which STATE COMPONENT the potential should read:
--       bestSoFar  [LEARNED]  (together with nextQuery, which is drawn from it, and the
--       isInitialised flag).  The potential must read BOTH the anchor and the pending draw:
--       reading the anchor alone makes g independent of rand and p_mass unprovable; reading
--       the pending query alone makes g non‑monotone and q_mass unprovable.
--   update statement — how the [LEARNED] component changes with f each step:
--       bestSoFar ← x' when fx' ≥ fx, else unchanged (and ← x' unconditionally on the first
--       step).  Under ReachableWith the fitness fed to step is the TRUE fitness of the query,
--       so the update is genuinely elitist: d(current_best) = min (d(x')) (d(x)) = n·g(s).
--   drift story:
--       Because selection is elitist, n·g never increases: after the step,
--       g(step(u,s,f)) = min (d(new query)) (n·g(s)) / n ≤ g(s) for EVERY draw u — so the
--       Worsen and BigWorsen sets are EMPTY (F3 first bullet, one `absurd` line each).
--       A non‑optimal state has current_best at distance d_e = n·g(s) ≥ 1, hence at least one
--       wrong coordinate i₀; the draw that keeps all other coordinates and flips i₀ produces
--       a query at distance d_e − 1, dropping g by exactly ε = 1/n.  Under rand_unif3 its
--       mass is, by prob_rand_bits_vec_of_unif3_toReal, exactly
--           (1/(n+1)) · (n/(n+1))^(n−1)  ≈ 1/(e n),
--       the SAME value at every state (each non‑flipped coordinate contributes n/(n+1)
--       whether its anchor bit is true or false), so p is uniform in s as F1 demands.
--       For the jump clause, the draw producing bitstringCompl ↑z outright has mass
--       ∏ᵢ (1/(n+1) or n/(n+1)) ≥ (1/(n+1))ⁿ =: pj > 0 at EVERY state, optimal ones included
--       (F2 satisfied by a uniform lower bound rather than a constant mass).
--       So ε·p ≈ (1/n)·(1/(e n)) ≈ 1/(3n²) at the worst state, against 0's 2⁻ⁿ:
--       per‑step improvement 1/n instead of 2⁻ⁿ, runtime ≈ 12n² instead of Θ(2ⁿ).
--   what could make it FAIL (read this as "WHERE 1 LOSES ε·p"):
--       The certificate is pinned by the ENDGAME state — stored best at Hamming distance 1
--       from bitstringCompl z.  There, exactly one of n coordinates is the right one to flip,
--       so the improving mass is (1/(n+1))·(n/(n+1))^(n−1) ≈ 1/(e n), and since ε and p are
--       worst‑case over all reachable non‑optimal states, that single state sets p1 for the
--       whole run.  Everything else is faster than the bound credits: at distance d_e the
--       true improving mass is d_e times larger, and multi‑bit corrections are ignored
--       entirely, so the early phase is thrown away in the constants.  The mutation rate is
--       also FIXED at 1/(n+1) — only the anchor is learned — so the algorithm carries no
--       memory of WHICH coordinates it has already resolved: at distance 1 it re‑randomises
--       all n coordinates to fix one, and the n−1 coordinates the history has effectively
--       settled still absorb a (n/(n+1))^(n−1) ≈ 1/e factor of the mass.  A successor should
--       attack exactly this: keep the state layout, but let the history WEIGHT the bias
--       vector per coordinate (resolved coordinates pushed toward 0 or 1 under a clamp, still
--       < 1 so O1 and the jump clause survive) so that the endgame improving mass rises from
--       ≈ 1/(e n) toward Θ(1), taking ε·p from ≈ 1/(3n²) toward ≈ 1/n.  Secondary weakness:
--       pj = (n+1)^(−n) is astronomically small — adequate here, since jump_mass only needs
--       positivity for integrability, but useless if a future bound has to be quantitative
--       in pj.  A third, milder risk: ε = 1/n assumes the potential drops by a full unit of
--       Hamming distance per improving step; a potential that measured fitness gaps in a
--       coarser way would shrink ε without buying anything back in p.
-- ════════════════════════════════════════════════════════════════════════════════
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx) := state
  let current_best : Bitstring n :=
    if isInitialised then (if fx' ≥ fx then x' else x) else x'
  let current_best_fitness : ℝ :=
    if isInitialised then (if fx' ≥ fx then fx' else fx) else fx'
  let ps : Fin n → ENNReal :=
    fun i =>
      if getBit current_best i then (n : ENNReal) / ((n : ENNReal) + 1)
      else 1 / ((n : ENNReal) + 1)
  let nextQuery := rand_bits_of_rand2_vec n ps rand
  (nextQuery, true, current_best, current_best_fitness)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  -- peels the 4-tuple, the two atomic selection `if`s and every projection,
  -- leaving only the state-dependent-bias sampler leaf
  measurable_tuple
  -- the sampler leaf: split into the bias-update lambda (hf) and the rand read (hg)
  any_goals (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)
  -- hg (and any plain projection remnants)
  any_goals measurable_proj
  -- hf : the `Fin n → ENNReal` bias-update lambda.  Index-split it, then factor the index
  -- component through the (measurable) selection bitstring: every function out of
  -- `Bitstring n` is measurable, so no `getBit` leaf is needed.
  any_goals
    (refine (measurable_pi_iff_forall_measurable _).mpr ?_
     intro i
     have hb : Measurable (fun a : ((ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) =>
         if a.2.1.2.1 = true then (if a.2.2 ≥ a.2.1.2.2.2 then a.2.1.1 else a.2.1.2.2.1)
         else a.2.1.1) := by
       measurable_tuple
       all_goals measurable_proj
     exact (measurable_from_top (f := fun x : Bitstring n =>
         if getBit x i = true then (n : ENNReal) / ((n : ENNReal) + 1)
         else 1 / ((n : ENNReal) + 1))).comp hb)

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  -- The bias vector is computed FRESH inside the step (CASE A): every component is either
  -- n/(n+1) or 1/(n+1), both < 1, so reachability is not needed.
  obtain ⟨q, isInit, best, fbest⟩ := state
  refine ⟨rand_of_bitstring n x, 0, ?_⟩
  unfold algorithm1_query algorithm1_step
  simp only []
  apply rand_inverse_vec
  intro i
  split_ifs
  all_goals
    first
      | exact one_div_succ_lt_one _
      | exact enn_real_ratio_lt_one (ENNReal.lt_add_right (by simp) (by norm_num))
      | exact enn_real_ratio_lt_one (by simp)
      | simp [enn_real_ratio_lt_one]
      | (apply ENNReal.div_lt_one_of_lt
         exact ENNReal.lt_add_right (by simp) (by norm_num))

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  -- Stage 2 step 0: name every field, so no projection chains are needed.
  obtain ⟨q, isInit, best, fbest⟩ := state
  -- The INVERSION skeleton of Stage 2, packaged once and used on two distinct targets.
  -- The bias vector is computed FRESH inside the step (CASE A): every component is either
  -- n/(n+1) or 1/(n+1), both < 1, so reachability is not needed.
  have key : ∀ y : Bitstring n,
      algorithm1_query n
        (algorithm1_step n (rand_of_bitstring n y, (q, isInit, best, fbest), f)) = y := by
    intro y
    unfold algorithm1_query algorithm1_step
    simp only []
    apply rand_inverse_vec
    intro i
    split_ifs
    all_goals
      first
        | exact one_div_succ_lt_one _
        | exact enn_real_ratio_lt_one (ENNReal.lt_add_right (by simp) (by norm_num))
        | exact enn_real_ratio_lt_one (by simp)
        | simp [enn_real_ratio_lt_one]
        | (apply ENNReal.div_lt_one_of_lt
           exact ENNReal.lt_add_right (by simp) (by norm_num))
  refine ⟨rand_of_bitstring n (all_ones_bitstring n),
          rand_of_bitstring n (all_zeros_bitstring n), ?_⟩
  rw [key, key]
  exact all_ones_ne_all_zeros n

-- ==================== Stage 5 ====================
/-- The constantly-1 random seed: rand_const_one i = 1 for every i.  Used as the witness rand
    in the shortcut lemma `not_rs_corollary1` below. -/
def rand_const_one (_: ℕ) := (1 : Set.Icc (0:ℝ) 1)

/-- Shortcut witness: rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n (every
    threshold 1 ≤ 0.5 fails, so every bit samples to 0).  Consequently, if the algorithm under
    rand_const_one and zero fitness produces any bitstring OTHER than all_zeros, the triple
    (rand_const_one, state, f = 0) is already a valid witness for
    algorithm1_not_random_search. -/
lemma not_rs_corollary1 (n : PNat)
  ( state : Alg1State n )
  ( hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state )
  ( h : algorithm1_query n (algorithm1_step n ((rand_const_one, state, 0)))
      ≠ all_zeros_bitstring n ) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  refine ⟨rand_const_one, state, 0, hreach, ?_⟩
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  rw [hz]
  exact h
lemma algorithm1_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  -- STEP 1.  The constantly-1 seed samples every bit to 0 at bias 1/2, so the init state built
  -- from `rand_const_one` is the concrete tuple (all_zeros, false, all_zeros, 0).
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  have hb : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_init n rand_const_one) := ReachableState.base rand_const_one
  have hinit : algorithm1_init n rand_const_one
      = ((all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ)) : Alg1State n) := by
    unfold algorithm1_init
    rw [hz]
  rw [hinit] at hb
  -- STEP 2.  At that reachable state the step's bias vector is CONSTANT at 1/(n+1) ≠ 1/2
  -- (isInitialised = false, so current_best = all_zeros and every bit takes the `else` branch).
  have hhalf_le_one : (1/2 : ENNReal) ≤ 1 := by
    first
      | exact le_of_lt (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
      | (rw [one_div]; exact le_of_lt (ENNReal.inv_lt_one.mpr (by norm_num)))
      | (rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num))
      | simp
      | norm_num
  have hp_ne : (1:ENNReal) / ((n:ENNReal) + 1) ≠ 1/2 := by
    first
      | exact one_div_succ_ne_half n n_gt_two
      | exact one_div_succ_ne_half _ n_gt_two
      | simpa using one_div_succ_ne_half n n_gt_two
  have hp_le : (1:ENNReal) / ((n:ENNReal) + 1) ≤ 1 := by
    first
      | exact le_of_lt (one_div_succ_lt_one n)
      | exact le_of_lt (one_div_succ_lt_one _)
      | simpa using le_of_lt (one_div_succ_lt_one n)
  have hex : ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
      rand_bits_of_rand2 n ((1:ENNReal) / ((n:ENNReal) + 1)) rand
        ≠ rand_bits_of_rand2 n (1/2) rand := by
    first
      | exact rand_bits_of_rand2_neq n ((1:ENNReal)/((n:ENNReal)+1)) (1/2) hp_ne hp_le hhalf_le_one
      | exact rand_bits_of_rand2_neq hp_ne hp_le hhalf_le_one
      | exact rand_bits_of_rand2_neq (n := n) hp_ne hp_le hhalf_le_one
      | exact rand_bits_of_rand2_neq (n := n) (p := (1:ENNReal)/((n:ENNReal)+1))
                (q := (1/2 : ENNReal)) hp_ne hp_le hhalf_le_one
  obtain ⟨rand, hrand⟩ := hex
  -- STEP 3.  Reduce the query of the step at that state to the scalar sampler (C7) and conclude.
  refine ⟨rand, ((all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ)) : Alg1State n),
          0, hb, ?_⟩
  unfold algorithm1_query algorithm1_step
  simp only []
  first
    | (simp only [getBit_all_zeros, rand_bits_of_rand2_vec_const]
       exact hrand)
    | (simp only [getBit_all_zeros, rand_bits_of_rand2_vec_const]
       simpa using hrand)
    | (simp only [getBit_all_zeros]
       rw [rand_bits_of_rand2_vec_const]
       exact hrand)
    | (simp [getBit_all_zeros, rand_bits_of_rand2_vec_const]
       exact hrand)
    | (simpa [getBit_all_zeros, rand_bits_of_rand2_vec_const] using hrand)

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hn2 : (2:ℕ) < (n:ℕ) := n_gt_two
  -- the two bias values that the design can hold, and the fact that both are < 1
  have hq_lt : ((n:ENNReal))/((n:ENNReal)+1) < 1 :=
    enn_real_ratio_lt_one (ENNReal.lt_add_right (by simp) (by norm_num))
  have hp_lt : ((1:ENNReal))/((n:ENNReal)+1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | exact one_div_succ_lt_one _
      | exact enn_real_ratio_lt_one (by simp)
  have hbias_lt : ∀ (b : Bitstring n) (i : Fin n),
      (if getBit b i then ((n:ENNReal))/((n:ENNReal)+1)
       else ((1:ENNReal))/((n:ENNReal)+1)) < 1 := by
    intro b i
    split_ifs
    all_goals first | exact hq_lt | exact hp_lt
  have hvec : ∀ (b y : Bitstring n),
      rand_bits_of_rand2_vec n
        (fun i => if getBit b i then ((n:ENNReal))/((n:ENNReal)+1)
                  else ((1:ENNReal))/((n:ENNReal)+1))
        (rand_of_bitstring n y) = y := by
    intro b y
    first
      | exact rand_inverse_vec n _ (fun i => hbias_lt b i) y
      | (apply rand_inverse_vec
         intro i
         exact hbias_lt b i)
  -- the two biases are DIFFERENT: 1/(n+1) ≠ n/(n+1)
  have hpq : ((1:ENNReal))/((n:ENNReal)+1) ≠ ((n:ENNReal))/((n:ENNReal)+1) := by
    have hden0 : ((n:ENNReal)+1) ≠ 0 := by simp
    have hdent : ((n:ENNReal)+1) ≠ ⊤ := by simp
    have hne1n : (1:ENNReal) ≠ (n:ENNReal) := by
      intro hh
      first
        | (have h3 : (1:ℕ) = (n:ℕ) := by exact_mod_cast hh
           omega)
        | (have h3 := congrArg ENNReal.toReal hh
           simp at h3
           omega)
        | (have h3 := congrArg ENNReal.toReal hh
           simp at h3
           norm_cast at h3
           omega)
        | (simp at hh
           omega)
    intro h
    apply hne1n
    first
      | (calc (1:ENNReal)
              = (1:ENNReal)/((n:ENNReal)+1) * ((n:ENNReal)+1) :=
                (ENNReal.div_mul_cancel hden0 hdent).symm
            _ = ((n:ENNReal))/((n:ENNReal)+1) * ((n:ENNReal)+1) := by rw [h]
            _ = (n:ENNReal) := ENNReal.div_mul_cancel hden0 hdent)
      | (have h2 := congrArg (fun t : ENNReal => t * ((n:ENNReal)+1)) h
         simpa [ENNReal.div_mul_cancel, hden0, hdent] using h2)
      | (rw [ENNReal.div_eq_div_iff hden0 hdent hden0 hdent] at h
         simpa using h)
      | (field_simp at h
         simpa using h)
  -- a seed that separates the two biases
  obtain ⟨w, hw⟩ : ∃ rd : (ℕ → Set.Icc (0:ℝ) 1),
      rand_bits_of_rand2 n ((1:ENNReal)/((n:ENNReal)+1)) rd
        ≠ rand_bits_of_rand2 n ((n:ENNReal)/((n:ENNReal)+1)) rd := by
    first
      | exact rand_bits_of_rand2_neq hpq (le_of_lt hp_lt) (le_of_lt hq_lt)
      | exact rand_bits_of_rand2_neq (n := n) hpq (le_of_lt hp_lt) (le_of_lt hq_lt)
      | exact rand_bits_of_rand2_neq n ((1:ENNReal)/((n:ENNReal)+1))
                ((n:ENNReal)/((n:ENNReal)+1)) hpq (le_of_lt hp_lt) (le_of_lt hq_lt)
  -- THE REACHABLE WITNESS STATE: one step past init, with stored query all_zeros and best all_ones
  have hst : algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), (0:ℝ))
      = ((all_zeros_bitstring n, true, all_ones_bitstring n, (0:ℝ)) : Alg1State n) := by
    have h1 : algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n),
          algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), (0:ℝ))
        = ((rand_bits_of_rand2_vec n
              (fun i => if getBit (all_ones_bitstring n) i then ((n:ENNReal))/((n:ENNReal)+1)
                        else ((1:ENNReal))/((n:ENNReal)+1))
              (rand_of_bitstring n (all_zeros_bitstring n)),
            true, all_ones_bitstring n, (0:ℝ)) : Alg1State n) := by
      unfold algorithm1_step algorithm1_init
      -- after `rand_inverse'` the `isInitialised = false` guards must still be reduced away:
      -- `simp` turns every `if False then _ else _` into its else-branch, closing the goal.
      first
        | (simp only []
           rw [rand_inverse' n (all_ones_bitstring n)]
           simp
           done)
        | (simp only []
           rw [rand_inverse' n (all_ones_bitstring n)]
           norm_num
           done)
        | (simp only []
           rw [rand_inverse' n (all_ones_bitstring n)]
           simp only [Bool.false_eq_true, if_false, ite_false]
           done)
        | (simp only []
           rw [rand_inverse' n (all_ones_bitstring n)]
           simp only [Bool.false_eq_true, if_false, ite_false]
           rfl)
        | (simp [rand_inverse']
           done)
        | (dsimp only
           simp [rand_inverse']
           done)
    rw [h1, hvec]
  have hreach : ReachableState (algorithm1_init n) (algorithm1_step n)
      ((all_zeros_bitstring n, true, all_ones_bitstring n, (0:ℝ)) : Alg1State n) := by
    have hbase : ReachableState (algorithm1_init n) (algorithm1_step n)
        (algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n))) :=
      ReachableState.base _
    have hb := ReachableState.next (rand_of_bitstring n (all_zeros_bitstring n)) (0:ℝ) hbase
    rwa [hst] at hb
  -- STEERING: fitness 1 keeps the stored query (all_zeros) as best, fitness -1 keeps all_ones,
  -- and one step later that difference shows up in the QUERY through the bias vector.
  have ha : ∀ u v : (ℕ → Set.Icc (0:ℝ) 1),
      algorithm1_query n (algorithm1_step n (v,
        algorithm1_step n (u,
          ((all_zeros_bitstring n, true, all_ones_bitstring n, (0:ℝ)) : Alg1State n), (1:ℝ)),
        (-1:ℝ)))
      = rand_bits_of_rand2 n ((1:ENNReal)/((n:ENNReal)+1)) v := by
    intro u v
    unfold algorithm1_query algorithm1_step
    first
      | (norm_num [getBit_all_zeros, rand_bits_of_rand2_vec_const]
         done)
      | (simp only []
         norm_num [getBit_all_zeros, rand_bits_of_rand2_vec_const]
         done)
      | (dsimp only
         norm_num [getBit_all_zeros, rand_bits_of_rand2_vec_const]
         done)
      | (simp only []
         simp [getBit_all_zeros, rand_bits_of_rand2_vec_const]
         done)
  have hb2 : ∀ u v : (ℕ → Set.Icc (0:ℝ) 1),
      algorithm1_query n (algorithm1_step n (v,
        algorithm1_step n (u,
          ((all_zeros_bitstring n, true, all_ones_bitstring n, (0:ℝ)) : Alg1State n), (-1:ℝ)),
        (-1:ℝ)))
      = rand_bits_of_rand2 n ((n:ENNReal)/((n:ENNReal)+1)) v := by
    intro u v
    unfold algorithm1_query algorithm1_step
    first
      | (norm_num [getBit_all_ones, rand_bits_of_rand2_vec_const]
         done)
      | (simp only []
         norm_num [getBit_all_ones, rand_bits_of_rand2_vec_const]
         done)
      | (dsimp only
         norm_num [getBit_all_ones, rand_bits_of_rand2_vec_const]
         done)
      | (simp only []
         simp [getBit_all_ones, rand_bits_of_rand2_vec_const]
         done)
  refine ⟨((all_zeros_bitstring n, true, all_ones_bitstring n, (0:ℝ)) : Alg1State n),
          hreach, w, w, 1, -1, -1, ?_⟩
  first
    | (rw [ha w w, hb2 w w]
       exact hw)
    | (intro hc
       apply hw
       rw [← ha w w, ← hb2 w w]
       exact hc)

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨((all_zeros_bitstring n, true,  all_ones_bitstring n, (0:ℝ)) : Alg1State n),
          ((all_zeros_bitstring n, false, all_ones_bitstring n, (0:ℝ)) : Alg1State n),
          rfl, ?_⟩
  -- C4: lift the disequality from the Bool flag component `s.2.1`.
  first
    | exact ne_of_apply_ne (fun s : Alg1State n => s.2.1) (by simp)
    | exact ne_of_apply_ne (fun s : Alg1State n => s.2.1) (by norm_num)
    | exact ne_of_apply_ne (fun s : Alg1State n => s.2.1) (by decide)
    | (intro h
       have h2 := congrArg (fun s : Alg1State n => s.2.1) h
       simp at h2)
    | (intro h
       have h2 := congrArg (fun s : Alg1State n => s.2.1) h
       exact Bool.noConfusion h2)
    | simp

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := by
  first
    | exact Prod.instMeasurableSpace
    | infer_instance

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := by
  first
    | exact instTopologicalSpaceProd
    | infer_instance

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by
  first
    | exact pseudoMetrizableSpace_prod
    | infer_instance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by
  first
    | exact Prod.borelSpace
    | infer_instance

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by
  first
    | exact instSecondCountableTopologyProd
    | infer_instance

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  first
    | (measurable_tuple
       any_goals exact measurable_rand_bits_of_rand2 n (1/2)
       any_goals measurable_proj
       any_goals exact measurable_const)
    | (refine Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2)) ?_
       exact measurable_const)
    | (apply Measurable.prod_mk
       · exact measurable_rand_bits_of_rand2 n (1/2)
       · exact measurable_const)
    | measurability
    | exact measurable_rand_bits_of_rand2 n (1/2)

-- ==================== Stage 10 ====================
lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  first
    | exact measurable_fst
    | measurable_proj
    | exact m_nth 0
    | measurability

-- ==================== Stage 11 ====================
noncomputable abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg1State n
  instMState   := Alg1State_ms n
  instTState   := Alg1State_ts n
  instPMState  := Alg1State_pms n
  instBState   := Alg1State_borel n
  instSCTState := Alg1State_sct n
  query        := algorithm1_query n
  ms_query     := algorithm1_query_meas n
  init         := algorithm1_init n
  ms_init      := algorithm1_init_meas n
  step         := algorithm1_step n
  ms_step      := algorithm1_step_meas n
theorem algorithm1_type (n : PNat) :
    ((algorithm1 n : BlackBoxAlgorithm (Bitstring n)) = algorithm1 n) ∧
    ((algorithm1 n).State = Alg1State n) ∧
    ((algorithm1 n).query = algorithm1_query n) ∧
    ((algorithm1 n).step  = algorithm1_step n) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- No Lean in this stage — three candidate potentials, screened in sequence, then a ranked shortlist for the ledger.
-- 
-- ## Notation used throughout
-- 
-- For `z : (onemax_class n).Instances` write `t_z := bitstringCompl ↑z` (the unique optimum: `F y ≤ F t_z` for all y, with equality only at `t_z`), and
-- 
-- - `F y := onemax (xorBitstring y ↑z) ∈ [0, n]`, so `F y = n − Hamming(y, t_z)`, and `F y = n ↔ y = t_z`.
-- 
-- State layout: `s = (q, isInit, best, fbest)` with `q = s.1` (nextQuery), `isInit = s.2.1`, `best = s.2.2.1`, `fbest = s.2.2.2`.
-- 
-- **What the [LEARNED] component is here.** The bias vector `ps` is not stored; it is recomputed each step from `best` — bit i is sampled 1 with probability `n/(n+1)` when `getBit best i` is true and `1/(n+1)` otherwise. Equivalently: *the next query is `best` with every bit flipped independently with probability `1/(n+1)`*. So `best` **is** the learned component, and any potential that a bias-driven drift can move must be a function of `best` (and/or of `q`, which is drawn from it).
-- 
-- Two dynamical facts that decide everything below (both used repeatedly):
-- 
-- - (D1) The step's `best` update does **not** read the draw `u`: `best_{t+1} = better(q_t, best_t)`, decided entirely by the incoming state. The draw only decides `q_{t+1}`.
-- - (D2) On `ReachableWith` states the invariant `fbest = F best` holds from the first step onward (init sets `(all_zeros, 0)` with `isInit = false`; the first step overwrites both with `(q₀, F q₀)`; later steps compare `F q_t` against `fbest = F best_t`). Hence `F best` is non-decreasing after step 1 — but **not** across step 1, where the stale `all_zeros` is discarded.
-- 
-- ---
-- 
-- ## Candidate 1 — pure normalised query gap
-- 
-- **g z s** = `1 − F q / n`
-- 
-- **state components read:** `q` only. No [LEARNED] component read directly (it is read implicitly, since `q` is drawn from the bias built from `best`).
-- 
-- **R1 OPT-IFF**
-- - (→) `g ≤ 0` forces `F q ≥ n`, and `F q ≤ n` always, so `F q = n`, which by `onemax_class_optimality` means `q = t_z`, i.e. `query s` is optimal.
-- - (←) `q` optimal means `q = t_z`, so `F q = n` and `g = 1 − 1 = 0 ≤ 0`.
-- Both directions read only `q`, hold for arbitrary (unreachable) `isInit/best/fbest`, and use no lower bound on `n`.
-- 
-- **R2 BOUNDS:** `0 ≤ F q ≤ n` by `onemax_lb`/`onemax_ub`, and `n ≥ 1`, so `F q / n ∈ [0,1]` and `g ∈ [0,1]`.
-- 
-- **R3 MEASURABILITY STYLE:** one Finset sum `∑ i, bool_to_real (getBit (xorBitstring q ↑z) i)`, one real division by `(n:ℝ)`, one subtraction. Leaves: `getBit` of a bitstring built from a state projection — the `(measurable_getBit _).comp ?_ <;> measurable_proj` idiom. No `if` at all.
-- 
-- **R4 DRIFT COMPATIBILITY:** the learned component moves it: `q_{t+1}` is a mutation of `best_{t+1}`, whose fitness is at least `F q_t`, so in expectation `g` falls. An improving draw (flip exactly one wrong bit of `best_{t+1}`, keep the rest) has probability `≈ (1/(n+1))(n/(n+1))^{n−1} ≥ 1/(e(n+1))`, and drops `g` by `1/n`. Order: `ε ≈ 1/n`, `p ≈ 1/(3n)`.
-- 
-- **R5 FINE-GRAINED:** takes the `n+1` values `k/n`, `k = 0..n`; intermediate on every non-optimal state at distance `< n`.
-- 
-- ---
-- 
-- ## Candidate 2 — coarse query indicator, modulated by the learned component
-- 
-- **Critique of #1.** #1 passes R1–R3 and R5 cleanly and is the cheapest formula in the file, but it is predicted to die at Stage 10a on `q_mass`, and the reason is structural, not a matter of constants. `g₁` is a function of the *freshly resampled* query alone, and the query is a `1/(n+1)`-per-bit mutation of `best`. Whenever `q_t` is already as good as `best_t` (the common case, since `best` absorbs every improving query), a draw that flips a correct bit strictly lowers `F q_{t+1}` and therefore strictly *raises* `g₁`. That event has probability `1 − (n/(n+1))^{n} − O(1/n) = Ω(1)`. `Worsen s` must be a superset of the increasing draws, so `μ(Worsen s) = Ω(1)`, while `p = O(1/n)`; `μ(Worsen s) ≤ p/2` is then false for every large `n`. The fix must make the potential *non-increasing* at non-optimal reachable states, which means building it out of quantities that only move one way — and `F q` is not one of them, while `F best` is (D2). But an **additive** `best` term is fatal to R1(←): a sta
-- and a garbage best would have g > 0. So the best term must enter multiplicatively, under a floor.
-- 
-- g z s = (if q = t_z then 0 else 1) · ( λ + (1−λ)·(1 − F best / n) ), with λ := 1/(n+1)
-- 
-- state components read: q; best [LEARNED]. isInit, fbest unread.
-- 
-- R1 OPT-IFF
-- 
-- (→) g ≤ 0: the modulator is ≥ λ > 0 for every value of best, so the indicator must be 0, i.e. q = t_z, which is optimality by onemax_class_optimality.
-- (←) q optimal means q = t_z, the guard fires, and g = 0 regardless of best.
-- Holds for arbitrary best and every n : ℕ+ (λ = 1/(n+1) > 0 for all n).
-- 
-- R2 BOUNDS: 1 − F best / n ∈ [0,1], so the modulator is a convex combination of 1 and a [0,1] value, hence in [λ,1] ⊆ [0,1]; multiplied by an indicator, g ∈ [0,1].
-- 
-- R3 MEASURABILITY STYLE: one atomic countable-equality guard if q = bitstringCompl ↑z (Measurable.ite_eq_countable), one Finset sum, real + − * /. Leaves: getBit of the stored best and of xorBitstring q ↑z via (measurable_getBit _).comp ?_ <;> measurable_proj.
-- 
-- R4 DRIFT COMPATIBILITY: the modulator is a strictly decreasing function of F best, which the learned component increases whenever a query beats the stored best; Worsen = BigWorsen = ∅ after step 1, since neither factor can rise (D2). Drop when F best increases: (1−λ)/n ≈ 1/n; drop when the query hits t_z: λ ≈ 1/n.
-- 
-- R5 FINE-GRAINED: n+1 distinct non-zero values λ + (1−λ)k/n, plus 0.
-- 
-- Candidate 3 — same shape, but the modulator reads the fitness best is about to have
-- 
-- Critique of #2. #2 buys monotonicity (Worsen empty) at the price of p_mass, and the culprit is (D1). At a state where q_t is not better than best_t, the best update is a no-op and is in any case decided before the draw, so the modulator of g₂ is frozen for that step no matter which u occurs; the only draw that lowers g₂ is one that lands the new query exactly on t_z, whose probability is ≈ (1/(n+1))^{d}(n/(n+1))^{n−d} with d = Hamming(best, t_z). F1 demands one p valid at every non-optimal state, so p would have to be that exponentially small minimum, and 4/(ε·p) degenerates to the random-search bound. #2 also has a second, smaller defect: across step 1 the stale (all_zeros, 0) best is discarded, so F best can fall exactly once, and the worsens obligation is stated at every reachable state including the init state, so Worsen = ∅ is not actually provable there. Both defects are repaired by the same edit: measure the fitness best will hold after this step — max (F q) (F best), which by (D1) is ex
-- is exactly F best_{t+1} — and gate the stale value behind the positive isInit guard.
-- 
-- g z s = (if q = t_z then 0 else 1) · ( λ + (1−λ)·(1 − M s / n) ), where
-- M s := if isInit then max (F q) (F best) else F q, and λ := 1/(n+1)
-- 
-- state components read: q; best [LEARNED]; isInit (guard only). fbest unread.
-- 
-- R1 OPT-IFF
-- 
-- (→) g ≤ 0: the modulator is ≥ λ = 1/(n+1) > 0 whatever M s is (M s ≤ n gives modulator ≥ λ, M s ≥ 0 gives ≤ 1), so the indicator must vanish, i.e. q = t_z, i.e. optimal.
-- (←) optimal q fires the guard and g = 0, for every isInit, best, fbest, and every n : ℕ+.
-- 
-- R2 BOUNDS: M s ∈ [0,n] because both branches are values of F (onemax_lb/onemax_ub) and max of two [0,n] reals stays in [0,n]; modulator ∈ [λ,1]; product with an indicator ∈ [0,1].R3 MEASURABILITY STYLE: two atomic guards, one countable-equality (Measurable.ite_eq_countable) and one Bool in the positive form if isInit then … else … (Measurable.ite_bool, C0-compliant); one max of two reals; one Finset sum per F; real + − * /. Expected leaves: getBit (xorBitstring q ↑z) i and getBit (xorBitstring best ↑z) i, both closed by (refine (measurable_getBit _).comp ?_ <;> measurable_proj) — plain state-field reads, not resampled-bitstring reads.
-- 
-- R4 DRIFT COMPATIBILITY: M is non-decreasing along the whole run including step 1: M s_{t+1} = max (F q_{t+1}) (F best_{t+1}) = max (F q_{t+1}) (M s_t) ≥ M s_t, using (D1) for F best_{t+1} = M s_t and the isInit guard to kill the stale init value. So the modulator never rises and the indicator only ever falls: Worsen = BigWorsen = ∅, one absurd line each. Downward drift is driven by the learned component in the only way this design offers: Good s := the single draw producing y s := best_{t+1} with its first wrong bit corrected (or best_{t+1} itself when it has none). That draw flips one specified bit and no other, so its mass is ≥ (1/(n+1))(n/(n+1))^{n−1} ≥ 1/(e(n+1)), uniformly over all non-optimal states including those with best already optimal (there the "no flip" draw has mass (n/(n+1))^n ≥ 1/e). It lowers g by (1−λ)/n = 1/(n+1) when M rises, and by λ = 1/(n+1) when the new query is t_z itself. Order: ε ≈ 1/n, p ≈ 1/(3n), hence 4/(ε·p) = O(n²) — polynomial, not 2ⁿ. The choice
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================
-- Expose instances so `Potential (onemax_class n) (algorithm1 n)` and
-- `Measurable (potential1_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithm1_instMState (n : PNat) :
    MeasurableSpace (algorithm1 n).State := (algorithm1 n).instMState
private noncomputable instance algorithm1_instTState (n : PNat) :
    TopologicalSpace (algorithm1 n).State := (algorithm1 n).instTState
private noncomputable instance algorithm1_instBState (n : PNat) :
    BorelSpace (algorithm1 n).State := (algorithm1 n).instBState
private noncomputable instance algorithm1_instSCTState (n : PNat) :
    SecondCountableTopology (algorithm1 n).State := (algorithm1 n).instSCTState
/-- Stage-9a candidate 3 (top of the shortlist).
    `g z s = (if q = bitstringCompl ↑z then 0 else 1) * (λ + (1-λ)*(1 - M s / n))`
    with `λ = 1/(n+1)` and `M s = if isInit then max (F q) (F best) else F q`,
    written with the indicator as the outer atomic-guard `if`.
    Components read: `state.1` (query), `state.2.1` (isInit, guard only),
    `state.2.2.1` (bestSoFar, the [LEARNED] component). `fbest` is unread.
    Zero set: exactly `{s | s.1 = bitstringCompl ↑z}` — the else-branch is `≥ 1/(n+1) > 0`. -/
noncomputable def potential1_fun (n : PNat) (z : (onemax_class n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  if state.1 = bitstringCompl ↑z then 0
  else
    1 / ((n : ℝ) + 1)
      + ((n : ℝ) / ((n : ℝ) + 1))
        * (1 - (if state.2.1 then
                  max (onemax (xorBitstring state.1 ↑z))
                      (onemax (xorBitstring state.2.2.1 ↑z))
                else onemax (xorBitstring state.1 ↑z)) / (n : ℝ))
lemma potential1_nonneg (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hnat : 0 < (n : ℕ) := n.pos
  have hn : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
      | simp
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- the else-branch is bounded below by the floor `λ = 1/(n+1) > 0`, for ANY M ∈ [0,n]
  have key : ∀ M : ℝ, 0 ≤ M → M ≤ (n : ℝ) →
      0 ≤ 1 / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ)) := by
    intro M hM0 hMn
    have h1 : M / (n : ℝ) ≤ 1 := (div_le_one hn).mpr hMn
    have hc0 : (0:ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hprod : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ)) :=
      mul_nonneg hc0 (by linarith)
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  first
    | rw [ge_iff_le]
    | skip
  unfold potential1_fun
  split_ifs
  all_goals
    first
      | (norm_num
         done)
      | (refine key _ ?_ ?_ <;>
          first
            | exact onemax_lb _
            | exact onemax_ub _
            | exact le_trans (onemax_lb _) (le_max_left _ _)
            | exact max_le (onemax_ub _) (onemax_ub _)
            | exact_mod_cast onemax_ub _
            | exact_mod_cast max_le (onemax_ub _) (onemax_ub _))

lemma potential1_ub (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hnat : 0 < (n : ℕ) := n.pos
  have hn : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
      | simp
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- the else-branch is a convex combination: `λ + (1-λ)*t` with `t ∈ [0,1]`
  have key : ∀ M : ℝ, 0 ≤ M → M ≤ (n : ℝ) →
      1 / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ)) ≤ 1 := by
    intro M hM0 hMn
    have h2 : (0:ℝ) ≤ M / (n : ℝ) := div_nonneg hM0 (le_of_lt hn)
    have hc0 : (0:ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hmul : ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ))
        ≤ ((n : ℝ) / ((n : ℝ) + 1)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    -- NOTE: bare `field_simp` leaves `1 + n = n + 1`; chain `ring` with `<;>` so the
    -- combination is what `first` commits to (and so `ring` is skipped if no goal remains).
    have hsum : 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) = 1 := by
      first
        | (field_simp <;> ring)
        | (field_simp <;> linarith)
        | (rw [div_add_div_same] <;> field_simp <;> ring)
        | (rw [div_add_div_same, add_comm]
           exact div_self hne)
        | (rw [div_add_div_same]
           rw [add_comm]
           exact div_self hne)
    linarith
  unfold potential1_fun
  split_ifs
  all_goals
    first
      | (norm_num
         done)
      | (refine key _ ?_ ?_ <;>
          first
            | exact onemax_lb _
            | exact onemax_ub _
            | exact le_trans (onemax_lb _) (le_max_left _ _)
            | exact max_le (onemax_ub _) (onemax_ub _)
            | exact_mod_cast onemax_ub _
            | exact_mod_cast max_le (onemax_ub _) (onemax_ub _))

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hnat : 0 < (n : ℕ) := n.pos
  have hn : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
      | simp
  -- the else-branch is STRICTLY positive for every M ∈ [0,n]: floor λ = 1/(n+1) > 0
  have key : ∀ M : ℝ, 0 ≤ M → M ≤ (n : ℝ) →
      0 < 1 / ((n : ℝ) + 1) + ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ)) := by
    intro M hM0 hMn
    have h1 : M / (n : ℝ) ≤ 1 := (div_le_one hn).mpr hMn
    have hc0 : (0:ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hprod : 0 ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (1 - M / (n : ℝ)) :=
      mul_nonneg hc0 (by linarith)
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  -- g is strictly positive off the zero set
  have hposg : s.1 ≠ bitstringCompl ↑z → 0 < potential1_fun n z s := by
    intro hne
    unfold potential1_fun
    rw [if_neg hne]
    split_ifs
    all_goals
      first
        | (refine key _ ?_ ?_ <;>
            first
              | exact le_trans (onemax_lb _) (le_max_left _ _)
              | exact max_le (onemax_ub _) (onemax_ub _)
              | exact onemax_lb _
              | exact onemax_ub _
              | exact_mod_cast onemax_ub _
              | exact_mod_cast max_le (onemax_ub _) (onemax_ub _))
  -- `(algorithm1 n).query s` is definitionally `s.1`, so the optimality iff applies at `s.1`
  have hopt : (∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s))
      ↔ s.1 = bitstringCompl ↑z := onemax_class_optimality n z s.1
  rw [hopt]
  constructor
  · -- (→) g ≤ 0 forces the indicator branch, i.e. the query is the optimum
    intro h
    by_contra hne
    exact absurd h (not_le.mpr (hposg hne))
  · -- (←) an optimal query fires the guard and g = 0
    intro h
    first
      | (unfold potential1_fun
         rw [if_pos h])
      | (simp only [potential1_fun, if_pos h])
      | simp [potential1_fun, h]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (onemax_class n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  have hnat : 0 < (n : ℕ) := n.pos
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast
         exact_mod_cast hnat)
      | positivity
      | simp
  have hn1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  -- every bit of all_ones is 1, so its onemax is exactly n (bit-by-bit; C2: no `decide`)
  have hbit : ∀ i : Fin n, bool_to_real (getBit (all_ones_bitstring n) i) = (1:ℝ) := by
    intro i
    rw [getBit_all_ones]
    first
      | rfl
      | simp [bool_to_real]
      | norm_num [bool_to_real]
      | simp
  have hsum : ∑ i : Fin n, bool_to_real (getBit (all_ones_bitstring n) i) = (n : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => hbit i)]
    first
      | simp
      | (rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
         simp)
      | norm_num
  have hones : onemax (all_ones_bitstring n) = (n : ℝ) := by
    first
      | exact hsum
      | (unfold onemax
         exact hsum)
      | (simp only [onemax]
         exact hsum)
      | simpa [onemax] using hsum
  have main : ∀ z : (onemax_class n).Instances,
      ∃ s : (algorithm1 n).State, 0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
    intro z
    -- stored best has MAXIMAL fitness n, so `M = max (F q) n = n` and g collapses to the floor
    have hbest : onemax (xorBitstring (xorBitstring (↑z : Bitstring n) (all_ones_bitstring n))
        (↑z : Bitstring n)) = (n : ℝ) := by
      rw [xor_bitstring_xyx]
      exact hones
    have hcalc : ∀ q : Bitstring n, q ≠ bitstringCompl (↑z : Bitstring n) →
        potential1_fun n z
          ((q, true, xorBitstring (↑z : Bitstring n) (all_ones_bitstring n), (0:ℝ)) :
            (algorithm1 n).State) = 1 / ((n : ℝ) + 1) := by
      intro q hq
      have hle : onemax (xorBitstring q (↑z : Bitstring n)) ≤ (n : ℝ) := by
        first
          | exact onemax_ub _
          | exact_mod_cast onemax_ub _
      -- stated AFTER `hbest` has been rewritten in, i.e. with the literal `↑↑n` on the right
      have hmx : max (onemax (xorBitstring q (↑z : Bitstring n))) ((n:ℝ)) = (n:ℝ) :=
        max_eq_right hle
      -- reduce the tuple projections and the `isInit = true` guard by `rfl`, keeping the
      -- (non-computable) outer guard intact; then rewrite, never `norm_num`, which
      -- re-associates the xor and mangles the goal.
      have hred : potential1_fun n z
          ((q, true, xorBitstring (↑z : Bitstring n) (all_ones_bitstring n), (0:ℝ)) :
            (algorithm1 n).State)
          = (if q = bitstringCompl (↑z : Bitstring n) then 0
             else 1 / ((n:ℝ) + 1) + ((n:ℝ) / ((n:ℝ) + 1)) *
               (1 - (max (onemax (xorBitstring q (↑z : Bitstring n)))
                         (onemax (xorBitstring (xorBitstring (↑z : Bitstring n)
                             (all_ones_bitstring n)) (↑z : Bitstring n)))) / (n:ℝ))) := rfl
      rw [hred, if_neg hq, hbest, hmx, div_self hnne]
      first
        | ring
        | norm_num
        | simp
    by_cases hcase : all_ones_bitstring n = bitstringCompl (↑z : Bitstring n)
    · have hq : all_zeros_bitstring n ≠ bitstringCompl (↑z : Bitstring n) := by
        first
          | (rw [← hcase]
             exact Ne.symm (all_ones_ne_all_zeros n))
          | (rw [← hcase]
             exact (all_ones_ne_all_zeros n).symm)
          | (intro hcon
             exact (all_ones_ne_all_zeros n) (by rw [hcase, ← hcon]))
      refine ⟨(all_zeros_bitstring n, true,
        xorBitstring (↑z : Bitstring n) (all_ones_bitstring n), (0:ℝ)), ?_, ?_⟩
      · rw [hcalc _ hq]
        positivity
      · rw [hcalc _ hq]
        first
          | (rw [div_lt_one hn1]
             linarith)
          | (rw [div_lt_one hn1] <;> linarith)
    · refine ⟨(all_ones_bitstring n, true,
        xorBitstring (↑z : Bitstring n) (all_ones_bitstring n), (0:ℝ)), ?_, ?_⟩
      · rw [hcalc _ hcase]
        positivity
      · rw [hcalc _ hcase]
        first
          | (rw [div_lt_one hn1]
             linarith)
          | (rw [div_lt_one hn1] <;> linarith)
  -- BOTH existentials: the instance z, then `main` for the state.
  exact ⟨⟨all_zeros_bitstring n, allBitstrings_mem _⟩,
         main ⟨all_zeros_bitstring n, allBitstrings_mem _⟩⟩

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (onemax_class n).Instances, Measurable (potential1_fun n z) := by
  intro z
  -- `measurable_tuple` unfolds `onemax` into its Finset sum, so the surviving leaves are the
  -- per-bit summands `bool_to_real (getBit (xorBitstring <field> ↑z) i)`.  Each is a function
  -- OUT OF `Bitstring n` (⊤ σ-algebra) composed with a state projection — package that once.
  have key : ∀ (g : (algorithm1 n).State → Bitstring n), Measurable g → ∀ i : Fin n,
      Measurable (fun a : (algorithm1 n).State =>
        bool_to_real (getBit (xorBitstring (g a) (↑z : Bitstring n)) i)) := by
    intro g hg i
    exact (measurable_from_top (f := fun x : Bitstring n =>
      bool_to_real (getBit (xorBitstring x (↑z : Bitstring n)) i))).comp hg
  have p1 : Measurable (fun a : (algorithm1 n).State => a.1) := by measurable_proj
  have p3 : Measurable (fun a : (algorithm1 n).State => a.2.2.1) := by measurable_proj
  dsimp [potential1_fun]
  measurable_tuple
  -- ⚠ `measurable_proj` can SUCCEED without closing one of these summand leaves, which silently
  -- swallowed them in the previous attempt.  So the specific `key` branches come FIRST, and every
  -- generic branch is guarded with `done` so a non-closing tactic cannot be chosen by `first`.
  all_goals
    first
      | exact key (fun a : (algorithm1 n).State => a.1) p1 _
      | exact key (fun a : (algorithm1 n).State => a.2.2.1) p3 _
      | exact (measurable_from_top (f := fun x : Bitstring n =>
          onemax (xorBitstring x (↑z : Bitstring n)))).comp p1
      | exact (measurable_from_top (f := fun x : Bitstring n =>
          onemax (xorBitstring x (↑z : Bitstring n)))).comp p3
      | (refine key _ ?_ _ <;> measurable_proj)
      | exact measurable_const
      | (measurable_proj
         done)
      | (refine (measurable_getBit _).comp ?_ <;> measurable_proj
         done)
      | (refine (measurable_pi_apply _).comp ?_ <;> measurable_proj
         done)
      | (exact measurable_from_top)
      | (measurability
         done)

-- ==================== Stage 17 ====================
noncomputable def potential1 (n : PNat) : Potential (onemax_class n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n
theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (onemax_class n) (algorithm1 n)) = potential1 n := rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- ```lean4
-- # Stage 10a — drift design (prose only)
-- 
-- Notation: `t_z := bitstringCompl ↑z` (the unique optimum), `F y := onemax (xorBitstring y ↑z) ∈ [0,n]`, so `F y = n − Hamming(y, t_z)` and `F y = n ↔ y = t_z`. State `s = (q, isInit, best, fbest)`. For a state `s` write
-- 
-- - `cb s := if isInit then (if F q ≥ fbest then q else best) else q`  — the bitstring the step stores as the new best (note: the framework feeds `f = F q`, the TRUE fitness of the query, so `cb` is a function of `s` and `z` alone);
-- - `ps s : Fin n → ENNReal`, `ps s i = if getBit (cb s) i then n/(n+1) else 1/(n+1)` — the rate vector the step builds;
-- - `d s := n − F (cb s)` — the Hamming distance from the stored best to the optimum.
-- 
-- Two facts used throughout.
-- 
-- **(A) The sampler is a uniform 1/(n+1) per-bit mutation of `cb s`.** If `getBit (cb s) i = true` the bit is resampled to 1 with probability `n/(n+1)`; if false, to 1 with probability `1/(n+1)`. Either way the bit *flips* with probability exactly `1/(n+1)`.
-- 
-- **(B) Fitness-consistency invariant.** `isInit = true → fbest = F best`, for every `ReachableWith ((onemax_class n).F z) (algorithm1 n)` state. Proof by induction on `ReachableWith`: the init state has `isInit = false`; a step with `isInit = false` sets `(cb, cbf) = (q, F q)`; a step with `isInit = true` sets `(q, F q)` or `(best, fbest) = (best, F best)` by the IH. Consequence: **`F (cb s) = M s`**, where `M s` is the quantity read by the potential.
-- 
-- ⚠ This invariant is FALSE for `ReachableState` (which allows an arbitrary `f` to be fed to `step`, so `fbest` can be a lie and `cb` can select the *worse* bitstring). It must be proved directly by induction on `ReachableWith`; `reachableState_of_reachableWith` is the wrong direction here and cannot be used for it. Stages 10f/10g hand us `ReachableWith`, so this is fine — but it is a NEW invariant, not one importable from Stages 2–6.
-- 
-- ---
-- 
-- ## 1. The committed design
-- 
-- ```
-- g z s = potential1_fun n z s
--       = if q = t_z then 0
--         else 1/(n+1) + (n/(n+1)) * (1 − M s / n),
--   where M s = if isInit then max (F q) (F best) else F q,   λ := 1/(n+1)
-- ```
-- 
-- - **[LEARNED] component that `g` reads:** `best` (`state.2.2.1`), through `M`. (`q` is read by the indicator; `isInit` is a guard; `fbest` is unread.)
-- - **Sampler used by `algorithm1_step`:** the PER-BIT sampler `rand_bits_of_rand2_vec n (ps s) rand`.
-- 
-- **Monotonicity (needed in §4).** After a step, `isInit' = true` and `q' = ` the draw, so
-- `M s' = max (F q') (F (cb s)) = max (F q') (M s) ≥ M s` using (B). Hence the non-zero branch of `g` never rises, and the zero branch is the minimum. **`g` is non-increasing along every reachable trajectory, including across the first step** (the `isInit` guard in `M` is exactly what kills the stale `(all_zeros, 0)` initial best).
-- 
-- ---
-- 
-- ## 2. The Good set and ε1
-- 
-- Let `corr : Bitstring n → Bitstring n` flip the least index at which its argument disagrees with `t_z` (identity if there is none), and set `y s := corr (cb s)`, so `F (y s) = min (M s + 1) n`.
-- 
-- ```
-- Good1 n z s = { u | rand_bits_of_rand2_vec n (ps s) u = y s }        (a single draw-outcome)
-- ε1 n = 1/(n+1)
-- ```
-- 
-- **Why every `u ∈ Good1 n z s` drops `g` by at least `ε1 n`,** at every reachable non-optimal `s` (so `q ≠ t_z` and `g z s = λ + (1−λ)(1 − M s/n)`), splitting on `M s`:
-- 
-- - **`M s < n`** (stored best not yet optimal). Then `q' = y s` with `F (y s) = M s + 1`, so `M s' = M s + 1` and
--  `g z s' ≤ λ + (1−λ)(1 − (M s+1)/n) = g z s − (1−λ)/n = g z s − 1/(n+1)`.
--  (`≤` rather than `=` because if `y s = t_z` the indicator fires and `g z s' = 0`, an even bigger drop.)
-- - **`M s = n`** (stored best already optimal, i.e. `cb s = t_z`, but the query isn't). Then `y s = cb s = t_z`, so `q' = t_z`, `g z s' = 0`, and `g z s = λ = 1/(n+1)`. Drop `= 1/(n+1)`.
-- 
-- **F1 check — worst case.** The drop is *exactly* `1/(n+1)` in BOTH branches, so there is no gap between the typical and the worst reachable non-optimal state. The two branches are the only ones; `ε1 n = 1/(n+1)` is tight, not optimistic. **F4 check:** `g ∈ [0,1]` and one corrected bit moves `M` by 1 out of `n`, giving `(1−λ)/n = 1/(n+1) ≈ 1/n` — not 1, as F4 warns.
-- 
-- ---
-- 
-- ## 3. p1 — the mass of the Good set
-- 
-- ```
-- p1 n = 2/(n+1)^2
-- ```
-- 
-- By `prob_rand_bits_vec_of_unif3_toReal`, `P[draw ∈ Good1 n z s] = ∏_i (if getBit (y s) i then (ps s i).toReal else 1 − (ps s i).toReal)`. By (A) each index contributes `n/(n+1)` when `y s` agrees with `cb s` there and `1/(n+1)` when it disagrees:
-- 
-- - **`M s < n`:** `y s` differs from `cb s` in exactly one index, so the product is `(1/(n+1))·(n/(n+1))^{n−1}`. Bernoulli (`one_add_mul_le_pow`, with `x = −1/(n+1)`, `m = n−1`) gives `(n/(n+1))^{n−1} ≥ 1 − (n−1)/(n+1) = 2/(n+1)`, hence the product `≥ 2/(n+1)^2 = p1 n`.
-- - **`M s = n`:** `y s = cb s`, product `= (n/(n+1))^n ≥ 1 − n/(n+1) = 1/(n+1) ≥ 2/(n+1)^2` (since `n+1 ≥ 2`).
-- 
-- **F1 check.** `p1` is the minimum over states: the improving branch is the smaller of the two and it does not degrade as the algorithm approaches the optimum — the mutation rate is a *fixed* `1/(n+1)` per bit, so a one-bit correction always costs the same `1/(n+1)` factor regardless of `d s`. This is exactly the property a fixed bias `1/2` would lack (it would give `2^{-n}`).
-- 
-- **Deliberate slack.** The true probability is `Θ(1/n)` (the constant is `e^{-1}`, giving `p1 ≈ 1/(e(n+1))`), but proving `(n/(n+1))^{n−1} ≥ e^{-1}` in Lean needs real exponential analysis, whereas Bernoulli is one Mathlib lemma. The cost is one factor of `n` in the final bound — `2(n+1)^3` instead of `≈ 16(n+1)^2` — which is irrelevant to the polynomial-vs-exponential certificate. **Take the Bernoulli bound.**
-- 
-- ---
-- 
-- ## 4. The negative sets
-- 
-- **Can `g` increase from a reachable non-optimal state? NO.** Reason, verbatim from the monotonicity computation above: for any draw `u`, `M s' = max (F q') (F (cb s)) = max (F q') (M s) ≥ M s` — using (B) for `F (cb s) = M s` — and `g z s' ∈ {0} ∪ {λ + (1−λ)(1 − M s'/n)}`, both of which are `≤ λ + (1−λ)(1 − M s/n) = g z s`. The draw only chooses `q'`; it cannot touch the stored best (which is decided before the draw), and the `max` in `M` means a bad `q'` is ignored rather than absorbed.
-- 
-- ```
-- Worsen1    n z s = ∅
-- BigWorsen1 n z s = ∅
-- ```
-- 
-- The one-line fact Stage 10g will use: *"a draw that increases `g` would contradict `M s' ≥ M s`, which follows from `M s' = max (F q') (M s)` and `F (cb s) = M s` (invariant (B))."* Both mass obligations are then `0 ≤ p1 n / 2` and `0 ≤ ε1 n * p1 n / 4`, i.e. `positivity`.
-- 
-- ⚠ F3 acknowledged: `∅` is the *strong* claim "no draw increases `g`", proved as the contrapositive, not a weaker statement. The `≤ p1/2` design constraint ("improving must be twice as likely as worsening") is satisfied vacuously — worsening has probability 0 — so the net drift is unambiguous.
-- 
-- ---
-- 
-- ## 5. The Jump set and pj1
-- 
-- ```
-- Jump1 n z s = { u | rand_bits_of_rand2_vec n (ps s) u = t_z }        (CONSTANT target)
-- pj1 n = (1/(n+1))^n
-- ```
-- 
-- **Why every `u ∈ Jump1 n z s` makes the potential exactly 0:** the step sets `q' = t_z`, and `g` is `0` on the outer indicator branch `q' = t_z` — with no dependence on `isInit`, `best` or `fbest`. So `g z s' = 0` at every `s`, optimal or not, which is what `jumps` (no positivity guard) demands.
-- 
-- **Why `P[draw ∈ Jump1 n z s] ≥ pj1 n` for EVERY `s`:** by `prob_rand_bits_vec_of_unif3_toReal` the mass is `∏_i (…)` where each factor is `n/(n+1)` (index where `cb s` already agrees with `t_z`) or `1/(n+1)` (index where it disagrees) — i.e. `(1/(n+1))^{d s} (n/(n+1))^{n − d s}`. Every factor is `≥ 1/(n+1)`, so the product is `≥ (1/(n+1))^n` **uniformly in `s`**, by `Finset.prod_le_prod`-style factorwise comparison. Also `0 < (1/(n+1))^n ≤ 1/2 < 1`, giving `pj_pos` and `pj_lt_one`.
-- 
-- ⚠ F2 honesty note: this Jump set's mass **does** vary with `s` (it is largest when `cb s = t_z`, smallest when `cb s` is the antipode). It is still admissible because the variation is bounded below uniformly by the factorwise argument above, and `pj1` does not enter the runtime bound `4/(ε1·p1)` at all — only `0 < pj1 < 1` is required. A truly state-independent alternative is not available here, since the design has no fixed-bias sampler to fall back on.
-- 
-- ---
-- 
-- ## 6. The speedup certificate
-- 
-- ```
-- ε1 n * p1 n = (1/(n+1)) * (2/(n+1)^2) = 2/(n+1)^3
-- ε0 n * p0 n = 1 * 2^(-n) = 2^(-n)
-- δ  = 1
-- n0 = 10        (the certificate is claimed for all n > 10)
-- ```
-- 
-- Required: `(1+δ)·2^{-n} < 2/(n+1)^3`, i.e. `2^{1−n} < 2/(n+1)^3`, i.e. **`(n+1)^3 < 2^n`**.
-- 
-- - **Base case `n = 11`:** `12^3 = 1728 < 2048 = 2^11`. ✓ (It genuinely fails below: `n = 10` gives `1331 > 1024`, so the `∃ n0` is doing real work — an unconditional `∀ n` is FALSE.)
-- - **Induction step,** assuming `(n+1)^3 < 2^n` with `n ≥ 11`: `2^{n+1} = 2·2^n > 2(n+1)^3 ≥ (n+2)^3`, where the last inequality is `2(n+1)^3 ≥ (n+2)^3` ⟸ `((n+2)/(n+1))^3 ≤ (13/12)^3 < 2` for `n ≥ 11`; as a polynomial inequality, `2(n+1)^3 − (n+2)^3 = n^3 + 3n^2 − 6n − 6 > 0` for `n ≥ 2`, closable by `nlinarith`.
-- 
-- ⚠ This is the "polynomial beats exponential past a crossover" shape flagged in the task: it needs `Nat.le_induction` from the base case `n = 11`, and it is the hardest arithmetic obligation in the pipeline. Resulting runtime bound: `4/(ε1·p1) = 2(n+1)^3`.
-- 
-- ---
-- 
-- ## 7. Lean provability check
-- 
-- **Stage 10e (four `MeasurableSet` goals).** Two ingredients are shared: `hcb : Measurable (fun s => cb s)` — the `hb`-style `have` already written in `algorithm1_step_meas` (atomic Bool guard `isInit`, atomic real guard `F q ≥ fbest`, closed by `measurable_tuple` + `measurable_proj`, with `F` factored through `measurable_from_top` out of `Bitstring n`) — and `hjoint : Measurable (fun p : State × draws => rand_bits_of_rand2_vec n (ps p.1) p.2)`, which is `measurable_rand_bits_of_rand2_vec_joint n (rate-vector measurability, index-split exactly as in Stage 1c) measurable_snd`.
-- - `Worsen1`, `BigWorsen1`: **idiom (i)**, `exact MeasurableSet.const False`.
-- - `Jump1`: **idiom (ii) with a joint sampler** — the target is the constant `t_z`, so `exact hjoint (measurableSet_singleton (bitstringCompl ↑z))`. (Note the sampler is joint, not draw-only, because the rates depend on `s`; the idiom still applies since only the *target* needs to be constant.)
-- - `Good1`: **idiom (iii)** — `measurableSet_eq_fun_of_countable hjoint ((measurable_from_top (f := corr)).comp hcb)`; `corr` is a function out of `Bitstring n`, hence measurable for free.
-- 
-- **Stage 10f (`Good1_improves`).** Needs invariant (B) (`isInit → fbest = F best`), which gives `F (cb s) = M s`. It does **NOT** come via `reachableState_of_reachableWith` — that bridge points the wrong way and the invariant is false for `ReachableState`. It must be proved as a fresh lemma by `induction hreach` on the `ReachableWith` hypothesis that 10f supplies. Everything else in 10f is the two-case real arithmetic of §2 (`split_ifs` on the indicator and on `M s = n` vs `M s < n`, then `linarith`/`field_simp`).
-- 
-- **Stage 10h (`Good1_mass`).** `prob_rand_bits_vec_of_unif3_toReal` (per-bit sampler). Its `hps` side condition `(ps s i).toReal ∈ Set.Icc 0 1` comes from `⟨ENNReal.toReal_nonneg, …⟩`, with the upper half from the Stage-2 ledger entries `hq_lt : n/(n+1) < 1` and `hp_lt : 1/(n+1) < 1` via `le_of_lt` and `ENNReal.toReal_le_one`. **There is no clamp in the update rule and none is needed**: the rate vector is rebuilt from scratch every step out of two literal ratios (the Stage-2 "CASE A" situation), so no reachability hypothesis enters. The product bound is then `Finset.prod` split at the single flipped index plus `one_add_mul_le_pow`.
-- 
-- **Stage 10i (`Jump1_mass`).** Same lemma, same `hps`. The F2 uniformity argument is the factorwise bound: `∀ i, 1/(n+1) ≤ (if getBit t_z i then (ps s i).toReal else 1 − (ps s i).toReal)` (each factor is `n/(n+1)` or `1/(n+1)`, by `split_ifs` on `getBit (cb s) i` and `getBit t_z i`), then `Finset.prod_le_prod` against the constant `1/(n+1)` and `Finset.prod_const` + `Fintype.card_fin`. No `0 < g s` hypothesis is used anywhere in it, as F2 requires.
-- 
-- ---
-- 
-- ## Honesty statement
-- 
-- Every step of §§2–6 goes through with the constants as stated. The two places where the design is *tight* rather than comfortable, recorded so that a later stage failure is diagnosable:
-- 
-- 1. **Invariant (B) is load-bearing and is not inherited from earlier stages.** If it cannot be proved by induction on `ReachableWith`, both `Good1_improves` and `Worsen1 = ∅` fail, and the design (not the proof) is at fault.
-- 2. **The crossover `n0 = 10` is real** — the speedup certificate is false for `n ≤ 10` and the induction needs the explicit base case `n = 11`.
-- 
-- No constant has been inflated: `ε1 = 1/(n+1)` is the exact worst-case drop, `p1 = 2/(n+1)^2` is a deliberate (Lean-motivated) *under*-estimate of a `Θ(1/n)` probability, and `pj1 = (1/(n+1))^n` is the exact uniform floor.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := ((n : ℝ) + 1)⁻¹

noncomputable def pGood1  (n : PNat) : ℝ := 2 * ((n : ℝ) + 1)⁻¹ ^ 2

noncomputable def pj1 (n : PNat) : ℝ := ((n : ℝ) + 1)⁻¹ ^ (n : ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  have hnat : 0 < (n : ℕ) := n.pos
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
      | simp
  have hN1 : (1:ℝ) < (n : ℝ) + 1 := by linarith
  have hbase0 : (0:ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hbase1 : ((n : ℝ) + 1)⁻¹ < 1 := by
    first
      | exact inv_lt_one hN1
      | exact inv_lt_one_of_one_lt₀ hN1
      | exact inv_lt_one₀ hN1
      | (rw [inv_lt_one_iff₀]
         right
         exact hN1)
      | (rw [inv_lt_one_iff_of_pos (by linarith)]
         exact hN1)
      | (rw [inv_eq_one_div, div_lt_one (by linarith)]
         linarith)
  have hne : (n : ℕ) ≠ 0 := by omega
  unfold pj1
  first
    | exact pow_lt_one hbase0 hbase1 hne
    | exact pow_lt_one₀ hbase0 hbase1 hne
    | exact pow_lt_one_of_lt_one hbase0 hbase1 hne
    | exact (pow_lt_one_iff_of_nonneg hbase0 hne).mpr hbase1
    | exact (pow_lt_one_iff hne).mpr ⟨hbase0, hbase1⟩

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- STANDALONE "polynomial beats exponential", base case n = 11 (Stage 10a: 12³ = 1728 < 2048).
  have hpoly : ∀ m : ℕ, 11 ≤ m → ((m : ℝ) + 1) ^ 3 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      first
        | norm_num
        | (push_cast
           norm_num)
    | succ k hk ih =>
      have hk11 : (11:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkpos : (0:ℝ) ≤ (k : ℝ) := by linarith
      have hsq : (121:ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [hk11]
      have hcube : (121:ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith [hsq, hkpos]
      have hstep : ((k : ℝ) + 1 + 1) ^ 3 ≤ 2 * ((k : ℝ) + 1) ^ 3 := by
        nlinarith [hcube, hk11]
      have hpow : (2:ℝ) ^ (k + 1) = 2 * 2 ^ k := by
        first
          | (rw [pow_succ]; ring)
          | ring
          | (rw [pow_succ] <;> ring_nf)
      have hgoal : ((k : ℝ) + 1 + 1) ^ 3 < (2:ℝ) ^ (k + 1) := by
        rw [hpow]
        linarith
      push_cast
      first
        | linarith [hgoal]
        | nlinarith [hgoal]
        | exact hgoal
  -- the baseline product, from the API chain ε0 = 1, p0 = (punif_n n).toReal, punif_n = 2⁻¹ ^ n
  have h0 : ∀ m : PNat, ε0 m * p0 m = ((1:ℝ)/2) ^ (m : ℕ) := by
    intro m
    have he0 : ε0 m = 1 := by
      first
        | rfl
        | simp [ε0]
        | norm_num [ε0]
        | (unfold ε0
           norm_num)
    -- ⚠ Round-0 leftover: after `ENNReal.toReal_pow` the goal was
    -- `2⁻¹.toReal ^ m = (2 ^ m)⁻¹`; the missing step is `ENNReal.toReal_inv` on the BASE.
    have h2 : ((2:ENNReal)⁻¹).toReal = (1:ℝ)/2 := by
      first
        | (rw [ENNReal.toReal_inv]
           norm_num)
        | (rw [ENNReal.toReal_inv]
           simp)
        | norm_num [ENNReal.toReal_inv]
        | simp [ENNReal.toReal_inv]
        | simp
    have hp : p0 m = ((1:ℝ)/2) ^ (m : ℕ) := by
      first
        | simp only [p0, punif_n, ENNReal.toReal_pow, h2]
        | (simp only [p0, punif_n, ENNReal.toReal_pow, h2]
           ring)
        | (unfold p0 punif_n
           rw [ENNReal.toReal_pow, h2])
        | (unfold p0 punif_n
           rw [ENNReal.toReal_pow, h2]
           ring)
        | simp [p0, punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow]
        | (simp [p0, punif_n, ENNReal.toReal_pow]
           rw [h2, div_pow, one_pow, inv_pow])
        | (simp [p0, punif_n, ENNReal.toReal_pow]
           rw [h2]
           norm_num)
    rw [he0, hp, one_mul]
  refine ⟨1, by norm_num, (11 : PNat), ?_⟩
  intro n hn
  have hn11 : (11:ℕ) < (n : ℕ) := by
    first
      | exact hn
      | exact_mod_cast hn
      | simpa using hn
  have hn11' : (11:ℕ) ≤ (n : ℕ) := le_of_lt hn11
  have hpn := hpoly (n : ℕ) hn11'
  have hnat : 0 < (n : ℕ) := n.pos
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
      | simp
  have hN1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN1
  have hcube : (0:ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have hpow : (0:ℝ) < (2:ℝ) ^ (n : ℕ) := by positivity
  -- the numeric heart: 2·2⁻ⁿ < 2/(n+1)³, i.e. (n+1)³ < 2ⁿ
  have hkey : (2:ℝ) * ((1:ℝ)/2) ^ (n : ℕ) < 2 / ((n : ℝ) + 1) ^ 3 := by
    have h1 : (2:ℝ) * ((1:ℝ)/2) ^ (n : ℕ) = 2 / 2 ^ (n : ℕ) := by
      rw [div_pow, one_pow]
      ring
    rw [h1]
    first
      | (rw [div_lt_div_iff hpow hcube]
         linarith)
      | (rw [div_lt_div_iff₀ hpow hcube]
         linarith)
      | (rw [div_lt_div_iff_of_pos hpow hcube]
         linarith)
  have hr : ε1 n * pGood1 n = 2 / ((n : ℝ) + 1) ^ 3 := by
    unfold ε1 pGood1
    first
      | (field_simp <;> ring)
      | field_simp
      | (rw [inv_pow, inv_pow] <;> field_simp <;> ring)
  rw [hr, h0 n]
  first
    | linarith [hkey]
    | (have htwo : (1:ℝ) + 1 = 2 := by norm_num
       rw [htwo]
       exact hkey)
    | nlinarith [hkey]

-- ==================== Stage 21 ====================
/-- Stage-10a Good set (redefined: `bitstring_ofFn` target, `t` as the fallback branch).

    `cb s` is the bitstring the step will store as the new best.  Under `ReachableWith` the
    fitness fed to the step is the TRUE fitness `onemax (xorBitstring s.1 ↑z)` of the query, so
    `cb` is a function of `s` and `z` alone.

    Two deliberate changes from the previous version, each fixing a recorded proof failure:

    * the corrected target is built with `bitstring_ofFn` rather than `flipBit`.  `flipBit b i`
      unfolds to `Vector.set b i !(Vector.get b i)`, whose per-index rule needs the
      `Vector.get_set_*` family (names unstable across Mathlib versions); `getBit (bitstring_ofFn f) j
      = f j` holds by `rfl`.
    * the `dif`'s ELSE branch is `bitstringCompl ↑z`, not `cb`.  When `cb` already agrees with the
      optimum everywhere the two are equal anyway, but writing `t` there means the step
      "no disagreeing index ⇒ target is the optimum" is `dif_neg` alone, with no bitstring
      extensionality lemma needed — that `cb = t` residual goal is what blocked the last attempt.

    Mass is unaffected (`pGood1 = 2/(n+1)^2` still holds): with a disagreeing index the target
    differs from `cb` in exactly one position, mass `(1/(n+1))(n/(n+1))^(n-1)`; without one every
    index agrees with `t`, mass `(n/(n+1))^n ≥ 1/(n+1)`.  Shape: idiom (iii). -/
noncomputable def Good1 (n : PNat) (z : (onemax_class n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  let cb : Bitstring n :=
    if s.2.1 then (if onemax (xorBitstring s.1 (↑z : Bitstring n)) ≥ s.2.2.2 then s.1 else s.2.2.1)
    else s.1
  { u | rand_bits_of_rand2_vec n
          (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
                    else 1 / ((n : ENNReal) + 1)) u
        = (if h : ∃ i : Fin n, getBit cb i ≠ getBit (bitstringCompl (↑z : Bitstring n)) i
             then bitstring_ofFn (fun j : Fin n =>
                    if j = Classical.choose h
                      then getBit (bitstringCompl (↑z : Bitstring n)) j
                      else getBit cb j)
             else bitstringCompl (↑z : Bitstring n)) }

/-- Stage-10a step 4: the potential can NEVER increase from a reachable state, because
    `M s' = max (F q') (F (cb s)) = max (F q') (M s) ≥ M s` (invariant (B): `isInit → fbest =
    F best`) and the graded factor is antitone in `M`.  Hence the empty set (idiom (i)). -/
noncomputable def Worsen1 (n : PNat) (z : (onemax_class n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

/-- Same monotonicity fact: no draw increases the potential at all, a fortiori none increases it
    by more than `ε1 n`.  Empty set (idiom (i)). -/
noncomputable def BigWorsen1 (n : PNat) (z : (onemax_class n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

/-- Stage-10a Jump set: the draw that makes the sampler output the CONSTANT target
    `bitstringCompl ↑z`, which sends the potential to exactly 0 through the outer indicator of
    `potential1_fun`, at every state (F2).  The rate vector is the state-dependent one the step
    actually uses, but the target is constant, so idiom (ii) applies. -/
noncomputable def Jump1 (n : PNat) (z : (onemax_class n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  let cb : Bitstring n :=
    if s.2.1 then (if onemax (xorBitstring s.1 (↑z : Bitstring n)) ≥ s.2.2.2 then s.1 else s.2.2.1)
    else s.1
  { u | rand_bits_of_rand2_vec n
          (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
                    else 1 / ((n : ENNReal) + 1)) u
        = bitstringCompl (↑z : Bitstring n) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (onemax_class n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  -- ⚠ `measurable_from_top` requires its DOMAIN to carry the ⊤ σ-algebra.  `(algorithm1 n).State`
  -- does NOT (it carries `algorithm1_instMState n`), which is exactly the recorded mismatch:
  -- `measurable_from_top` forced ⊤ on the state and then `measurable_fst` no longer typed.
  -- `Bitstring n` DOES carry ⊤, so the composite must be split: first a genuinely-proved
  -- `Measurable` map `State → Bitstring n` (the stored-best-to-be `cb`), then `measurable_from_top`
  -- on the functions OUT of `Bitstring n` (the rate vector and the target).
  have hcb : Measurable (fun s : (algorithm1 n).State =>
      if s.2.1 then
        (if onemax (xorBitstring s.1 (↑z : Bitstring n)) ≥ s.2.2.2 then s.1 else s.2.2.1)
      else s.1) := by
    measurable_tuple
    all_goals
      first
        | (measurable_proj
           done)
        | (exact measurable_const)
        | (refine (measurable_from_top
             (f := fun x : Bitstring n => onemax (xorBitstring x (↑z : Bitstring n)))).comp ?_ <;>
           measurable_proj)
        | (measurability
           done)
  have hcbq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      if q.1.2.1 then
        (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2 then q.1.1 else q.1.2.2.1)
      else q.1.1) := hcb.comp measurable_fst
  have hrate : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (fun i : Fin n =>
        if getBit (if q.1.2.1 then
                     (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                        then q.1.1 else q.1.2.2.1)
                   else q.1.1) i
          then (n : ENNReal) / ((n : ENNReal) + 1)
          else 1 / ((n : ENNReal) + 1))) :=
    (measurable_from_top
      (f := fun x : Bitstring n =>
        (fun i : Fin n => if getBit x i then (n : ENNReal) / ((n : ENNReal) + 1)
                          else 1 / ((n : ENNReal) + 1)))).comp hcbq
  have hsamp : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (fun i : Fin n =>
          if getBit (if q.1.2.1 then
                       (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                          then q.1.1 else q.1.2.2.1)
                     else q.1.1) i
            then (n : ENNReal) / ((n : ENNReal) + 1)
            else 1 / ((n : ENNReal) + 1)) q.2) :=
    measurable_rand_bits_of_rand2_vec_joint n hrate measurable_snd
  have htgt : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (fun cb : Bitstring n =>
        if h : ∃ i : Fin n, getBit cb i ≠ getBit (bitstringCompl (↑z : Bitstring n)) i
          then bitstring_ofFn (fun j : Fin n =>
                 if j = Classical.choose h
                   then getBit (bitstringCompl (↑z : Bitstring n)) j
                   else getBit cb j)
          else bitstringCompl (↑z : Bitstring n))
        (if q.1.2.1 then
           (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
              then q.1.1 else q.1.2.2.1)
         else q.1.1)) :=
    (measurable_from_top
      (f := fun cb : Bitstring n =>
        if h : ∃ i : Fin n, getBit cb i ≠ getBit (bitstringCompl (↑z : Bitstring n)) i
          then bitstring_ofFn (fun j : Fin n =>
                 if j = Classical.choose h
                   then getBit (bitstringCompl (↑z : Bitstring n)) j
                   else getBit cb j)
          else bitstringCompl (↑z : Bitstring n))).comp hcbq
  first
    | exact measurableSet_eq_fun_of_countable hsamp htgt
    | (refine measurableSet_eq_fun_of_countable ?_ ?_
       · exact hsamp
       · exact htgt)
    | (have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1}
          = {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
              rand_bits_of_rand2_vec n
                (fun i : Fin n =>
                  if getBit (if q.1.2.1 then
                               (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                                  then q.1.1 else q.1.2.2.1)
                             else q.1.1) i
                    then (n : ENNReal) / ((n : ENNReal) + 1)
                    else 1 / ((n : ENNReal) + 1)) q.2
              = (fun cb : Bitstring n =>
                  if h : ∃ i : Fin n, getBit cb i ≠ getBit (bitstringCompl (↑z : Bitstring n)) i
                    then bitstring_ofFn (fun j : Fin n =>
                           if j = Classical.choose h
                             then getBit (bitstringCompl (↑z : Bitstring n)) j
                             else getBit cb j)
                    else bitstringCompl (↑z : Bitstring n))
                  (if q.1.2.1 then
                     (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                        then q.1.1 else q.1.2.2.1)
                   else q.1.1)} := rfl
       rw [hset]
       exact measurableSet_eq_fun_of_countable hsamp htgt)

lemma ms_Worsen1 (n : PNat) (z : (onemax_class n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  -- Idiom (i): `Worsen1 = ∅`, so the graph set is `{q | False}`.
  first
    | exact MeasurableSet.const False
    | simp [Worsen1]
    | exact MeasurableSet.empty

lemma ms_BigWorsen1 (n : PNat) (z : (onemax_class n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen1]
    | exact MeasurableSet.empty

lemma ms_Jump1 (n : PNat) (z : (onemax_class n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  -- Same split as `ms_Good1`, with the CONSTANT target `bitstringCompl ↑z`.
  -- ⚠ Applying the `Measurable` fact to `measurableSet_singleton` triggered an instance-defeq
  -- error on the product σ-algebra, so the eq-fun idiom against `measurable_const` is tried first.
  have hcb : Measurable (fun s : (algorithm1 n).State =>
      if s.2.1 then
        (if onemax (xorBitstring s.1 (↑z : Bitstring n)) ≥ s.2.2.2 then s.1 else s.2.2.1)
      else s.1) := by
    measurable_tuple
    all_goals
      first
        | (measurable_proj
           done)
        | (exact measurable_const)
        | (refine (measurable_from_top
             (f := fun x : Bitstring n => onemax (xorBitstring x (↑z : Bitstring n)))).comp ?_ <;>
           measurable_proj)
        | (measurability
           done)
  have hcbq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      if q.1.2.1 then
        (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2 then q.1.1 else q.1.2.2.1)
      else q.1.1) := hcb.comp measurable_fst
  have hrate : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (fun i : Fin n =>
        if getBit (if q.1.2.1 then
                     (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                        then q.1.1 else q.1.2.2.1)
                   else q.1.1) i
          then (n : ENNReal) / ((n : ENNReal) + 1)
          else 1 / ((n : ENNReal) + 1))) :=
    (measurable_from_top
      (f := fun x : Bitstring n =>
        (fun i : Fin n => if getBit x i then (n : ENNReal) / ((n : ENNReal) + 1)
                          else 1 / ((n : ENNReal) + 1)))).comp hcbq
  have hsamp : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (fun i : Fin n =>
          if getBit (if q.1.2.1 then
                       (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                          then q.1.1 else q.1.2.2.1)
                     else q.1.1) i
            then (n : ENNReal) / ((n : ENNReal) + 1)
            else 1 / ((n : ENNReal) + 1)) q.2) :=
    measurable_rand_bits_of_rand2_vec_joint n hrate measurable_snd
  first
    | exact measurableSet_eq_fun_of_countable hsamp measurable_const
    | (refine measurableSet_eq_fun_of_countable ?_ ?_
       · exact hsamp
       · exact measurable_const)
    | exact hsamp (measurableSet_singleton (bitstringCompl (↑z : Bitstring n)))
    | (have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1}
          = {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
              rand_bits_of_rand2_vec n
                (fun i : Fin n =>
                  if getBit (if q.1.2.1 then
                               (if onemax (xorBitstring q.1.1 (↑z : Bitstring n)) ≥ q.1.2.2.2
                                  then q.1.1 else q.1.2.2.1)
                             else q.1.1) i
                    then (n : ENNReal) / ((n : ENNReal) + 1)
                    else 1 / ((n : ENNReal) + 1)) q.2
              = bitstringCompl (↑z : Bitstring n)} := rfl
       rw [hset]
       exact measurableSet_eq_fun_of_countable hsamp measurable_const)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances) :
    ∀ s, ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (onemax_class n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have hnat : 0 < (n : ℕ) := n.pos
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
  have hN1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN1
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hone : (1:ℝ)/((n:ℝ)+1) = ((n:ℝ)+1)⁻¹ := one_div _
  -- the graded factor `G M = λ + (n/(n+1))(1 - M/n)` and its three arithmetic facts
  have hG_mono : ∀ a b : ℝ, b ≤ a →
      ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - a/(n:ℝ))
        ≤ ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - b/(n:ℝ)) := by
    intro a b h
    have hc : (0:ℝ) ≤ (n:ℝ)/((n:ℝ)+1) := by positivity
    have hd : b/(n:ℝ) ≤ a/(n:ℝ) := by
      first
        | exact div_le_div_of_nonneg_right h hnR
        | gcongr
        | (rw [div_le_div_iff hnR hnR]; nlinarith)
    nlinarith [hc, hd]
  have hG_shift : ∀ a : ℝ,
      ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - (a+1)/(n:ℝ))
        = (((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - a/(n:ℝ))) - ((n:ℝ)+1)⁻¹ := by
    intro a
    field_simp
    ring
  have hG_lb : ∀ a : ℝ, a ≤ (n:ℝ) →
      ((n:ℝ)+1)⁻¹ ≤ ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - a/(n:ℝ)) := by
    intro a ha
    have hc : (0:ℝ) ≤ (n:ℝ)/((n:ℝ)+1) := by positivity
    have hd : a/(n:ℝ) ≤ 1 := (div_le_one hnR).mpr ha
    nlinarith [hc, hd]
  -- invariant (B): on `ReachableWith` states, `isInit → fbest = F best`.
  -- ⚠ `base` takes 0 names, `next` takes 3; and NO branch may be `exact … (by simp …)` —
  -- a failing nested `by` is a hard error that `first` cannot backtrack past.
  have hinv : ∀ s : (algorithm1 n).State,
      ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = onemax (xorBitstring s.2.2.1 (↑z : Bitstring n))) := by
    intro s hr
    induction hr
    all_goals
      first
        | (intro hc
           simp [algorithm1, algorithm1_init] at hc
           done)
        | (rename_i s' rand hr ih
           obtain ⟨q, isInit, best, fbest⟩ := s'
           intro _
           dsimp [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (rename_i s' rand hr ih
           obtain ⟨q, isInit, best, fbest⟩ := s'
           intro _
           simp only [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (rename_i rand hr ih
           intro _
           dsimp [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (intro _
           simp_all [algorithm1, algorithm1_init, algorithm1_step, algorithm1_query]
           done)
  -- ⚠ `getBit_bitstringCompl` does NOT exist in the API; the complement is `bitstring_ofFn`.
  have hcompl : ∀ j : Fin n,
      getBit (bitstringCompl (↑z : Bitstring n)) j = !(getBit (↑z : Bitstring n) j) := by
    intro j
    first
      | rfl
      | (unfold bitstringCompl
         first
           | rfl
           | exact getBit_bitstring_ofFn _ _
           | exact getBit_ofFn _ _
           | simp [getBit_bitstring_ofFn]
           | simp [getBit_ofFn]
           | simp)
      | simp [bitstringCompl, getBit_bitstring_ofFn]
      | simp [bitstringCompl, getBit_ofFn]
      | simp [bitstringCompl]
      | simp
  have hofFn : ∀ (f : Fin n → Bool) (j : Fin n), getBit (bitstring_ofFn f) j = f j := by
    intro f j
    first
      | rfl
      | exact getBit_bitstring_ofFn _ _
      | exact getBit_ofFn _ _
      | simp [getBit_bitstring_ofFn]
      | simp [getBit_ofFn]
      | simp
  -- correcting the bit at a DISAGREEING index raises the fitness by exactly 1.  The target is the
  -- `bitstring_ofFn` shape of the current `Good1` (no `flipBit`, so no `Vector.get_set` lemmas).
  have hflip : ∀ (b : Bitstring n) (i0 : Fin n),
      getBit b i0 ≠ getBit (bitstringCompl (↑z : Bitstring n)) i0 →
      onemax (xorBitstring
          (bitstring_ofFn (fun j : Fin n =>
            if j = i0 then getBit (bitstringCompl (↑z : Bitstring n)) j else getBit b j))
          (↑z : Bitstring n))
        = onemax (xorBitstring b (↑z : Bitstring n)) + 1 := by
    intro b i0 hne
    set T : Bitstring n :=
      bitstring_ofFn (fun j : Fin n =>
        if j = i0 then getBit (bitstringCompl (↑z : Bitstring n)) j else getBit b j) with hT
    have hTbit : ∀ j : Fin n, getBit T j =
        (if j = i0 then getBit (bitstringCompl (↑z : Bitstring n)) j else getBit b j) := by
      intro j
      rw [hT]
      exact hofFn _ j
    have hsplit : ∀ y : Bitstring n,
        onemax (xorBitstring y (↑z : Bitstring n))
          = bool_to_real (getBit (xorBitstring y (↑z : Bitstring n)) i0)
            + ∑ j ∈ Finset.univ.erase i0,
                bool_to_real (getBit (xorBitstring y (↑z : Bitstring n)) j) := by
      intro y
      first
        | (unfold onemax
           exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm)
        | (simp only [onemax]
           exact (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm)
        | (unfold onemax
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)])
    have hrest : ∑ j ∈ Finset.univ.erase i0,
          bool_to_real (getBit (xorBitstring T (↑z : Bitstring n)) j)
        = ∑ j ∈ Finset.univ.erase i0,
          bool_to_real (getBit (xorBitstring b (↑z : Bitstring n)) j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjne : j ≠ i0 := Finset.ne_of_mem_erase hj
      first
        | simp [getBit_xorBitstring, hTbit j, hjne]
        | simp [xorBitstring, hTbit j, hjne]
        | (rw [getBit_xorBitstring, getBit_xorBitstring, hTbit j, if_neg hjne])
    have hbz : getBit b i0 = getBit (↑z : Bitstring n) i0 := by
      have hx := hne
      rw [hcompl i0] at hx
      cases hz : getBit (↑z : Bitstring n) i0 <;> cases hbb : getBit b i0 <;> simp_all
    have hi0T : bool_to_real (getBit (xorBitstring T (↑z : Bitstring n)) i0) = 1 := by
      first
        | simp [getBit_xorBitstring, hTbit i0, hcompl i0, bool_to_real]
        | simp [xorBitstring, hTbit i0, hcompl i0, bool_to_real]
        | (rw [getBit_xorBitstring, hTbit i0, if_pos rfl, hcompl i0]
           cases getBit (↑z : Bitstring n) i0 <;> simp [bool_to_real])
    have hi0b : bool_to_real (getBit (xorBitstring b (↑z : Bitstring n)) i0) = 0 := by
      first
        | simp [getBit_xorBitstring, hbz, bool_to_real]
        | simp [xorBitstring, hbz, bool_to_real]
        | (rw [getBit_xorBitstring, hbz]
           cases getBit (↑z : Bitstring n) i0 <;> simp [bool_to_real])
    rw [hsplit T, hsplit b, hrest, hi0T, hi0b]
    ring
  -- MAIN ARGUMENT
  intro s hreach hpos u hu
  obtain ⟨q, isInit, best, fbest⟩ := s
  have hinv' := hinv (q, isInit, best, fbest) hreach
  set t : Bitstring n := bitstringCompl (↑z : Bitstring n) with htdef
  set fq : ℝ := onemax (xorBitstring q (↑z : Bitstring n)) with hfqdef
  set fb : ℝ := onemax (xorBitstring best (↑z : Bitstring n)) with hfbdef
  set cb : Bitstring n := (if isInit then (if fq ≥ fbest then q else best) else q) with hcbdef
  -- the current `Good1` target: `bitstring_ofFn` on a disagreeing index, ELSE the optimum `t`
  set T : Bitstring n :=
    (if h : ∃ i : Fin n, getBit cb i ≠ getBit t i
       then bitstring_ofFn (fun j : Fin n =>
              if j = Classical.choose h then getBit t j else getBit cb j)
       else t) with hTdef
  set M : ℝ := (if isInit then max fq fb else fq) with hMdef
  have hu' : rand_bits_of_rand2_vec n
      (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
                else 1 / ((n : ENNReal) + 1)) u = T := by
    first
      | exact hu
      | (dsimp [Good1] at hu; exact hu)
      | (simp only [Good1, Set.mem_setOf_eq] at hu; exact hu)
      | simpa [Good1, hcbdef, hTdef, htdef] using hu
  have hstep : (algorithm1 n).step
      (u, (q, isInit, best, fbest),
        (onemax_class n).F z ((algorithm1 n).query (q, isInit, best, fbest)))
      = ((T, true, cb, (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
          (algorithm1 n).State) := by
    first
      | (dsimp [algorithm1, algorithm1_step, algorithm1_query]
         rw [hu'])
      | (simp only [algorithm1, algorithm1_step, algorithm1_query]
         rw [hu'])
      | (show (algorithm1_step n
            (u, (q, isInit, best, fbest), onemax (xorBitstring q (↑z : Bitstring n)))) = _
         unfold algorithm1_step
         simp only []
         rw [hu'])
  have hqne : q ≠ t := by
    intro hc
    have hzero : (potential1 n).g z ((q, isInit, best, fbest) : (algorithm1 n).State) = 0 := by
      first
        | (show potential1_fun n z _ = 0
           unfold potential1_fun
           rw [if_pos hc])
        | simp [potential1, potential1_fun, hc]
    exact absurd hzero (ne_of_gt hpos)
  have hgs : (potential1 n).g z ((q, isInit, best, fbest) : (algorithm1 n).State)
      = ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - M/(n:ℝ)) := by
    first
      | simp [potential1, potential1_fun, hqne, hMdef, hfqdef, hfbdef]
      | (show potential1_fun n z _ = _
         unfold potential1_fun
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef, hone])
      | (show potential1_fun n z _ = _
         unfold potential1_fun
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef])
      | (simp only [potential1, potential1_fun]
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef, hone])
  have hMub : M ≤ (n:ℝ) := by
    rw [hMdef]
    split_ifs
    all_goals
      first
        | exact max_le (onemax_ub _) (onemax_ub _)
        | exact onemax_ub _
        | exact_mod_cast max_le (onemax_ub _) (onemax_ub _)
        | exact_mod_cast onemax_ub _
  -- invariant (B) in the form used: `F cb ≥ M`.  `split_ifs` peels both sides' guards at once
  -- (a repeated `rw [if_pos h]` fails: one `rw` rewrites ALL occurrences).
  have hcbM : M ≤ onemax (xorBitstring cb (↑z : Bitstring n)) := by
    have hq' : onemax (xorBitstring q (↑z : Bitstring n)) = fq := hfqdef.symm
    have hb' : onemax (xorBitstring best (↑z : Bitstring n)) = fb := hfbdef.symm
    rw [hMdef, hcbdef]
    split_ifs with h1 h2
    · have hfbeq : fbest = fb := hinv' h1
      have hfble : fb ≤ fq := by
        rw [← hfbeq]
        exact h2
      first
        | (rw [hq']
           exact max_le (le_refl fq) hfble)
        | exact max_le (le_refl fq) hfble
        | (rw [hq', max_eq_left hfble])
    · have hfbeq : fbest = fb := hinv' h1
      have hfqle : fq ≤ fb := by
        rw [← hfbeq]
        exact le_of_lt (lt_of_not_ge h2)
      first
        | (rw [hb']
           exact max_le hfqle (le_refl fb))
        | exact max_le hfqle (le_refl fb)
        | (rw [hb', max_eq_right hfqle])
    · first
        | (rw [hq'])
        | exact le_of_eq hq'.symm
        | simp
  rw [hstep]
  -- SPLIT on the `dif` guard itself, NOT on `T = t`: in the else-branch `T` IS `t` definitionally,
  -- so no bitstring-extensionality lemma is ever needed (that residual `cb = t` goal is what the
  -- Stage-10d redefinition removed).
  by_cases hex : ∃ i : Fin n, getBit cb i ≠ getBit t i
  · -- a disagreeing index exists: the target is `cb` with that bit corrected, `F T = F cb + 1`
    have hTval : T = bitstring_ofFn (fun j : Fin n =>
        if j = Classical.choose hex then getBit t j else getBit cb j) := by
      rw [hTdef, dif_pos hex]
    have hchoose : getBit cb (Classical.choose hex) ≠ getBit t (Classical.choose hex) :=
      Classical.choose_spec hex
    have hFT : onemax (xorBitstring T (↑z : Bitstring n))
        = onemax (xorBitstring cb (↑z : Bitstring n)) + 1 := by
      rw [hTval]
      first
        | exact hflip cb (Classical.choose hex) hchoose
        | (refine hflip cb (Classical.choose hex) ?_
           exact hchoose)
    by_cases hTt : T = t
    · -- the corrected bitstring is already the optimum: potential drops to 0
      have hz : (potential1 n).g z ((T, true, cb,
          (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
            (algorithm1 n).State) = 0 := by
        first
          | (show potential1_fun n z _ = 0
             unfold potential1_fun
             rw [if_pos hTt])
          | simp [potential1, potential1_fun, hTt]
      rw [hz, hgs]
      have hlb := hG_lb M hMub
      unfold ε1
      linarith
    · have hgs' : (potential1 n).g z ((T, true, cb,
          (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) : (algorithm1 n).State)
          = ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) *
              (1 - (max (onemax (xorBitstring T (↑z : Bitstring n)))
                        (onemax (xorBitstring cb (↑z : Bitstring n)))) / (n:ℝ)) := by
        first
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hTt]
             dsimp only
             simp only [if_true, ite_true]
             rw [hone])
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hTt]
             dsimp only
             rw [if_pos trivial, hone])
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hTt]
             dsimp only
             norm_num [hone])
          | (simp only [potential1, potential1_fun]
             rw [if_neg hTt]
             dsimp only
             simp only [if_true, ite_true]
             rw [hone])
          | simp [potential1, potential1_fun, hTt, hone]
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hTt]
             dsimp only
             rw [hone])
      have hmax : max (onemax (xorBitstring T (↑z : Bitstring n)))
          (onemax (xorBitstring cb (↑z : Bitstring n)))
          = onemax (xorBitstring cb (↑z : Bitstring n)) + 1 := by
        rw [hFT]
        first
          | exact max_eq_left (by linarith)
          | (apply max_eq_left; linarith)
      rw [hgs', hmax, hgs, hG_shift]
      have hmono := hG_mono (onemax (xorBitstring cb (↑z : Bitstring n))) M hcbM
      unfold ε1
      linarith
  · -- no disagreeing index: the target IS the optimum by `dif_neg`, potential drops to 0
    have hTt : T = t := by
      rw [hTdef, dif_neg hex]
    have hz : (potential1 n).g z ((T, true, cb,
        (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
          (algorithm1 n).State) = 0 := by
      first
        | (show potential1_fun n z _ = 0
           unfold potential1_fun
           rw [if_pos hTt])
        | simp [potential1, potential1_fun, hTt]
    rw [hz, hgs]
    have hlb := hG_lb M hMub
    unfold ε1
    linarith

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances) :
    ∀ s, ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (onemax_class n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  -- CASE A: `Worsen1 = ∅`.  The content is the Stage-10a non-increase fact:
  -- `M s' = max (F q') (F (cb s)) = max (F q') (M s) ≥ M s`, using invariant (B)
  -- (`isInit → fbest = F best`) for `F (cb s) ≥ M s`, and `G` is antitone in `M`.
  -- Scaffolding (hinv, hgs, hcbM, hstep, hgs') is reused verbatim from `Good1_improves`.
  have hnat : 0 < (n : ℕ) := n.pos
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
  have hN1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hone : (1:ℝ)/((n:ℝ)+1) = ((n:ℝ)+1)⁻¹ := one_div _
  have hG_mono : ∀ a b : ℝ, b ≤ a →
      ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - a/(n:ℝ))
        ≤ ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - b/(n:ℝ)) := by
    intro a b h
    have hc : (0:ℝ) ≤ (n:ℝ)/((n:ℝ)+1) := by positivity
    have hd : b/(n:ℝ) ≤ a/(n:ℝ) := by
      first
        | exact div_le_div_of_nonneg_right h hnR
        | gcongr
        | (rw [div_le_div_iff hnR hnR]; nlinarith)
    nlinarith [hc, hd]
  have hG_nonneg : ∀ a : ℝ, a ≤ (n:ℝ) →
      0 ≤ ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - a/(n:ℝ)) := by
    intro a ha
    have hc : (0:ℝ) ≤ (n:ℝ)/((n:ℝ)+1) := by positivity
    have hd : a/(n:ℝ) ≤ 1 := (div_le_one hnR).mpr ha
    have hpos : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
    nlinarith [hc, hd]
  have hinv : ∀ s : (algorithm1 n).State,
      ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = onemax (xorBitstring s.2.2.1 (↑z : Bitstring n))) := by
    intro s hr
    induction hr
    all_goals
      first
        | (intro hc
           simp [algorithm1, algorithm1_init] at hc
           done)
        | (rename_i s' rand hr ih
           obtain ⟨q, isInit, best, fbest⟩ := s'
           intro _
           dsimp [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (rename_i s' rand hr ih
           obtain ⟨q, isInit, best, fbest⟩ := s'
           intro _
           simp only [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (rename_i rand hr ih
           intro _
           dsimp [algorithm1, algorithm1_step, algorithm1_query] at ih ⊢
           split_ifs with h1 h2
           all_goals first | rfl | exact ih h1 | simp_all
           done)
        | (intro _
           simp_all [algorithm1, algorithm1_init, algorithm1_step, algorithm1_query]
           done)
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, isInit, best, fbest⟩ := s
  have hinv' := hinv (q, isInit, best, fbest) hreach
  set t : Bitstring n := bitstringCompl (↑z : Bitstring n) with htdef
  set fq : ℝ := onemax (xorBitstring q (↑z : Bitstring n)) with hfqdef
  set fb : ℝ := onemax (xorBitstring best (↑z : Bitstring n)) with hfbdef
  set cb : Bitstring n := (if isInit then (if fq ≥ fbest then q else best) else q) with hcbdef
  set M : ℝ := (if isInit then max fq fb else fq) with hMdef
  -- the draw's output; unlike Stage 10f there is NO membership equation, it is just named
  set q' : Bitstring n := rand_bits_of_rand2_vec n
      (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
                else 1 / ((n : ENNReal) + 1)) u with hq'def
  have hstep : (algorithm1 n).step
      (u, (q, isInit, best, fbest),
        (onemax_class n).F z ((algorithm1 n).query (q, isInit, best, fbest)))
      = ((q', true, cb, (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
          (algorithm1 n).State) := by
    first
      | rfl
      | (dsimp [algorithm1, algorithm1_step, algorithm1_query]
         rw [hq'def])
      | (simp only [algorithm1, algorithm1_step, algorithm1_query]
         rw [hq'def])
      | (dsimp [algorithm1, algorithm1_step, algorithm1_query]
         rw [hq'def, hcbdef])
      | (show (algorithm1_step n
            (u, (q, isInit, best, fbest), onemax (xorBitstring q (↑z : Bitstring n)))) = _
         unfold algorithm1_step
         simp only []
         rw [hq'def])
  have hqne : q ≠ t := by
    intro hc
    have hzero : (potential1 n).g z ((q, isInit, best, fbest) : (algorithm1 n).State) = 0 := by
      first
        | (show potential1_fun n z _ = 0
           unfold potential1_fun
           rw [if_pos hc])
        | simp [potential1, potential1_fun, hc]
    exact absurd hzero (ne_of_gt hpos)
  have hgs : (potential1 n).g z ((q, isInit, best, fbest) : (algorithm1 n).State)
      = ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) * (1 - M/(n:ℝ)) := by
    first
      | simp [potential1, potential1_fun, hqne, hMdef, hfqdef, hfbdef]
      | (show potential1_fun n z _ = _
         unfold potential1_fun
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef, hone])
      | (show potential1_fun n z _ = _
         unfold potential1_fun
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef])
      | (simp only [potential1, potential1_fun]
         rw [if_neg hqne]
         dsimp only
         rw [← hfqdef, ← hfbdef, ← hMdef, hone])
  have hMub : M ≤ (n:ℝ) := by
    rw [hMdef]
    split_ifs
    all_goals
      first
        | exact max_le (onemax_ub _) (onemax_ub _)
        | exact onemax_ub _
        | exact_mod_cast max_le (onemax_ub _) (onemax_ub _)
        | exact_mod_cast onemax_ub _
  have hcbM : M ≤ onemax (xorBitstring cb (↑z : Bitstring n)) := by
    have hq2 : onemax (xorBitstring q (↑z : Bitstring n)) = fq := hfqdef.symm
    have hb2 : onemax (xorBitstring best (↑z : Bitstring n)) = fb := hfbdef.symm
    rw [hMdef, hcbdef]
    split_ifs with h1 h2
    · have hfbeq : fbest = fb := hinv' h1
      have hfble : fb ≤ fq := by
        rw [← hfbeq]
        exact h2
      first
        | (rw [hq2]
           exact max_le (le_refl fq) hfble)
        | exact max_le (le_refl fq) hfble
        | (rw [hq2, max_eq_left hfble])
    · have hfbeq : fbest = fb := hinv' h1
      have hfqle : fq ≤ fb := by
        rw [← hfbeq]
        exact le_of_lt (lt_of_not_ge h2)
      first
        | (rw [hb2]
           exact max_le hfqle (le_refl fb))
        | exact max_le hfqle (le_refl fb)
        | (rw [hb2, max_eq_right hfqle])
    · first
        | (rw [hq2])
        | exact le_of_eq hq2.symm
        | simp
  have hle : (potential1 n).g z
        ((algorithm1 n).step (u, (q, isInit, best, fbest),
          (onemax_class n).F z ((algorithm1 n).query (q, isInit, best, fbest))))
      ≤ (potential1 n).g z ((q, isInit, best, fbest) : (algorithm1 n).State) := by
    rw [hstep, hgs]
    by_cases hq't : q' = t
    · -- the draw lands on the optimum: the potential becomes 0, which is at most `g s`
      have hz : (potential1 n).g z ((q', true, cb,
          (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
            (algorithm1 n).State) = 0 := by
        first
          | (show potential1_fun n z _ = 0
             unfold potential1_fun
             rw [if_pos hq't])
          | simp [potential1, potential1_fun, hq't]
      rw [hz]
      exact hG_nonneg M hMub
    · -- otherwise the new `M` is `max (F q') (F cb) ≥ F cb ≥ M`, and `G` is antitone
      have hgs' : (potential1 n).g z ((q', true, cb,
          (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) : (algorithm1 n).State)
          = ((n:ℝ)+1)⁻¹ + ((n:ℝ)/((n:ℝ)+1)) *
              (1 - (max (onemax (xorBitstring q' (↑z : Bitstring n)))
                        (onemax (xorBitstring cb (↑z : Bitstring n)))) / (n:ℝ)) := by
        first
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hq't]
             dsimp only
             simp only [if_true, ite_true]
             rw [hone])
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hq't]
             dsimp only
             rw [if_pos trivial, hone])
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hq't]
             dsimp only
             norm_num [hone])
          | (simp only [potential1, potential1_fun]
             rw [if_neg hq't]
             dsimp only
             simp only [if_true, ite_true]
             rw [hone])
          | simp [potential1, potential1_fun, hq't, hone]
          | (show potential1_fun n z _ = _
             unfold potential1_fun
             rw [if_neg hq't]
             dsimp only
             rw [hone])
      rw [hgs']
      exact hG_mono _ _ (le_trans hcbM (le_max_right _ _))
  first
    | exact absurd hlt (not_lt.mpr hle)
    | linarith
    | exact absurd hle (not_le.mpr hlt)

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances) :
    ∀ s, ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (onemax_class n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  -- Strictly weaker than `Worsen1_worsens` (ε1 n > 0), so reuse it rather than redo the
  -- monotonicity computation; `Worsen1 = ∅` turns its conclusion into a contradiction.
  intro s hreach hpos u hlt
  have hpe : 0 < ε1 n := eps1_pos n n_gt_two
  have hlt' : (potential1 n).g z s
      < (potential1 n).g z
          ((algorithm1 n).step (u, s, (onemax_class n).F z ((algorithm1 n).query s))) := by
    linarith
  have hmem := Worsen1_worsens n n_gt_two z s hreach hpos u hlt'
  first
    | exact absurd hmem (Set.not_mem_empty u)
    | (exfalso
       simp [Worsen1] at hmem)
    | exact hmem.elim
    | (exfalso
       exact hmem)

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances) :
    ∀ s, ReachableWith ((onemax_class n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (onemax_class n).F z ((algorithm1 n).query s))) = 0 := by
  -- Membership says the sampler output IS `bitstringCompl ↑z`, so the step's query component is
  -- the optimum and the outer indicator of `potential1_fun` fires — no `0 < g z s` needed.
  intro s hreach u hu
  obtain ⟨q, isInit, best, fbest⟩ := s
  set t : Bitstring n := bitstringCompl (↑z : Bitstring n) with htdef
  set fq : ℝ := onemax (xorBitstring q (↑z : Bitstring n)) with hfqdef
  set fb : ℝ := onemax (xorBitstring best (↑z : Bitstring n)) with hfbdef
  set cb : Bitstring n := (if isInit then (if fq ≥ fbest then q else best) else q) with hcbdef
  have hu' : rand_bits_of_rand2_vec n
      (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
                else 1 / ((n : ENNReal) + 1)) u = t := by
    first
      | exact hu
      | (dsimp [Jump1] at hu; exact hu)
      | (simp only [Jump1, Set.mem_setOf_eq] at hu; exact hu)
      | simpa [Jump1, hcbdef, htdef] using hu
  have hstep : (algorithm1 n).step
      (u, (q, isInit, best, fbest),
        (onemax_class n).F z ((algorithm1 n).query (q, isInit, best, fbest)))
      = ((t, true, cb, (if isInit then (if fq ≥ fbest then fq else fbest) else fq)) :
          (algorithm1 n).State) := by
    first
      | (dsimp [algorithm1, algorithm1_step, algorithm1_query]
         rw [hu'])
      | (simp only [algorithm1, algorithm1_step, algorithm1_query]
         rw [hu'])
      | (show (algorithm1_step n
            (u, (q, isInit, best, fbest), onemax (xorBitstring q (↑z : Bitstring n)))) = _
         unfold algorithm1_step
         simp only []
         rw [hu'])
  rw [hstep]
  first
    | (show potential1_fun n z _ = 0
       unfold potential1_fun
       rw [if_pos rfl])
    | (show potential1_fun n z _ = 0
       unfold potential1_fun
       rw [if_pos htdef])
    | (simp only [potential1, potential1_fun]
       rw [if_pos rfl])
    | simp [potential1, potential1_fun]
    | simp [potential1, potential1_fun, htdef]

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, 0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s _hpos
  -- ---------- numeric preliminaries ----------
  have hnat : 0 < (n : ℕ) := n.pos
  have h1n : (1:ℕ) ≤ (n : ℕ) := hnat
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
  have hn1R : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
  have hN1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN1
  -- ---------- ENNReal → Real conversions ----------
  have hntop : ((n:ENNReal)) ≠ ⊤ := by
    first
      | simp
      | exact ENNReal.natCast_ne_top _
      | exact ENNReal.coe_ne_top
  have h1top : (1:ENNReal) ≠ ⊤ := ENNReal.one_ne_top
  have hden : ((n:ENNReal)+1).toReal = (n:ℝ)+1 := by
    first
      | (rw [ENNReal.toReal_add hntop h1top]
         simp)
      | (rw [ENNReal.toReal_add hntop h1top, ENNReal.toReal_natCast, ENNReal.one_toReal])
      | (simp; done)
      | norm_num
  have hqR : ((n:ENNReal)/((n:ENNReal)+1)).toReal = (n:ℝ)/((n:ℝ)+1) := by
    rw [ENNReal.toReal_div, hden]
    first | (simp; done) | norm_num | rfl
  have hpR : ((1:ENNReal)/((n:ENNReal)+1)).toReal = 1/((n:ℝ)+1) := by
    rw [ENNReal.toReal_div, hden]
    first | (simp; done) | norm_num | rfl
  have hone_sub : (1:ℝ) - 1/((n:ℝ)+1) = (n:ℝ)/((n:ℝ)+1) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [eq_div_iff hNne]; field_simp; ring)
  have hsub_q : (1:ℝ) - (n:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [eq_div_iff hNne]; field_simp; ring)
  have hle_pq : 1/((n:ℝ)+1) ≤ (n:ℝ)/((n:ℝ)+1) := by
    first
      | gcongr
      | (rw [div_le_div_iff hN1 hN1]; nlinarith [hn1R, hN1])
      | (rw [div_le_div_iff hN1 hN1]; nlinarith)
  -- ---------- the state, the bias vector, the target ----------
  obtain ⟨q, isInit, best, fbest⟩ := s
  set t0 : Bitstring n := bitstringCompl (↑z : Bitstring n) with ht0def
  set cb : Bitstring n :=
    (if isInit then
       (if onemax (xorBitstring q (↑z : Bitstring n)) ≥ fbest then q else best) else q)
    with hcbdef
  set T : Bitstring n :=
    (if h : ∃ i : Fin n, getBit cb i ≠ getBit t0 i
       then bitstring_ofFn (fun j : Fin n =>
              if j = Classical.choose h then getBit t0 j else getBit cb j)
       else t0) with hTdef
  set ps : Fin n → ENNReal :=
    (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
              else 1 / ((n : ENNReal) + 1)) with hpsdef
  have hpsi : ∀ i : Fin n, ps i
      = (if getBit cb i then ((n:ENNReal)/((n:ENNReal)+1)) else ((1:ENNReal)/((n:ENNReal)+1))) := by
    intro i
    rw [hpsdef]
  -- CASE A of the Stage-2 ledger: the bias vector is rebuilt fresh from two literal ratios,
  -- so the clamp needs no reachability hypothesis.
  have hps : ∀ i : Fin n, (ps i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hpsi i]
    split_ifs
    · rw [hqR, div_le_one hN1]
      linarith
    · rw [hpR, div_le_one hN1]
      linarith
  have hset : {ω | rand (t+1) ω ∈ Good1 n z ((q, isInit, best, fbest) : (algorithm1 n).State)}
      = {ω | rand_bits_of_rand2_vec n ps (rand (t+1) ω) = T} := by
    first
      | rfl
      | (ext ω
         simp only [Good1, Set.mem_setOf_eq, hcbdef, hTdef, hpsdef, ht0def])
      | (ext ω
         constructor <;> (intro h; exact h))
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n ps hps rand h_rand (t+1) T]
  -- ---------- per-index factors ----------
  have hfac_agree : ∀ i : Fin n, getBit T i = getBit cb i →
      (if getBit T i then (ps i).toReal else 1 - (ps i).toReal) = (n:ℝ)/((n:ℝ)+1) := by
    intro i h
    rw [h, hpsi i]
    split_ifs
    · exact hqR
    · rw [hpR]
      exact hone_sub
  -- ⚠ `rw` auto-closes reflexive goals, so a following `exact le_refl _` errors with "no goals"
  -- and derails the `first` ladder.  Compute `(ps i).toReal` ONCE, then let `linarith` handle all
  -- four `split_ifs` branches from the three linear facts about the two atoms.
  have hpsR : ∀ i : Fin n, (ps i).toReal
      = (if getBit cb i then (n:ℝ)/((n:ℝ)+1) else 1/((n:ℝ)+1)) := by
    intro i
    rw [hpsi i]
    split_ifs
    · exact hqR
    · exact hpR
  have hfac_lb : ∀ i : Fin n,
      1/((n:ℝ)+1) ≤ (if getBit T i then (ps i).toReal else 1 - (ps i).toReal) := by
    intro i
    rw [hpsR i]
    split_ifs
    all_goals
      first
        | linarith [hle_pq, hone_sub, hsub_q]
        | nlinarith [hle_pq, hone_sub, hsub_q]
  -- ---------- isolate the (at most one) disagreeing index ----------
  have hprod_ge : ∀ i0 : Fin n,
      (∀ i : Fin n, i ≠ i0 → getBit T i = getBit cb i) →
      (1/((n:ℝ)+1)) * ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1)
        ≤ ∏ i : Fin n, (if getBit T i then (ps i).toReal else 1 - (ps i).toReal) := by
    intro i0 hoff
    have hmem : i0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i0
    rw [← Finset.prod_erase_mul _ _ hmem]
    have hcard : (Finset.univ.erase i0).card = (n:ℕ) - 1 := by
      first
        | (rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin])
        | simp
    have hrest : (∏ i ∈ Finset.univ.erase i0,
          (if getBit T i then (ps i).toReal else 1 - (ps i).toReal))
        = ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) := by
      calc (∏ i ∈ Finset.univ.erase i0,
              (if getBit T i then (ps i).toReal else 1 - (ps i).toReal))
          = ∏ _i ∈ Finset.univ.erase i0, ((n:ℝ)/((n:ℝ)+1)) :=
            Finset.prod_congr rfl
              (fun i hi => hfac_agree i (hoff i (Finset.ne_of_mem_erase hi)))
        _ = ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) := by rw [Finset.prod_const, hcard]
    rw [hrest]
    have hr0 : (0:ℝ) ≤ ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) := by positivity
    calc (1/((n:ℝ)+1)) * ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1)
        = ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) * (1/((n:ℝ)+1)) := by ring
      _ ≤ ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1)
            * (if getBit T i0 then (ps i0).toReal else 1 - (ps i0).toReal) :=
          mul_le_mul_of_nonneg_left (hfac_lb i0) hr0
  -- ---------- Bernoulli: (n/(n+1))^(n-1) ≥ 2/(n+1) ----------
  have hbern : 2/((n:ℝ)+1) ≤ ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) := by
    have hsmall : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one hN1]
      linarith
    have hx : (-2:ℝ) ≤ -(1/((n:ℝ)+1)) := by linarith
    have hb := one_add_mul_le_pow hx ((n:ℕ) - 1)
    have heq : (1:ℝ) + -(1/((n:ℝ)+1)) = (n:ℝ)/((n:ℝ)+1) := by
      first
        | (field_simp; done)
        | (field_simp; ring)
        | (rw [eq_div_iff hNne]; field_simp; ring)
    rw [heq] at hb
    have hcast : (((n:ℕ) - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
      first
        | (rw [Nat.cast_sub h1n]; norm_num)
        | (rw [Nat.cast_sub h1n]; push_cast; ring)
        | (push_cast [Nat.cast_sub h1n]; ring)
    rw [hcast] at hb
    have heq2 : (1:ℝ) + ((n:ℝ) - 1) * -(1/((n:ℝ)+1)) = 2/((n:ℝ)+1) := by
      first
        | (field_simp; done)
        | (field_simp; ring)
        | (rw [eq_div_iff hNne]; field_simp; ring)
    rw [heq2] at hb
    exact hb
  -- ⚠ Do NOT normalise `pGood1` to `2/((n+1)^2)`: `field_simp` expands the square and `ring`
  -- cannot relate `(1+2n+n²)⁻¹` to `((1+n)⁻¹)²`.  Keep it as a product of two first-power
  -- fractions, which is exactly the shape `hprod_ge` and `hbern` produce.
  have hp0 : (0:ℝ) ≤ 1/((n:ℝ)+1) := by positivity
  have hpg : pGood1 n = (1/((n:ℝ)+1)) * (2/((n:ℝ)+1)) := by
    unfold pGood1
    first
      | (rw [one_div, div_eq_mul_inv]; ring)
      | (rw [one_div, div_eq_mul_inv]; ring_nf)
      | (rw [div_eq_mul_inv, one_div]; ring)
      | ring
      | (field_simp; ring)
  rw [hpg]
  have hstep2 : (1/((n:ℝ)+1)) * (2/((n:ℝ)+1))
      ≤ (1/((n:ℝ)+1)) * ((n:ℝ)/((n:ℝ)+1))^((n:ℕ) - 1) :=
    mul_le_mul_of_nonneg_left hbern hp0
  -- ---------- pick the isolated index ----------
  by_cases hex : ∃ i : Fin n, getBit cb i ≠ getBit t0 i
  · have hTval : T = bitstring_ofFn (fun j : Fin n =>
        if j = Classical.choose hex then getBit t0 j else getBit cb j) := by
      rw [hTdef, dif_pos hex]
    have hTbit : ∀ j : Fin n, getBit T j =
        (if j = Classical.choose hex then getBit t0 j else getBit cb j) := by
      intro j
      rw [hTval]
      first
        | rfl
        | exact getBit_bitstring_ofFn _ _
        | exact getBit_ofFn _ _
        | simp [getBit_bitstring_ofFn]
        | simp [getBit_ofFn]
        | simp
    refine le_trans hstep2 (hprod_ge (Classical.choose hex) ?_)
    intro i hine
    rw [hTbit i, if_neg hine]
  · have hTt : T = t0 := by
      rw [hTdef, dif_neg hex]
    push_neg at hex
    refine le_trans hstep2 (hprod_ge ⟨0, n.pos⟩ ?_)
    intro i _
    rw [hTt]
    exact (hex i).symm

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, 0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _hpos
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = (∅ : Set Ω) := by
    first
      | rfl
      | (ext ω; simp [Worsen1])
  rw [h, measure_empty]
  have hz : (0:ENNReal).toReal = 0 := ENNReal.zero_toReal
  rw [hz]
  have hp : 0 < pGood1 n := pGood1_pos n n_gt_two
  linarith

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, 0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _hpos
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = (∅ : Set Ω) := by
    first
      | rfl
      | (ext ω; simp [BigWorsen1])
  rw [h, measure_empty]
  have hz : (0:ENNReal).toReal = 0 := ENNReal.zero_toReal
  rw [hz]
  have he : 0 < ε1 n := eps1_pos n n_gt_two
  have hp : 0 < pGood1 n := pGood1_pos n n_gt_two
  exact mul_nonneg (le_of_lt he) (by linarith)

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (onemax_class n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s
  -- The TARGET of `Jump1` is the constant `bitstringCompl ↑z`; only the bias vector depends on `s`,
  -- and it is rebuilt fresh each step from two literal ratios (Stage-2 CASE A), so the clamp holds
  -- at EVERY state with no reachability hypothesis — which is exactly what this obligation needs.
  -- Every factor of the resulting product is `n/(n+1)` or `1/(n+1)`, hence `≥ 1/(n+1)` uniformly,
  -- so the product is `≥ (1/(n+1))^n = pj1 n` (F2: the bound does not depend on `s`).
  have hnat : 0 < (n : ℕ) := n.pos
  have h1n : (1:ℕ) ≤ (n : ℕ) := hnat
  have hnR : (0:ℝ) < (n : ℝ) := by
    first
      | exact_mod_cast hnat
      | (push_cast; exact_mod_cast hnat)
      | positivity
  have hn1R : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast h1n
  have hN1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hN1
  -- ENNReal → Real conversions
  have hntop : ((n:ENNReal)) ≠ ⊤ := by
    first
      | simp
      | exact ENNReal.natCast_ne_top _
      | exact ENNReal.coe_ne_top
  have h1top : (1:ENNReal) ≠ ⊤ := ENNReal.one_ne_top
  have hden : ((n:ENNReal)+1).toReal = (n:ℝ)+1 := by
    first
      | (rw [ENNReal.toReal_add hntop h1top]
         simp)
      | (rw [ENNReal.toReal_add hntop h1top, ENNReal.toReal_natCast, ENNReal.one_toReal])
      | (simp; done)
      | norm_num
  have hqR : ((n:ENNReal)/((n:ENNReal)+1)).toReal = (n:ℝ)/((n:ℝ)+1) := by
    rw [ENNReal.toReal_div, hden]
    first | (simp; done) | norm_num | rfl
  have hpR : ((1:ENNReal)/((n:ENNReal)+1)).toReal = 1/((n:ℝ)+1) := by
    rw [ENNReal.toReal_div, hden]
    first | (simp; done) | norm_num | rfl
  have hone_sub : (1:ℝ) - 1/((n:ℝ)+1) = (n:ℝ)/((n:ℝ)+1) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [eq_div_iff hNne]; field_simp; ring)
  have hsub_q : (1:ℝ) - (n:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [eq_div_iff hNne]; field_simp; ring)
  have hle_pq : 1/((n:ℝ)+1) ≤ (n:ℝ)/((n:ℝ)+1) := by
    first
      | gcongr
      | (rw [div_le_div_iff hN1 hN1]; nlinarith [hn1R, hN1])
      | (rw [div_le_div_iff hN1 hN1]; nlinarith)
  -- the state, the bias vector, the CONSTANT target
  obtain ⟨q, isInit, best, fbest⟩ := s
  set t0 : Bitstring n := bitstringCompl (↑z : Bitstring n) with ht0def
  set cb : Bitstring n :=
    (if isInit then
       (if onemax (xorBitstring q (↑z : Bitstring n)) ≥ fbest then q else best) else q)
    with hcbdef
  set ps : Fin n → ENNReal :=
    (fun i => if getBit cb i then (n : ENNReal) / ((n : ENNReal) + 1)
              else 1 / ((n : ENNReal) + 1)) with hpsdef
  have hpsi : ∀ i : Fin n, ps i
      = (if getBit cb i then ((n:ENNReal)/((n:ENNReal)+1)) else ((1:ENNReal)/((n:ENNReal)+1))) := by
    intro i
    rw [hpsdef]
  have hps : ∀ i : Fin n, (ps i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [hpsi i]
    split_ifs
    · rw [hqR, div_le_one hN1]
      linarith
    · rw [hpR, div_le_one hN1]
      linarith
  have hset : {ω | rand (t+1) ω ∈ Jump1 n z ((q, isInit, best, fbest) : (algorithm1 n).State)}
      = {ω | rand_bits_of_rand2_vec n ps (rand (t+1) ω) = t0} := by
    first
      | rfl
      | (ext ω
         simp only [Jump1, Set.mem_setOf_eq, hcbdef, hpsdef, ht0def])
      | (ext ω
         constructor <;> (intro h; exact h))
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n ps hps rand h_rand (t+1) t0]
  -- ⚠ `rw` auto-closes reflexive goals, so compute `(ps i).toReal` ONCE and let `linarith`
  -- discharge all four `split_ifs` branches from the linear facts about the two atoms.
  have hpsR : ∀ i : Fin n, (ps i).toReal
      = (if getBit cb i then (n:ℝ)/((n:ℝ)+1) else 1/((n:ℝ)+1)) := by
    intro i
    rw [hpsi i]
    split_ifs
    · exact hqR
    · exact hpR
  -- FACTORWISE FLOOR, uniform in `s`: each factor is `n/(n+1)` or `1/(n+1)`, both `≥ 1/(n+1)`
  have hfac_lb : ∀ i : Fin n,
      1/((n:ℝ)+1) ≤ (if getBit t0 i then (ps i).toReal else 1 - (ps i).toReal) := by
    intro i
    rw [hpsR i]
    split_ifs
    all_goals
      first
        | linarith [hle_pq, hone_sub, hsub_q]
        | nlinarith [hle_pq, hone_sub, hsub_q]
  have hprod : (1/((n:ℝ)+1))^((n:ℕ))
      ≤ ∏ i : Fin n, (if getBit t0 i then (ps i).toReal else 1 - (ps i).toReal) := by
    have hcard : (Finset.univ : Finset (Fin n)).card = (n:ℕ) := by
      first
        | (rw [Finset.card_univ, Fintype.card_fin])
        | simp
    calc (1/((n:ℝ)+1))^((n:ℕ))
        = ∏ _i : Fin n, (1/((n:ℝ)+1)) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i : Fin n, (if getBit t0 i then (ps i).toReal else 1 - (ps i).toReal) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro i _
            positivity
          · intro i _
            exact hfac_lb i
  have hpj : pj1 n = (1/((n:ℝ)+1))^((n:ℕ)) := by
    unfold pj1
    first
      | (rw [one_div])
      | (rw [one_div]; ring)
      | (simp only [one_div])
      | norm_num [one_div]
  rw [hpj]
  exact hprod

-- ==================== Stage 27 ====================
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (onemax_class n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((onemax_class n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  -- No new mathematics: the named artifacts of Stages 10b–10i, in the order the combinatorial
  -- lemma expects.  `pj` is left to unification and gets fixed to `pj1 n` by `pj1_pos`.
  apply runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1                      -- ∀ t, StronglyMeasurable (rand t)
    h_rand.2.1                    -- iIndepFun …
    (onemax_class n) z (algorithm1 n) (potential1 n)
    (ε1 n) (pGood1 n)
    (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
    (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
    (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
  -- remaining goals, positional:
  apply Good1_improves n n_gt_two                 -- improves
  apply Worsen1_worsens n n_gt_two                -- worsens
  apply BigWorsen1_bigworsens n n_gt_two          -- bigworsens
  apply Jump1_jumps n n_gt_two                    -- jumps
  apply pj1_pos n n_gt_two                        -- pj_pos  (fixes pj := pj1 n)
  apply pj1_lt_one n n_gt_two                     -- pj_lt_one
  apply Good1_mass n n_gt_two z rand h_rand       -- p_mass
  apply Worsen1_mass n n_gt_two z rand h_rand     -- q_mass
  apply BigWorsen1_mass n n_gt_two z rand h_rand  -- r_mass
  apply Jump1_mass n n_gt_two z rand h_rand
