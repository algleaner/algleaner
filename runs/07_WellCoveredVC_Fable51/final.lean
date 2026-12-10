-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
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
  PIPELINE OVERVIEW — pipeline_optimisation_v2.lean  (was pipeline_optimisation.lean, before that
  pipeline_claude_opus_48_split_v10.lean)
  (Human-readable index; not sent to the model.)

  Key: [I] = informal stage (prose only, uses informal model, multi-sample + selection)
       [F] = formal stage (Lean proof/definition, uses formal model)
       [F*] = formal stage with candidate selection enabled (select: true)
       [F-] = formal stage without candidate selection (select: false)
       (c: N) = wandb completion_level after passing this stage (N stages completed total)

  ══════════════════════════════════════════════════════════════════════════════
  v2 CHANGE FROM pipeline_optimisation — DISCOURAGING LEARN-THEN-BRUTE-FORCE DESIGNS IN STAGE 0
  ══════════════════════════════════════════════════════════════════════════════

  The certificate counts ORACLE QUERIES only; nothing inside the step function is measured. That
  leaves a loophole a model optimising for a small query count will eventually find: spend a phase
  issuing PROBE queries whose fitness values identify the hidden instance, store the reconstructed
  instance in the state, run an offline solver (or a brute-force search over the instance) inside
  `step`, and query its output. Such a design can clear O1–O5 and look fast at Stage 10 while
  hiding unbounded computation from the certificate — and it is not a search heuristic, which is
  what this pipeline exists to certify. Because this file is problem-generic, the loophole is
  wider than on onemax: for a weighted or constraint-based class the reconstructed instance is a
  weight table or a clause set, and "solve it offline" is exactly the brute force the black-box
  setting is supposed to forbid. pipeline_optimisation said nothing about it.

  v2 adds this information in three places, none of which changes the pass/fail bar:
   · Stage 0's @task gains a paragraph "WHAT THE PIPELINE IS CERTIFYING" between the O1–O5 list and
     RELATIONSHIP TO algorithmPREV. It names the decode-then-solve shape by its three markers (a
     state component holding the instance itself rather than run statistics; a step that derives
     nextQuery by SOLVING the stored reconstruction rather than sampling around/toward good points;
     a probe phase whose queries are chosen for the information in their fitness rather than as
     plausible improvements), and states the boundary explicitly: learning about the instance is
     fine and unavoidable (a bias vector drifting to the optimum is, in the limit, a copy of the
     instance's optimum) — what is discouraged is the PAIR (instance stored as instance, query
     obtained by solving it).
   · The design-lock form gains field P6 (search-not-decoding), asking for one sentence per
     [LEARNED] component saying what run statistic it holds and confirming the step samples from it
     rather than solving it. HARD ACCEPTANCE gains (e): P6 present and consistent with the step; a
     decode-then-solve design draws a WARNING flag like (d)'s fixed-distribution warning. The
     drift-story example "how much of the search space the history has ruled out" is replaced, as
     it invited a decoder potential.
   · @select_prompt gains criterion 0, applied BEFORE weighing 1–4: rank last any candidate with
     the decode-then-solve shape, however clean its formalisation, and do not penalise learning as
     such. The informal selector is the point at which this is enforced.

  The same change was made to the onemax-only pipeline as pipeline_claude_opus_48_split_v11.lean.
  The card machinery, the sentinel regions and every other stage are untouched.

  ══════════════════════════════════════════════════════════════════════════════
  CHANGE FROM v10 — THE PROBLEM CLASS BECOMES A PARAMETER
  ══════════════════════════════════════════════════════════════════════════════

  v10 and everything before it were written for onemax. Almost nothing had to change, because the
  backbone never was: `runtime_bbalg_of_combinatorial_natural`, `BlackBoxAlgorithm`,
  `FunctionClass` and `Potential` are all generic over the search space, and `Potential.opt` is
  stated as `g i s ≤ 0 ↔ ∀ y, P.F i y ≤ P.F i (A.query s)` — which is `is_optimal (A.query s)
  (P.F i)` unfolded (Leanec4.Common), and mentions no particular optimum. So EVERY obligation in
  Stages 9–10 was already problem-independent as stated. The coupling was in this prompt file
  alone: the stubs named `onemax_class`, and the prose named `onemax_class_optimality`,
  `bitstringCompl ↑z` and `1 − onemax(…)/n` as the route to prove things.

  WHAT CHANGED — TWO REGIONS, NO LIBRARY CHANGES

   (1) A PROBLEM BINDING BLOCK in the Lean preamble: `problemClass` (a reducible `abbrev`, so
       `rfl`/`simp`/`show` see through it and no stage pays a proof tax) and `problemWitness` (one
       concrete instance, for the Stage-9d existential). All 63 stub and guard references now go
       through `problemClass`.

   (2) A "THE PROBLEM" BLOCK at the end of the @global_prompt API section, holding everything true
       of onemax specifically — the objective, the class, its range lemmas, the unique optimum
       `bitstringCompl ↑z`, and the point to use for the Stage-9d witness — presented as THE FACTS
       AVAILABLE about this run's objective. Stages 9a–9d point at it instead of hard-coding those
       facts inline.

  TO RETARGET THE PIPELINE AT A DIFFERENT PROBLEM, do not edit this file: pass `--problem <name>`
  and the harness splices in a PROBLEM CARD. Three regions here are sentinel-delimited —

      -- @problem_imports_begin  …  -- @problem_imports_end     (in the import block)
      -- @problem_binding_begin  …  -- @problem_binding_end     (in the Lean preamble)
      -- @problem_facts_begin    …  -- @problem_facts_end       (inside @global_prompt)

  — and a card (`problems/cards/<name>.lean`) supplies a replacement for each, under a matching
  `-- @<section>` header. `lean_pipeline.apply_problem_card` does the splice, at the point where
  test_interactively.py reads this file from disk, which is BEFORE the source is embedded in the
  checkpoint — so a resumed run reuses the problem it started with and `--problem` need not be
  repeated. Omitting `--problem` splices nothing and uses this file exactly as it stands.

  The sentinels delimit the DEFAULT problem's content (onemax) rather than a placeholder, so this
  file still elaborates standalone in VS Code, and `problems/cards/onemax.lean` is a byte-identical
  round-trip of these three regions — which is also the regression test for the card machinery.
  A card is itself a valid .lean file (its facts section is line comments), so it can be
  typechecked on its own. Note the rendered prompt has NEXT → t and PREV → t−1 applied to it by a
  blind string replace, so a card must avoid those substrings except where it means the index.

  WHAT IS NOT CARD-CONTROLLED, deliberately: the search space. `Bitstring n`, the sampler API and
  the Stage 0–8 / 10e / 10h / 10i recipes written against them are fixed for every problem, and the
  bitstring witnesses those stages use (all_zeros_bitstring, all_ones_bitstring, …) are search-space
  values, not problem values. Also not card-controlled: the iteration-1 baseline constants
  εPREV n = 1, pPREV n = 2⁻ⁿ, which the harness ledger injects. Those are the drift constants of
  random search WITH A UNIQUE OPTIMUM (algorithm0's drift and jump sets are both
  `{rand | sampler rand = bitstringCompl z.val}`, and 2⁻ⁿ is the chance of hitting that one point).
  On a class with many optima random search is faster than that, so pPREV understates it, which
  LOWERS the Stage-10c bar rather than raising it. Fix the ledger before reading a speedup
  certificate on such a class as a real result.

  WHY THERE IS NO GENERIC "PROBLEM SPEC" STRUCTURE. An earlier cut of this change added one — a
  `FitnessRange` bundling per-instance fmin/fmax with an attainment proof, plus a generic
  optimality lemma and a ready-made normalised-fitness potential. It was removed, for two reasons
  worth recording so it is not reintroduced:
   · It bought nothing the binding block did not already buy. Because `Potential.opt` is stated
     via `is_optimal`, no stage needs to NAME where the optimum is in order to STATE its
     obligation. The generic lemma's entire content was converting a ∀-quantified optimality into
     an EQUATION between fitness values — useful only for potentials that compare values, i.e. for
     gap-shaped ones. Stated in terms of optimality directly, the "general bridge" lemma is `rfl`.
   · So it silently privileged one family of potentials, which is the same mistake v9 removed from
     Stage 0 when it replaced a prescribed algorithm family with the family-neutral O1–O5. The
     potential is what sets εNEXT at Stage 10f; choosing it is Stage 9a's job and the prompt must
     not pre-commit it. It also added a second layer of structure projections to a file whose
     documented top failure mode is projection confusion (run 712: 293 of 322 errors).
  What a new problem must supply is therefore a `FunctionClass (Bitstring n)`, one instance
  witness, and whatever LEMMAS its own Stage-9 proofs need — listed in THE PROBLEM block, with the
  binding block's comment as the checklist. Those are per-problem facts either way; bundling them
  into a structure would have been bookkeeping, not substance.

  SCOPE. The SEARCH SPACE is still `Bitstring n`. Stages 0–8 and the draw-mass stages 10e/10h/10i
  are written against the bitstring sampler API (`rand_bits_of_rand2*`, `rand_of_bitstring`,
  `rand_inverse*`, `prob_rand_bits_*_of_unif3`) and are untouched by this change — they never
  mention a fitness function. A different search space would need new library work of a different
  kind: a sampler, a seed/inversion lemma (the crux of Stage 2 completeness1) and a
  draw-probability lemma under `rand_unif3`, none of which a prompt edit can supply.

  WHERE THE PROSE CHANGED: @global_prompt opening and PROBLEM CLASS block, @select_prompt's R1,
  and Stages 9a / 9b / 9c / 9d. Stage 10a/10g/10i's Jump-set discussion now says "a fixed optimal
  point of z" where it said `bitstringCompl ↑z`; uniqueness of the optimum is still available to
  those stages via THE PROBLEM, but Stages 9b–9d must not depend on it, so that a swapped-in
  problem with several optima still passes them. No stage list or completion_level numbering is
  affected, and the file elaborates with exactly the same 13 template-artifact errors as v10
  (missing AlgNEXTState instances, supplied at Stage 7; εPREV/pPREV, injected by the harness).

  ══════════════════════════════════════════════════════════════════════════════
  v10 CHANGE FROM v9 — RAISING THE NOVELTY BAR IN STAGE 0
  ══════════════════════════════════════════════════════════════════════════════

  v9's Stage-0 prompt told the model to "CHANGE THE LEAST THAT FIXES IT" and stated outright that
  "a marginal, well-understood change ... is worth far more than a novel design" — this was a
  deliberate anti-711/712 measure (see below) but it over-corrected: runs converged on the same
  design family generation after generation, tuning constants rather than exploring the state
  space. v10 flips the framing in three places in Stage 0's @task (RELATIONSHIP TO algorithmPREV,
  the design-lock form's "WHAT YOU KEEP UNCHANGED" field, and the LATER GENERATIONS paragraph):
  the fix now must change a STRUCTURAL element (a state component, the query shape, or the update
  rule) rather than only a constant, but the pass/fail bar is UNCHANGED — O1–O5 must still hold and
  Stage 10c's `(1 + δ) * (εPREV * pPREV) < εNEXT * pGoodNEXT` must still be provable. Novelty is
  free to fail; only a novel design that also clears every stage counts.

  The @task edit alone left a second, easy-to-miss conservatism: the shared @select_prompt used to
  pick among multiple sampled Stage-0 candidates ranked NOVELTY last and treated it as a tiebreaker
  only "among equally provable designs" — a condition that near-never holds exactly, so the selector
  kept discarding structurally novel candidates in favour of the safest, most PREV-like one even
  after the generator started proposing them.

  A second pass pushed both edits further, in response to feedback that the first pass was still too
  timid:
   · Stage 0's @task now asks the model to SKETCH TWO alternatives that each change a different
     structural element before settling on one (it may still pick the safer of the two — the
     requirement is comparing against something other than a retuned PREV, not using the riskier
     design), and the LATER GENERATIONS paragraph now defaults to changing MORE THAN ONE of
     {state layout, query shape, update rule} unless there is a specific, stated reason one suffices.
   · @select_prompt's NOVELTY criterion moved from 4th (a tiebreaker among exactly-tied candidates)
     to 2nd, right after DRIFT PLAUSIBILITY: the selector now prefers the structurally novel
     candidate over a closer-to-PREV one UNLESS the latter has a specific, named advantage on
     drift plausibility, the completeness1 witness, or Lean formalisability — not mere familiarity.
  In both places the pass/fail bar is still untouched: O1–O5 and Stage 10c's product comparison
  remain hard requirements: novelty is asked for, never allowed to substitute for it. No other stage
  changes.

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
  `runtime_bbalg_of_combinatorial_natural` carries no `0 < g s` guard — from EVERY reachable state,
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
  `ReachableWith ((problemClass n).F z) (algorithmNEXT n) s`, whereas Stages 2–6 prove their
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
    every REACHABLE state, including already-optimal ones. All four mass obligations are guarded by
    `ReachableWith`, so the design is free to let the Jump set depend on the state as long as its
    probability has a lower bound valid across reachable states; a Jump set whose probability does
    not depend on the state at all is simply the cheapest way to get one. Stage 10i spells out both
    routes.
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

You are formally verifying properties of algorithmNEXT on a class of maximisation problems over
bitstrings in Lean 4. The algorithm definitions are fixed for this iteration; your task is to prove
the property stated in each @task block. The baseline algorithm0, available API, and proof cookbook
follow.

THE PROBLEM CLASS IS A PARAMETER OF THIS PIPELINE. It is named `problemClass n` throughout, and
everything you may assume about it is stated in the PROBLEM CLASS and FITNESS RANGE blocks of the
API below, ending with a THE PROBLEM block that names the concrete problem for THIS run. For an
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
-- `z : (problemClass n).Instances`, so the exact shape of that type matters.  The declaration
-- below is the real one (Leanec4.Common), not a paraphrase:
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
--   Common), which is BY DEFINITION `∀ y, P.F z y ≤ P.F z (A.query s)` — the exact right-hand side
--   the `Potential.opt` field and the Stage-9c stub are written with, and the same condition
--   `runtime_bbalg_fun` uses to define the hitting time. So no stage ever has to name WHERE the
--   optimum is in order to STATE its obligation. Naming it is only ever a proof convenience, and
--   what is available for that this run is in THE PROBLEM.
-- ⚠ THE TRAP THAT COSTS WHOLE STAGES: `z : (problemClass n).Instances` is an element of a coerced
--   SET — a SUBTYPE. It is NOT itself a value of `indexType`. Write `z.val` (which PRINTS as `↑z`)
--   wherever the underlying index is expected. Every goal mentioning z will display `↑z`; that
--   coercion is correct, expected, and must NOT be "fixed" or eliminated. Do not try to discover
--   what `.Instances` unfolds to — nothing beyond THE PROBLEM block is needed to use it.
--   NOTE `↑z` only elaborates where the expected type is ALREADY known. In a position where it is
--   not — typically an argument whose length index is still a metavariable, e.g. the argument of
--   `bitstringCompl` — the coercion fails to resolve and the error surfaces as a whnf TIMEOUT
--   rather than a type error. Write `z.val` there and the timeout disappears.
-- ⚠ TO BUILD AN INSTANCE (Stage 9d must exhibit a concrete witness), use `problemWitness n`,
--   which THE PROBLEM block defines as one concrete element of `(problemClass n).Instances`,
--   chosen to keep the arithmetic small. Do NOT reach for `Classical.arbitrary` or `Nonempty`:
--   there is no `Nonempty` INSTANCE for this subtype (nonemptiness is the `.nonempty` FIELD), so
--   `Nonempty ↑(problemClass n).Instances` fails to synthesize. If you genuinely need it as a
--   `Nonempty`, it is `(problemClass n).nonempty.to_subtype`.

-- WORKED EXAMPLE of the Stage-9b/9c opt-iff pattern — the baseline's own potential, in
-- Leanec4.RandomSearch, which you may read as a template:
--   potential0_fun n z state := if (algorithm0 n).query state = <the optimum of z> then 0 else 1
--   potential0_fun_opt       -- the Stage-9c obligation, in ~8 lines
-- Read it for the SHAPE of the opt-iff only: it is a 0/1 INDICATOR, so it would fail Stage 9d.

-- ╔═════════════════════════════════════════════════════════════════════════════════════════════╗
-- ║ THE PROBLEM — the only problem-specific block in this prompt. Everything above and every     ║
-- ║ stage below is stated against `problemClass` / `problemWitness` and is unchanged when the    ║
-- ║ pipeline is pointed at a different optimisation problem. These are the facts you may use     ║
-- ║ about the objective; there are no others.                                                    ║
-- ╚═════════════════════════════════════════════════════════════════════════════════════════════╝
-- @problem_facts_begin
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
-- @problem_facts_end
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
-- Typical use inside a 10f/10g proof, where `hreach : ReachableWith ((problemClass n).F z) (algorithmNEXT n) s`:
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
  (p_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
  (q_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
  (r_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
  (jump_mass : ∀ t, ∀ s, ReachableWith (P.F i) bbalg s →
      pj ≤ (μ {ω | rand (t+1) ω ∈ Jump s}).toReal)
  : ∫ ω, ((runtime_bbalg_fun (P.F i) rand bbalg ω : ENNReal).toReal) ∂μ ≤ 4 / (ε*p)

-- FOUR FACTS ABOUT THAT SIGNATURE THAT DECIDE YOUR DESIGN (do not guess these):
--  F1. ONE ε and ONE p serve ALL non-optimal reachable states. `p_mass` demands `p ≤ μ(Good s)`
--      for EVERY reachable s with g s > 0, so p is the MINIMUM over those states, not a typical
--      value. Likewise ε is the WORST-CASE one-step drop. Designing for the average case fails
--      here.
--  F2. ALL EIGHT obligations — the four pointwise ones AND the four mass ones — are guarded by
--      `ReachableWith (P.F i) bbalg s`, so every Stage-2..6 invariant is available in all of
--      them (route it through `reachableState_of_reachableWith`). What `jump_mass` does NOT get
--      is the `0 < g s` guard that p_mass/q_mass/r_mass carry: it must hold at every reachable
--      state, optimal ones included. A state-DEPENDENT `Jump s` is therefore fine provided its
--      mass is bounded below across reachable states — which is what your Stage-2 clamp buys
--      you. A state-INDEPENDENT Jump set (e.g. "the draw that produces one fixed bitstring")
--      still makes this the cheapest of the four, and remains the recommended default.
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
-- allows it (for the Jump set above all, though F2 no longer forces one there).
-/

/- @select_prompt
Select the design proposal most likely to lead to a COMPLETE formally-verified Lean 4 proof
that algorithmNEXT is asymptotically faster than algorithmPREV on this run's problem class.

Weight proposals on the following criteria (in order of importance):
0. BLACK-BOX SEARCH, NOT INSTANCE DECODING (overriding — apply BEFORE weighing 1–4). The certificate
   counts oracle queries only; nothing inside `step` is measured. Rank LAST any candidate with the
   LEARN-THEN-BRUTE-FORCE shape described in the Stage-0 task, whichever of its three markers you
   find: a state component that stores (part of) the instance itself — the hidden target or its
   bits, a weight table, a clause or edge set — rather than statistics of the run; a step that
   obtains nextQuery by SOLVING for or ENUMERATING the optimum of that reconstruction rather than by
   sampling around or toward the run's good points; or a probe phase whose queries are chosen for
   the information in their fitness value rather than as plausible improvements. Such a design can
   look fast at Stage 10 while hiding an unbounded offline computation in the step, and it is not a
   search heuristic — a clean formalisation, a tidy completeness1 witness, or a large claimed ε·p
   does NOT rescue it, and neither does the instance being cheap to solve once known on this run's
   particular problem class. Do NOT penalise learning as such: every fitness-driven design learns
   about the instance (a bias vector drifting toward the optimum is, in the limit, a copy of an
   optimal point). Penalise the PAIR (instance stored as instance, query derived by solving it). A
   [LEARNED] component that WEIGHTS a full-support draw, with the next query a SAMPLE from it, is
   search, and is what criterion 1 rewards. Check the candidate's P6 field against its step
   expression rather than taking P6's word for it.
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
2. NOVELTY: prefer a design that differs structurally from the previous algorithm — a new state
   component, a different query shape, or a different update rule at PREV's weak state — over one
   that only retunes a constant. This is the SECOND-ranked criterion, not a tiebreaker: prefer the
   structurally novel candidate over the closer-to-PREV one UNLESS the closer-to-PREV candidate has
   a SPECIFIC, NAMED advantage on criterion 1 above or criteria 3–4 below — familiarity, or "it
   worked last generation," is not such an advantage. A candidate that is only a retuned constant on
   an otherwise-unchanged state layout should be ranked below any candidate that changed the state
   layout, query shape, or update rule, even if the retuned candidate looks marginally safer.
3. COMPLETENESS1 WITNESS: is there a clear one-step witness reducing nextQuery to ANY x?
   Per-bit biases clamped strictly below 1 always work; designs that only reach a restricted
   set in one step fail Stage 2 and should be ranked low.
4. LEAN FORMALISABILITY: are the state type, step function, and potential definition likely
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
      potentialNEXT_fun n z s ≤ 0 ↔ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (query s)
  whose right-hand side just says the query is fitness-maximal for instance z (it is literally
  `is_optimal (query s) ((problemClass n).F z)`). Note it quantifies over EVERY state of the type
  and every n : ℕ+ — the opt lemma gets no `2 < n` hypothesis and no reachability hypothesis.
  MECHANICAL CHECK, apply to both candidates before anything else: find the term that makes g
  vanish, and read the query component off `algorithmNEXT_query` in the declarations shown to you
  — do not assume a tuple depth. If g's zero set is determined by any component OTHER than the one
  the query returns (a best-so-far, a fitness, a learned bias), the iff is FALSE in both directions
  over arbitrary states and the candidate MUST lose, however clean it looks. The objective is
  MAXIMISED at the optimum, so a fitness term must be INVERTED before it can be a potential.
  Do NOT rank candidates by which is easiest to prove: R1 is a property of the ZERO SET, and a
  candidate with a sharper drift story is worth more than one whose opt-iff is a one-liner.
  Rank BELOW an otherwise-equal candidate one whose zero-set argument depends on the optimum being
  a single named point. Uniqueness of the optimum is a property of this run's problem, not of the
  pipeline, and a g that needs it does not survive a change of problem.
-/

-- @problem_imports_begin
-- @problem_imports_end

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
-- PROBLEM BINDING — the ONLY problem-specific Lean in this file.
-- =========================================================================
-- Every stage, stub, type-check guard and proof recipe below is stated against these two names,
-- never against a concrete objective. To point the pipeline at a different optimisation problem,
-- change the two right-hand sides here and the THE PROBLEM block in @global_prompt above;
-- nothing else in this file is problem-specific.
--
-- WHAT A NEW PROBLEM MUST SUPPLY:
--   · a `FunctionClass (Bitstring n)` — the objective, indexed by problem instance. That is ALL
--     the pipeline's obligations are stated against: `Potential.opt` is already spelled
--     problem-independently as `g z s ≤ 0 ↔ ∀ y, F z y ≤ F z (query s)` (Leanec4.Common), i.e. as
--     `is_optimal (query s) (F z)`, so no notion of "where the optimum is" enters any statement.
--   · one concrete element of its `.Instances`, for the Stage-9d existential — `problemWitness`.
--   · whatever LEMMAS its own Stage-9b/9c/9d proofs need — typically fitness bounds, an optimality
--     characterisation, and one search point of intermediate fitness. These are listed in THE
--     PROBLEM block so the model can see them; they are per-problem facts and there is deliberately
--     no generic structure bundling them. A uniform interface here would only pay off for
--     potentials that compare fitness VALUES, and choosing the potential is Stage 9a's job.
-- The search space stays `Bitstring n`: Stages 0–8 and the draw-mass Stages 10e/10h/10i are
-- written against the bitstring sampler API and do not change with the problem.
--
-- `problemClass` is an `abbrev`, hence reducible, so `rfl`/`simp`/`show` see straight through it to
-- the concrete definition and no stage pays a proof tax for the indirection.

-- @problem_binding_begin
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
-- @problem_binding_end

-- =========================================================================
-- v8 PREAMBLE ADDITION — the ReachableWith → ReachableState bridge (header GAP 2)
-- =========================================================================
-- The combinatorial drift obligations (Stages 10f–10i) quantify over
-- `ReachableWith ((problemClass n).F z) (algorithmNEXT n) s`, but every invariant proved in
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
-- DESIGN RATIONALE — generation 1 (successor of algorithm0 = random search)
-- 
-- ===== FILL-FIRST BLOCK =====
-- 
-- 0's step rule, in one sentence:
--   Draw a fresh uniform bitstring `rand_bits_of_rand2 n (1/2) rand` that ignores the state entirely,
--   and keep the better of (current query, stored best) as the new incumbent.
-- 
-- WHERE 0 LOSES ε·p:
--   Everywhere, and totally: the draw never reads the incumbent, so at EVERY reachable state — including
--   one whose incumbent is a single vertex flip away from a minimum cover — the probability that the next
--   query is at least as good as the incumbent is (#points at least that good)/2^n, i.e. Θ(2⁻ⁿ) at the
--   states just below the optimum. The information carried by best/fbest is collected and never used.
-- 
-- THE CHANGE that raises ε·p at exactly that state:
--   Make the next query a PERTURBATION OF THE INCUMBENT by a per-bit random mask whose per-bit flip
--   rates are chosen by the DIRECTION the observed fitness says is needed: the fitness value alone tells
--   whether the incumbent is a cover (fbest ≥ -n) or not (fbest < -n). If it is NOT a cover the mask
--   flips 0-bits (adding vertices) at the forward rate 1/(n+1) and 1-bits at the back rate 1/(2(n+1));
--   if it IS a cover the mask flips 1-bits (dropping vertices) at the forward rate and 0-bits at the back
--   rate. On a non-cover ≥ 2 single additions strictly improve (endpoints of an uncovered edge); on a
--   non-minimum cover ≥ 1 single deletion strictly improves (well-coveredness:
--   wc_exists_removable_of_not_minimum). So the exact single-flip mask that improves has probability
--   Θ(1/n) instead of 2⁻ⁿ, at every reachable non-optimal state.
-- 
-- WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--   KEPT: the components (nextQuery, isInitialised, best, fbest) and the positive-guard elitist selection
--   `if isInitialised then (if fx' ≥ fx then (x',fx') else (x,fx)) else (x',fx')`; the uniform init draw.
--   From the selection rule I inherit only its ELITISM (incumbent fitness never decreases ⇒ Worsen = ∅ at
--   Stage 10a) and the measurability idioms for that `if`. Nothing of O1–O4 is inherited: the draw is new,
--   so O1 (P3), O2 (P4), O3 (P2), O4 are all re-argued below against the new query map.
--   REDESIGNED: (i) the QUERY SHAPE — nextQuery = xorBitstring best' mask with a per-bit, per-direction
--   rate vector, not a state-free draw; (ii) a NEW STATE COMPONENT `grow : Bool` [LEARNED], the phase
--   flag decided from the observed fitness (`fbest' < -n`), which selects which direction gets the
--   forward rate; (iii) the UPDATE RULE now re-derives the phase flag from f every step and the rates
--   read the incumbent's bits. Init also stores the initial query as the initial best (so best = query at
--   init), which lets the potential ignore isInitialised.
--   ALTERNATIVE SKETCHED AND REJECTED: a learned per-bit bias VECTOR sampled directly (PBIL/cGA-like,
--   `rand_bits_of_rand2_vec n ps rand` with ps nudged toward the better of the last two queries, clamped
--   to [1/n, 1-1/n]). It clears O1–O4 but its potential must read the vector, the vector can saturate on
--   a wrong bit (probability ~1/n per bit of back-flip), so Worsen is non-empty with mass that is hard
--   to keep below p/2, and the drift is only Θ(1/n) anyway. A second alternative — the same XOR mask with
--   a phase-dependent SCALAR rate — is a retuned (1+1) EA and was discarded as a mere constant change.
--   The chosen design changes both the query shape and the state layout, and its Worsen set is empty.
-- 
-- EXPECTED EFFECT on ε·p (order of magnitude):
--   p: 2⁻ⁿ → Θ(1/n) at the worst reachable non-optimal state (forward flip of the one needed vertex,
--   all other bits kept). ε: with a potential normalised over the ≤ (n+1)(n²+1) fitness levels,
--   ε ≈ 1/n³, so ε·p ≈ 1/n⁴ versus 2⁻ⁿ·1 for algorithm0. (A coarser two-tier potential could raise ε to
--   ~1/n²; Stage 9a decides.)
-- 
-- ===== DESIGN-LOCK FORM =====
-- 
-- STATE tuple + meaning of each component:
--   abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ × Bool)
--   -- (nextQuery, isInitialised, best, fbest, grow)
--   nextQuery     : Bitstring n — the point to be queried next (= the query map's output).
--   isInitialised : Bool        — false only at init (positive guard everywhere).
--   best  [LEARNED] : Bitstring n — the best point of the run's OWN trajectory so far; the mask is
--                     applied to it (nextQuery = xorBitstring best mask) and the mask's per-bit rates
--                     read its bits, so D depends on it.
--   fbest [LEARNED] : ℝ          — the observed fitness of best; compared with f to update best, and
--                     thresholded at -n to set the phase.
--   grow  [LEARNED] : Bool       — the phase flag `decide (fbest < -n)`: true = incumbent is not a
--                     cover (add-vertex direction gets the forward rate), false = incumbent is a cover
--                     (drop-vertex direction gets the forward rate). D depends on it through the rates.
-- 
-- Helper (term-mode, no tactics) — the per-bit FLIP-rate vector of the mask:
--   def alg1_rates (n : PNat) (grow : Bool) (b : Bitstring n) : Fin n → ENNReal :=
--     fun i =>
--       if grow then
--         (if getBit b i then (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1))
--                        else (1:ENNReal) / (((n:ℕ):ENNReal) + 1))
--       else
--         (if getBit b i then (1:ENNReal) / (((n:ℕ):ENNReal) + 1)
--                        else (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)))
--   -- forward rate 1/(n+1) on the bits whose flip moves in the direction the fitness asks for,
--   -- back rate 1/(2(n+1)) on the others; every rate is in (0, 1/2) for every n.
-- 
-- query expression (a function of the state):
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
-- init expression:
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     let q := rand_bits_of_rand2 n (1/2) rand
--     (q, false, q, 0, true)
-- 
-- step expression for nextQuery (and the selection/update rule):
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx, _grow) := state
--     let (best, fbest) :=
--       if isInitialised then
--         (if fx' ≥ fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     let grow' := if fbest < -((n:ℕ):ℝ) then true else false
--     let mask := rand_bits_of_rand2_vec n (alg1_rates n grow' best) rand
--     (xorBitstring best mask, true, best, fbest, grow')
--   QUERY MAP: Q(rand, state, f) = xorBitstring best' (rand_bits_of_rand2_vec n (alg1_rates n grow' best') rand),
--   where best' = the elitist selection above and grow' = decide (fbest' < -n).
--   D(state, f): each bit i of best' is flipped independently with probability alg1_rates n grow' best' i
--   ∈ {1/(n+1), 1/(2(n+1))}; full support since every rate is in (0,1).
-- 
-- P1 non-injective query — a concrete witnessing pair of states:
--   s₁ := (all_zeros_bitstring n, true, all_zeros_bitstring n, (0:ℝ), false)
--   s₂ := (all_zeros_bitstring n, true, all_ones_bitstring n,  (0:ℝ), false)
--   algorithm1_query n s₁ = all_zeros_bitstring n = algorithm1_query n s₂, while s₁ ≠ s₂ via
--   `ne_of_apply_ne (fun s => s.2.2.1) (all_zeros_ne_all_ones-direction of all_ones_ne_all_zeros)`.
-- 
-- P2 not-random-search — why nextQuery ≠ rand_bits_of_rand2 n (1/2) rand:
--   Take state s := (all_ones_bitstring n, true, all_ones_bitstring n, -((n:ℕ):ℝ), false), f := -n,
--   rand := rand_of_bitstring n (all_ones_bitstring n). Then best' = all_ones, every rate < 1, so by
--   rand_inverse_vec the mask is all_ones and nextQuery = xorBitstring all_ones all_ones =
--   all_zeros_bitstring n (xor_bitstring_self), whereas rand_bits_of_rand2 n (1/2) rand = all_ones
--   (rand_inverse'); they differ by all_ones_ne_all_zeros. Structurally: the mask rates are 1/(n+1) and
--   1/(2(n+1)), never 1/2 for n > 2, and xor with best' is a state-dependent bijection, so D is not the
--   uniform law and is not a relabelling of it.
-- 
-- P3 completeness1 (O1):
--   nextQuery as a function of rand: xorBitstring best' (rand_bits_of_rand2_vec n (alg1_rates n grow' best') rand).
--   Seed for an arbitrary target x:  S := xorBitstring best' x,  rand := rand_of_bitstring n S.
--   Chain:
--     algorithm1_query n (algorithm1_step n (rand_of_bitstring n (xorBitstring best' x), state, f))
--       = xorBitstring best' (rand_bits_of_rand2_vec n (alg1_rates n grow' best')
--                                                     (rand_of_bitstring n (xorBitstring best' x)))
--       = xorBitstring best' (xorBitstring best' x)      -- rand_inverse_vec n _ hlt (xorBitstring best' x)
--       = x                                                -- xor_bitstring_xxy
--   where hlt : ∀ i, alg1_rates n grow' best' i < 1 holds for EVERY state (no reachability needed —
--   Stage 2 CASE A): each rate is either (1:ENNReal)/(n+1) < 1 (one_div_succ_lt_one n) or
--   (1:ENNReal)/(2(n+1)) ≤ (1:ENNReal)/(n+1) < 1 (ENNReal.div_le_div_left with n+1 ≤ 2(n+1)).
-- 
-- P4 non-absorbing — for EVERY state and fitness f, two rands giving distinct next queries:
--   r₀ := rand_of_bitstring n (all_zeros_bitstring n), r₁ := rand_of_bitstring n (all_ones_bitstring n).
--   By rand_inverse_vec (rates < 1) the masks are all_zeros and all_ones, so the queries are
--   xorBitstring best' (all_zeros_bitstring n) = best' (xor_bitstring_all_zeros) and
--   xorBitstring best' (all_ones_bitstring n), which differ at bit ⟨0, n.pos⟩:
--   getBit_xorBitstring + getBit_all_ones give ¬ getBit best' 0 ≠ getBit best' 0, so bitstring_uneq closes it.
-- 
-- P5 adaptive — which fitness comparison changes the next state:
--   `fx' ≥ fx` (elitist replacement of best/fbest by the just-queried point), and the threshold
--   `fbest' < -n` that sets grow', which in turn selects which bit-direction of best' receives the
--   forward flip rate in alg1_rates.
-- 
-- P6 search-not-decoding:
--   best  — holds the best point OF THE RUN'S OWN TRAJECTORY (a past query); it is not a reconstruction
--           of the graph. nextQuery is a random single/multi-bit perturbation SAMPLED around it.
--   fbest — the observed fitness of that past query (a run statistic), used only for comparison with f
--           and for the -n threshold.
--   grow  — a one-bit statistic of the observed fitness ("the incumbent's fitness is in the non-cover
--           range"); it encodes no edge of the instance and is never solved over.
--   No component stores edges, degrees or any reconstruction of z; no phase issues probe queries; the
--   step never enumerates or solves anything — nextQuery is xorBitstring best' (random mask), a sample.
-- 
-- DRIFT STORY (qualitative):
--   what the potential should MEASURE:
--     The lexicographic shortfall of the better of (current query, incumbent) from a minimum cover:
--     (n+1)·(its uncovered-edge count) + (its size − minimum cover size), i.e. F_opt − F(vbest), scaled
--     into (0,1] and lifted by one level so that it is ≥ ε whenever positive; forced to exactly 0 when
--     the current query is fitness-maximal (so Potential.opt holds even when only the incumbent is
--     optimal). It falls because the queries get BETTER (an accepted query strictly improves F), never
--     because the graph becomes known. It reads fitness values only, not the identity of the point, so
--     equal-fitness replacements (the `≥`) leave it unchanged.
--   which STATE COMPONENT the potential should read:
--     best [LEARNED] (together with nextQuery, whose fitness it also takes into account); it does not
--     read fbest (real component) or grow, so it is measurable from the ⊤ σ-algebra on bitstrings.
--   update statement:
--     best' := query if f ≥ fbest else best (unconditionally the query when isInitialised = false);
--     fbest' := the corresponding fitness; grow' := decide (fbest' < -n). So fbest never decreases
--     along the run, and grow' is exactly "best' is not a cover".
--   drift story:
--     At any reachable state with positive potential, let b = best' (the point the mask is applied to).
--     If b is not a cover, wc_exists_uncovered_edge_of_not_cover gives an edge {u,v} with both bits 0;
--     grow' = true, so the mask flips u alone with probability (1/(n+1))·∏_{i≠u}(1 − rate i) ≥
--     (1/(n+1))·(1 − 1/(n+1))^(n−1) = Θ(1/n), and wc_F_flip_gt_of_uncovered_edge says F strictly
--     improves — by at least 1, i.e. one potential level. If b is a cover but not minimum, the promise
--     (wc_exists_removable_of_not_minimum) gives a removable v with bit 1; grow' = false, so the mask
--     flips v alone with probability Θ(1/n) and wc_F_flip_removable gives F + 1. If b is already optimal
--     (only the query is not), the empty mask (probability (1 − 1/(n+1))^(n−k)(1 − 1/(2(n+1)))^k ≥ const)
--     makes the next query optimal, potential 0. Elitism means no draw can raise the potential
--     (Worsen = BigWorsen = ∅, F3 first bullet). Jump: from every reachable state the mask carrying b to
--     a fixed minimum cover x* has positive probability (all rates in (0,1)), so pj > 0. Net: improving
--     probability Θ(1/n) per step versus 2⁻ⁿ for algorithm0, with a potential that drops one level per
--     improvement.
--   what could make it FAIL (weakest state):
--     (1) The shrink phase at a non-minimum cover with EXACTLY ONE removable vertex: the improving mask is
--     a single specific flip among the k chosen vertices, p ≈ (1/(n+1))(1−1/(n+1))^(k−1)(1−1/(2(n+1)))^(n−k)
--     ≈ 1/(e·n); Stage 10a must lower-bound this product (Bernoulli, one_add_mul_le_pow) and it is the
--     global minimum of p. (2) ε is 1/(#fitness levels) ≈ 1/n³ if the potential is linear in F; the
--     product ε·p ≈ 1/n⁴ is therefore dominated by the potential's granularity, not by the operator — a
--     successor should attack ε (coarser potential, or an operator that removes several redundant
--     vertices at once) rather than p. (3) The back rate 1/(2(n+1)) must stay positive for O1 and the
--     jump clause, so wrong-direction flips cost a constant factor in p at every state; the asymmetry
--     buys only a constant over a symmetric 1/(n+1) mask. (4) The phase flag is decided from fbest', so
--     it is never stale, but the design has no memory of WHICH vertices were recently tried: on a cover
--     with one removable vertex it re-tries the same n−1 useless deletions with the same probability
--     every step.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × Bool)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  let q := rand_bits_of_rand2 n (1/2) rand
  (q, false, q, 0, true)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, _grow) := state
  -- elitist selection (positive guard), written as two SCALAR ifs so that the components stay
  -- plain `ite`s for the measurability / property stages
  let best : Bitstring n :=
    if isInitialised then (if fx' ≥ fx then x' else x) else x'
  let fbest : ℝ :=
    if isInitialised then (if fx' ≥ fx then fx' else fx) else fx'
  let grow' : Bool := if fbest < -((n:ℕ):ℝ) then true else false
  -- per-bit FLIP-rate vector of the mask (= alg1_rates n grow' best, inlined): forward rate 1/(n+1)
  -- on the bits whose flip moves in the direction the fitness asks for, back rate 1/(2(n+1)) otherwise
  let rates : Fin n → ENNReal := fun i =>
    if grow' then
      (if getBit best i then (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1))
                        else (1:ENNReal) / (((n:ℕ):ENNReal) + 1))
    else
      (if getBit best i then (1:ENNReal) / (((n:ℕ):ENNReal) + 1)
                        else (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)))
  let mask := rand_bits_of_rand2_vec n rates rand
  (xorBitstring best mask, true, best, fbest, grow')

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  -- xorBitstring on the (finite, ⊤-σ-algebra) product of two bitstrings is measurable
  have hxor : Measurable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2) := by
    first
      | exact measurable_of_countable _
      | exact Measurable.of_discrete
      | exact measurable_from_top
  unfold algorithm1_step
  dsimp only
  -- split the 5-tuple by hand (the first component is an xor-composed leaf measurable_tuple
  -- does not know)
  refine Measurable.prod_mk ?_ (Measurable.prod_mk measurable_const
    (Measurable.prod_mk ?_ (Measurable.prod_mk ?_ ?_)))
  · -- nextQuery = xorBitstring incumbent mask
    refine hxor.comp (Measurable.prod_mk ?_ ?_)
    · measurable_tuple
    · refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_
      · -- the Fin n → ENNReal rate lambda: index-split, peel ifs, close the getBit leaves
        try measurable_tuple
        try any_goals (refine (measurable_getBit _).comp ?_)
        try any_goals measurable_tuple
        all_goals (try measurable_proj)
      · measurable_proj
  · measurable_tuple
  · measurable_tuple
  · measurable_tuple

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, best, fbest, g⟩ := state
  -- Feeding back the stored fitness makes the elitist selection keep the current query q as the
  -- incumbent (fbest ≥ fbest), so NQ = xorBitstring q (mask); the seed is the mask carrying q to x.
  refine ⟨rand_of_bitstring n (xorBitstring q x), fbest, ?_⟩
  -- CASE A: every rate of the mask is a constant < 1, no reachability needed
  have h1 : (1:ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | (rw [one_div]; exact ENNReal.inv_lt_one.mpr (lt_add_of_pos_left _ (by exact_mod_cast n.pos)))
  have h2 : (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) < 1 := by
    refine lt_of_le_of_lt (ENNReal.div_le_div_left ?_ _) h1
    first
      | exact le_mul_of_one_le_left (zero_le _) one_le_two
      | exact le_mul_of_one_le_left' one_le_two
      | (rw [two_mul]; exact le_add_self)
  unfold algorithm1_query algorithm1_step
  simp only []
  rw [rand_inverse_vec]
  · simp [xor_bitstring_xxy]
  · intro i
    try simp only []
    split_ifs <;> first | exact h1 | exact h2 | simp_all

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, isInit, best, fbest, g⟩ := state
  -- CASE A rate bounds (constants, same as Stage 2)
  have h1 : (1:ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | (rw [one_div]; exact ENNReal.inv_lt_one.mpr (lt_add_of_pos_left _ (by exact_mod_cast n.pos)))
  have h2 : (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) < 1 := by
    refine lt_of_le_of_lt (ENNReal.div_le_div_left ?_ _) h1
    first
      | exact le_mul_of_one_le_left (zero_le _) one_le_two
      | exact le_mul_of_one_le_left' one_le_two
      | (rw [two_mul]; exact le_add_self)
  -- xor with a fixed incumbent is injective in the mask
  have hinj : ∀ (b m1 m2 : Bitstring n), xorBitstring b m1 = xorBitstring b m2 → m1 = m2 := by
    intro b m1 m2 h
    have := congrArg (fun y => xorBitstring b y) h
    simpa [xor_bitstring_xxy] using this
  -- two seeds: the masks all_zeros and all_ones
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  simp only []
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact fun h => (all_ones_ne_all_zeros n).symm (hinj _ _ _ h)
    | (intro i
       try simp only []
       split_ifs <;> first | exact h1 | exact h2 | simp_all)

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
  -- CASE A rate bounds (constants, same as Stage 2)
  have h1 : (1:ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | (rw [one_div]; exact ENNReal.inv_lt_one.mpr (lt_add_of_pos_left _ (by exact_mod_cast n.pos)))
  have h2 : (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) < 1 := by
    refine lt_of_le_of_lt (ENNReal.div_le_div_left ?_ _) h1
    first
      | exact le_mul_of_one_le_left (zero_le _) one_le_two
      | exact le_mul_of_one_le_left' one_le_two
      | (rw [two_mul]; exact le_add_self)
  -- xor-ing with the all-ones mask flips bit 0, so it never returns its input
  have hne : ∀ b : Bitstring n, b ≠ xorBitstring b (all_ones_bitstring n) := by
    intro b hb
    have hb0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) hb
    simp [getBit_xorBitstring, getBit_all_ones] at hb0
    try (cases hc : getBit b ⟨0, n.pos⟩ <;> simp_all)
  -- witness: the INIT state seeded so that its query is all_ones (reachable by `base`), the step
  -- seed inverting to the all_ones mask, and f = 0. The step then queries all_ones ⊕ all_ones,
  -- while the uniform draw from the same seed is all_ones.
  refine ⟨rand_of_bitstring n (all_ones_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse']
  unfold algorithm1_query algorithm1_step algorithm1_init
  simp only []
  rw [rand_inverse', rand_inverse_vec]
  all_goals first
    | exact (hne _).symm
    | (simp only [Bool.false_eq_true, if_false]; exact (hne _).symm)
    | (simp; exact (hne _).symm)
    | (simp [xor_bitstring_self]; exact (all_ones_ne_all_zeros n).symm)
    | (intro i
       try simp only []
       split_ifs <;> first | exact h1 | exact h2 | simp_all)

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  -- CASE A rate bounds (constants, same as Stage 2)
  have h1 : (1:ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | (rw [one_div]; exact ENNReal.inv_lt_one.mpr (lt_add_of_pos_left _ (by exact_mod_cast n.pos)))
  have h2 : (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) < 1 := by
    refine lt_of_le_of_lt (ENNReal.div_le_div_left ?_ _) h1
    first
      | exact le_mul_of_one_le_left (zero_le _) one_le_two
      | exact le_mul_of_one_le_left' one_le_two
      | (rw [two_mul]; exact le_add_self)
  -- the mask sampler, fed the inverse seed of x, returns x whatever the (state-dependent) rates
  have hR : ∀ (b : Bitstring n) (fb : ℝ) (x : Bitstring n),
      rand_bits_of_rand2_vec n
        (fun i => if (if fb < -((n:ℕ):ℝ) then true else false) = true then
            (if getBit b i = true then (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1))
                                  else (1:ENNReal) / (((n:ℕ):ENNReal) + 1))
          else
            (if getBit b i = true then (1:ENNReal) / (((n:ℕ):ENNReal) + 1)
                                  else (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1))))
        (rand_of_bitstring n x) = x := by
    intro b fb x
    apply rand_inverse_vec
    intro i
    split_ifs <;> first | exact h1 | exact h2 | simp_all
  -- Witness: init state with query all_zeros (reachable by `base`); both seeds invert to the
  -- all_ones mask.  Step 1 stores fbest = f1 (resp. f2) and queries q' = all_zeros ⊕ all_ones.
  -- Step 2 with f = 0 ACCEPTS q' as incumbent when f1 = 0 (0 ≥ 0) but REJECTS it when f2 = 1
  -- (0 ≥ 1 fails), so the two second queries are q' ⊕ all_ones ≠ all_zeros ⊕ all_ones at bit 0.
  refine ⟨algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)), ReachableState.base _,
    rand_of_bitstring n (all_ones_bitstring n), rand_of_bitstring n (all_ones_bitstring n),
    0, 1, 0, ?_⟩
  intro h
  have hb := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  unfold algorithm1_query algorithm1_step algorithm1_init at hb
  try simp only [] at hb
  simp only [hR] at hb
  norm_num [rand_inverse', getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at hb

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0, false),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0, false), rfl, ?_⟩
  first
    | exact ne_of_apply_ne (fun s => s.2.1) (by simp)
    | (intro h; have := congrArg (fun s => s.2.1) h; simp at this)
    | simp

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  dsimp only
  first
    | exact Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2))
        (Measurable.prod_mk measurable_const
          (Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2))
            (Measurable.prod_mk measurable_const measurable_const)))
    | (measurable_tuple
       all_goals exact measurable_rand_bits_of_rand2 n (1/2))
    | measurability

-- ==================== Stage 10 ====================
lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  first
    | exact measurable_fst
    | measurable_proj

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
-- POTENTIAL PROPOSALS (Stage 8) — prose and formulas only.
-- 
-- NOTATION (all in the ANALYSIS, where z : (problemClass n).Instances is fixed; F := (problemClass n).F z):
--   s = (q, isInit, b, fb, gr) : Alg1State n, with query(s) = q and b = best [LEARNED].
--   opt(x) := ∀ y, F y ≤ F x                                   (the is_optimal condition, Stage-9c RHS)
--   mstar   := sInf {k : ℕ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = k}      (minimum cover size;
--              nonempty via wc_allOnes_isCover, so Nat.sInf_mem / Nat.sInf_le give: ∃ cover of size mstar,
--              and mstar ≤ onemax y for every cover y. By wc_optimality, opt(x) ↔ isCover x ∧ onemax x = mstar.)
--   REACHABILITY INVARIANT used by every drift argument below (proved once at Stage 10 by induction on
--   ReachableWith): isInit = true → fb = F b, and isInit = false → b = q. Hence at every reachable state the
--   step's incumbent best' = (if F b ≤ F q then q else b) is the better of (q, b) by TRUE fitness, and
--   grow' = decide (F best' < -n) is exactly "best' is not a cover" (wc_isCover_iff_F_ge).
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────────
-- CANDIDATE #1 — normalised fitness gap of the better of (query, incumbent), with an indicator floor
--   g z s = if opt(q) then 0
--           else (1 + (F xopt − max (F q) (F b))) / (L1 + 1),
--         where xopt is any fixed fitness-maximal point (Classical.choose of Finite.exists_max (F)),
--         and L1 := (n + 1) * n * n + n   (the full range of F, from wc_F_ub / wc_F_lb).
--   state components read: q = nextQuery (not learned), b = best [LEARNED].   (fb, grow NOT read.)
--   R1 OPT-IFF (zero-set claim): g z s ≤ 0 exactly when q is fitness-maximal, because
--      (→) if g ≤ 0 the `else` branch is impossible: its value is ≥ 1/(L1+1) > 0 (F xopt − max ≥ 0 as xopt is
--          maximal), so the `if` took the `then` branch, i.e. opt(q) holds;
--      (←) opt(q) selects the `then` branch, value 0.  Holds for every s of the TYPE and every n (no 2 < n).
--   R2 BOUNDS: 0 ≤ g since F xopt ≥ max (F q) (F b). g ≤ 1 since F xopt − max ≤ F xopt − F q ≤ 0 − F q ≤ L1
--      by wc_F_ub (F xopt ≤ 0) and wc_F_lb (F q ≥ −L1), so the numerator is ≤ L1 + 1.
--   R3 MEASURABILITY STYLE: g depends on s only through (q, b) : Bitstring n × Bitstring n, a finite type
--      carrying ⊤; g = G ∘ (fun s => (s.1, s.2.2.1)) with G arbitrary (measurable_of_countable /
--      measurable_from_top) composed with two projections (measurable_fst, measurable_proj). Leaves: the two
--      projections only. The classical `if` on the Prop opt(q) is inside G and costs nothing.
--   R4 DRIFT: at a reachable non-optimal state g reads F best' (the max), and best' is exactly what the mask
--      is applied to. Good draws = the single-flip mask on an improving vertex of best' (endpoint of an
--      uncovered edge if best' is not a cover — wc_F_flip_gt_of_uncovered_edge; a removable vertex if it is a
--      non-minimum cover — wc_exists_removable_of_not_minimum + wc_F_flip_removable), or the empty mask when
--      best' is already optimal. F is integer-valued, so any strict improvement is ≥ 1 and g drops by
--      ≥ 1/(L1+1) ≈ 1/n³, with probability ≈ (1/(n+1))(1−1/(n+1))^(n−1) ≈ 1/(e n). Elitism makes g
--      non-increasing (Worsen = ∅). Order: drop 1/n³ w.p. 1/n, versus 2⁻ⁿ for algorithm0.
--      Weakness: the (n+1)-weighting of uncovered edges spreads the ≤ n²+n+1 genuinely distinct
--      "progress levels" over (n+1)n²+n fitness units, so ε is a factor ≈ n smaller than necessary; and
--      "strict improvement ⇒ ≥ 1" needs an integrality argument through wc_F_eq at Stage 10f.
--   R5 FINE-GRAINED: on problemWitness n (edgeless, F = −onemax, xopt = all_zeros), the state
--      s = (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, −1, false)
--      has F q = F b = −1 (wc_witness_F_flip_zero), q not optimal (wc_witness_optimality), so
--      g = 2/((n+1)n²+n+1), strictly inside (0,1) for every n ≥ 1.
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────────
-- CRITIQUE OF #1. R1–R3 and R5 are clean, and R4 holds, but the drift constant is needlessly small: the
-- gap F xopt − F counts (n+1) units per uncovered edge although a Good step removes exactly one level of
-- progress (one uncovered edge, or one redundant vertex). Since Stage 10a must take the WORST one-step drop as
-- ε, the (n+1)-weighting costs a factor n in ε·p for nothing, and the integrality step ("F improves strictly
-- ⇒ by ≥ 1") is an extra real-arithmetic obligation. Repair: count progress LEVELS as a natural number,
-- lexicographically as F does, but with the two tiers packed tightly.
-- 
-- CANDIDATE #2 — packed lexicographic level of the better of (query, incumbent), with an indicator floor
--   lev(x) : ℕ := if isCover n z.val x then onemax x − mstar else (n + 1) + uncovered n z.val x
--       (covers occupy levels 0 … n − mstar ≤ n; non-covers occupy levels n+2 … n+1+n², using
--        wc_uncovered_pos_of_not_cover and wc_uncovered_le. lev is antitone in F: for two covers F = −onemax
--        (wc_F_of_cover); for two non-covers F x ≤ F y ⇒ uncovered y ≤ uncovered x (wc_uncovered_le_of_F_le);
--        a cover always beats a non-cover (wc_cover_gt_not_cover) and sits at a lower level (≤ n < n+2).
--        lev x = 0 ↔ isCover x ∧ onemax x = mstar ↔ opt(x).)
--   L2 := n * n + n + 1                                        (max lev)
--   g z s = if opt(q) then 0
--           else ((1 + min (lev q) (lev b) : ℕ) : ℝ) / (L2 + 1)
--   state components read: q = nextQuery (not learned), b = best [LEARNED].   (fb, grow NOT read.)
--   R1 OPT-IFF (zero-set claim): g z s ≤ 0 exactly when q is fitness-maximal, because
--      (→) the `else` value is ≥ 1/(L2+1) > 0 (a natural number + 1 over a positive constant), so g ≤ 0
--          forces the `then` branch, i.e. opt(q);
--      (←) opt(q) gives the `then` branch, value 0.  Every s of the TYPE, every n : ℕ+ (no 2 < n used).
--   R2 BOUNDS: 0 ≤ g (ℕ cast over a positive real). g ≤ 1 because lev x ≤ L2 for every x: covers have
--      onemax x − mstar ≤ n (onemax_ub, truncated subtraction), non-covers have
--      (n+1) + uncovered ≤ (n+1) + n·n (wc_uncovered_le), so 1 + min … ≤ L2 + 1.
--   R3 MEASURABILITY STYLE: identical to #1 — g = G ∘ (fun s => (s.1, s.2.2.1)) for a function G out of
--      the finite ⊤-type Bitstring n × Bitstring n; leaves are the two projections (measurable_fst /
--      measurable_proj) and measurable_of_countable (or measurable_from_top) for G. No ℝ component is read.
--   R4 DRIFT: at a reachable state with g > 0, min (lev q) (lev b) = lev best' (antitonicity + the
--      invariant), and best' is the point the mask perturbs. Good draws (single-flip mask on an improving
--      vertex v of best', or the empty mask when best' is optimal):
--        · best' not a cover: grow' = true, v = an endpoint (bit 0) of an uncovered edge, forward rate
--          1/(n+1); wc_uncovered_flip_lt gives uncovered (flipBit best' v) < uncovered best', so lev drops by
--          ≥ 1 whether the result is still a non-cover or has become a cover (then it drops from ≥ n+2 to ≤ n);
--        · best' a non-minimum cover: grow' = false, v removable (bit 1), forward rate 1/(n+1);
--          wc_exists_removable_of_not_minimum + onemax_flipBit_of_true give a cover with onemax − 1, lev − 1;
--        · best' optimal but q not: g = 1/(L2+1) = ε, and the empty mask (probability
--          ∏(1 − rate_i) ≥ (1 − 1/(n+1))^n ≥ 1/(n+1)) makes the next query optimal, g → 0.
--      So every Good draw lowers g by ε = 1/(L2+1) = 1/(n²+n+2), with probability ≥
--      (1/(n+1))·(1−1/(n+1))^(n−1) ≥ 2/(n+1)² (Bernoulli, one_add_mul_le_pow) in the first two cases.
--      Elitism: the next state's incumbent has F ≥ F best', lev is antitone, and min (lev q') (lev best')
--      ≤ lev best', so g never increases from a reachable state — Worsen = BigWorsen = ∅. Jump: the mask
--      carrying best' to a fixed minimum cover has probability ≥ (1/(2(n+1)))^n > 0 at every reachable
--      state. Order: drop ≈ 1/n² w.p. ≈ 1/n per step (ε·p ≈ 1/n⁴), a factor n better than #1, versus 2⁻ⁿ.
--      Weakness (honest): the worst state is still a non-minimum cover with a single removable vertex
--      (p ≈ 1/(e n)), and ε is limited by the n² possible uncovered counts; neither can be improved by the
--      potential alone.
--   R5 FINE-GRAINED: on problemWitness n (edgeless; every x is a cover, mstar = 0, lev x = onemax x) the
--      state s = (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩,
--      −1, false) has lev q = lev b = 1 (onemax_flipBit_of_false), q not optimal (wc_witness_optimality,
--      as q ≠ all_zeros), so g = 2/(n²+n+2) ∈ (0,1) for every n ≥ 1 (denominator ≥ 4).
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────────
-- CRITIQUE OF #1 AND #2. Both read the incumbent b AND the query q and take the better of the two, which
-- costs a `min` and the antitonicity lemma in every Stage-10 case. One might hope to read the [LEARNED]
-- incumbent alone, since that is the component the drift story names. Candidate #3 tests that.
-- 
-- CANDIDATE #3 — incumbent-only level with an indicator floor (structurally different: drops q from the level)
--   g z s = if opt(q) then 0 else ((1 + lev b : ℕ) : ℝ) / (L2 + 1)      (lev, L2 as in #2)
--   state components read: q (only through the opt indicator), b = best [LEARNED].
--   R1 OPT-IFF: as in #2 — (→) the else-branch is ≥ 1/(L2+1) > 0 so g ≤ 0 forces opt(q); (←) opt(q) gives 0.
--      All states of the type, all n.
--   R2 BOUNDS: 0 ≤ g; lev b ≤ L2 as in #2, so g ≤ 1.
--   R3 MEASURABILITY STYLE: as in #2 (function of (q, b) through two projections).
--   R4 DRIFT — FAILS the pointwise `improves` obligation. From a reachable state s with g s > 0, the next
--      state's incumbent best' = better of (q, b) is FIXED BY s, independent of the draw u; the draw only
--      shapes the NEXT query q', which #3 does not read (except through the indicator). So for a state where
--      q is not better than b, g s' = (1 + lev b)/(L2+1) = g s for every draw except those making q' optimal,
--      and `improves` (∀ u ∈ Good s, g s' ≤ g s − ε) would need Good s ⊆ {q' optimal}, whose probability is
--      exponentially small far from the optimum — p_mass then cannot hold with a polynomial p. The learned
--      component does move #3 down, but one step too late for the pointwise framework (the same one-step lag
--      that motivates the two-step statement of Stage 5). A potential MUST read the query it is about to
--      evaluate, which is what the `min` in #2 does.
--   R5 FINE-GRAINED: same witness state as #2, g = 2/(n²+n+2) ∈ (0,1) — but R4 already disqualifies it.
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────────
-- RANKED SHORTLIST (pass R1–R5):
--   1. CANDIDATE #2 (packed lexicographic level, min over query/incumbent, indicator floor):
--        g z s = if (∀ y, F y ≤ F q) then 0 else ((1 + min (lev q) (lev b) : ℕ) : ℝ) / (n*n + n + 2),
--        lev x = if isCover n z.val x then onemax x − mstar else (n + 1) + uncovered n z.val x,
--        mstar = sInf {k | ∃ y, isCover n z.val y ∧ onemax y = k}.
--      Justification: same clean opt-iff, bounds and measurability as #1, Worsen = ∅ by elitism, and ε =
--      1/(n²+n+2) — a factor n larger than #1's — with all one-step drops certified by ℕ-valued lemmas
--      (wc_uncovered_flip_lt, onemax_flipBit_of_true) instead of real integrality arguments.
--   2. CANDIDATE #1 (normalised fitness gap of the better of query/incumbent, indicator floor):
--        g z s = if (∀ y, F y ≤ F q) then 0 else (1 + (F xopt − max (F q) (F b))) / ((n+1)*n*n + n + 1).
--      Justification: passes R1–R5 and needs no isCover case split, but ε ≈ 1/n³ (a factor n worse) and
--      the improvement step needs "strict ⇒ ≥ 1" integrality of F.
--   CANDIDATE #3 is REJECTED (fails R4: does not read the query whose fitness the next step realises).
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================
-- Expose instances so `Potential (problemClass n) (algorithm1 n)` and
-- `Measurable (potential1_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithm1_instMState (n : PNat) :
    MeasurableSpace (algorithm1 n).State := (algorithm1 n).instMState
private noncomputable instance algorithm1_instTState (n : PNat) :
    TopologicalSpace (algorithm1 n).State := (algorithm1 n).instTState
private noncomputable instance algorithm1_instBState (n : PNat) :
    BorelSpace (algorithm1 n).State := (algorithm1 n).instBState
private noncomputable instance algorithm1_instSCTState (n : PNat) :
    SecondCountableTopology (algorithm1 n).State := (algorithm1 n).instSCTState
noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  -- minimum vertex-cover size of the hidden graph (as a real infimum over the covers)
  let mstar : ℝ := sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r}
  -- packed lexicographic progress level: covers occupy 0 … n, non-covers n+2 … n²+n+1
  let lev : Bitstring n → ℝ := fun x =>
    @ite ℝ (isCover n z.val x) (Classical.propDecidable _)
      (onemax x - mstar) (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ))
  @ite ℝ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z state.1)
    (Classical.propDecidable _)
    0
    ((1 + min (lev state.1) (lev state.2.2.1)) /
      (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2))
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  -- the cover sizes are bounded below by 0, so mstar ≤ onemax x for every cover x
  have hS_bdd : BddBelow {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hm_le : ∀ x : Bitstring n, isCover n z.val x →
      sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} ≤ onemax x :=
    fun x hx => csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hlev0 : ∀ x : Bitstring n, 0 ≤
      (@ite ℝ (isCover n z.val x) (Classical.propDecidable _)
        (onemax x - sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r})
        (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ))) := by
    intro x
    split_ifs with hc
    · exact sub_nonneg.mpr (hm_le x hc)
    · positivity
  unfold potential1_fun
  dsimp only
  by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos hopt]
    try norm_num
  · rw [if_neg hopt, ge_iff_le]
    apply div_nonneg _ (by positivity)
    exact add_nonneg zero_le_one (le_min (hlev0 _) (hlev0 _))

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hn : (0:ℝ) < ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by positivity
  -- mstar ≥ 0 (every cover size is ≥ 0 and the set is nonempty: all_ones is a cover)
  have hcov_ones : isCover n z.val (all_ones_bitstring n) := by
    first
      | exact wc_allOnes_isCover
      | exact wc_allOnes_isCover n z
      | exact wc_allOnes_isCover (n := n) (z := z)
      | exact wc_allOnes_isCover (z := z)
  have hS_ne : ({r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r}).Nonempty :=
    ⟨onemax (all_ones_bitstring n), all_ones_bitstring n, hcov_ones, rfl⟩
  have hm_nonneg : 0 ≤ sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} := by
    apply le_csInf hS_ne
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  -- every level is at most n² + n + 1
  have hlev1 : ∀ x : Bitstring n, 1 +
      (@ite ℝ (isCover n z.val x) (Classical.propDecidable _)
        (onemax x - sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r})
        (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ)))
      ≤ ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by
    intro x
    have hom : onemax x ≤ ((n:ℕ):ℝ) := by
      first
        | exact onemax_ub x
        | exact onemax_ub
        | exact_mod_cast onemax_ub x
        | simpa using (onemax_ub x)
        | simpa using (onemax_ub (x := x))
    have hun : uncovered n z.val x ≤ (n:ℕ) * (n:ℕ) := by
      first
        | exact wc_uncovered_le x
        | exact wc_uncovered_le n z x
        | exact wc_uncovered_le (n := n) (z := z) x
        | exact_mod_cast wc_uncovered_le x
        | simpa using (wc_uncovered_le x)
        | simpa using (wc_uncovered_le n z x)
        | simpa using (wc_uncovered_le (n := n) (z := z) x)
    have hu : ((uncovered n z.val x : ℕ) : ℝ) ≤ ((n:ℕ):ℝ) * ((n:ℕ):ℝ) := by exact_mod_cast hun
    have hnn : (0:ℝ) ≤ ((n:ℕ):ℝ) * ((n:ℕ):ℝ) := mul_self_nonneg _
    split_ifs with hc
    · linarith
    · linarith
  unfold potential1_fun
  dsimp only
  by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos hopt]
    norm_num
  · rw [if_neg hopt, div_le_one hn]
    exact le_trans (add_le_add_left (min_le_left _ _) 1) (hlev1 _)

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  have hn : (0:ℝ) < ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by positivity
  -- the level is non-negative (same facts as Stage 9b)
  have hS_bdd : BddBelow {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hm_le : ∀ x : Bitstring n, isCover n z.val x →
      sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} ≤ onemax x :=
    fun x hx => csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hlev0 : ∀ x : Bitstring n, 0 ≤
      (@ite ℝ (isCover n z.val x) (Classical.propDecidable _)
        (onemax x - sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r})
        (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ))) := by
    intro x
    split_ifs with hc
    · exact sub_nonneg.mpr (hm_le x hc)
    · positivity
  unfold potential1_fun
  dsimp only
  by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · -- optimal query: the indicator is 0
    rw [if_pos hopt]
    exact ⟨fun _ => hopt, fun _ => le_refl 0⟩
  · -- non-optimal query: the else-branch is strictly positive, so g ≤ 0 is impossible
    rw [if_neg hopt]
    constructor
    · intro hle
      have hpos : (0:ℝ) < _ :=
        div_pos (add_pos_of_pos_of_nonneg zero_lt_one (le_min (hlev0 s.1) (hlev0 s.2.2.1))) hn
      exact absurd hle (not_le.mpr hpos)
    · intro h
      exact absurd h hopt

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  -- the one-vertex point on the edgeless witness instance
  obtain ⟨x1, hx1⟩ : ∃ x1 : Bitstring n, x1 = flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩ := ⟨_, rfl⟩
  refine ⟨problemWitness n, (x1, true, x1, (-1 : ℝ), false), ?_⟩
  have hD : (0:ℝ) < ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by positivity
  have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hnR : (1:ℝ) ≤ ((n:ℕ):ℝ) := by exact_mod_cast hn1
  -- x1 ≠ all_zeros, hence x1 is not optimal on the witness
  have hx1ne : x1 ≠ all_zeros_bitstring n := by
    intro h
    have hb := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
    rw [hx1] at hb
    first
      | simp [getBit_flipBit_same, getBit_all_zeros] at hb
      | simp_all [getBit_flipBit_same, getBit_all_zeros]
  have hnopt : ¬ (∀ y : Bitstring n,
      (problemClass n).F (problemWitness n) y ≤ (problemClass n).F (problemWitness n) x1) := by
    intro h
    first
      | exact hx1ne ((wc_witness_optimality _).mp h)
      | exact hx1ne ((wc_witness_optimality _ _).mp h)
      | exact hx1ne ((wc_witness_optimality (n := n) x1).mp h)
      | exact hx1ne (wc_witness_optimality.mp h)
  -- onemax x1 = 1
  have hom1 : onemax x1 = 1 := by
    rw [hx1]
    first
      | (rw [onemax_flipBit_of_false _ _ (getBit_all_zeros n _), onemax_all_zeros]; norm_num)
      | (simp [onemax_flipBit_of_false, getBit_all_zeros, onemax_all_zeros])
      | (rw [onemax_flipBit_of_false _ _ (getBit_all_zeros n _)]; simp [onemax_all_zeros])
  -- every point is a cover of the witness
  have hcov : ∀ x : Bitstring n, isCover n (problemWitness n).val x := by
    intro x
    first
      | exact wc_witness_isCover x
      | exact wc_witness_isCover n x
      | exact wc_witness_isCover (n := n) x
      | exact wc_witness_isCover
  -- mstar = 0 on the witness (bounds suffice)
  have hS_bdd : BddBelow {r : ℝ | ∃ y : Bitstring n, isCover n (problemWitness n).val y ∧ onemax y = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hS_ne : ({r : ℝ | ∃ y : Bitstring n, isCover n (problemWitness n).val y ∧ onemax y = r}).Nonempty :=
    ⟨onemax x1, x1, hcov x1, rfl⟩
  have hm_nonneg : 0 ≤ sInf {r : ℝ | ∃ y : Bitstring n, isCover n (problemWitness n).val y ∧ onemax y = r} := by
    apply le_csInf hS_ne
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hm_le0 : sInf {r : ℝ | ∃ y : Bitstring n, isCover n (problemWitness n).val y ∧ onemax y = r} ≤ 0 := by
    have h0 := csInf_le hS_bdd ⟨all_zeros_bitstring n, hcov _, rfl⟩
    have hz : onemax (all_zeros_bitstring n) = 0 := by
      first | exact onemax_all_zeros n | exact onemax_all_zeros | simpa using (onemax_all_zeros n)
    rw [hz] at h0
    exact h0
  unfold potential1_fun
  dsimp only
  rw [if_neg hnopt, if_pos (hcov x1), min_self]
  constructor
  · apply div_pos _ hD
    linarith
  · rw [div_lt_one hD]
    nlinarith [mul_self_nonneg (((n:ℕ):ℝ))]

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  -- g reads the state only through (nextQuery, best) : Bitstring n × Bitstring n, a finite ⊤-type
  have hH : Measurable (fun q : Bitstring n × Bitstring n =>
      potential1_fun n z (q.1, true, q.2, (0:ℝ), false)) := by
    first
      | exact measurable_of_countable _
      | exact Measurable.of_discrete
      | exact measurable_from_top
  have hP : Measurable (fun s : (algorithm1 n).State => (s.1, s.2.2.1)) := by
    first
      | exact Measurable.prod_mk measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
      | (refine Measurable.prod_mk ?_ ?_ <;> measurable_proj)
  have key : potential1_fun n z =
      (fun q : Bitstring n × Bitstring n => potential1_fun n z (q.1, true, q.2, (0:ℝ), false)) ∘
        (fun s : (algorithm1 n).State => (s.1, s.2.2.1)) := by
    funext s
    first
      | rfl
      | (unfold potential1_fun; rfl)
      | (simp only [Function.comp, potential1_fun])
  rw [key]
  exact hH.comp hP

-- ==================== Stage 17 ====================
noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n
theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- ```lean4
-- DRIFT DESIGN (Stage 10a) — prose and formulas; the Lean-shaped expressions are what 10b/10d transcribe.
-- 
-- Throughout: F := (problemClass n).F z, s = (q, isInit, b, fb, gr) : Alg1State n (q = s.1 the query, b = s.2.2.1
-- the [LEARNED] incumbent), D n := n*n + n + 2, and
--   opt(x)   := ∀ y, F y ≤ F x
--   mstar    := sInf {r : ℝ | ∃ y, isCover n z.val y ∧ onemax y = r}
--   lev(x)   := if isCover n z.val x then onemax x − mstar else (n + 1) + uncovered n z.val x      (ℝ, ≥ 0)
--   nb(s)    := if F b ≤ F q then q else b            -- "the incumbent the step selects", written with TRUE fitness
--   Q(u, s)  := (algorithm1 n).query ((algorithm1 n).step (u, s, F ((algorithm1 n).query s)))
--              = xorBitstring best'(s) (rand_bits_of_rand2_vec n (rates'(s)) u)     (by unfolding the step)
-- 
-- REACHABILITY INVARIANT (proved once, by `induction hreach` on ReachableWith F (algorithm1 n) s; used by 10f/10h):
--   (I1) isInit = false → b = q            (init states: best is a copy of the initial query)
--   (I2) isInit = true  → fb = F b         (elitist selection keeps fbest equal to the true fitness of best)
--   Base: algorithm1_init = (q₀, false, q₀, 0, true) gives (I1) by rfl, (I2) vacuous. Next: the new state has
--   isInit = true, best' = (if isInit then (if F q ≥ fb then q else b) else q) and fbest' the matching fitness;
--   in every branch fbest' = F best' using (I2) for the `else b` branch.
--   CONSEQUENCES at every reachable s (with f = F q fed to the step, as ReachableWith pins it):
--     best'(s) = nb(s), fbest'(s) = F (nb s), grow'(s) = decide (F (nb s) < −n) = decide (¬ isCover (nb s))
--     (wc_isCover_iff_F_ge), and F (nb s) ≥ F q, F (nb s) ≥ F b.
--   ANTITONICITY OF lev (pure problem facts, no reachability):  F x ≤ F y → lev y ≤ lev x.
--     cover/cover: F = −onemax (wc_F_of_cover); non-cover/non-cover: wc_uncovered_le_of_F_le;
--     non-cover x / cover y: lev y ≤ onemax y ≤ n < n+1 ≤ lev x (onemax_ub, mstar ≥ 0, uncovered ≥ 0);
--     cover x / non-cover y: impossible under F x ≤ F y (wc_cover_gt_not_cover).
--     Hence lev (nb s) ≤ min (lev q) (lev b) at every reachable s, so g z s ≥ (1 + lev (nb s)) / D.
-- 
-- 1. RECALL
--    g z s = potential1_fun n z s
--          = if opt(q) then 0 else (1 + min (lev q) (lev b)) / (n*n + n + 2)
--    [LEARNED] component read by g: b = s.2.2.1 (best); it also reads the query s.1 (indicator and level).
--    Sampler: the PER-BIT rand_bits_of_rand2_vec n rates' u, composed with xorBitstring best' (mask); the rate
--    vector is rates'(s) i = if grow' then (if getBit best' i then 1/(2(n+1)) else 1/(n+1))
--                                      else (if getBit best' i then 1/(n+1) else 1/(2(n+1))),
--    i.e. forward rate 1/(n+1) on the bits whose flip moves in the fitness-selected direction, back rate 1/(2(n+1)).
-- 
-- 2. THE GOOD SET AND ε1
--    Improving-flip predicate and its chosen witness (Classical.epsilon needs no proof inside the definition):
--      imp(x, v) := (getBit x v = false ∧ uncovered n z.val (flipBit x v) < uncovered n z.val x)
--                 ∨ (getBit x v = true  ∧ isCover n z.val (flipBit x v))
--      vstar(x)  := @Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => imp(x, v))
--      T(s)      := @ite (Bitstring n) (opt (nb s)) (Classical.propDecidable _) (nb s) (flipBit (nb s) (vstar (nb s)))
--    Good1 n z s := { u | Q(u, s) = T(s) }
--      — "the next query is the single-flip improvement of the selected incumbent, or the incumbent itself when
--         that incumbent is already optimal". State-dependent through nb s (a function of (q, b) only).
--    ε1 n := 1 / (n*n + n + 2)
--    WHY g z (step (u, s, F q)) ≤ g z s − ε1 for reachable s with 0 < g z s and u ∈ Good1 n z s:
--      0 < g s gives ¬opt(q). The new state s' has query q' = Q(u,s) = T(s) and incumbent nb s (by the invariant).
--      (a) nb s optimal: q' = nb s is optimal, so g s' = 0, and g s ≥ 1/D = ε1 since min(lev q, lev b) ≥ 0.
--      (b) nb s not optimal: existence of v with imp(nb s, v) — if nb s is not a cover,
--          wc_exists_uncovered_edge_of_not_cover gives adjacent u,v with both bits 0 and wc_uncovered_flip_lt gives
--          the first disjunct; if nb s is a cover but not minimum, wc_optimality + wc_exists_removable_of_not_minimum
--          give the second — so Classical.epsilon_spec yields imp(nb s, vstar). ONE-LEVEL DROP:
--          lev (flipBit (nb s) vstar) + 1 ≤ lev (nb s):
--            first disjunct ⇒ uncovered (nb s) ≥ 1 so nb s is not a cover, lev (nb s) = n+1+uncovered(nb s);
--              if the flip is still not a cover its level is n+1+uncovered(flip) ≤ lev(nb s) − 1 (ℕ `<` cast);
--              if it is a cover its level is onemax − mstar ≤ n ≤ lev(nb s) − 1 (onemax_ub, mstar ≥ 0, uncovered ≥ 1);
--            second disjunct ⇒ the flip is a cover, so nb s is a cover too (wc_uncovered_anti: removing a chosen
--              vertex cannot decrease uncovered, and covers are exactly uncovered = 0 — wc_uncovered_eq_zero_iff),
--              and onemax_flipBit_of_true gives lev(flip) = onemax(nb s) − 1 − mstar = lev(nb s) − 1.
--          Then g s' ≤ (1 + min (lev q') (lev (nb s))) / D ≤ (1 + lev q') / D ≤ lev (nb s) / D
--          ≤ min (lev q) (lev b) / D = g s − 1/D (antitonicity: lev (nb s) ≤ min (lev q) (lev b)); if q' happens
--          to be optimal, g s' = 0 ≤ g s − 1/D as in (a).
--      WORST CASE (F1): a reachable state whose selected incumbent is a non-minimum COVER with exactly one removable
--      vertex; the drop is still exactly one level = 1/D (the potential counts levels, not fitness units), so ε1 is
--      uniform — the worst case shows up in pGood1, not in ε1.  (F4: ε1 ≈ 1/n², as expected for a graded g.)
-- 
-- 3. pGood1
--    pGood1 n := 1 / ((n + 1) * (n + 1))
--    Mass computation at a reachable non-optimal s (10h): unfolding Q, u ∈ Good1 ⇔ xorBitstring (nb s) (mask u) = T(s)
--    ⇔ mask u = xorBitstring (nb s) (T s) (xor_bitstring_xxy both ways), so with the per-bit lemma
--    prob_rand_bits_vec_of_unif3_toReal the mass equals ∏_i (if getBit m i then (rates' i).toReal else 1 − (rates' i).toReal)
--    for the fixed target mask m := xorBitstring (nb s) (T s). Two cases:
--      (a) nb s optimal: m = xorBitstring (nb s) (nb s) = all_zeros (getBit_xorBitstring, Bool.xor_self), so the mass is
--          ∏_i (1 − rate_i) ≥ ∏_i (1 − 1/(n+1)) = (n/(n+1))^n ≥ 1 − n/(n+1) = 1/(n+1) ≥ 1/(n+1)²  (Bernoulli:
--          one_add_mul_le_pow with a = −1/(n+1) ≥ −2).
--      (b) nb s not optimal: m = xorBitstring (nb s) (flipBit (nb s) v*) has getBit m i = (i = v*)
--          (getBit_xorBitstring, getBit_flipBit_same/ne, Bool.xor_self / Bool.xor_not_self), so the mass is
--          rate_{v*} · ∏_{i ≠ v*} (1 − rate_i). The rate at v* is the FORWARD rate 1/(n+1): from imp, the first disjunct
--          forces nb s to be a non-cover (grow' = true) with getBit (nb s) v* = false, the second forces nb s to be a
--          cover (grow' = false) with getBit (nb s) v* = true — in both cases rates' v* = 1/(n+1). Every other factor is
--          ≥ 1 − 1/(n+1), so the mass is ≥ (1/(n+1)) · (n/(n+1))^(n−1) ≥ (1/(n+1)) · (1 − (n−1)/(n+1)) = 2/(n+1)²
--          ≥ 1/(n+1)²  (Finset.mul_prod_erase, Finset.prod_le_prod, Finset.prod_const, card_erase, Bernoulli).
--    F1 check: the Good set is a SINGLE mask in every state, so its mass never collapses — it is ≥ 1/(n+1)² at every
--    reachable non-optimal state, optimum-adjacent ones included (case (a) covers the state where the incumbent is
--    optimal and only the query lags).
-- 
-- 4. THE NEGATIVE SETS
--    Can g increase from a reachable non-optimal s?  NO. g s' is either 0 (q' optimal) or
--    (1 + min (lev q') (lev (nb s))) / D ≤ (1 + lev (nb s)) / D ≤ (1 + min (lev q) (lev b)) / D = g s, because the step's
--    elitist selection makes the new incumbent nb s at least as fit as both q and b (invariant), and lev is antitone in F.
--    Worsen1 n z s := ∅,  BigWorsen1 n z s := ∅.
--    One-line fact for 10g: "a draw that increases g would contradict  g z (step (u,s,F q)) ≤ (1 + lev (nb s))/D ≤ g z s,
--    which follows from elitism (F (nb s) ≥ F q, F (nb s) ≥ F b via the invariant) and the antitonicity of lev."
--    q_mass and r_mass are then measure_empty: 0 ≤ pGood1/2 and 0 ≤ ε1·pGood1/4.
-- 
-- 5. THE JUMP SET AND pj1
--    xstar := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, F y ≤ F x)     (state-INDEPENDENT)
--    Jump1 n z s := { u | Q(u, s) = xstar }
--    pj1 n := (1 / (2 * (n + 1)))^n          (0 < pj1 < 1 since 0 < 1/(2(n+1)) < 1 and n ≥ 1)
--    Every u ∈ Jump1 makes g exactly 0: the next query is xstar, which is fitness-maximal — Classical.epsilon_spec
--    applied to the existence of a maximiser, obtained from Finite.exists_max (F) after establishing
--    Finite (Bitstring n) by Finite.of_injective (fun x i => getBit x i) (injective by bitstring_ext_iff) and
--    Nonempty (Bitstring n) by ⟨all_zeros_bitstring n⟩ — and potential1_fun_opt turns opt(q') into g = 0.
--    Mass ≥ pj1 at EVERY reachable state (F2, no optimality guard): u ∈ Jump1 ⇔ mask u = xorBitstring best' xstar, so the
--    mass is ∏_i (if getBit m i then rate_i else 1 − rate_i) with m fixed by s. Each factor is ≥ 1/(2(n+1)) whatever the
--    state: rate_i ∈ {1/(n+1), 1/(2(n+1))} syntactically from the step (split_ifs), and 1 − rate_i ≥ 1 − 1/(n+1) =
--    n/(n+1) ≥ 1/2 ≥ 1/(2(n+1)). Hence mass ≥ ∏_i 1/(2(n+1)) = (1/(2(n+1)))^n = pj1 (Finset.prod_le_prod,
--    Finset.prod_const, Finset.card_fin). No invariant is needed — the bound is uniform over ALL states of the type.
-- 
-- 6. THE SPEEDUP CERTIFICATE
--    ε1 n · pGood1 n = 1 / ((n*n + n + 2) * (n + 1) * (n + 1))     (a degree-4 polynomial reciprocal).
--    algorithm0: ε0 n · p0 n = 1 · 2⁻ⁿ.
--    δ := 1, n0 := 20:  for all n > 20,  (1 + 1) · 2⁻ⁿ < 1 / ((n²+n+2)(n+1)²), equivalently
--      2 · (n² + n + 2) · (n + 1)² < 2ⁿ.
--    Crossover computed: n = 17 gives 2·308·324 = 199 584 > 2¹⁷ = 131 072 (fails); n = 18 gives 2·344·361 = 248 368 <
--    262 144 (holds); so the true crossover is 18 and n0 = 20 leaves slack. Symbolic argument: induction on n from the
--    base case n = 21 (2·464·484 = 449 152 < 2 097 152 = 2²¹, by norm_num), step: 2^(n+1) = 2·2ⁿ > 2·[2(n²+n+2)(n+1)²]
--    ≥ 2((n+1)²+(n+1)+2)(n+2)², the last inequality being the polynomial fact 2(n²+n+2)(n+1)² ≥ (n²+3n+4)(n+2)² for
--    n ≥ 21 (nlinarith from n ≥ 21). This IS a "polynomial < exponential" obligation; base case n = 21.
-- 
-- 7. LEAN PROVABILITY CHECK
--    10e: Worsen1/BigWorsen1 = ∅ → idiom (i) (the set {p | p.2 ∈ ∅} is ∅: MeasurableSet.empty / MeasurableSet.const False).
--         Good1 and Jump1 are both {p | Q(p.2, p.1) = T'(p.1)} → idiom (iii): measurableSet_eq_fun_of_countable with
--         hQ := (algorithm1 n).ms_query.comp ((algorithm1 n).ms_step.comp (Measurable.prod_mk measurable_snd
--               (Measurable.prod_mk measurable_fst (((problemClass n).measurable z).comp ((algorithm1 n).ms_query.comp measurable_fst)))))
--         and hT: for Jump1 measurable_const (xstar is fixed); for Good1, T factors through (s.1, s.2.2.1) : Bitstring n ×
--         Bitstring n, so hT := (measurable_of_countable _).comp ((Measurable.prod_mk measurable_fst (measurable_proj…)).comp measurable_fst)
--         — exactly the Stage-9e pattern.
--    10f: needs (I1)/(I2) — proved directly by `induction hreach` on the ReachableWith hypothesis (no Stage-2..6 invariant
--         is required, since the rate bounds are constants); plus lev antitonicity, the one-level-drop lemma, and
--         Classical.epsilon_spec with the existence argument of item 2(b).
--    10h: prob_rand_bits_vec_of_unif3_toReal (per-bit sampler) after rewriting the set to {mask = m}. hps: each rate is
--         literally 1/(n+1) or 1/(2(n+1)) (split_ifs on the step's lambda), whose toReal is 1/(n+1) (one_div_succ_toReal)
--         resp. 1/(2(n+1)) (ENNReal.toReal_div, toReal_mul, toReal_add, toReal_natCast, toReal_one, toReal_ofNat), both in
--         [0,1]. The forward-rate identification at v* uses the invariant consequences best' = nb s and
--         grow' = decide (¬ isCover (nb s)).
--    10i: same lemma; the factor-wise bound min(rate, 1 − rate) ≥ 1/(2(n+1)) holds at every state of the TYPE, so F2
--         uniformity is automatic (no reachability needed).
-- 
-- HONESTY: all constants are worst-case over reachable non-optimal states; nothing is inflated. The certificate holds only
-- past the crossover (n ≥ 18), which is why ∃ n0 (= 20) does real work.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2)

noncomputable def pGood1  (n : PNat) : ℝ := 1 / ((((n:ℕ):ℝ) + 1) * (((n:ℕ):ℝ) + 1))

noncomputable def pj1 (n : PNat) : ℝ := (1 / (2 * (((n:ℕ):ℝ) + 1))) ^ (n:ℕ)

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
  unfold pj1
  have hn0 : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hlt : (1:ℝ) / (2 * (((n:ℕ):ℝ) + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hne : (n:ℕ) ≠ 0 := n.ne_zero
  first
    | exact pow_lt_one (by positivity) hlt hne
    | exact pow_lt_one₀ (by positivity) hlt hne
    | exact (pow_lt_one_iff_of_nonneg (by positivity) hne).mpr hlt

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- polynomial beats exponential: 2 (m² + m + 2)(m + 1)² < 2^m for all m ≥ 21 (induction, base 21)
  have key : ∀ m : ℕ, 21 ≤ m →
      2 * (((m:ℝ) * m + m + 2) * (((m:ℝ) + 1) * ((m:ℝ) + 1))) < (2:ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
      have hkR : (21:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      -- polynomial step: 2((k+1)²+(k+1)+2)(k+2)² ≤ 2·[2(k²+k+2)(k+1)²] for k ≥ 21
      have hpoly : 2 * ((((k:ℝ) + 1) * ((k:ℝ) + 1) + ((k:ℝ) + 1) + 2) *
            ((((k:ℝ) + 1) + 1) * (((k:ℝ) + 1) + 1)))
          ≤ 2 * (2 * (((k:ℝ) * k + k + 2) * (((k:ℝ) + 1) * ((k:ℝ) + 1)))) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (pow_nonneg hk0 3),
                   mul_nonneg (sub_nonneg.mpr hkR) (pow_nonneg hk0 2),
                   mul_nonneg (sub_nonneg.mpr hkR) hk0, hkR]
      rw [pow_succ]
      push_cast
      linarith [hpoly, ih]
  refine ⟨1, by norm_num, 20, ?_⟩
  intro n hn
  have hn20 : (20:ℕ) < (n:ℕ) := by
    first
      | exact hn
      | exact_mod_cast hn
      | exact PNat.coe_lt_coe.mpr hn
      | simpa using hn
  have hm : 21 ≤ (n:ℕ) := by omega
  -- algorithm0's product is 2⁻ⁿ
  have h0 : ε0 n * p0 n = (1/2:ℝ) ^ (n:ℕ) := by
    first
      | (simp [ε0, p0, punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div,
               ENNReal.toReal_mul, one_div, inv_pow])
      | (simp [ε0, p0, punif_n_toReal, one_div, inv_pow])
      | (unfold ε0 p0 punif_n
         norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div, one_div, inv_pow])
      | (unfold ε0 p0 punif_n
         rw [ENNReal.toReal_ofReal (by positivity)]
         simp [one_div, inv_pow])
      | (unfold ε0 p0
         simp [punif_n, one_div, inv_pow, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal])
  have hA : (0:ℝ) < (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2) *
      ((((n:ℕ):ℝ) + 1) * (((n:ℕ):ℝ) + 1)) := by positivity
  have h2n : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  have hL : (1 + (1:ℝ)) * (ε0 n * p0 n) = 2 / 2 ^ (n:ℕ) := by
    rw [h0, one_div_pow]
    ring
  have hR : ε1 n * pGood1 n =
      1 / ((((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2) * ((((n:ℕ):ℝ) + 1) * (((n:ℕ):ℝ) + 1))) := by
    unfold ε1 pGood1
    first
      | rw [_root_.div_mul_div_comm, one_mul]
      | rw [one_div_mul_one_div]
      | (field_simp)
  rw [hL, hR]
  have hk := key (n:ℕ) hm
  first
    | (rw [_root_.div_lt_div_iff h2n hA]; linarith)
    | (rw [div_lt_div_iff_of_pos h2n hA]; linarith)
    | (apply (_root_.div_lt_div_iff h2n hA).mpr; linarith)

-- ==================== Stage 21 ====================
/-- Good draws: the next query is the single improving flip of the incumbent the step selects
(add an endpoint of an uncovered edge / drop a removable vertex), or that incumbent itself when it is
already fitness-maximal. -/
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  -- the incumbent the (elitist, ties-to-query) step selects, written with the TRUE fitness
  let nb : Bitstring n :=
    @ite (Bitstring n) ((problemClass n).F z s.2.2.1 ≤ (problemClass n).F z s.1)
      (Classical.propDecidable _) s.1 s.2.2.1
  -- an improving single flip of nb
  let vstar : Fin n :=
    @Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
      (getBit nb v = false ∧ uncovered n z.val (flipBit nb v) < uncovered n z.val nb) ∨
      (getBit nb v = true ∧ isCover n z.val (flipBit nb v)))
  -- the target next query
  let target : Bitstring n :=
    @ite (Bitstring n) (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z nb)
      (Classical.propDecidable _) nb (flipBit nb vstar)
  { u | (algorithm1 n).query
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = target }

/-- The potential never increases (elitist selection + antitone level), so no draw worsens it. -/
noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

/-- Jump draws: the next query is one FIXED fitness-maximal point of z (state-independent target). -/
noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  let xstar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
  { u | (algorithm1 n).query
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = xstar }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  -- the next-query map (state, draw) ↦ query (step (draw, state, F (query state))) is measurable
  have hQ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query
        ((algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) := by
    exact (algorithm1 n).ms_query.comp ((algorithm1 n).ms_step.comp
      (Measurable.prod_mk measurable_snd (Measurable.prod_mk measurable_fst
        (((problemClass n).measurable z).comp ((algorithm1 n).ms_query.comp measurable_fst)))))
  -- the target depends on the state only through (nextQuery, best) : Bitstring n × Bitstring n
  let G : Bitstring n × Bitstring n → Bitstring n := fun p =>
    let nb : Bitstring n :=
      @ite (Bitstring n) ((problemClass n).F z p.2 ≤ (problemClass n).F z p.1)
        (Classical.propDecidable _) p.1 p.2
    let vstar : Fin n :=
      @Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
        (getBit nb v = false ∧ uncovered n z.val (flipBit nb v) < uncovered n z.val nb) ∨
        (getBit nb v = true ∧ isCover n z.val (flipBit nb v)))
    @ite (Bitstring n) (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z nb)
      (Classical.propDecidable _) nb (flipBit nb vstar)
  have hG : Measurable G := by
    first
      | exact measurable_of_countable _
      | exact Measurable.of_discrete
      | exact measurable_from_top
  have hP : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.1.1, q.1.2.2.1)) := by
    first
      | exact Measurable.prod_mk (measurable_fst.comp measurable_fst)
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      | (refine Measurable.prod_mk ?_ ?_ <;> measurable_proj)
  have hT : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      G (q.1.1, q.1.2.2.1)) := hG.comp hP
  first
    | exact measurableSet_eq_fun_of_countable hQ hT
    | (simp only [Good1, Set.mem_setOf_eq]
       exact measurableSet_eq_fun_of_countable hQ hT)

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen1]

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen1]

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hQ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query
        ((algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) := by
    exact (algorithm1 n).ms_query.comp ((algorithm1 n).ms_step.comp
      (Measurable.prod_mk measurable_snd (Measurable.prod_mk measurable_fst
        (((problemClass n).measurable z).comp ((algorithm1 n).ms_query.comp measurable_fst)))))
  -- the target xstar is a constant
  first
    | exact measurableSet_eq_fun_of_countable hQ measurable_const
    | (simp only [Jump1, Set.mem_setOf_eq]
       exact measurableSet_eq_fun_of_countable hQ measurable_const)
    | exact hQ (measurableSet_singleton _)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  -- ── reachability invariant: init states copy the query into best; afterwards fbest = F best
  have hinv : ∀ t : (algorithm1 n).State,
      ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      (t.2.1 = false → t.2.2.1 = t.1) ∧
      (t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1) := by
    intro t ht
    induction ht with
    | base rand =>
      refine ⟨fun _ => rfl, fun h => ?_⟩
      first
        | cases h
        | (simp [algorithm1, algorithm1_init] at h)
    | @next t rand ht ih =>
      obtain ⟨q, isInit, b, fb, gr⟩ := t
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · first
          | cases h
          | (simp [algorithm1, algorithm1_step] at h)
      · show (if isInit = true then
                (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
              else (problemClass n).F z q)
            = (problemClass n).F z
                (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q)
        cases isInit
        · rw [if_neg Bool.false_ne_true]
          try rw [if_neg Bool.false_ne_true]
        · have hfb : fb = (problemClass n).F z b := ih.2 rfl
          subst hfb
          rw [if_pos (rfl : true = true)]
          try rw [if_pos (rfl : true = true)]
          by_cases h : (problemClass n).F z q ≥ (problemClass n).F z b
          · rw [if_pos h]
            try rw [if_pos h]
          · rw [if_neg h]
            try rw [if_neg h]
  intro s hreach hpos u hu
  obtain ⟨hI1, hI2⟩ := hinv s hreach
  obtain ⟨q, isInit, b, fb, gr⟩ := s
  -- ── level machinery (mirrors potential1_fun)
  set mstar : ℝ := sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} with hmstar
  set lev : Bitstring n → ℝ := fun x =>
    @ite ℝ (isCover n z.val x) (Classical.propDecidable _)
      (onemax x - mstar) (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ)) with hlev
  have hD : (0:ℝ) < ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by positivity
  have hS_bdd : BddBelow {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hcov_ones : isCover n z.val (all_ones_bitstring n) := by
    first
      | exact wc_allOnes_isCover
      | exact wc_allOnes_isCover n z
      | exact wc_allOnes_isCover (n := n) (z := z)
      | exact wc_allOnes_isCover (z := z)
  have hS_ne : ({r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r}).Nonempty :=
    ⟨onemax (all_ones_bitstring n), all_ones_bitstring n, hcov_ones, rfl⟩
  have hm_le : ∀ x : Bitstring n, isCover n z.val x → mstar ≤ onemax x :=
    fun x hx => csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hm_nonneg : 0 ≤ mstar := by
    apply le_csInf hS_ne
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  -- problem facts, with signature ladders
  have honemax_ub : ∀ x : Bitstring n, onemax x ≤ ((n:ℕ):ℝ) := by
    intro x
    first
      | exact onemax_ub x
      | exact onemax_ub
      | exact_mod_cast onemax_ub x
      | simpa using (onemax_ub x)
      | simpa using (onemax_ub (x := x))
  have hzero_of_cover : ∀ x : Bitstring n, isCover n z.val x → uncovered n z.val x = 0 := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mpr hx
      | exact (wc_uncovered_eq_zero_iff n z x).mpr hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mpr hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mpr hx
  have hcover_of_zero : ∀ x : Bitstring n, uncovered n z.val x = 0 → isCover n z.val x := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mp hx
      | exact (wc_uncovered_eq_zero_iff n z x).mp hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mp hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mp hx
  have hF_cover : ∀ x : Bitstring n, isCover n z.val x →
      (problemClass n).F z x = -(onemax x) := by
    intro x hx
    first
      | exact wc_F_of_cover hx
      | exact wc_F_of_cover n z x hx
      | exact wc_F_of_cover (x := x) hx
      | exact wc_F_of_cover x hx
  have hgap : ∀ x y : Bitstring n, isCover n z.val x → ¬ isCover n z.val y →
      (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
    intro x y hx hy
    first
      | exact wc_cover_gt_not_cover hx hy
      | exact wc_cover_gt_not_cover n z x y hx hy
      | exact wc_cover_gt_not_cover (x := x) (y := y) hx hy
      | exact wc_cover_gt_not_cover x y hx hy
  have hunc_le : ∀ x y : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y →
      uncovered n z.val y ≤ uncovered n z.val x := by
    intro x y h
    first
      | exact wc_uncovered_le_of_F_le h
      | exact wc_uncovered_le_of_F_le n z x y h
      | exact wc_uncovered_le_of_F_le (x := x) (y := y) h
      | exact wc_uncovered_le_of_F_le x y h
  have hunc_anti : ∀ x y : Bitstring n, (∀ i, getBit x i = true → getBit y i = true) →
      uncovered n z.val y ≤ uncovered n z.val x := by
    intro x y h
    first
      | exact wc_uncovered_anti h
      | exact wc_uncovered_anti n z x y h
      | exact wc_uncovered_anti (x := x) (y := y) h
      | exact wc_uncovered_anti x y h
  -- lev ≥ 0
  have hlev_nonneg : ∀ x : Bitstring n, 0 ≤ lev x := by
    intro x
    simp only [hlev]
    by_cases hx : isCover n z.val x
    · rw [if_pos hx]
      exact sub_nonneg.mpr (hm_le x hx)
    · rw [if_neg hx]
      positivity
  -- lev is antitone in the fitness
  have hlev_anti : ∀ x y : Bitstring n,
      (problemClass n).F z x ≤ (problemClass n).F z y → lev y ≤ lev x := by
    intro x y hxy
    simp only [hlev]
    by_cases hx : isCover n z.val x <;> by_cases hy : isCover n z.val y
    · rw [if_pos hx, if_pos hy]
      have h1 := hF_cover x hx
      have h2 := hF_cover y hy
      linarith
    · exfalso
      have := hgap x y hx hy
      linarith
    · rw [if_neg hx, if_pos hy]
      have h1 := honemax_ub y
      have h2 : (0:ℝ) ≤ ((uncovered n z.val x : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [if_neg hx, if_neg hy]
      have h1 : ((uncovered n z.val y : ℕ) : ℝ) ≤ ((uncovered n z.val x : ℕ) : ℝ) := by
        exact_mod_cast hunc_le x y hxy
      linarith
  -- an improving single flip drops the level by at least one
  have hlev_drop : ∀ (x : Bitstring n) (v : Fin n),
      ((getBit x v = false ∧ uncovered n z.val (flipBit x v) < uncovered n z.val x) ∨
       (getBit x v = true ∧ isCover n z.val (flipBit x v))) →
      lev (flipBit x v) + 1 ≤ lev x := by
    intro x v hv
    simp only [hlev]
    rcases hv with ⟨hb, hlt⟩ | ⟨hb, hcov⟩
    · have hxnc : ¬ isCover n z.val x := by
        intro hc
        have h0 := hzero_of_cover x hc
        omega
      rw [if_neg hxnc]
      by_cases hfc : isCover n z.val (flipBit x v)
      · rw [if_pos hfc]
        have h1 := honemax_ub (flipBit x v)
        have h2 : (1:ℝ) ≤ ((uncovered n z.val x : ℕ) : ℝ) := by
          have : 1 ≤ uncovered n z.val x := by omega
          exact_mod_cast this
        linarith
      · rw [if_neg hfc]
        have h1 : ((uncovered n z.val (flipBit x v) : ℕ) : ℝ) + 1 ≤
            ((uncovered n z.val x : ℕ) : ℝ) := by
          have : uncovered n z.val (flipBit x v) + 1 ≤ uncovered n z.val x := hlt
          exact_mod_cast this
        linarith
    · have hsub : ∀ i, getBit (flipBit x v) i = true → getBit x i = true := by
        intro i hi
        by_cases hiv : i = v
        · subst hiv
          exfalso
          first
            | (rw [getBit_flipBit_same, hb] at hi; simp at hi)
            | (simp [getBit_flipBit_same, hb] at hi)
        · first
            | (rw [getBit_flipBit_ne x v i (Ne.symm hiv)] at hi; exact hi)
            | (rwa [getBit_flipBit_ne x v i (fun h => hiv h.symm)] at hi)
            | (simp [getBit_flipBit_ne, hiv] at hi; exact hi)
      have hxc : isCover n z.val x := by
        apply hcover_of_zero
        have h0 := hzero_of_cover _ hcov
        have hle := hunc_anti (flipBit x v) x hsub
        omega
      rw [if_pos hxc, if_pos hcov]
      have h1 := onemax_flipBit_of_true x v hb
      linarith
  -- existence of an improving flip at a non-optimal point
  have hex : ∀ x : Bitstring n,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) →
      ∃ v : Fin n, ((getBit x v = false ∧ uncovered n z.val (flipBit x v) < uncovered n z.val x) ∨
                    (getBit x v = true ∧ isCover n z.val (flipBit x v))) := by
    intro x hnopt
    by_cases hc : isCover n z.val x
    · have hnm : ¬ ∀ y : Bitstring n, isCover n z.val y → onemax x ≤ onemax y := by
        intro hall
        apply hnopt
        first
          | exact (wc_optimality n z x).mpr ⟨hc, hall⟩
          | exact (wc_optimality x).mpr ⟨hc, hall⟩
          | exact (wc_optimality _ _ _).mpr ⟨hc, hall⟩
          | exact wc_optimality.mpr ⟨hc, hall⟩
      obtain ⟨v, hv1, hv2⟩ : ∃ v : Fin n, getBit x v = true ∧ isCover n z.val (flipBit x v) := by
        first
          | exact wc_exists_removable_of_not_minimum x hc hnm
          | exact wc_exists_removable_of_not_minimum n z x hc hnm
          | exact wc_exists_removable_of_not_minimum (x := x) hc hnm
          | exact wc_exists_removable_of_not_minimum hc hnm
      exact ⟨v, Or.inr ⟨hv1, hv2⟩⟩
    · obtain ⟨a, c, hac, ha, hc'⟩ :
          ∃ a c : Fin n, z.val.G.Adj a c ∧ getBit x a = false ∧ getBit x c = false := by
        first
          | exact wc_exists_uncovered_edge_of_not_cover hc
          | exact wc_exists_uncovered_edge_of_not_cover x hc
          | exact wc_exists_uncovered_edge_of_not_cover n z x hc
          | exact wc_exists_uncovered_edge_of_not_cover (x := x) hc
      refine ⟨a, Or.inl ⟨ha, ?_⟩⟩
      first
        | exact wc_uncovered_flip_lt a c hac ha hc'
        | exact wc_uncovered_flip_lt n z x a c hac ha hc'
        | exact wc_uncovered_flip_lt (x := x) a c hac ha hc'
        | exact wc_uncovered_flip_lt x a c hac ha hc'
  -- ── the step's incumbent, the Good target, and the new state
  set nb : Bitstring n :=
    @ite (Bitstring n) ((problemClass n).F z b ≤ (problemClass n).F z q)
      (Classical.propDecidable _) q b with hnb
  set vstar : Fin n :=
    @Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
      (getBit nb v = false ∧ uncovered n z.val (flipBit nb v) < uncovered n z.val nb) ∨
      (getBit nb v = true ∧ isCover n z.val (flipBit nb v))) with hvstar
  set target : Bitstring n :=
    @ite (Bitstring n) (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z nb)
      (Classical.propDecidable _) nb (flipBit nb vstar) with htarget
  set s' := (algorithm1 n).step (u, (q, isInit, b, fb, gr),
      (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr))) with hs'
  show (potential1 n).g z s' ≤ (potential1 n).g z (q, isInit, b, fb, gr) - ε1 n
  have hu' : (algorithm1 n).query s' = target := by
    first
      | exact hu
      | (simp only [Good1, Set.mem_setOf_eq] at hu; exact hu)
      | simpa [Good1] using hu
  have e1 : s'.1 = target := hu'
  have e2raw : s'.2.2.1 =
      (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) := rfl
  have hbest : (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) = nb := by
    cases isInit
    · have hb : b = q := hI1 rfl
      simp only [hnb, hb]
      simp
    · have hfb : fb = (problemClass n).F z b := hI2 rfl
      simp only [hnb, hfb]
      by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
      · simp [h]
      · simp [h]
  have e2 : s'.2.2.1 = nb := by
    rw [e2raw]
    exact hbest
  -- ── the potential, read through (query, best) only
  have hgdef : ∀ x y : Bitstring n, potential1_fun n z (x, true, y, (0:ℝ), false) =
      @ite ℝ (∀ w : Bitstring n, (problemClass n).F z w ≤ (problemClass n).F z x)
        (Classical.propDecidable _) 0
        ((1 + min (lev x) (lev y)) / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2)) :=
    fun x y => rfl
  have hgs' : (potential1 n).g z s' = potential1_fun n z (target, true, nb, (0:ℝ), false) := by
    show potential1_fun n z s' = _
    rw [show potential1_fun n z s' = potential1_fun n z (s'.1, true, s'.2.2.1, (0:ℝ), false) from rfl,
      e1, e2]
  have hgs : (potential1 n).g z (q, isInit, b, fb, gr) =
      potential1_fun n z (q, true, b, (0:ℝ), false) := rfl
  have hnopt_q : ¬ (∀ w : Bitstring n, (problemClass n).F z w ≤ (problemClass n).F z q) := by
    intro h
    rw [hgs, hgdef, if_pos h] at hpos
    exact lt_irrefl _ hpos
  rw [hgs', hgs, hgdef, hgdef, if_neg hnopt_q]
  unfold ε1
  -- ── elitism: the incumbent is at least as fit as both q and b, so its level is ≤ both
  have hnb_ge : (problemClass n).F z q ≤ (problemClass n).F z nb ∧
      (problemClass n).F z b ≤ (problemClass n).F z nb := by
    simp only [hnb]
    by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
    · rw [if_pos h]
      exact ⟨le_refl _, h⟩
    · rw [if_neg h]
      exact ⟨le_of_lt (not_le.mp h), le_refl _⟩
  have hlev_nb : lev nb ≤ min (lev q) (lev b) :=
    le_min (hlev_anti _ _ hnb_ge.1) (hlev_anti _ _ hnb_ge.2)
  have hm0 : 0 ≤ min (lev q) (lev b) := le_min (hlev_nonneg q) (hlev_nonneg b)
  have hrhs : (1 + min (lev q) (lev b)) / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2)
      - 1 / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2)
      = min (lev q) (lev b) / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2) := by
    rw [div_sub_div_same]
    congr 1
    ring
  rw [hrhs]
  by_cases hopt_nb : ∀ w : Bitstring n, (problemClass n).F z w ≤ (problemClass n).F z nb
  · -- the incumbent is already optimal: the Good draw copies it, so the potential becomes 0
    have ht : target = nb := by
      simp only [htarget]
      exact if_pos hopt_nb
    rw [ht, if_pos hopt_nb]
    exact div_nonneg hm0 hD.le
  · -- the incumbent is not optimal: the Good draw is the improving flip, one level down
    have ht : target = flipBit nb vstar := by
      simp only [htarget]
      exact if_neg hopt_nb
    have himp := Classical.epsilon_spec (hex nb hopt_nb)
    have hdrop : lev (flipBit nb vstar) + 1 ≤ lev nb := hlev_drop nb vstar himp
    rw [ht]
    split_ifs with hopt_t
    · exact div_nonneg hm0 hD.le
    · have hnum : 1 + min (lev (flipBit nb vstar)) (lev nb) ≤ min (lev q) (lev b) := by
        linarith [min_le_left (lev (flipBit nb vstar)) (lev nb)]
      first
        | exact (div_le_div_right hD).mpr hnum
        | exact div_le_div_of_nonneg_right hnum hD.le
        | exact (div_le_div_iff_of_pos_right hD).mpr hnum
        | (gcongr)

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  -- ── reachability invariant: init states copy the query into best; afterwards fbest = F best
  have hinv : ∀ t : (algorithm1 n).State,
      ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      (t.2.1 = false → t.2.2.1 = t.1) ∧
      (t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1) := by
    intro t ht
    induction ht with
    | base rand =>
      refine ⟨fun _ => rfl, fun h => ?_⟩
      first
        | cases h
        | (simp [algorithm1, algorithm1_init] at h)
    | @next t rand ht ih =>
      obtain ⟨q, isInit, b, fb, gr⟩ := t
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · first
          | cases h
          | (simp [algorithm1, algorithm1_step] at h)
      · show (if isInit = true then
                (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
              else (problemClass n).F z q)
            = (problemClass n).F z
                (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q)
        cases isInit
        · rw [if_neg Bool.false_ne_true]
          try rw [if_neg Bool.false_ne_true]
        · have hfb : fb = (problemClass n).F z b := ih.2 rfl
          subst hfb
          rw [if_pos (rfl : true = true)]
          try rw [if_pos (rfl : true = true)]
          by_cases h : (problemClass n).F z q ≥ (problemClass n).F z b
          · rw [if_pos h]
            try rw [if_pos h]
          · rw [if_neg h]
            try rw [if_neg h]
  intro s hreach hpos u hlt
  obtain ⟨hI1, hI2⟩ := hinv s hreach
  obtain ⟨q, isInit, b, fb, gr⟩ := s
  -- ── level machinery (mirrors potential1_fun)
  set mstar : ℝ := sInf {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} with hmstar
  set lev : Bitstring n → ℝ := fun x =>
    @ite ℝ (isCover n z.val x) (Classical.propDecidable _)
      (onemax x - mstar) (((n:ℕ):ℝ) + 1 + ((uncovered n z.val x : ℕ) : ℝ)) with hlev
  have hD : (0:ℝ) < ((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2 := by positivity
  have hS_bdd : BddBelow {r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  have hcov_ones : isCover n z.val (all_ones_bitstring n) := by
    first
      | exact wc_allOnes_isCover
      | exact wc_allOnes_isCover n z
      | exact wc_allOnes_isCover (n := n) (z := z)
      | exact wc_allOnes_isCover (z := z)
  have hS_ne : ({r : ℝ | ∃ y : Bitstring n, isCover n z.val y ∧ onemax y = r}).Nonempty :=
    ⟨onemax (all_ones_bitstring n), all_ones_bitstring n, hcov_ones, rfl⟩
  have hm_le : ∀ x : Bitstring n, isCover n z.val x → mstar ≤ onemax x :=
    fun x hx => csInf_le hS_bdd ⟨x, hx, rfl⟩
  have hm_nonneg : 0 ≤ mstar := by
    apply le_csInf hS_ne
    rintro r ⟨y, -, rfl⟩
    first | exact onemax_lb y | exact onemax_lb | exact (onemax_lb (x := y)) | simpa using onemax_lb y
  -- problem facts, with signature ladders
  have honemax_ub : ∀ x : Bitstring n, onemax x ≤ ((n:ℕ):ℝ) := by
    intro x
    first
      | exact onemax_ub x
      | exact onemax_ub
      | exact_mod_cast onemax_ub x
      | simpa using (onemax_ub x)
      | simpa using (onemax_ub (x := x))
  have hzero_of_cover : ∀ x : Bitstring n, isCover n z.val x → uncovered n z.val x = 0 := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mpr hx
      | exact (wc_uncovered_eq_zero_iff n z x).mpr hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mpr hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mpr hx
  have hcover_of_zero : ∀ x : Bitstring n, uncovered n z.val x = 0 → isCover n z.val x := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mp hx
      | exact (wc_uncovered_eq_zero_iff n z x).mp hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mp hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mp hx
  have hF_cover : ∀ x : Bitstring n, isCover n z.val x →
      (problemClass n).F z x = -(onemax x) := by
    intro x hx
    first
      | exact wc_F_of_cover hx
      | exact wc_F_of_cover n z x hx
      | exact wc_F_of_cover (x := x) hx
      | exact wc_F_of_cover x hx
  have hgap : ∀ x y : Bitstring n, isCover n z.val x → ¬ isCover n z.val y →
      (problemClass n).F z y + 1 ≤ (problemClass n).F z x := by
    intro x y hx hy
    first
      | exact wc_cover_gt_not_cover hx hy
      | exact wc_cover_gt_not_cover n z x y hx hy
      | exact wc_cover_gt_not_cover (x := x) (y := y) hx hy
      | exact wc_cover_gt_not_cover x y hx hy
  have hunc_le : ∀ x y : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y →
      uncovered n z.val y ≤ uncovered n z.val x := by
    intro x y h
    first
      | exact wc_uncovered_le_of_F_le h
      | exact wc_uncovered_le_of_F_le n z x y h
      | exact wc_uncovered_le_of_F_le (x := x) (y := y) h
      | exact wc_uncovered_le_of_F_le x y h
  have hunc_anti : ∀ x y : Bitstring n, (∀ i, getBit x i = true → getBit y i = true) →
      uncovered n z.val y ≤ uncovered n z.val x := by
    intro x y h
    first
      | exact wc_uncovered_anti h
      | exact wc_uncovered_anti n z x y h
      | exact wc_uncovered_anti (x := x) (y := y) h
      | exact wc_uncovered_anti x y h
  -- lev ≥ 0
  have hlev_nonneg : ∀ x : Bitstring n, 0 ≤ lev x := by
    intro x
    simp only [hlev]
    by_cases hx : isCover n z.val x
    · rw [if_pos hx]
      exact sub_nonneg.mpr (hm_le x hx)
    · rw [if_neg hx]
      positivity
  -- lev is antitone in the fitness
  have hlev_anti : ∀ x y : Bitstring n,
      (problemClass n).F z x ≤ (problemClass n).F z y → lev y ≤ lev x := by
    intro x y hxy
    simp only [hlev]
    by_cases hx : isCover n z.val x <;> by_cases hy : isCover n z.val y
    · rw [if_pos hx, if_pos hy]
      have h1 := hF_cover x hx
      have h2 := hF_cover y hy
      linarith
    · exfalso
      have := hgap x y hx hy
      linarith
    · rw [if_neg hx, if_pos hy]
      have h1 := honemax_ub y
      have h2 : (0:ℝ) ≤ ((uncovered n z.val x : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [if_neg hx, if_neg hy]
      have h1 : ((uncovered n z.val y : ℕ) : ℝ) ≤ ((uncovered n z.val x : ℕ) : ℝ) := by
        exact_mod_cast hunc_le x y hxy
      linarith
  -- ── the step's incumbent and the new state
  set nb : Bitstring n :=
    @ite (Bitstring n) ((problemClass n).F z b ≤ (problemClass n).F z q)
      (Classical.propDecidable _) q b with hnb
  set s' := (algorithm1 n).step (u, (q, isInit, b, fb, gr),
      (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr))) with hs'
  have e2raw : s'.2.2.1 =
      (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) := rfl
  have hbest : (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) = nb := by
    cases isInit
    · have hb : b = q := hI1 rfl
      simp only [hnb, hb]
      simp
    · have hfb : fb = (problemClass n).F z b := hI2 rfl
      simp only [hnb, hfb]
      by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
      · simp [h]
      · simp [h]
  have e2 : s'.2.2.1 = nb := by
    rw [e2raw]
    exact hbest
  have hgdef : ∀ x y : Bitstring n, potential1_fun n z (x, true, y, (0:ℝ), false) =
      @ite ℝ (∀ w : Bitstring n, (problemClass n).F z w ≤ (problemClass n).F z x)
        (Classical.propDecidable _) 0
        ((1 + min (lev x) (lev y)) / (((n:ℕ):ℝ) * ((n:ℕ):ℝ) + ((n:ℕ):ℝ) + 2)) :=
    fun x y => rfl
  have hgs' : (potential1 n).g z s' = potential1_fun n z (s'.1, true, nb, (0:ℝ), false) := by
    show potential1_fun n z s' = _
    rw [show potential1_fun n z s' = potential1_fun n z (s'.1, true, s'.2.2.1, (0:ℝ), false) from rfl,
      e2]
  have hgs : (potential1 n).g z (q, isInit, b, fb, gr) =
      potential1_fun n z (q, true, b, (0:ℝ), false) := rfl
  have hnopt_q : ¬ (∀ w : Bitstring n, (problemClass n).F z w ≤ (problemClass n).F z q) := by
    intro h
    rw [hgs, hgdef, if_pos h] at hpos
    exact lt_irrefl _ hpos
  -- elitism: the incumbent is at least as fit as q and b
  have hnb_ge : (problemClass n).F z q ≤ (problemClass n).F z nb ∧
      (problemClass n).F z b ≤ (problemClass n).F z nb := by
    simp only [hnb]
    by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
    · rw [if_pos h]
      exact ⟨le_refl _, h⟩
    · rw [if_neg h]
      exact ⟨le_of_lt (not_le.mp h), le_refl _⟩
  have hlev_nb : lev nb ≤ min (lev q) (lev b) :=
    le_min (hlev_anti _ _ hnb_ge.1) (hlev_anti _ _ hnb_ge.2)
  have hm0 : 0 ≤ min (lev q) (lev b) := le_min (hlev_nonneg q) (hlev_nonneg b)
  -- the potential never increases
  have hle : (potential1 n).g z s' ≤ (potential1 n).g z (q, isInit, b, fb, gr) := by
    rw [hgs', hgs, hgdef, hgdef, if_neg hnopt_q]
    split_ifs with hopt'
    · exact div_nonneg (by linarith) hD.le
    · have hnum : 1 + min (lev s'.1) (lev nb) ≤ 1 + min (lev q) (lev b) := by
        linarith [min_le_right (lev s'.1) (lev nb)]
      first
        | exact (div_le_div_right hD).mpr hnum
        | exact div_le_div_of_nonneg_right hnum hD.le
        | exact (div_le_div_iff_of_pos_right hD).mpr hnum
        | (gcongr)
  exact absurd hlt (not_lt.mpr hle)

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  intro s hreach hpos u hlt
  have heps : 0 < ε1 n := by
    unfold ε1
    positivity
  have hlt' : (potential1 n).g z s
      < (potential1 n).g z
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) :=
    lt_trans (lt_add_of_pos_right _ heps) hlt
  have hmem := Worsen1_worsens n n_gt_two z s hreach hpos u hlt'
  first
    | exact False.elim hmem
    | exact absurd hmem (by simp [Worsen1])
    | (simp [Worsen1] at hmem)

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s hreach u hu
  -- a fitness maximiser exists (Bitstring n is finite: it embeds into Fin n → Bool via getBit)
  have hfin : Finite (Bitstring n) := by
    refine Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i) ?_
    intro x y h
    first
      | exact (bitstring_ext_iff x y).mp (fun i => congrFun h i)
      | exact (bitstring_ext_iff _ _).mp (fun i => congrFun h i)
      | exact bitstring_ext_iff.mp (fun i => congrFun h i)
      | exact (bitstring_ext_iff (x := x) (y := y)).mp (fun i => congrFun h i)
  have hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  obtain ⟨xm, hxm⟩ : ∃ x₀ : Bitstring n, ∀ x, (problemClass n).F z x ≤ (problemClass n).F z x₀ := by
    haveI := hfin
    haveI := hne
    exact Finite.exists_max ((problemClass n).F z)
  set xstar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) with hxstar
  have hopt_x : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z xstar :=
    Classical.epsilon_spec (p := fun x : Bitstring n =>
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) ⟨xm, hxm⟩
  set s' := (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) with hs'
  have hu' : (algorithm1 n).query s' = xstar := by
    first
      | exact hu
      | (simp only [Jump1, Set.mem_setOf_eq] at hu; exact hu)
      | simpa [Jump1] using hu
  have hq : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s') := by
    rw [hu']
    exact hopt_x
  have h1 : potential1_fun n z s' ≤ 0 := (potential1_fun_opt n z s').mpr hq
  have h2 : potential1_fun n z s' ≥ 0 := potential1_nonneg n z s'
  show potential1_fun n z s' = 0
  exact le_antisymm h1 h2

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  -- ── reachability invariant: init states copy the query into best; afterwards fbest = F best
  have hinv : ∀ t : (algorithm1 n).State,
      ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      (t.2.1 = false → t.2.2.1 = t.1) ∧
      (t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1) := by
    intro t ht
    induction ht with
    | base rand =>
      refine ⟨fun _ => rfl, fun h => ?_⟩
      first
        | cases h
        | (simp [algorithm1, algorithm1_init] at h)
    | @next t rand ht ih =>
      obtain ⟨q, isInit, b, fb, gr⟩ := t
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · first
          | cases h
          | (simp [algorithm1, algorithm1_step] at h)
      · show (if isInit = true then
                (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
              else (problemClass n).F z q)
            = (problemClass n).F z
                (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q)
        cases isInit
        · rw [if_neg Bool.false_ne_true]
          try rw [if_neg Bool.false_ne_true]
        · have hfb : fb = (problemClass n).F z b := ih.2 rfl
          subst hfb
          rw [if_pos (rfl : true = true)]
          try rw [if_pos (rfl : true = true)]
          by_cases h : (problemClass n).F z q ≥ (problemClass n).F z b
          · rw [if_pos h]
            try rw [if_pos h]
          · rw [if_neg h]
            try rw [if_neg h]
  intro t s hreach _hpos
  obtain ⟨hI1, hI2⟩ := hinv s hreach
  obtain ⟨q, isInit, b, fb, gr⟩ := s
  -- ── problem facts (signature ladders)
  have hzero_of_cover : ∀ x : Bitstring n, isCover n z.val x → uncovered n z.val x = 0 := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mpr hx
      | exact (wc_uncovered_eq_zero_iff n z x).mpr hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mpr hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mpr hx
  have hcover_of_zero : ∀ x : Bitstring n, uncovered n z.val x = 0 → isCover n z.val x := by
    intro x hx
    first
      | exact wc_uncovered_eq_zero_iff.mp hx
      | exact (wc_uncovered_eq_zero_iff n z x).mp hx
      | exact (wc_uncovered_eq_zero_iff (x := x)).mp hx
      | exact (wc_uncovered_eq_zero_iff (n := n) (z := z) (x := x)).mp hx
  have hunc_anti : ∀ x y : Bitstring n, (∀ i, getBit x i = true → getBit y i = true) →
      uncovered n z.val y ≤ uncovered n z.val x := by
    intro x y h
    first
      | exact wc_uncovered_anti h
      | exact wc_uncovered_anti n z x y h
      | exact wc_uncovered_anti (x := x) (y := y) h
      | exact wc_uncovered_anti x y h
  have hFnc : ∀ x : Bitstring n, ¬ isCover n z.val x →
      (problemClass n).F z x ≤ -((n:ℕ):ℝ) - 1 := by
    intro x hx
    first
      | exact wc_F_not_cover_le hx
      | exact_mod_cast wc_F_not_cover_le hx
      | exact wc_F_not_cover_le n z x hx
      | exact wc_F_not_cover_le (x := x) hx
      | (have h := wc_F_not_cover_le hx; simpa using h)
  have hFc : ∀ x : Bitstring n, isCover n z.val x → -((n:ℕ):ℝ) ≤ (problemClass n).F z x := by
    intro x hx
    first
      | exact wc_F_cover_ge hx
      | exact_mod_cast wc_F_cover_ge hx
      | exact wc_F_cover_ge n z x hx
      | exact wc_F_cover_ge (x := x) hx
      | (have h := wc_F_cover_ge hx; simpa using h)
  -- existence of an improving flip at a non-optimal point
  have hex : ∀ x : Bitstring n,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) →
      ∃ v : Fin n, ((getBit x v = false ∧ uncovered n z.val (flipBit x v) < uncovered n z.val x) ∨
                    (getBit x v = true ∧ isCover n z.val (flipBit x v))) := by
    intro x hnopt
    by_cases hc : isCover n z.val x
    · have hnm : ¬ ∀ y : Bitstring n, isCover n z.val y → onemax x ≤ onemax y := by
        intro hall
        apply hnopt
        first
          | exact (wc_optimality n z x).mpr ⟨hc, hall⟩
          | exact (wc_optimality x).mpr ⟨hc, hall⟩
          | exact (wc_optimality _ _ _).mpr ⟨hc, hall⟩
          | exact wc_optimality.mpr ⟨hc, hall⟩
      obtain ⟨v, hv1, hv2⟩ : ∃ v : Fin n, getBit x v = true ∧ isCover n z.val (flipBit x v) := by
        first
          | exact wc_exists_removable_of_not_minimum x hc hnm
          | exact wc_exists_removable_of_not_minimum n z x hc hnm
          | exact wc_exists_removable_of_not_minimum (x := x) hc hnm
          | exact wc_exists_removable_of_not_minimum hc hnm
      exact ⟨v, Or.inr ⟨hv1, hv2⟩⟩
    · obtain ⟨a, c, hac, ha, hc'⟩ :
          ∃ a c : Fin n, z.val.G.Adj a c ∧ getBit x a = false ∧ getBit x c = false := by
        first
          | exact wc_exists_uncovered_edge_of_not_cover hc
          | exact wc_exists_uncovered_edge_of_not_cover x hc
          | exact wc_exists_uncovered_edge_of_not_cover n z x hc
          | exact wc_exists_uncovered_edge_of_not_cover (x := x) hc
      refine ⟨a, Or.inl ⟨ha, ?_⟩⟩
      first
        | exact wc_uncovered_flip_lt a c hac ha hc'
        | exact wc_uncovered_flip_lt n z x a c hac ha hc'
        | exact wc_uncovered_flip_lt (x := x) a c hac ha hc'
        | exact wc_uncovered_flip_lt x a c hac ha hc'
  -- ── the step's incumbent, the Good target, the rates
  set nb : Bitstring n :=
    @ite (Bitstring n) ((problemClass n).F z b ≤ (problemClass n).F z q)
      (Classical.propDecidable _) q b with hnb
  set vstar : Fin n :=
    @Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
      (getBit nb v = false ∧ uncovered n z.val (flipBit nb v) < uncovered n z.val nb) ∨
      (getBit nb v = true ∧ isCover n z.val (flipBit nb v))) with hvstar
  set target : Bitstring n :=
    @ite (Bitstring n) (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z nb)
      (Classical.propDecidable _) nb (flipBit nb vstar) with htarget
  set r1 : ENNReal := (1:ENNReal) / (((n:ℕ):ENNReal) + 1) with hr1def
  set r2 : ENNReal := (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) with hr2def
  set Rnb : Fin n → ENNReal := fun i =>
    if (if (problemClass n).F z nb < -((n:ℕ):ℝ) then true else false) = true then
      (if getBit nb i = true then r2 else r1)
    else (if getBit nb i = true then r1 else r2) with hRnb
  have hbest : (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) = nb := by
    cases isInit
    · have hb : b = q := hI1 rfl
      simp only [hnb, hb]
      simp
    · have hfb : fb = (problemClass n).F z b := hI2 rfl
      simp only [hnb, hfb]
      by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
      · simp [h]
      · simp [h]
  have hfbest : (if isInit = true then
        (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
      else (problemClass n).F z q) = (problemClass n).F z nb := by
    cases isInit
    · have hb : b = q := hI1 rfl
      rw [if_neg Bool.false_ne_true, hnb, hb, ite_self]
    · have hfb : fb = (problemClass n).F z b := hI2 rfl
      rw [if_pos (rfl : true = true), hnb, hfb]
      by_cases h : (problemClass n).F z b ≤ (problemClass n).F z q
      · rw [if_pos (h : (problemClass n).F z q ≥ (problemClass n).F z b)]
        try rw [if_pos h]
      · rw [if_neg (h : ¬ ((problemClass n).F z q ≥ (problemClass n).F z b))]
        try rw [if_neg h]
  -- the step's next query, in terms of nb
  have hstep : ∀ u : ℕ → Set.Icc (0:ℝ) 1,
      (algorithm1 n).query ((algorithm1 n).step (u, (q, isInit, b, fb, gr),
        (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr))))
      = xorBitstring nb (rand_bits_of_rand2_vec n Rnb u) := by
    intro u
    show xorBitstring (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q)
        (rand_bits_of_rand2_vec n (fun i =>
          if (if (if isInit = true then
                    (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
                  else (problemClass n).F z q) < -((n:ℕ):ℝ) then true else false) = true then
            (if getBit (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) i = true
              then r2 else r1)
          else
            (if getBit (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) i = true
              then r1 else r2)) u)
      = xorBitstring nb (rand_bits_of_rand2_vec n Rnb u)
    rw [hbest, hfbest]
    try rfl
  -- ── the Good event in sampler form
  set m : Bitstring n := xorBitstring nb target with hm
  have hset : {ω | rand (t+1) ω ∈ Good1 n z (q, isInit, b, fb, gr)}
      = {ω | rand_bits_of_rand2_vec n Rnb (rand (t+1) ω) = m} := by
    ext ω
    show (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, (q, isInit, b, fb, gr),
        (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr)))) = target
      ↔ rand_bits_of_rand2_vec n Rnb (rand (t+1) ω) = m
    rw [hstep]
    constructor
    · intro h
      rw [hm, ← h]
      first
        | exact (xor_bitstring_xxy _ _).symm
        | exact xor_bitstring_xxy.symm
        | simp [xor_bitstring_xxy]
    · intro h
      rw [h, hm]
      first
        | exact xor_bitstring_xxy _ _
        | exact xor_bitstring_xxy
        | simp [xor_bitstring_xxy]
  -- ── rate values
  have hr1 : r1.toReal = 1 / (((n:ℕ):ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [hr1def, ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
         simp)
      | (simp [hr1def, ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.natCast_ne_top])
  have hr2 : r2.toReal = 1 / (2 * (((n:ℕ):ℝ) + 1)) := by
    first
      | (rw [hr2def, ENNReal.toReal_div, ENNReal.toReal_mul,
            ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
         simp)
      | (simp [hr2def, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.natCast_ne_top])
  have hnR : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hn1 : (1:ℝ) ≤ ((n:ℕ):ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hpos1 : (0:ℝ) < ((n:ℕ):ℝ) + 1 := by positivity
  have hr1le : 1 / (((n:ℕ):ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos1]
    linarith
  have hr2le : 1 / (2 * (((n:ℕ):ℝ) + 1)) ≤ 1 / (((n:ℕ):ℝ) + 1) :=
    one_div_le_one_div_of_le hpos1 (by linarith)
  have hRcases : ∀ i : Fin n, Rnb i = r1 ∨ Rnb i = r2 := by
    intro i
    show (if (if (problemClass n).F z nb < -((n:ℕ):ℝ) then true else false) = true then
      (if getBit nb i = true then r2 else r1)
    else (if getBit nb i = true then r1 else r2)) = r1 ∨
      (if (if (problemClass n).F z nb < -((n:ℕ):ℝ) then true else false) = true then
      (if getBit nb i = true then r2 else r1)
    else (if getBit nb i = true then r1 else r2)) = r2
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hRle : ∀ i : Fin n, (Rnb i).toReal ≤ 1 / (((n:ℕ):ℝ) + 1) := by
    intro i
    rcases hRcases i with h | h
    · rw [h, hr1]
    · rw [h, hr2]
      exact hr2le
  have hps : ∀ i : Fin n, (Rnb i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, le_trans (hRle i) hr1le⟩
  -- ── the mass is the product formula
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n Rnb hps rand h_rand (t+1) m]
  -- ── Bernoulli: 1/(n+1) ≤ (1 - 1/(n+1))^n
  set c : ℝ := 1 + -(1 / (((n:ℕ):ℝ) + 1)) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    linarith
  have hc1 : c ≤ 1 := by
    rw [hc]
    have : (0:ℝ) ≤ 1 / (((n:ℕ):ℝ) + 1) := by positivity
    linarith
  have hbern : 1 / (((n:ℕ):ℝ) + 1) ≤ c ^ (n:ℕ) := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1 / (((n:ℕ):ℝ) + 1)) by linarith) (n:ℕ)
    have hne : ((n:ℕ):ℝ) + 1 ≠ 0 := by positivity
    have heq : 1 + ((n:ℕ):ℝ) * -(1 / (((n:ℕ):ℝ) + 1)) = 1 / (((n:ℕ):ℝ) + 1) := by
      field_simp
      try ring
    rw [heq] at h
    exact h
  have hp : pGood1 n ≤ 1 / (((n:ℕ):ℝ) + 1) * (1 / (((n:ℕ):ℝ) + 1)) := by
    unfold pGood1
    rw [_root_.div_mul_div_comm, one_mul]
  have hp' : pGood1 n ≤ 1 / (((n:ℕ):ℝ) + 1) := by
    have : 1 / (((n:ℕ):ℝ) + 1) * (1 / (((n:ℕ):ℝ) + 1)) ≤ 1 * (1 / (((n:ℕ):ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hr1le (by positivity)
    rw [one_mul] at this
    exact le_trans hp this
  by_cases hopt_nb : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z nb
  · -- the incumbent is optimal: the Good mask is all zeros, every factor is 1 - rate ≥ c
    have ht : target = nb := by
      simp only [htarget]
      exact if_pos hopt_nb
    have hm0 : ∀ i : Fin n, getBit m i = false := by
      intro i
      rw [hm, ht]
      first
        | (rw [getBit_xorBitstring]; exact Bool.xor_self _)
        | simp [getBit_xorBitstring]
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        c ≤ (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) := by
      intro i _
      rw [hm0 i, if_neg Bool.false_ne_true, hc]
      linarith [hRle i]
    calc pGood1 n ≤ 1 / (((n:ℕ):ℝ) + 1) := hp'
      _ ≤ c ^ (n:ℕ) := hbern
      _ = ∏ _i : Fin n, c := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) :=
          Finset.prod_le_prod (fun i _ => hc0) hfac
  · -- the incumbent is not optimal: the Good mask is the single forward flip at vstar
    have ht : target = flipBit nb vstar := by
      simp only [htarget]
      exact if_neg hopt_nb
    have himp0 := Classical.epsilon_spec (hex nb hopt_nb)
    have himp : (getBit nb vstar = false ∧
          uncovered n z.val (flipBit nb vstar) < uncovered n z.val nb) ∨
        (getBit nb vstar = true ∧ isCover n z.val (flipBit nb vstar)) := himp0
    have hmv : getBit m vstar = true := by
      rw [hm, ht]
      first
        | (rw [getBit_xorBitstring, getBit_flipBit_same]; exact Bool.xor_not_self _)
        | simp [getBit_xorBitstring, getBit_flipBit_same]
    have hmi : ∀ i : Fin n, i ≠ vstar → getBit m i = false := by
      intro i hi
      rw [hm, ht]
      first
        | (rw [getBit_xorBitstring, getBit_flipBit_ne nb vstar i (Ne.symm hi)]; exact Bool.xor_self _)
        | simp [getBit_xorBitstring, getBit_flipBit_ne nb vstar i (Ne.symm hi)]
        | simp [getBit_xorBitstring, getBit_flipBit_ne, hi]
    -- the rate at vstar is the forward rate 1/(n+1)
    have hR1 : Rnb vstar = r1 := by
      show (if (if (problemClass n).F z nb < -((n:ℕ):ℝ) then true else false) = true then
        (if getBit nb vstar = true then r2 else r1)
      else (if getBit nb vstar = true then r1 else r2)) = r1
      rcases himp with ⟨hbit, hlt⟩ | ⟨hbit, hcov⟩
      · have hnc : ¬ isCover n z.val nb := by
          intro hc'
          have h0 := hzero_of_cover nb hc'
          omega
        have hphase : (problemClass n).F z nb < -((n:ℕ):ℝ) := by
          have := hFnc nb hnc
          linarith
        rw [if_pos hphase, if_pos (rfl : true = true), hbit, if_neg Bool.false_ne_true]
      · have hsub : ∀ i, getBit (flipBit nb vstar) i = true → getBit nb i = true := by
          intro i hi
          by_cases hiv : i = vstar
          · subst hiv
            exfalso
            first
              | (rw [getBit_flipBit_same, hbit] at hi; simp at hi)
              | (simp [getBit_flipBit_same, hbit] at hi)
          · first
              | (rw [getBit_flipBit_ne nb vstar i (Ne.symm hiv)] at hi; exact hi)
              | (rwa [getBit_flipBit_ne nb vstar i (fun h => hiv h.symm)] at hi)
              | (simp [getBit_flipBit_ne, hiv] at hi; exact hi)
        have hc' : isCover n z.val nb := by
          apply hcover_of_zero
          have h0 := hzero_of_cover _ hcov
          have hle := hunc_anti (flipBit nb vstar) nb hsub
          omega
        have hnphase : ¬ ((problemClass n).F z nb < -((n:ℕ):ℝ)) := not_lt.mpr (hFc nb hc')
        rw [if_neg hnphase, if_neg Bool.false_ne_true, hbit, if_pos (rfl : true = true)]
    have hRv : (Rnb vstar).toReal = 1 / (((n:ℕ):ℝ) + 1) := by
      rw [hR1, hr1]
    -- the other factors are ≥ c
    have hfac : ∀ i ∈ Finset.univ.erase vstar,
        c ≤ (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) := by
      intro i hi
      have hne : i ≠ vstar := Finset.ne_of_mem_erase hi
      rw [hmi i hne, if_neg Bool.false_ne_true, hc]
      linarith [hRle i]
    have hcard : (Finset.univ.erase vstar).card ≤ (n:ℕ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_le _ _
    have hprod_erase : c ^ (n:ℕ) ≤
        ∏ i in Finset.univ.erase vstar,
          (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) := by
      calc c ^ (n:ℕ) ≤ c ^ (Finset.univ.erase vstar).card := pow_le_pow_of_le_one hc0 hc1 hcard
        _ = ∏ _i in Finset.univ.erase vstar, c := (Finset.prod_const c).symm
        _ ≤ ∏ i in Finset.univ.erase vstar,
              (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) :=
            Finset.prod_le_prod (fun i _ => hc0) hfac
    have hsplit : ∏ i : Fin n, (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal)
        = (if getBit m vstar = true then (Rnb vstar).toReal else 1 - (Rnb vstar).toReal) *
          ∏ i in Finset.univ.erase vstar,
            (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ vstar)).symm
    rw [hsplit, hmv, if_pos (rfl : true = true), hRv]
    calc pGood1 n ≤ 1 / (((n:ℕ):ℝ) + 1) * (1 / (((n:ℕ):ℝ) + 1)) := hp
      _ ≤ 1 / (((n:ℕ):ℝ) + 1) * c ^ (n:ℕ) :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ ≤ 1 / (((n:ℕ):ℝ) + 1) *
            ∏ i in Finset.univ.erase vstar,
              (if getBit m i = true then (Rnb i).toReal else 1 - (Rnb i).toReal) :=
          mul_le_mul_of_nonneg_left hprod_erase (by positivity)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by
    first
      | exact rfl
      | (ext ω; simp [Worsen1])
  rw [h]
  simp
  all_goals (unfold pGood1; positivity)

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by
    first
      | exact rfl
      | (ext ω; simp [BigWorsen1])
  rw [h]
  simp
  all_goals (unfold ε1 pGood1; positivity)

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  obtain ⟨q, isInit, b, fb, gr⟩ := s
  -- ── the step's own incumbent, phase and rates (no invariant needed: the bound is uniform)
  set r1 : ENNReal := (1:ENNReal) / (((n:ℕ):ENNReal) + 1) with hr1def
  set r2 : ENNReal := (1:ENNReal) / (2 * (((n:ℕ):ENNReal) + 1)) with hr2def
  set B0 : Bitstring n :=
    (if isInit = true then (if (problemClass n).F z q ≥ fb then q else b) else q) with hB0
  set FB : ℝ :=
    (if isInit = true then (if (problemClass n).F z q ≥ fb then (problemClass n).F z q else fb)
     else (problemClass n).F z q) with hFB
  set R0 : Fin n → ENNReal := fun i =>
    if (if FB < -((n:ℕ):ℝ) then true else false) = true then
      (if getBit B0 i = true then r2 else r1)
    else (if getBit B0 i = true then r1 else r2) with hR0
  set xstar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x) with hxstar
  have hstep : ∀ u : ℕ → Set.Icc (0:ℝ) 1,
      (algorithm1 n).query ((algorithm1 n).step (u, (q, isInit, b, fb, gr),
        (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr))))
      = xorBitstring B0 (rand_bits_of_rand2_vec n R0 u) := by
    intro u
    first
      | rfl
      | (show xorBitstring B0 (rand_bits_of_rand2_vec n R0 u) = _; rfl)
  -- ── the Jump event in sampler form
  set m : Bitstring n := xorBitstring B0 xstar with hm
  have hset : {ω | rand (t+1) ω ∈ Jump1 n z (q, isInit, b, fb, gr)}
      = {ω | rand_bits_of_rand2_vec n R0 (rand (t+1) ω) = m} := by
    ext ω
    show (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, (q, isInit, b, fb, gr),
        (problemClass n).F z ((algorithm1 n).query (q, isInit, b, fb, gr)))) = xstar
      ↔ rand_bits_of_rand2_vec n R0 (rand (t+1) ω) = m
    rw [hstep]
    constructor
    · intro h
      rw [hm, ← h]
      first
        | exact (xor_bitstring_xxy _ _).symm
        | exact xor_bitstring_xxy.symm
        | simp [xor_bitstring_xxy]
    · intro h
      rw [h, hm]
      first
        | exact xor_bitstring_xxy _ _
        | exact xor_bitstring_xxy
        | simp [xor_bitstring_xxy]
  -- ── rate values
  have hr1 : r1.toReal = 1 / (((n:ℕ):ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [hr1def, ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
         simp)
      | (simp [hr1def, ENNReal.toReal_div, ENNReal.toReal_add, ENNReal.natCast_ne_top])
  have hr2 : r2.toReal = 1 / (2 * (((n:ℕ):ℝ) + 1)) := by
    first
      | (rw [hr2def, ENNReal.toReal_div, ENNReal.toReal_mul,
            ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
         simp)
      | (simp [hr2def, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.natCast_ne_top])
  have hnR : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hn1 : (1:ℝ) ≤ ((n:ℕ):ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hpos1 : (0:ℝ) < ((n:ℕ):ℝ) + 1 := by positivity
  set d : ℝ := 1 / (2 * (((n:ℕ):ℝ) + 1)) with hd
  have hd0 : 0 ≤ d := by
    rw [hd]
    positivity
  have hd_le_r1 : d ≤ 1 / (((n:ℕ):ℝ) + 1) := by
    rw [hd]
    exact one_div_le_one_div_of_le hpos1 (by linarith)
  have hr1_half : 1 / (((n:ℕ):ℝ) + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd_half : d ≤ 1 / 2 := by
    rw [hd]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hRcases : ∀ i : Fin n, R0 i = r1 ∨ R0 i = r2 := by
    intro i
    show (if (if FB < -((n:ℕ):ℝ) then true else false) = true then
        (if getBit B0 i = true then r2 else r1)
      else (if getBit B0 i = true then r1 else r2)) = r1 ∨
      (if (if FB < -((n:ℕ):ℝ) then true else false) = true then
        (if getBit B0 i = true then r2 else r1)
      else (if getBit B0 i = true then r1 else r2)) = r2
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hRhi : ∀ i : Fin n, (R0 i).toReal ≤ 1 / (((n:ℕ):ℝ) + 1) := by
    intro i
    rcases hRcases i with h | h
    · rw [h, hr1]
    · rw [h, hr2]
      exact hd_le_r1
  have hRlo : ∀ i : Fin n, d ≤ (R0 i).toReal := by
    intro i
    rcases hRcases i with h | h
    · rw [h, hr1]
      exact hd_le_r1
    · rw [h, hr2]
  have hps : ∀ i : Fin n, (R0 i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, le_trans (hRhi i) (by rw [div_le_one hpos1]; linarith)⟩
  -- ── the mass is the product formula, every factor ≥ d
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n R0 hps rand h_rand (t+1) m]
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      d ≤ (if getBit m i = true then (R0 i).toReal else 1 - (R0 i).toReal) := by
    intro i _
    split_ifs
    · exact hRlo i
    · have := hRhi i
      linarith
  have hpj : pj1 n = d ^ (n:ℕ) := by
    first
      | rfl
      | (unfold pj1; rfl)
      | (rw [hd]; unfold pj1; rfl)
      | (rw [hd]; rfl)
  calc pj1 n = d ^ (n:ℕ) := hpj
    _ = ∏ _i : Fin n, d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin n, (if getBit m i = true then (R0 i).toReal else 1 - (R0 i).toReal) :=
        Finset.prod_le_prod (fun i _ => hd0) hfac

-- ==================== Stage 27 ====================
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  apply runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1
    h_rand.2.1
    (problemClass n) z (algorithm1 n) (potential1 n)
    (ε1 n) (pGood1 n)
    (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
    (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
    (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
  · apply Good1_improves n n_gt_two
  · apply Worsen1_worsens n n_gt_two
  · apply BigWorsen1_bigworsens n n_gt_two
  · apply Jump1_jumps n n_gt_two
  · apply pj1_pos n n_gt_two
  · apply pj1_lt_one n n_gt_two
  · apply Good1_mass n n_gt_two z rand h_rand
  · apply Worsen1_mass n n_gt_two z rand h_rand
  · apply BigWorsen1_mass n n_gt_two z rand h_rand
  · apply Jump1_mass n n_gt_two z rand h_rand
