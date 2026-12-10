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
-- /- DESIGN-LOCK FORM — algorithm1 (generation 1): "Regime-switching asymmetric mutation" (RSAM)
-- 
-- PRE-FORM
--   0's step rule, in one sentence: algorithm0 ignores the state and draws the next query uniformly
--      (rand_bits_of_rand2 n (1/2) rand), keeping the better of (last query, stored best) by fitness only
--      as bookkeeping — the stored best never influences the next draw.
--   WHERE 0 LOSES ε·p: everywhere, and structurally — at EVERY non-optimal state, in particular a state
--      whose best-so-far is one bit-flip from a strictly better point (a cover with one redundant vertex,
--      or a non-cover with an uncovered pair both of whose endpoints are 0), the probability of drawing
--      that better point is 2⁻ⁿ because the draw never reads the best-so-far.
--   THE CHANGE: (i) anchor the draw at the best-so-far via an XOR mask (reference-point composition), and
--      (ii) make the per-bit mask rates ASYMMETRIC and REGIME-DEPENDENT: the step reads the stored best
--      fitness, decides whether the best-so-far is in the "no uncovered pair" regime (fitness ≥ -n, which
--      the fitness value alone reveals because onemax ≤ n < n+1), and flips bits in the direction that can
--      improve in that regime at rate 1/(n+1) while flipping bits in the useless direction at the much
--      smaller rate 1/(n+1)²: in the covered regime 1-bits flip at 1/(n+1) and 0-bits at 1/(n+1)²; in the
--      uncovered regime 0-bits flip at 1/(n+1) and 1-bits at 1/(n+1)².
--   WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN: KEPT: the state layout (nextQuery, isInitialised,
--      bestSoFar, bestFitnessSoFar), the positive-guard elitist selection `if isInitialised then (if fx' ≥
--      fx then (x',fx') else (x,fx)) else (x',fx')`, the query map `state.1`, and the init — so P5 (O4's
--      fitness comparison) is inherited verbatim. REDESIGNED: the query SHAPE (xor-composition with the
--      best-so-far instead of a free draw) and the draw DISTRIBUTION (a per-bit, state- and fitness-
--      dependent rate vector via rand_bits_of_rand2_vec instead of the scalar 1/2). O1–O3 are re-argued
--      below (they change because the query shape changes).
--   EXPECTED EFFECT on ε·p: pGood 2⁻ⁿ → Θ(1/n) at the worst non-optimal state (one specific single flip at
--      rate 1/(n+1), all other bits unchanged with probability ≥ (1-1/(n+1))^n·(1-1/(n+1)²)^n ≥ ~1/e);
--      ε is set by the potential at Stage 9 (see FAIL field). Compared to a symmetric 1/n-rate anchored
--      mutation, the wrong-direction bits cost only a (1-1/(n+1)²)^n ≈ 1 - 1/n factor instead of a
--      (1-1/n)^n ≈ 1/e share of the loss.
-- 
-- DESIGN (Lean, term mode):
-- 
--   abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
--   -- components: (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar [LEARNED])
-- 
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
-- 
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx) := state
--     let (current_best, current_best_fitness) :=
--       if isInitialised then
--         (if fx' ≥ fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     let hi : ENNReal := 1 / ((n:ENNReal) + 1)
--     let lo : ENNReal := 1 / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
--     let rates : Fin n → ENNReal :=
--       if current_best_fitness ≥ -(n:ℝ) then
--         (fun i => if getBit current_best i then hi else lo)
--       else
--         (fun i => if getBit current_best i then lo else hi)
--     let nextQuery := xorBitstring current_best (rand_bits_of_rand2_vec n rates rand)
--     (nextQuery, true, current_best, current_best_fitness)
-- 
-- FORM
--   STATE tuple + meaning of each component: (nextQuery : Bitstring n — the point to be evaluated next;
--      isInitialised : Bool — false only before the first evaluation; bestSoFar : Bitstring n [LEARNED] —
--      the best evaluated point so far, the XOR anchor of the draw AND the selector of which bits get the
--      high rate; bestFitnessSoFar : ℝ [LEARNED] — its fitness, which selects the regime (covered /
--      uncovered) and hence the rate vector).
--   query expression: algorithm1_query n state = state.1
--   init expression: (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
--   step expression for nextQuery (and the selection/update rule): elitist selection with the positive
--      guard `if isInitialised then (if fx' ≥ fx then (x', fx') else (x, fx)) else (x', fx')` giving
--      (current_best, current_best_fitness); then
--      nextQuery := xorBitstring current_best (rand_bits_of_rand2_vec n rates rand) with
--      rates := if current_best_fitness ≥ -(n:ℝ) then (fun i => if getBit current_best i then hi else lo)
--               else (fun i => if getBit current_best i then lo else hi),
--      hi = 1/((n:ENNReal)+1), lo = 1/(((n:ENNReal)+1)*((n:ENNReal)+1)).
--      (The rate is recomputed fresh at every step from constants — CASE A: no carried bias, so the
--      bound rates i < 1 needs no reachability: rates i ∈ {hi, lo}, hi < 1 by one_div_succ_lt_one n,
--      lo ≤ hi.)
--   P1 non-injective query: s1 := (all_zeros_bitstring n, true, all_zeros_bitstring n, 0) and
--      s2 := (all_zeros_bitstring n, false, all_ones_bitstring n, 1) are distinct (second component
--      true ≠ false) but algorithm1_query n s1 = algorithm1_query n s2 = all_zeros_bitstring n.
--   P2 not-random-search: nextQuery = xorBitstring current_best (rand_bits_of_rand2_vec n rates rand)
--      with every rate in {1/(n+1), 1/(n+1)²}, never 1/2; e.g. at the reachable state after the first
--      step from x' = all_zeros with f = 0 (covered regime since 0 ≥ -n, rates all = lo), the probability
--      of nextQuery = all_zeros is (1-lo)^n > 2⁻ⁿ, so the law differs from the uniform draw.
--   P3 completeness1 (O1): current_best / current_best_fitness depend only on (state, f), not on rand, and
--      every rates i ∈ {hi, lo} is < 1 (one_div_succ_lt_one; lo ≤ hi). Seed S := xorBitstring current_best x.
--      Chain: nextQuery(rand_of_bitstring n S)
--        = xorBitstring current_best (rand_bits_of_rand2_vec n rates (rand_of_bitstring n (xorBitstring current_best x)))
--        = xorBitstring current_best (xorBitstring current_best x)     [rand_inverse_vec n rates hlt _]
--        = x                                                            [xor_bitstring_xxy].
--   P4 non-absorbing: for every state and f take rand1 := rand_of_bitstring n (all_zeros_bitstring n) and
--      rand2 := rand_of_bitstring n (all_ones_bitstring n). By rand_inverse_vec the masks are all_zeros and
--      all_ones, so the next queries are current_best and xorBitstring current_best (all_ones_bitstring n)
--      (its complement), which differ at every bit (getBit_xorBitstring, getBit_all_ones) — equivalently,
--      by P3 with targets all_zeros vs all_ones directly.
--   P5 adaptive: the comparison fx' ≥ fx (observed fitness of the last query vs stored best fitness)
--      decides whether (current_best, current_best_fitness) becomes (x', fx') or stays (x, fx); in
--      addition current_best_fitness ≥ -(n:ℝ) switches the rate vector.
--   P6 search-not-decoding: bestSoFar holds the best POINT OF THE RUN'S OWN TRAJECTORY (an argmax of the
--      observed fitness values over past queries), not any part of the hidden relation;
--      bestFitnessSoFar holds the best OBSERVED FITNESS VALUE, and the step only compares it with the
--      constant -n to choose a mutation direction. No pair/edge set, adjacency, or per-vertex coverage
--      information is stored, no probe queries are issued, and nextQuery is always a SAMPLE — an
--      independent per-bit random mask XORed onto the best-so-far — never the output of a solver.
--   DRIFT STORY:
--      what the potential should MEASURE: the fitness shortfall of the best-so-far from the optimal
--         fitness (normalised into [0,1]), forced to 0 exactly when the current query is fitness-maximal
--         (e.g. "0 if query is optimal, otherwise a positive normalised shortfall of bestSoFar"), so it
--         falls because the anchor point gets BETTER.
--      which STATE COMPONENT the potential should read: bestSoFar and bestFitnessSoFar [LEARNED]
--         (plus the query, only for the opt-iff clause).
--      update statement: bestSoFar/bestFitnessSoFar are replaced by the last query and its fitness f
--         exactly when f ≥ bestFitnessSoFar (elitist), so the shortfall never increases (Worsen can be
--         ∅ up to the query-optimality clause); the regime bit (bestFitnessSoFar ≥ -n) is recomputed
--         from the updated value each step.
--      drift story: at any non-optimal best-so-far there is a single-bit improving flip in the
--         direction the regime favours. Covered regime (no uncovered pair): the best is a cover that is
--         not of minimum size, hence by property_m (obj_property_m) not ¬-minimal — some 1-bit can be
--         cleared keeping every pair covered, raising F by 1. Uncovered regime: some pair has both
--         endpoints 0; setting one endpoint to 1 lowers card_p by ≥ 1 and raises onemax by 1, raising F
--         by ≥ n. That flip is drawn with the high rate 1/(n+1) and all other bits stay put with
--         probability ≥ (1-1/(n+1))^n (1-1/(n+1)²)^n ≥ ~1/e, so pGood = Θ(1/n) instead of 2⁻ⁿ; the Jump
--         set (mask = xor of bestSoFar with a fixed optimum) has mass ≥ lo^n > 0 at every state.
--      what could make it FAIL: (1) ε, not p, is the weak factor: a fitness-shortfall potential must be
--         normalised by the fitness range ≈ (n+1)·|E| + n = Θ(n³), and in the COVERED regime an improving
--         move gains only 1 fitness unit, so a naive normalised-shortfall potential gives ε = Θ(1/n³) and
--         ε·p = Θ(1/n⁴); a potential that weights the covered-regime (onemax) phase separately from the
--         uncovered-regime (card_p) phase is needed to get ε = Θ(1/n) per phase. (2) Worst p is at a
--         covered, non-minimum best-so-far with exactly ONE removable vertex and many 1-bits: only one
--         specific 1→0 flip improves, each of the other k-1 one-bits must stay (factor (1-1/(n+1))^{k-1}),
--         so pGood ≈ 1/(e(n+1)) — the asymmetry saves only the 0-bit factor there. (3) The regime
--         threshold -n uses the penalty weight n+1 of THIS objective; on a card with a different penalty
--         scale the regime test would be wrong and the "wrong-direction" rate 1/(n+1)² would become the
--         ONLY route to improvement, collapsing p to Θ(1/n²). (4) The query-optimality clause of the
--         potential: the potential must be 0 iff the QUERY (not the best) is optimal, so states whose
--         best is optimal but whose query is not must be handled via the Jump set / opt-iff, not drift.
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
  let (cb, cbf) :=
    if isInitialised then
      (if fx' ≥ fx then (x', fx') else (x, fx))
    else
      (x', fx')
  let hi : ENNReal := 1 / ((n:ENNReal) + 1)
  let lo : ENNReal := 1 / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
  let rates : Fin n → ENNReal :=
    if cbf ≥ -(n:ℝ) then
      (fun i => if getBit cb i then hi else lo)
    else
      (fun i => if getBit cb i then lo else hi)
  let nextQuery := xorBitstring cb (rand_bits_of_rand2_vec n rates rand)
  (nextQuery, true, cb, cbf)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  all_goals (
    have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
        Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
      intro f g hf hg
      exact (measurable_of_countable
        (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp
        (Measurable.prod (f := fun a => (f a, g a)) hf hg)
    refine hxor ?_ ?_)
  · measurable_tuple
  · refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_
    · measurable_tuple
      all_goals try (refine (measurable_getBit _).comp ?_ <;> measurable_tuple)
      all_goals try measurable_proj
    · measurable_proj

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, best, fbest⟩ := state
  refine ⟨rand_of_bitstring n (xorBitstring q x), fbest, ?_⟩
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  cases isInit
  all_goals
    simp only [algorithm1_query, algorithm1_step, ge_iff_le, le_refl, if_true, if_false,
      Bool.false_eq_true, reduceIte]
    rw [rand_inverse_vec]
    all_goals first
      | exact xor_bitstring_xxy _ _
      | (simp only [xor_bitstring_xxy]; done)
      | (intro i
         split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
      | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  obtain ⟨q, isInit, best, fbest⟩ := state
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  have key : ∀ c : Bitstring n,
      xorBitstring c (all_zeros_bitstring n) ≠ xorBitstring c (all_ones_bitstring n) := by
    intro c h
    apply all_ones_ne_all_zeros n
    have h2 := congrArg (xorBitstring c) h
    rw [xor_bitstring_xxy, xor_bitstring_xxy] at h2
    exact h2.symm
  simp only [algorithm1_query, algorithm1_step]
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i
       split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
    | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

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
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  simp only [algorithm1_query, algorithm1_step, algorithm1_init, Bool.false_eq_true,
    if_false, reduceIte]
  rw [rand_inverse' n (all_zeros_bitstring n), rand_inverse' n (all_ones_bitstring n)]
  rw [rand_inverse_vec]
  all_goals first
    | (intro h
       have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
       generalize (instDecidableEqBool false true) = d at h0
       cases d <;> simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h0)
    | (intro i
       split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
    | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  have H : ∀ (y q : Bitstring n) (b : Bool) (best : Bitstring n) (fb f : ℝ),
      algorithm1_step n (rand_of_bitstring n y, (q, b, best, fb), f) =
        (xorBitstring (if b then (if f ≥ fb then q else best) else q) y, true,
         (if b then (if f ≥ fb then q else best) else q),
         (if b then (if f ≥ fb then f else fb) else f)) := by
    intro y q b best fb f
    simp only [algorithm1_step]
    rw [rand_inverse_vec]
    all_goals first
      | (cases b <;> split_ifs <;> rfl)
      | (cases b <;> by_cases hc : f ≥ fb <;>
           simp only [hc, if_true, if_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
      | (intro i
         split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
      | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)
  have hinit : algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)) =
      (all_ones_bitstring n, false, all_zeros_bitstring n, 0) := by
    rw [algorithm1_init, rand_inverse']
  refine ⟨algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0),
    ReachableState.next _ _ (ReachableState.base _),
    rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
    1, -1, 5, ?_⟩
  rw [hinit]
  simp only [H]
  intro h
  have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
  norm_num [algorithm1_query, getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h0

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  exact Bool.noConfusion h2

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := by infer_instance

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := by infer_instance

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by infer_instance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by infer_instance

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by infer_instance

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  refine Measurable.prod (f := fun rand =>
    (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, (0:ℝ))) ?_ ?_
  · exact measurable_rand_bits_of_rand2 n (1/2)
  · exact measurable_const

-- ==================== Stage 10 ====================
lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  exact measurable_fst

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
    ((algorithm1 n).step  = algorithm1_step n) := ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- Notation (used by all candidates). F := (problemClass n).F z. A state is s = (q, b, best, fb)
-- (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar). Define the SELECTED ANCHOR — exactly the
-- point algorithm1_step will anchor its next draw at when fed the true fitness F q (ReachableWith):
--     sel z s := if b then (if F q ≥ fb then q else best) else q.
-- Normaliser (instance-independent, depends on n only):
--     N n := ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2.
-- Range fact (to be proved from obj_F_eq; TRUE BUT NOT GIVEN): for every x,
--     -(((n:ℝ)+1) * card(Sym2 (Fin n)) + n) ≤ F z x ≤ 0,
-- because card_p n z.val x ≤ card z.G.edgeFinset (Finset.card_filter_le) ≤ card (Sym2 (Fin n))
-- (Finset.card_le_univ) and 0 ≤ onemax x ≤ n (onemax_lb / onemax_ub).
-- Invariant (Stage 2-style, by induction on ReachableWith): b = true → fb = F best. Base: init has
-- b = false. Next: the new state is (q', true, cb, cbf) with (cb, cbf) ∈ {(q, F q), (best, fb)}, and in
-- the second case the induction hypothesis gives fb = F best.
-- 
-- ════════ CANDIDATE 1 ════════
--   g z s = if (∀ y, F y ≤ F q) then 0 else (1 - F (sel z s)) / N n
--   state components read: q (query, for the opt-iff), b, best [LEARNED], fb [LEARNED].
--   R1 OPT-IFF: g z s ≤ 0 exactly when the query is fitness-maximal, because the non-optimal branch
--      is (1 - F sel)/N with 1 - F sel ≥ 1 (F ≤ 0) and N > 0, hence strictly positive.
--      (→) if g ≤ 0 then the else-branch is impossible (it is > 0), so the guard holds, i.e.
--          ∀ y, F y ≤ F q — exactly is_optimal (query s). Holds for EVERY s and every n (no 2 < n
--          needed: N ≥ 2 because the card term is ≥ 0).
--      (←) if the query is optimal the guard is true and g = 0.
--   R2 BOUNDS: 0 ≤ g since 1 - F sel ≥ 1 > 0 and N > 0. g ≤ 1 since 1 - F sel ≤ 1 + (n+1)·card(Sym2)
--      + n < N by the range fact above. Both hold for every s (sel is SOME bitstring, whatever b, fb).
--   R3 MEASURABILITY STYLE: for fixed z, g is a function of (q, b, best, fb). The real-valued leaves
--      are F z applied to a Bitstring projection (measurable_from_top / measurable_of_countable, since
--      Bitstring n is countable with ⊤ σ-algebra), composed with an atomic `if b` Bool guard and an
--      atomic real guard `F q ≥ fb` (Measurable.ite_ge); the opt guard depends on q only, so
--      `fun s => if (∀ y, F y ≤ F s.1) then 0 else h s` is `Measurable.ite` with the measurable set
--      (fun s => s.1) ⁻¹' {q | ∀ y, F y ≤ F q} (any set of Bitstring n is measurable). N is a constant.
--   R4 DRIFT COMPATIBILITY: the [LEARNED] pair (best, fb) is exactly what sel reads. Under
--      ReachableWith, the step's current_best IS sel z s (definitionally, since f = F q), and the
--      next state is (q', true, sel z s, F(sel z s)) (invariant). Hence
--        · NO WORSENING: sel of the next state is `if F q' ≥ F(sel s) then q' else sel s`, so
--          F(sel s') ≥ F(sel s) and g never increases from a non-optimal reachable state:
--          Worsen = BigWorsen = ∅.
--        · IMPROVEMENT by ≥ 1/N per good draw: if sel s is not optimal, there is a single bit v whose
--          flip raises F by ≥ 1 (covered regime F(sel) ≥ -n: card_p = 0, and by obj_property_m +
--          obj_optimality a non-minimum cover has a 1-bit v whose removal keeps property_q, F rises
--          by exactly 1; uncovered regime: some pair has both endpoints 0, setting one endpoint v to 1
--          lowers card_p by ≥ 1 and raises onemax by 1, F rises by ≥ n). The step draws exactly that
--          flip (mask = flipBit all_zeros v) with probability ≥ hi·(1-hi)^(n-1), because the regime
--          test F(sel) ≥ -n selects rate hi = 1/(n+1) for precisely the bit direction of v (1-bits in
--          the covered regime, 0-bits in the uncovered one) and every other bit stays with
--          probability ≥ 1 - hi. If sel s is already optimal (but q is not), mask = all_zeros makes
--          q' = sel s optimal, g drops to 0 ≥ 1/N. So ε1 ≈ 1/N = Θ(1/n³) and pGood1 ≈ 1/(e(n+1)).
--   R5 FINE-GRAINED: on problemWitness n (no pairs, F = -onemax), the state
--      s = (all_ones_bitstring n, false, all_zeros_bitstring n, 0) has non-optimal query (F = -n < 0
--      = F all_zeros), sel = all_ones, so g = (1 + n)/N with N = (n+1)·card(Sym2 (Fin n)) + n + 2 ≥
--      n + 2 > n + 1 > 0: strictly inside (0,1).
-- 
-- ════════ CANDIDATE 2 ════════
--   Critique of #1: ε1 = 1/N is Θ(1/n³) because the penalty weight n+1 times the maximal number of
--   pairs inflates the range, although only O(n) accepted improvements can ever occur in the covered
--   phase; the normaliser is dominated by the uncovered phase, where each improvement is actually
--   worth ≥ n fitness units.
--   g z s = if (∀ y, F y ≤ F q) then 0
--           else (1 + card_p n z.val (sel z s) + onemax (sel z s)) / (card(Sym2 (Fin n)) + n + 2)
--   state components read: q, b, best [LEARNED], fb [LEARNED].
--   R1: same argument as #1 (numerator ≥ 1, denominator > 0).
--   R2: card_p ≤ card(Sym2), onemax ≤ n.
--   R3: same leaves as #1 plus card_p/onemax of a Bitstring projection (functions out of a countable
--       discrete type).
--   R4: ε is Θ(1/n²) per improving step — BUT the numerator is NOT monotone in F: an accepted
--       multi-bit move with Δcard = -1, Δonemax = +k (k ≤ n) raises F by (n+1) - k > 0 yet raises the
--       numerator by k - 1. So Worsen ≠ ∅ and its mass (multi-flip draws, ≥ 2 bits at rate 1/(n+1))
--       must be shown ≤ p/2 and BigWorsen ≤ ε·p/4 — the latter fails (a 2-flip worsening draw has
--       probability Θ(1/n²) > ε·p/4 = Θ(1/n³)).
--   R5: as #1, g = (1 + n)/(card(Sym2)+n+2).
-- 
-- ════════ CANDIDATE 3 ════════
--   Critique of #1/#2: #2 gains a factor n in ε but loses monotonicity, which makes 10g/10h false;
--   #1 is monotone by construction. A structurally different option folds the QUERY into the
--   potential instead of the selected anchor.
--   g z s = if (∀ y, F y ≤ F q) then 0 else (1 - F q) / N n     (N as in #1)
--   state components read: q only (not [LEARNED]).
--   R1, R2, R5: as #1.
--   R4: FAILS the drift-story requirement: the query is a fresh sample, so after an improving draw the
--       NEXT query is again random around the anchor and g jumps up with probability Θ(1) (any draw
--       flipping a useful bit back): Worsen has mass Θ(1) > p/2. The [LEARNED] components do not
--       enter g at all, so the learned anchor cannot drive it down. Rejected.
-- 
-- RANKED SHORTLIST (passing R1–R5):
--   1. CANDIDATE 1 — monotone by construction (Worsen = BigWorsen = ∅ via the fb = F best
--      invariant), opt-iff trivial, bounds from card_p ≤ card(Sym2) and onemax ≤ n, drift ε1 = 1/N,
--      pGood1 = (1/(n+1))·(1 - 1/(n+1))^(n-1), pj1 = (1/((n+1)(n+1)))^n; ε1·pGood1 = Θ(n⁻⁴) ≫ 2⁻ⁿ.
--   2. CANDIDATE 2 — larger ε but non-monotone; BigWorsen mass bound fails; keep only as fallback.
--   (Candidate 3 fails R4.)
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
  @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z state.1)
    (Classical.propDecidable _) 0
    ((1 - (problemClass n).F z
        (if state.2.1 then
          (if (problemClass n).F z state.1 ≥ state.2.2.2 then state.1 else state.2.2.1)
        else state.1))
      / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2))
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have key : ∀ x : Bitstring n, 0 ≤ (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro x
    have hc0 : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have ho0 : (0:ℝ) ≤ (onemax x : ℝ) := by
      first
        | exact onemax_lb x
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n x
        | linarith [onemax_lb x]
        | linarith [onemax_lb n x]
        | (have h := onemax_lb x; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val x : ℝ) := mul_nonneg hn1 hc0
    apply div_nonneg
    · rw [obj_F_eq]
      linarith
    · positivity
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
  · rw [if_neg h]
    exact key _

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have key : ∀ x : Bitstring n, (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) ≤ 1 := by
    intro x
    have hc' : card_p n z.val x ≤ Fintype.card (Sym2 (Fin n)) := by
      unfold card_p
      exact (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)
    have hc : (card_p n z.val x : ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := by
      exact_mod_cast hc'
    have hon : (onemax x : ℝ) ≤ (n:ℝ) := by
      first
        | exact onemax_ub x
        | exact_mod_cast onemax_ub x
        | exact onemax_ub
        | exact_mod_cast onemax_ub
        | exact onemax_ub _
        | exact onemax_ub n x
        | exact_mod_cast onemax_ub n x
        | linarith [onemax_ub x]
        | linarith [onemax_ub n x]
        | (have h := onemax_ub x; exact_mod_cast h)
        | (have h := onemax_ub (n := n) x; exact_mod_cast h)
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hc hn1
    rw [div_le_one (by positivity), obj_F_eq]
    linarith
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
    norm_num
  · rw [if_neg h]
    exact key _

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have key : ∀ x : Bitstring n, 0 < (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro x
    have hc0 : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have ho0 : (0:ℝ) ≤ (onemax x : ℝ) := by
      first
        | exact onemax_lb x
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n x
        | linarith [onemax_lb x]
        | linarith [onemax_lb n x]
        | (have h := onemax_lb x; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val x : ℝ) := mul_nonneg hn1 hc0
    apply div_pos
    · rw [obj_F_eq]
      linarith
    · positivity
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => le_refl 0⟩
  · rw [if_neg h]
    constructor
    · intro hle
      exact absurd hle (not_le.mpr (key _))
    · intro h'
      exact absurd h' h

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0), ?_⟩
  have hnot : ¬ ∀ y, (problemClass n).F (problemWitness n) y ≤
      (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) := by
    intro h
    have h0 := h (all_zeros_bitstring n)
    rw [obj_witness_F_flip_zero, obj_witness_F] at h0
    first
      | (rw [onemax_all_zeros] at h0; norm_num at h0)
      | (simp [onemax_all_zeros] at h0; linarith)
      | (simp [onemax_all_zeros] at h0)
      | (have h1 : onemax (all_zeros_bitstring n) = 0 := (onemax_eq_zero_iff _).mpr rfl
         rw [h1] at h0; norm_num at h0)
  have hval : potential1_fun n (problemWitness n)
      (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0) =
      (1 - (-1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    unfold potential1_fun
    rw [if_neg hnot]
    rw [← obj_witness_F_flip_zero n]
    rfl
  rw [hval]
  have h1 : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1
  have hC : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) := by positivity
  constructor
  · apply div_pos
    · norm_num
    · positivity
  · rw [div_lt_one (by positivity)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  unfold potential1_fun
  apply Measurable.ite
  · exact measurable_fst (Set.to_countable {q : Bitstring n |
      ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q}).measurableSet
  · exact measurable_const
  · apply Measurable.div_const
    apply Measurable.const_sub
    refine (measurable_of_countable ((problemClass n).F z)).comp ?_
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        ((measurable_of_countable ((problemClass n).F z)).comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)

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
-- NOTATION (all sets/constants below are written with these abbreviations INLINED in Lean, since
-- auxiliary definitions are not extracted). F := (problemClass n).F z. For s : (algorithm1 n).State:
--   cb s  := if s.2.1 then (if F s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1
--   cbf s := if s.2.1 then (if F s.1 ≥ s.2.2.2 then F s.1 else s.2.2.2) else F s.1
--   hi := (1:ENNReal) / ((n:ENNReal) + 1),  lo := (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
--   R s : Fin n → ENNReal := if cbf s ≥ -(n:ℝ) then (fun i => if getBit (cb s) i then hi else lo)
--                                            else (fun i => if getBit (cb s) i then lo else hi)
--   mask s u := rand_bits_of_rand2_vec n (R s) u
-- These are EXACTLY the current_best / current_best_fitness / rates / sampler call that
-- algorithm1_step computes on input (u, s, F s.1) — the fitness fed under ReachableWith — so
--   algorithm1_step n (u, s, F s.1) = (xorBitstring (cb s) (mask s u), true, cb s, cbf s)   (STEP EQ).
--   N n := ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2.
-- Invariant INV (by induction on ReachableWith, NOT via ReachableState — it is false for arbitrary
-- fed fitness): s.2.1 = true → s.2.2.2 = F s.2.2.1. Consequence: cbf s = F (cb s) at every reachable s.
-- 
-- 1. RECALL.
--    g z s = if (∀ y, F y ≤ F s.1) then 0 else (1 - F (cb s)) / N n     (cb s is the potential's sel)
--    [LEARNED] components read: bestSoFar s.2.2.1 and bestFitnessSoFar s.2.2.2 (through cb s).
--    sampler: per-bit rand_bits_of_rand2_vec n (R s) u, XOR-composed with the anchor cb s.
-- 
-- 2. GOOD SET AND ε1.
--    Improving-bit predicate (β : Bool is the regime's favoured bit value):
--      Q x β v := F x + 1 ≤ F (flipBit x v) ∧ getBit x v = β
--    Target mask:
--      T s := if -(n:ℝ) ≤ cbf s then Tb (cb s) true else Tb (cb s) false, where
--      Tb x β := if (∃ v, Q x β v) then flipBit (all_zeros_bitstring n)
--                     (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => Q x β v))
--                else all_zeros_bitstring n
--    Good1 n z s = {u | rand_bits_of_rand2_vec n (R s) u = T s}
--    ε1 n = 1 / N n
--    WHY: take reachable s with g s > 0, so s.1 is not optimal and g s = (1 - F(cb s))/N.
--    By STEP EQ the new state is s' = (xorBitstring (cb s) (T s), true, cb s, cbf s), and by INV
--    cbf s = F(cb s).
--    (a) Then-branch (an improving bit v* = epsilon exists, Classical.epsilon_spec): new query
--        q' = xorBitstring (cb s) (flipBit zeros v*) = flipBit (cb s) v* with F q' ≥ F(cb s) + 1.
--        If q' is optimal, g s' = 0 ≤ g s - 1/N because 1 - F(cb s) ≥ 1 (F ≤ 0). Otherwise
--        cb s' = (if F q' ≥ cbf s then q' else cb s) = q', so g s' = (1 - F q')/N ≤ (1 - F(cb s) - 1)/N
--        = g s - 1/N.
--    (b) Else-branch (no improving bit in the favoured direction): then cb s is OPTIMAL. Covered
--        regime (-n ≤ F(cb s)): card_p (cb s) = 0 (a positive count forces F ≤ -(n+1)), so
--        property_q holds; if cb s were not optimal, obj_optimality gives a cover y with smaller
--        onemax, obj_property_m then refutes property_r (cb s), i.e. some v with getBit (cb s) v = true
--        keeps property_q after the flip, and F rises by exactly 1 — a Q-witness with β = true,
--        contradiction. Uncovered regime (F(cb s) < -n): card_p ≥ 1, pick an uncovered pair
--        e = s(a,b) (both bits false); flipping a covers e and uncovers nothing, so card_p drops by
--        ≥ 1 and onemax rises by 1: F rises by ≥ n ≥ 1 — a Q-witness with β = false, contradiction.
--        So cb s is optimal, T s = zeros, q' = xorBitstring (cb s) zeros = cb s is optimal and
--        g s' = 0 ≤ g s - 1/N.
--    WORST CASE: a covered, non-minimum anchor with exactly one removable vertex (the only good
--    draw is that single 1→0 flip); ε1 = 1/N is attained there (F rises by exactly 1).
-- 
-- 3. pGood1.
--    pGood1 n = (1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)
--    COMPUTATION (no invariant, no problem theory needed): by prob_rand_bits_vec_of_unif3_toReal,
--    P[mask = T s] = ∏ i, (if getBit (T s) i then (R s i).toReal else 1 - (R s i).toReal).
--    Every rate is hi or lo, hi.toReal = 1/(n+1), lo.toReal = 1/((n+1)(n+1)) ≤ hi.toReal, so every
--    "stay" factor 1 - r_i ≥ n/(n+1).
--    · T s = flipBit zeros v*: the factor at v* is (R s v*).toReal = hi.toReal = 1/(n+1), because
--      v* satisfies getBit (cb s) v* = β with β = true exactly when cbf s ≥ -n — which is exactly
--      the case split in R s that assigns hi (covered: 1-bits get hi; uncovered: 0-bits get hi).
--      The other n-1 factors are ≥ n/(n+1) (Finset.mul_prod_erase + Finset.prod_le_prod +
--      Finset.prod_const, card (univ.erase v*) = n - 1). Product ≥ pGood1 n.
--    · T s = zeros: product = ∏ (1 - r_i) ≥ (n/(n+1))^n = (n/(n+1))·(n/(n+1))^(n-1) ≥ pGood1 n since
--      n/(n+1) ≥ 1/(n+1).
--    Holds at EVERY state (reachable or not); the per-index hps side condition (R s i).toReal ∈ [0,1]
--    is ENNReal.toReal_nonneg plus hi, lo < 1.
-- 
-- 4. NEGATIVE SETS.
--    Can g increase from a reachable non-optimal s? NO. By STEP EQ + INV, cb s' = (if F q' ≥ F(cb s)
--    then q' else cb s), so F(cb s') ≥ F(cb s), hence g s' ∈ {0, (1 - F(cb s'))/N} ≤ (1 - F(cb s))/N = g s.
--    Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--    One-line fact for 10g: "a draw that increases g would contradict F(cb s') ≥ F(cb s), which is the
--    elitist selection `if F q' ≥ cbf s then q' else cb s` together with INV (cbf s = F (cb s))."
-- 
-- 5. JUMP SET AND pj1.
--    xstar := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, F y ≤ F x)
--    (an optimum exists: Bitstring n is finite — it injects into Fin n → Bool via getBit,
--    bitstring_ext_iff — so Set.exists_max_image on Set.univ gives one; epsilon_spec picks it).
--    Jump1 n z s = {u | rand_bits_of_rand2_vec n (R s) u = xorBitstring (cb s) xstar}
--    pj1 n = (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)      (0 < pj1 < 1 since the base is in (0,1)
--                                                            and n ≥ 1)
--    WHY g = 0: by STEP EQ the new query is xorBitstring (cb s) (xorBitstring (cb s) xstar) = xstar
--    (xor_bitstring_xxy), which is optimal, so the guard of g holds and g s' = 0. No invariant needed.
--    WHY mass ≥ pj1 at EVERY reachable state (F2): every factor of the product is ≥ lo.toReal =
--    1/((n+1)(n+1)): a "flip" factor is hi.toReal or lo.toReal, both ≥ lo.toReal; a "stay" factor is
--    ≥ 1 - hi.toReal = n/(n+1) ≥ 1/((n+1)(n+1)). Finset.prod_le_prod + prod_const + Finset.card_fin.
--    This holds for ALL states: R s is recomputed from constants each step.
-- 
-- 6. SPEEDUP CERTIFICATE.
--    ε1 n * pGood1 n = (1/N n) · (1/(n+1)) · (n/(n+1))^(n-1).
--    Lower bound: Fintype.card (Sym2 (Fin n)) ≤ n·n (Sym2.mk is a surjection from Fin n × Fin n,
--    Fintype.card_le_of_surjective), so N n ≤ (n+1)n² + n + 2 ≤ (n+1)³; Bernoulli
--    (one_add_mul_le_pow with a = -1/(n+1), m = n-1) gives (n/(n+1))^(n-1) ≥ 1 - (n-1)/(n+1) = 2/(n+1).
--    Hence ε1·pGood1 ≥ 2/(n+1)⁵.
--    With ε0 n · p0 n = 2⁻ⁿ take δ = 1 and n0 = 23: (1+1)·2⁻ⁿ < 2/(n+1)⁵ ⟺ (n+1)⁵ < 2ⁿ, which holds for
--    all n ≥ 23 (crossover: n = 22 fails, 23⁵ = 6436343 > 4194304 = 2²²; n = 23 holds, 24⁵ = 7962624
--    < 8388608 = 2²³).
--    This IS a polynomial-vs-exponential inequality: induction on n ≥ 23, base case n = 23 by
--    norm_num, step (k+1)⁵ ≤ 2k⁵ for k = n+1 ≥ 24 (since k⁵ ≥ 24k⁴ ≥ 5k⁴ + 10k³ + 10k² + 5k + 1).
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good1 and Jump1 — idiom (iii): measurableSet_eq_fun_of_countable with the draw side
--         measurable_rand_bits_of_rand2_vec_joint (rates R measurable in the state as in Stage 1c) and
--         the state side a function of cb (and, for Good1, the real guard -n ≤ cbf via
--         Measurable.ite / measurableSet_le) composed with countable-domain maps
--         (measurable_of_countable). Worsen1, BigWorsen1 — idiom (i) MeasurableSet.const False / ∅.
--    10f: INV (fb = F best when initialised), proved by induction on the ReachableWith hypothesis
--         directly (it does NOT follow from ReachableState, which allows arbitrary fed fitness); plus
--         STEP EQ (unfold algorithm1_step, rand-independent selection) and the problem lemmas
--         obj_F_eq, obj_optimality, obj_property_m for the else-branch.
--    10h: prob_rand_bits_vec_of_unif3_toReal; hps from ENNReal.toReal_nonneg and hi, lo < 1
--         (ENNReal.div_lt_of_lt_mul), rates are constants recomputed each step (no clamp invariant).
--    10i: prob_rand_bits_vec_of_unif3_toReal again; uniform bound lo^n valid at every state, no
--         invariant needed.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1 (n : PNat) : ℝ :=
  1 / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)

noncomputable def pGood1 (n : PNat) : ℝ :=
  (1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)

noncomputable def pj1 (n : PNat) : ℝ :=
  (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hC : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  apply div_pos one_pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  exact mul_pos (div_pos one_pos (by linarith)) (pow_pos (div_pos hn (by linarith)) _)

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  exact pow_pos (div_pos one_pos (by nlinarith)) _

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hb0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hb1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 := by
    rw [div_lt_one (by nlinarith)]
    nlinarith
  have hk : (n:ℕ) ≠ 0 := by have := n.pos; omega
  first
    | exact pow_lt_one₀ hb0 hb1 hk
    | exact pow_lt_one hb0 hb1 hk
    | exact (pow_lt_one_iff_of_nonneg hb0 hk).mpr hb1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- polynomial beats exponential, in ℕ
  have hpowN : ∀ k : ℕ, 24 ≤ k → (k + 1) ^ 5 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h0 : 25 ≤ k + 1 := by omega
      have h1 : 25 * (k + 1) ≤ (k + 1) ^ 2 := by
        calc 25 * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 2 := by ring
      have h2 : 25 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by
        calc 25 * (k + 1) ^ 2 ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 3 := by ring
      have h3 : 25 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by
        calc 25 * (k + 1) ^ 3 ≤ (k + 1) * (k + 1) ^ 3 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 4 := by ring
      have h4 : 25 * (k + 1) ^ 4 ≤ (k + 1) ^ 5 := by
        calc 25 * (k + 1) ^ 4 ≤ (k + 1) * (k + 1) ^ 4 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 5 := by ring
      have hstep : (k + 1 + 1) ^ 5 ≤ 2 * (k + 1) ^ 5 := by nlinarith
      calc (k + 1 + 1) ^ 5 ≤ 2 * (k + 1) ^ 5 := hstep
        _ < 2 * 2 ^ k := by linarith
        _ = 2 ^ (k + 1) := by ring
  refine ⟨1, by norm_num, 23, ?_⟩
  intro n hn
  unfold ε0 p0
  have hp : (punif_n n).toReal = ((2:ℝ) ^ (n:ℕ))⁻¹ := by
    have h2 : ((2:ENNReal)⁻¹).toReal = (2:ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv]
      norm_num
    first
      | (unfold punif_n; simp; rw [h2, inv_pow])
      | (unfold punif_n; simp only [ENNReal.toReal_pow, one_div, h2, inv_pow])
      | (unfold punif_n; simp [h2, inv_pow])
      | (simp [punif_n, h2, inv_pow])
      | (simp [punif_n]; rw [h2, inv_pow])
      | (unfold punif_n; simp [ENNReal.toReal_pow, ENNReal.toReal_inv, one_div, inv_pow])
  have hn' : (23:ℕ) < (n:ℕ) := by exact_mod_cast hn
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hpow : ((n:ℝ) + 1) ^ 5 < (2:ℝ) ^ (n:ℕ) := by
    have h := hpowN (n:ℕ) (by omega)
    exact_mod_cast h
  have hsurj : Function.Surjective (fun p : Fin n × Fin n => Sym2.mk p) := by
    first
      | exact fun s => Quot.exists_rep s
      | (intro s
         refine Sym2.ind (fun a b => ?_) s
         exact ⟨(a, b), rfl⟩)
      | (intro s
         induction s using Sym2.ind with
         | _ a b => exact ⟨(a, b), rfl⟩)
  have hC' : Fintype.card (Sym2 (Fin n)) ≤ (n:ℕ) * (n:ℕ) := by
    have h := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hC : (Fintype.card (Sym2 (Fin n)) : ℝ) ≤ (n:ℝ) * (n:ℝ) := by exact_mod_cast hC'
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2 := by positivity
  have hNle : ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2 ≤ ((n:ℝ) + 1) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
    nlinarith [hm, hn1, sq_nonneg (n:ℝ)]
  -- Bernoulli
  have hB : 2 / ((n:ℝ) + 1) ≤ ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) := by
    have ha1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have ha : (-2:ℝ) ≤ -(1 / ((n:ℝ) + 1)) := by linarith
    have h := one_add_mul_le_pow ha ((n:ℕ) - 1)
    have heq : (n:ℝ) / ((n:ℝ) + 1) = 1 + -(1 / ((n:ℝ) + 1)) := by
      field_simp
    have hm : (((n:ℕ) - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub n.pos]
      simp
    rw [heq]
    calc 2 / ((n:ℝ) + 1) = 1 + (((n:ℕ) - 1 : ℕ) : ℝ) * -(1 / ((n:ℝ) + 1)) := by
          rw [hm]
          field_simp
          ring
      _ ≤ (1 + -(1 / ((n:ℝ) + 1))) ^ ((n:ℕ) - 1) := h
  have key : 2 / ((n:ℝ) + 1) ^ 5 ≤ ε1 n * pGood1 n := by
    unfold ε1 pGood1
    calc 2 / ((n:ℝ) + 1) ^ 5
        = (1 / ((n:ℝ) + 1) ^ 3) * ((1 / ((n:ℝ) + 1)) * (2 / ((n:ℝ) + 1))) := by
          field_simp
          ring
      _ ≤ (1 / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) *
            ((1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)) := by
          apply mul_le_mul (one_div_le_one_div_of_le hN hNle)
            (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity) (by positivity)
  rw [hp]
  have h3 : (1:ℝ) / (2:ℝ) ^ (n:ℕ) < 1 / ((n:ℝ) + 1) ^ 5 :=
    one_div_lt_one_div_of_lt (by positivity) hpow
  have h4 : (1 + 1 : ℝ) * (1 * ((2:ℝ) ^ (n:ℕ))⁻¹) = 2 * (1 / (2:ℝ) ^ (n:ℕ)) := by ring
  rw [h4]
  calc 2 * (1 / (2:ℝ) ^ (n:ℕ)) < 2 * (1 / ((n:ℝ) + 1) ^ 5) := by linarith
    _ = 2 / ((n:ℝ) + 1) ^ 5 := by ring
    _ ≤ ε1 n * pGood1 n := key

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (if (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) ≥ -(n:ℝ) then
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / ((n:ENNReal) + 1)
            else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))
       else
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
            else (1:ENNReal) / ((n:ENNReal) + 1)))
      u =
    @ite (Bitstring n)
      (∃ v : Fin n,
        (problemClass n).F z (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤
          (problemClass n).F z (flipBit (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧
        getBit (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v =
          (if -(n:ℝ) ≤ (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) then true else false))
      (Classical.propDecidable _)
      (flipBit (all_zeros_bitstring n)
        (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
          (problemClass n).F z (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤
            (problemClass n).F z (flipBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧
          getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v =
            (if -(n:ℝ) ≤ (if s.2.1 then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
              else (problemClass n).F z s.1) then true else false))))
      (all_zeros_bitstring n) }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (if (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) ≥ -(n:ℝ) then
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / ((n:ENNReal) + 1)
            else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))
       else
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
            else (1:ENNReal) / ((n:ENNReal) + 1)))
      u =
    xorBitstring (if s.2.1 then
        (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)
      (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hFm : Measurable ((problemClass n).F z) := measurable_of_countable _
  have hfst : Measurable (Prod.fst : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) →
      (algorithm1 n).State) := measurable_fst
  have hcb : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcbf : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ ?_ ?_) ?_
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact hFm.comp measurable_fst
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
    · exact hFm.comp measurable_fst
  have hdraw : ∀ (hiR loR : ENNReal), Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (if (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) q.1 ≥ -(n:ℝ) then
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then hiR else loR)
        else
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then loR else hiR))
        q.2) := by
    intro hiR loR
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le measurable_const (hcbf.comp measurable_fst)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
  have hβ : Measurable (fun s : (algorithm1 n).State =>
      if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false) :=
    Measurable.ite (measurableSet_le measurable_const hcbf) measurable_const measurable_const
  have hT := (measurable_of_countable (fun p : Bitstring n × Bool =>
          @ite (Bitstring n)
            (∃ v : Fin n, (problemClass n).F z p.1 + 1 ≤ (problemClass n).F z (flipBit p.1 v) ∧ getBit p.1 v = p.2)
            (Classical.propDecidable _)
            (flipBit (all_zeros_bitstring n)
              (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
                (problemClass n).F z p.1 + 1 ≤ (problemClass n).F z (flipBit p.1 v) ∧ getBit p.1 v = p.2)))
            (all_zeros_bitstring n))).comp
      ((Measurable.prod (f := fun s : (algorithm1 n).State =>
          ((if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) hcb hβ).comp hfst)
  exact measurableSet_eq_fun_of_countable (hdraw ((1:ENNReal) / ((n:ENNReal) + 1)) ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))) hT

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | (simp only [Worsen1, Set.mem_empty_iff_false, Set.setOf_false]; exact MeasurableSet.empty)
    | simp [Worsen1]

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | (simp only [BigWorsen1, Set.mem_empty_iff_false, Set.setOf_false]; exact MeasurableSet.empty)
    | simp [BigWorsen1]

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hFm : Measurable ((problemClass n).F z) := measurable_of_countable _
  have hfst : Measurable (Prod.fst : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) →
      (algorithm1 n).State) := measurable_fst
  have hcb : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcbf : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ ?_ ?_) ?_
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact hFm.comp measurable_fst
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
    · exact hFm.comp measurable_fst
  have hdraw : ∀ (hiR loR : ENNReal), Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (if (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) q.1 ≥ -(n:ℝ) then
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then hiR else loR)
        else
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then loR else hiR))
        q.2) := by
    intro hiR loR
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le measurable_const (hcbf.comp measurable_fst)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
  have hT := (measurable_of_countable (fun x : Bitstring n => xorBitstring x
      (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)))).comp (hcb.comp hfst)
  exact measurableSet_eq_fun_of_countable (hdraw ((1:ENNReal) / ((n:ENNReal) + 1)) ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))) hT

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  -- ── generic facts ──
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hon : ∀ w : Bitstring n, onemax w ≤ (n:ℝ) := by
    intro w
    first
        | exact onemax_ub w
        | exact_mod_cast onemax_ub w
        | exact onemax_ub
        | exact_mod_cast onemax_ub
        | exact onemax_ub _
        | exact onemax_ub n w
        | exact_mod_cast onemax_ub n w
        | linarith [onemax_ub w]
        | linarith [onemax_ub n w]
        | (have h := onemax_ub w; exact_mod_cast h)
        | (have h := onemax_ub (n := n) w; exact_mod_cast h)
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have hxz : ∀ c : Bitstring n, xorBitstring c (all_zeros_bitstring n) = c := by
    intro c
    apply (bitstring_ext_iff _ _).mp
    intro i
    simp [getBit_xorBitstring, getBit_all_zeros]
  have hxf : ∀ (c : Bitstring n) (v : Fin n),
      xorBitstring c (flipBit (all_zeros_bitstring n) v) = flipBit c v := by
    intro c v
    apply (bitstring_ext_iff _ _).mp
    intro i
    by_cases hiv : v = i
    · subst hiv
      simp [getBit_xorBitstring, getBit_flipBit_same, getBit_all_zeros]
    · rw [getBit_xorBitstring, getBit_flipBit_ne _ _ _ hiv, getBit_flipBit_ne _ _ _ hiv,
        getBit_all_zeros]
      simp
  have hspec : ∀ (P : Fin n → Prop) (inst : Nonempty (Fin n)), (∃ v, P v) →
      P (@Classical.epsilon (Fin n) inst P) := fun P inst h => Classical.epsilon_spec h
  -- ── step equation ──
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  -- ── invariant: stored fitness is the fitness of the stored best ──
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  -- ── problem lemma: no favoured improving bit ⇒ the anchor is optimal ──
  have hard : ∀ (x : Bitstring n) (c : ℝ), c = (problemClass n).F z x →
      (¬ ∃ v : Fin n, (problemClass n).F z x + 1 ≤ (problemClass n).F z (flipBit x v) ∧
          getBit x v = (if -(n:ℝ) ≤ c then true else false)) →
      ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
    intro x c hc hno
    subst hc
    by_cases hcov : -(n:ℝ) ≤ (problemClass n).F z x
    · rw [if_pos hcov] at hno
      have hcard : card_p n z.val x = 0 := by
        by_contra hne
        have h1' : 1 ≤ card_p n z.val x := Nat.one_le_iff_ne_zero.mpr hne
        have h1 : (1:ℝ) ≤ (card_p n z.val x : ℝ) := by exact_mod_cast h1'
        have hm := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)
        rw [obj_F_eq] at hcov
        linarith [ho0 x]
      have hqx : property_q n z.val x := by
        unfold property_q
        intro e he
        by_contra hne
        have hmem : e ∈ z.val.G.edgeFinset.filter (fun e => ¬ property_p n x e) :=
          Finset.mem_filter.mpr ⟨he, hne⟩
        have h0 := Finset.card_eq_zero.mp hcard
        rw [h0] at hmem
        exact Finset.not_mem_empty _ hmem
      rw [obj_optimality]
      refine ⟨hqx, ?_⟩
      intro y hy
      by_contra hlt
      push_neg at hlt
      have hnotr : ¬ property_r n z.val x :=
        fun hr => absurd (obj_property_m n z x hr y hy) (not_le.mpr hlt)
      unfold property_r at hnotr
      push_neg at hnotr
      obtain ⟨v, hv1, hv2⟩ := hnotr hqx
      apply hno
      refine ⟨v, ?_, hv1⟩
      have hcard' : card_p n z.val (flipBit x v) = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro e he hne
        exact hne (hv2 e he)
      rw [obj_F_eq, obj_F_eq, hcard, hcard', onemax_flipBit_of_true x v hv1]
      push_cast
      linarith
    · rw [if_neg hcov] at hno
      push_neg at hcov
      have hcard : 0 < card_p n z.val x := by
        rcases Nat.eq_zero_or_pos (card_p n z.val x) with h00 | hp
        · exfalso
          rw [obj_F_eq, h00] at hcov
          push_cast at hcov
          linarith [hon x, ho0 x]
        · exact hp
      obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_filter] at he
      obtain ⟨heE, hnp⟩ := he
      unfold property_p at hnp
      have hexa : ∃ a, a ∈ e := by
        first
          | (obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
             exact ⟨a, Sym2.mem_mk_left a b⟩)
          | (induction e using Sym2.ind with
             | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩)
      obtain ⟨a, ha⟩ := hexa
      have hxa : getBit x a = false := by
        by_contra hne
        apply hnp
        exact ⟨a, ha, by simpa using hne⟩
      exfalso
      apply hno
      refine ⟨a, ?_, hxa⟩
      have hlt' : card_p n z.val (flipBit x a) < card_p n z.val x := by
        unfold card_p
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨e, ?_, ?_⟩
        · intro e' he'
          simp only [Finset.mem_filter, property_p] at he' ⊢
          refine ⟨he'.1, ?_⟩
          rintro ⟨w, hw, hwx⟩
          apply he'.2
          refine ⟨w, hw, ?_⟩
          have hwa : a ≠ w := by
            rintro rfl
            rw [hxa] at hwx
            exact Bool.false_ne_true hwx
          rw [getBit_flipBit_ne x a w hwa]
          exact hwx
        · simp only [Finset.mem_filter, property_p]
          exact ⟨heE, hnp⟩
        · simp only [Finset.mem_filter, property_p, not_and, not_not]
          intro _
          exact ⟨a, ha, by simp [getBit_flipBit_same, hxa]⟩
      have hlt2 : card_p n z.val (flipBit x a) + 1 ≤ card_p n z.val x := hlt'
      have hlt3 : (card_p n z.val (flipBit x a) : ℝ) + 1 ≤ (card_p n z.val x : ℝ) := by
        exact_mod_cast hlt2
      have hm := mul_le_mul_of_nonneg_left hlt3 (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)
      rw [obj_F_eq, obj_F_eq, onemax_flipBit_of_false x a hxa]
      nlinarith [hm, hn1]
  -- ── potential evaluations ──
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  -- ── main argument ──
  intro s hreach hpos u hu
  have hpos' : 0 < potential1_fun n z s := hpos
  have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
    intro h
    have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
    linarith
  have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    unfold potential1_fun
    exact if_neg hq_notopt
  have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
    have hinv := inv s hreach
    split_ifs with h1 h2 <;> first | rfl | exact hinv h1
  have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
      (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
  show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
    ≤ potential1_fun n z s - ε1 n
  rw [hst, hgs]
  have hu' : rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u =
      @ite (Bitstring n) (∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) (Classical.propDecidable _)
        (flipBit (all_zeros_bitstring n) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) (all_zeros_bitstring n) := hu
  by_cases hex : ∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)
  · rw [if_pos hex] at hu'
    have hv := (hspec _ ⟨⟨0, n.pos⟩⟩ hex).1
    rw [hu', hxf]
    refine le_trans (hle' _ _ _) ?_
    have hge : (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) := by
      linarith [hCF, hv]
    rw [if_pos hge]
    unfold ε1
    rw [div_sub_div_same]
    first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith)
      | (rw [div_le_div_iff_of_pos_right hN]; linarith)
      | (rw [div_le_div_right hN]; linarith)
  · rw [if_neg hex] at hu'
    rw [hu', hxz]
    rw [hopt' _ _ _ (hard _ _ hCF hex)]
    unfold ε1
    rw [div_sub_div_same]
    refine div_nonneg ?_ hN.le
    linarith [hF0 (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)]

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have nonincr : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have hpos' : 0 < potential1_fun n z s := hpos
    have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
      intro h
      have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
      linarith
    have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
      unfold potential1_fun
      exact if_neg hq_notopt
    have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
      have hinv := inv s hreach
      split_ifs with h1 h2 <;> first | rfl | exact hinv h1
    have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
        (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
    show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      ≤ potential1_fun n z s
    rw [hst, hgs]
    refine le_trans (hle' _ _ _) ?_
    by_cases hge : (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)
    · rw [if_pos hge]
      have hFC : (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) ≤ (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) :=
        le_trans (le_of_eq hCF.symm) hge
      first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith [hFC])
      | (rw [div_le_div_iff_of_pos_right hN]; linarith [hFC])
      | (rw [div_le_div_right hN]; linarith [hFC])
    · rw [if_neg hge]
  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr (nonincr s hreach hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have nonincr : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have hpos' : 0 < potential1_fun n z s := hpos
    have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
      intro h
      have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
      linarith
    have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
      unfold potential1_fun
      exact if_neg hq_notopt
    have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
      have hinv := inv s hreach
      split_ifs with h1 h2 <;> first | rfl | exact hinv h1
    have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
        (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
    show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      ≤ potential1_fun n z s
    rw [hst, hgs]
    refine le_trans (hle' _ _ _) ?_
    by_cases hge : (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)
    · rw [if_pos hge]
      have hFC : (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) ≤ (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) :=
        le_trans (le_of_eq hCF.symm) hge
      first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith [hFC])
      | (rw [div_le_div_iff_of_pos_right hN]; linarith [hFC])
      | (rw [div_le_div_right hN]; linarith [hFC])
    · rw [if_neg hge]
  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr (nonincr s hreach hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  have hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hexm : ∃ x : Bitstring n, ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := Finite.exists_max _
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) := Classical.epsilon_spec hexm
  intro s hreach u hu
  have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
      (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
  show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0
  rw [hst]
  have hu' : rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u = xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) := hu
  rw [hu', xor_bitstring_xxy]
  exact hopt' _ _ _ hopt

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hhiR : ((1:ENNReal) / ((n:ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [ENNReal.toReal_div]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_add])
  have htoR : ((n:ENNReal) + 1).toReal = (n:ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  have hloR : ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    first
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, htoR]; simp)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add])
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]; simp)
  have hlohi : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / ((n:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hhi1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hrate : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / ((n:ℝ) + 1) ∨
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    intro c x i
    by_cases hc : c ≥ -(n:ℝ)
    · rw [if_pos hc]
      cases getBit x i
      · right; simpa using hloR
      · left; simpa using hhiR
    · rw [if_neg hc]
      cases getBit x i
      · left; simpa using hhiR
      · right; simpa using hloR
  have hstay : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal := by
    intro c x i
    have e1 : (n:ℝ) / ((n:ℝ) + 1) = 1 - 1 / ((n:ℝ) + 1) := by field_simp
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hle1 : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n), ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ≤ 1 := by
    intro c x i
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hvrate : ∀ (c : ℝ) (x : Bitstring n) (v : Fin n),
      getBit x v = (if -(n:ℝ) ≤ c then true else false) →
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) v).toReal = 1 / ((n:ℝ) + 1) := by
    intro c x v h
    by_cases hc : -(n:ℝ) ≤ c
    · have hc' : c ≥ -(n:ℝ) := hc
      rw [if_pos hc] at h
      rw [if_pos hc']
      simpa [h] using hhiR
    · have hc' : ¬ c ≥ -(n:ℝ) := hc
      rw [if_neg hc] at h
      rw [if_neg hc']
      simpa [h] using hhiR
  have prod1 : ∀ (r : Fin n → ℝ) (v : Fin n), (∀ i, (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - r i) →
      r v = 1 / ((n:ℝ) + 1) →
      pGood1 n ≤ ∏ i, (if getBit (flipBit (all_zeros_bitstring n) v) i then r i else 1 - r i) := by
    intro r v hst hrv
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have h1 : (if getBit (flipBit (all_zeros_bitstring n) v) v then r v else 1 - r v) =
        1 / ((n:ℝ) + 1) := by
      simp [getBit_flipBit_same, getBit_all_zeros, hrv]
    have h2 : ∀ i ∈ Finset.univ.erase v,
        (if getBit (flipBit (all_zeros_bitstring n) v) i then r i else 1 - r i) = 1 - r i := by
      intro i hi
      have hne : v ≠ i := fun h => (Finset.ne_of_mem_erase hi) h.symm
      rw [getBit_flipBit_ne _ _ _ hne, getBit_all_zeros]
      simp
    rw [h1, Finset.prod_congr rfl h2]
    have hc : (Finset.univ.erase v).card = (n:ℕ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have h3 : ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) ≤ ∏ i ∈ Finset.univ.erase v, (1 - r i) := by
      have h := Finset.prod_le_prod (s := Finset.univ.erase v)
        (f := fun _ => (n:ℝ) / ((n:ℝ) + 1)) (g := fun i => 1 - r i)
        (fun i _ => by positivity) (fun i _ => hst i)
      rw [Finset.prod_const, hc] at h
      exact h
    unfold pGood1
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have prod0 : ∀ (r : Fin n → ℝ), (∀ i, (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - r i) →
      pGood1 n ≤ ∏ i, (if getBit (all_zeros_bitstring n) i then r i else 1 - r i) := by
    intro r hst
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if getBit (all_zeros_bitstring n) i then r i else 1 - r i) = 1 - r i := by
      intro i _
      rw [getBit_all_zeros]
      simp
    rw [Finset.prod_congr rfl h2]
    have h3 : ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) ≤ ∏ i, (1 - r i) := by
      have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (n:ℝ) / ((n:ℝ) + 1)) (g := fun i => 1 - r i)
        (fun i _ => by positivity) (fun i _ => hst i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hpow : ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) =
        ((n:ℝ) / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) := by
      rw [← _root_.pow_succ']
      congr 1
      omega
    have hge : 1 / ((n:ℝ) + 1) ≤ (n:ℝ) / ((n:ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    unfold pGood1
    calc 1 / ((n:ℝ) + 1) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)
        ≤ ((n:ℝ) / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) := hpow.symm
      _ ≤ _ := h3
  have hspec : ∀ (P : Fin n → Prop) (inst : Nonempty (Fin n)), (∃ v, P v) →
      P (@Classical.epsilon (Fin n) inst P) := fun P inst h => Classical.epsilon_spec h
  intro t s _ _
  have hset : {ω | rand (t+1) ω ∈ Good1 n z s} =
      {ω | rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) (rand (t+1) ω) = (@ite (Bitstring n) (∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) (Classical.propDecidable _) (flipBit (all_zeros_bitstring n) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) (all_zeros_bitstring n))} := rfl
  have hps : ∀ i, ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, hle1 _ _ i⟩
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n _ hps rand h_rand (t+1) _]
  by_cases hex : ∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)
  · rw [if_pos hex]
    exact prod1 (fun i => ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false))) (fun i => hstay _ _ i)
      (hvrate _ _ _ (hspec _ ⟨⟨0, n.pos⟩⟩ hex).2)
  · rw [if_neg hex]
    exact prod0 (fun i => ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal) (fun i => hstay _ _ i)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hhiR : ((1:ENNReal) / ((n:ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [ENNReal.toReal_div]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_add])
  have htoR : ((n:ENNReal) + 1).toReal = (n:ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  have hloR : ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    first
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, htoR]; simp)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add])
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]; simp)
  have hlohi : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / ((n:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hhi1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hrate : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / ((n:ℝ) + 1) ∨
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    intro c x i
    by_cases hc : c ≥ -(n:ℝ)
    · rw [if_pos hc]
      cases getBit x i
      · right; simpa using hloR
      · left; simpa using hhiR
    · rw [if_neg hc]
      cases getBit x i
      · left; simpa using hhiR
      · right; simpa using hloR
  have hstay : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal := by
    intro c x i
    have e1 : (n:ℝ) / ((n:ℝ) + 1) = 1 - 1 / ((n:ℝ) + 1) := by field_simp
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hle1 : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n), ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ≤ 1 := by
    intro c x i
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hvrate : ∀ (c : ℝ) (x : Bitstring n) (v : Fin n),
      getBit x v = (if -(n:ℝ) ≤ c then true else false) →
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) v).toReal = 1 / ((n:ℝ) + 1) := by
    intro c x v h
    by_cases hc : -(n:ℝ) ≤ c
    · have hc' : c ≥ -(n:ℝ) := hc
      rw [if_pos hc] at h
      rw [if_pos hc']
      simpa [h] using hhiR
    · have hc' : ¬ c ≥ -(n:ℝ) := hc
      rw [if_neg hc] at h
      rw [if_neg hc']
      simpa [h] using hhiR
  have hlo0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hnn : 1 / ((n:ℝ) + 1) ≤ (n:ℝ) / ((n:ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have prodJ : ∀ (T : Bitstring n) (r : Fin n → ℝ),
      (∀ i, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ r i) →
      (∀ i, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 - r i) →
      pj1 n ≤ ∏ i, (if getBit T i then r i else 1 - r i) := by
    intro T r h1 h2
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
      (g := fun i => if getBit T i then r i else 1 - r i)
      (fun i _ => hlo0)
      (fun i _ => by
        by_cases hb : getBit T i = true
        · simp only [hb, if_true]
          exact h1 i
        · simp only [hb, if_false, Bool.false_eq_true]
          exact h2 i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    unfold pj1
    exact h
  intro t s _
  have hset : {ω | rand (t+1) ω ∈ Jump1 n z s} =
      {ω | rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) (rand (t+1) ω) = xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x))} := rfl
  have hps : ∀ i, ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, hle1 _ _ i⟩
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n _ hps rand h_rand (t+1) _]
  apply prodJ
  · intro i
    rcases hrate _ _ i with h | h <;> rw [h] <;> linarith
  · intro i
    exact le_trans (le_trans hlohi hnn) (hstay _ _ i)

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
  apply Good1_improves n n_gt_two
  apply Worsen1_worsens n n_gt_two
  apply BigWorsen1_bigworsens n n_gt_two
  apply Jump1_jumps n n_gt_two
  apply pj1_pos n n_gt_two
  apply pj1_lt_one n n_gt_two
  apply Good1_mass n n_gt_two z rand h_rand
  apply Worsen1_mass n n_gt_two z rand h_rand
  apply BigWorsen1_mass n n_gt_two z rand h_rand
  apply Jump1_mass n n_gt_two z rand h_rand
