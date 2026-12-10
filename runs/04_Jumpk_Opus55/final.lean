-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
import Leanec4.Mutation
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
-- THE OBJECTIVE. The hidden instance z is a bitstring of length n. A search point is a bitstring
-- x : Bitstring n. We maximise, over x,
--   F z x := value_v n (xorBitstring x z)                                    (a real number)
-- where, writing `onemax y` for the number of true bits of y,
--   noncomputable def value_v (n : PNat) (x : Bitstring n) : ℝ :=
--     if onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
--     then (param_k : ℝ) + onemax x
--     else (n : ℝ) - onemax x
-- The instance is HIDDEN: it is vocabulary for the ANALYSIS only, never available to
-- `query`/`step`, which observe fitness values alone.
--
-- THE CONSTANT k. `param_k : ℕ` is a constant of the class — the same value for every n and every
-- instance — and it is OPAQUE: it does NOT reduce to a numeral, so `decide`, `norm_num`, `rfl`
-- and `simp` will not evaluate it, and `(n - param_k : ℕ)` is TRUNCATED natural subtraction. Every
-- argument must be uniform in k. This is the only fact about it you are given, and it is enough:
--   lemma two_le_param_k : 2 ≤ param_k
-- Cast it into ℝ with `Nat.cast_le` / `exact_mod_cast` when you need `(2:ℝ) ≤ (param_k:ℝ)`;
-- `Nat.cast_nonneg param_k` gives `0 ≤ (param_k:ℝ)`. Nothing relates k to n: for small n the
-- truncation bites, and an argument that needs `k ≤ n` must carry that hypothesis itself.
--
-- The class (`objClass n`) has
--   indexType := Bitstring n
--   Instances := allBitstrings n              -- ALL bitstrings of length n qualify
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := objClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
-- There is no further parameter and no extra typeclass: `n` is the only argument.
--
-- `(problemClass n).F z x` is DEFINITIONALLY the expression above (`objClass` and `problemClass`
-- are both `abbrev`s), so `rfl` and `show` see through it, and
--   lemma obj_F_eq (n) (z) (x) : F z x = value_v n (xorBitstring x z.val)
-- is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
-- warning above) — the length index is a metavariable there and the bare `↑z` will hang.
-- F abbreviates `(problemClass n).F` throughout this block. To evaluate `value_v` at a point you
-- must first decide which branch that point is in; `unfold value_v` then `rw [if_pos …]` /
-- `rw [if_neg …]` is the way in.
--
-- OPTIMALITY (this is what Stage 9c's opt-iff is stated against):
--   lemma obj_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
--     (∀ y : Bitstring n, F z y ≤ F z x) ↔ x = bitstringCompl z.val
-- Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any statement
-- about the query being optimal into an equation between bitstrings in one step.
--   ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--     lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--     argument needs a single named optimum does not survive a change of problem, so prefer a
--     zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--
-- THE WITNESS. On `problemWitness n` the shift is trivial, so the objective is `value_v n x`:
--   lemma obj_witness_F (n) (x) : F (problemWitness n) x = value_v n x
-- and a point of strictly intermediate fitness on it, for the Stage-9d existential:
--   lemma obj_witness_F_zeros (n) : F (problemWitness n) (all_zeros_bitstring n) = (param_k : ℝ)
--
-- GENERIC HELPERS (about bitstrings, not about this objective):
--   `onemax_lb (x) : 0 ≤ onemax x`
--   `onemax_ub (x) : onemax x ≤ n`
--   `onemax_all_ones (n) : onemax (all_ones_bitstring n) = n`
--   `onemax_all_zeros (n) : onemax (all_zeros_bitstring n) = 0`
--   `onemax_eq_n_iff (n) (x) : onemax x = n ↔ x = all_ones_bitstring n`
--   `onemax_non_opt_cond3 (x) (h : ∃ i, getBit x i = false) : onemax x ≤ (n:ℝ) - 1`
--   `getBit_xorBitstring (x y) (i) : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)`
--   `getBit_flipBit_same (x) (i) : getBit (flipBit x i) i = ! getBit x i`
--   `getBit_flipBit_ne (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j`
--   `xor_flipBit (y z) (i) : xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i`
--   `xor_complement (x) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n`
--   `xor_bitstring_all_zeros (x) : xorBitstring x (all_zeros_bitstring n) = x`
--   `xor_bitstring_reduce (x y z) (h : xorBitstring x z = xorBitstring y z) : x = y`
--   `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`
--   `all_ones_bitstring_i (n) (i) : getBit (all_ones_bitstring n) i = true`
--   `getBit_all_zeros (n) (i) : getBit (all_zeros_bitstring n) i = false`
--
-- THAT IS THE COMPLETE LIST OF SUPPLIED FACTS ABOUT THIS OBJECTIVE. Anything else you need about
-- it — how F ranges, what it evaluates to on each branch, how large the region below the top is,
-- how F responds to a single bit flip, which points are reachable from which — is TRUE BUT NOT
-- GIVEN, and you must state and prove it yourself from the definition above before using it.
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
-- The objective branches on a real comparison, so it is noncomputable.  (The pipeline preamble is
-- already inside a `noncomputable section`; this inner one keeps the card standalone-compilable.)
noncomputable section

-- =========================================================================
-- THE CONSTANT k OF THE CLASS.  k ≥ 2, fixed, and opaque.
-- =========================================================================
opaque param_kImpl : {k : ℕ // 2 ≤ k} := ⟨2, by norm_num⟩

/-- The constant `k` of the class. -/
def param_k : ℕ := param_kImpl.val

lemma two_le_param_k : 2 ≤ param_k := param_kImpl.property

lemma param_k_pos : 0 < param_k := lt_of_lt_of_le (by norm_num) two_le_param_k

lemma one_lt_param_k_real : (1:ℝ) < (param_k : ℝ) := by
  have : (2:ℕ) ≤ param_k := two_le_param_k
  have : (2:ℝ) ≤ (param_k : ℝ) := by exact_mod_cast this
  linarith

/-- `value_v n x` — the objective on one bitstring. -/
noncomputable def value_v (n : PNat) (x : Bitstring n) : ℝ :=
  if onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  then (param_k : ℝ) + onemax x
  else (n : ℝ) - onemax x

abbrev objClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n
  nonempty := by
    apply Set.nonempty_of_mem
    exact allBitstrings_mem (all_ones_bitstring ↑n)

  F z x := value_v n (xorBitstring x z)

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.  k is a constant of the class, not a further argument.
abbrev problemClass (n : PNat) := objClass n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩

-- ---------------------------------------------------------------------------------------------
-- Generic bitstring facts (nothing problem-specific; advertised as helpers).
-- ---------------------------------------------------------------------------------------------

/-- A bit flip commutes with an XOR shift. -/
lemma xor_flipBit {n : ℕ} (y z : Bitstring n) (i : Fin n) :
    xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  by_cases h : i = j
  · subst h
    rw [getBit_xorBitstring, getBit_flipBit_same, getBit_flipBit_same, getBit_xorBitstring]
    cases getBit y i <;> cases getBit z i <;> rfl
  · rw [getBit_xorBitstring, getBit_flipBit_ne _ _ _ h, getBit_flipBit_ne _ _ _ h,
      getBit_xorBitstring]

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED.  Exactly these appear in the `@problem_facts` block below.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- The objective, unfolded.  `objClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma obj_F_eq (n : PNat) (z : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F z x = value_v n (xorBitstring x z.val) := rfl

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- WITHHELD.  Proved so that this card is a self-contained consistency check, and so that any of
-- them can be promoted by editing the facts block alone.  NOT advertised.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_a (n : PNat) (x : Bitstring n)
    (h : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n) :
    value_v n x = (param_k : ℝ) + onemax x := by
  unfold value_v; rw [if_pos h]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_b (n : PNat) (x : Bitstring n)
    (h : ¬ (onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n)) :
    value_v n x = (n : ℝ) - onemax x ∧ value_v n x ≤ (param_k : ℝ) := by
  have hv : value_v n x = (n : ℝ) - onemax x := by unfold value_v; rw [if_neg h]
  refine ⟨hv, ?_⟩
  push_neg at h
  obtain ⟨hreg, -⟩ := h
  have hcast : ((n : ℝ) - (param_k : ℝ)) ≤ ((n - param_k : ℕ) : ℝ) := by
    rcases le_or_lt (param_k : ℕ) (n : ℕ) with hle | hlt
    · rw [Nat.cast_sub hle]
    · have h1 : ((n : ℝ) - (param_k : ℝ)) ≤ 0 := by
        have : (n : ℝ) ≤ (param_k : ℝ) := by exact_mod_cast le_of_lt hlt
        linarith
      exact le_trans h1 (Nat.cast_nonneg _)
  rw [hv]; linarith

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_all_ones (n : PNat) : value_v n (all_ones_bitstring n) = (param_k : ℝ) + n := by
  rw [value_v_fact_a n _ (Or.inr (onemax_all_ones n)), onemax_all_ones]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_c (n : PNat) (x : Bitstring n) :
    0 ≤ value_v n x ∧ value_v n x ≤ (param_k : ℝ) + n := by
  by_cases h : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  · rw [value_v_fact_a n x h]
    exact ⟨by linarith [onemax_lb x, (Nat.cast_nonneg (α := ℝ) param_k)],
           by linarith [onemax_ub x]⟩
  · obtain ⟨hv, hle⟩ := value_v_fact_b n x h
    refine ⟨by rw [hv]; linarith [onemax_ub x], ?_⟩
    have : (0:ℝ) ≤ (param_k : ℝ) := Nat.cast_nonneg _
    linarith [onemax_lb x, hv ▸ hle]

/-- Withheld: every non-optimal point is strictly below the all-ones value. -/
lemma value_v_lt_of_ne (n : PNat) (x : Bitstring n) (h : x ≠ all_ones_bitstring n) :
    value_v n x < (param_k : ℝ) + n := by
  have hfalse : ∃ i, getBit x i = false := by
    by_contra hc
    push_neg at hc
    exact h ((bitstring_ext_iff x (all_ones_bitstring n)).mp
      (fun i => by rw [all_ones_bitstring_i]; simpa using hc i))
  have hub : onemax x ≤ (n : ℝ) - 1 := onemax_non_opt_cond3 x hfalse
  by_cases hb : onemax x ≤ ((n - param_k : ℕ) : ℝ) ∨ onemax x = n
  · rw [value_v_fact_a n x hb]; linarith
  · obtain ⟨_, hle⟩ := value_v_fact_b n x hb
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    linarith

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED (continued): the Stage-9c optimality characterisation and the Stage-9d witness.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- OPTIMALITY: `x` is fitness-maximal iff it is the complement of the hidden bitstring. -/
lemma obj_optimality (n : PNat) (z : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
      ↔ x = bitstringCompl z.val := by
  constructor
  · intro h
    have hmax : (param_k : ℝ) + n ≤ value_v n (xorBitstring x z.val) := by
      calc (param_k : ℝ) + n = value_v n (all_ones_bitstring n) := (value_v_all_ones n).symm
        _ = value_v n (xorBitstring (bitstringCompl z.val) z.val) := by rw [xor_complement]
        _ ≤ value_v n (xorBitstring x z.val) := h (bitstringCompl z.val)
    have heq : xorBitstring x z.val = all_ones_bitstring n := by
      by_contra hne
      exact absurd hmax (not_le.mpr (value_v_lt_of_ne n _ hne))
    refine xor_bitstring_reduce x (bitstringCompl z.val) z.val ?_
    rw [heq, xor_complement]
  · intro h; subst h
    intro y
    show value_v n (xorBitstring y z.val)
        ≤ value_v n (xorBitstring (bitstringCompl z.val) z.val)
    rw [xor_complement, value_v_all_ones]
    by_cases hy : xorBitstring y z.val = all_ones_bitstring n
    · rw [hy, value_v_all_ones]
    · exact le_of_lt (value_v_lt_of_ne n _ hy)

/-- On the witness the shift is trivial, so the objective is `value_v n x`. -/
lemma obj_witness_F (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = value_v n x := by
  rw [obj_F_eq]
  show value_v n (xorBitstring x (all_zeros_bitstring n)) = value_v n x
  rw [xor_bitstring_all_zeros]

/-- A point of strictly intermediate fitness on the witness, for the Stage-9d existential: the
all-zeros string has value exactly `k`, which is `> 0` and `< k + n`, the value at the optimum. -/
lemma obj_witness_F_zeros (n : PNat) :
    (problemClass n).F (problemWitness n) (all_zeros_bitstring n) = (param_k : ℝ) := by
  rw [obj_witness_F, value_v_fact_a n _ (Or.inl ?_), onemax_all_zeros]
  · ring
  · rw [onemax_all_zeros]; exact Nat.cast_nonneg _

end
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
-- /- DESIGN-LOCK FORM (generation 1)
-- 
-- 0's step rule, in one sentence:
--   algorithm0 draws every query as an unbiased 1/2 bitstring independent of the state and only keeps
--   (bestSoFar, bestFitnessSoFar) as bookkeeping that never influences the next query.
-- 
-- WHERE 0 LOSES ε·p:
--   Everywhere, uniformly: the draw never reads the state, so at EVERY reachable non-optimal state
--   (including a state whose best point is one bit, or k bits, from the optimum) the probability of an
--   improving query is Θ(2⁻ⁿ). For this run's objective the decisive state is any state whose best point
--   y has onemax(y xor z) = n - k (the local optimum of fitness n): an improvement needs exactly the k
--   missing bits, and 0 still pays 2⁻ⁿ there, although a state-aware draw could pay about n⁻ᵏ.
-- 
-- THE CHANGE that raises ε·p at exactly that state:
--   Change the QUERY SHAPE: instead of an independent uniform draw, the next query is the stored best
--   point XOR a sparse random mask, nextQuery = xorBitstring current_best (rand_bits_of_rand2 n (1/(n+1)) rand).
--   The [LEARNED] reference point current_best is updated from the observed fitness by elitist selection
--   (keep the query if fx' ≥ fx). Mass is thereby concentrated on Hamming-neighbourhoods of the best point:
--   a specific set of j bits is flipped (and no others) with probability (1/(n+1))^j (n/(n+1))^(n-j).
-- 
-- WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--   KEPT: the state layout (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar), the init function,
--     and the selection rule with the POSITIVE guard `if isInitialised` (inherit C0 and the Stage-1c
--     measurability shape; the selection is the same `ite_ge` guard).
--   REDESIGNED: the query shape — nextQuery is now a function of the freshly selected best point
--     (XOR composition with a biased mask) instead of a state-independent uniform draw. O1 is re-argued via
--     the XOR inversion (seed = mask carrying best to x), O2 via injectivity of the mask in the seed, O3 via
--     1/(n+1) ≠ 1/2 (n > 2), O4 because current_best is [LEARNED] and lies on the query path.
--   ALTERNATIVE SKETCHED (changes a different structural element): a PBIL-style per-bit bias vector
--     ps : Fin n → ENNReal, clamped to [1/n, 1-1/n], pushed toward the best point on improvement, queried as
--     rand_bits_of_rand2_vec n ps rand. Rejected: on this objective the bias vector converges toward the
--     LOCAL optimum (onemax(y xor z) = n-k), after which the worst-case jump probability is governed by the
--     clamp ((1/n)^k at best, but only after the model has fully converged — intermediate reachable bias
--     vectors give a worse worst-case p), and it adds a Fin n → ENNReal component whose reachability
--     invariant, measurability and mass bounds are all substantially heavier. The XOR/reference-point design
--     has the same n⁻ᵏ order at the worst state with a scalar constant bias and no learned-rate invariant.
-- 
-- EXPECTED EFFECT on ε·p:
--   2⁻ⁿ → about (1/n)·n⁻ᵏ at the worst state (the local optimum of fitness n), i.e. runtime bound
--   O(n^(k+1)) instead of O(2ⁿ) for constant k.
-- 
-- STATE tuple + meaning of each component:
--   abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
--   -- (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar [LEARNED])
--   -- bestSoFar is updated from f by the elitist comparison and the query distribution D is centred on it
--   -- (carries O4). bestFitnessSoFar is updated from f and decides the comparison.
-- 
-- query expression:
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
-- init expression:
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
-- 
-- step expression for nextQuery (and the selection/update rule):
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx) := state
--     let (current_best, current_best_fitness) :=
--       if isInitialised then
--         (if fx' ≥ fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     let nextQuery := xorBitstring current_best (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) rand)
--     (nextQuery, true, current_best, current_best_fitness)
-- 
-- P1 non-injective query — witnessing pair of states:
--   s₁ := (all_zeros_bitstring n, false, all_zeros_bitstring n, 0) and
--   s₂ := (all_zeros_bitstring n, true,  all_zeros_bitstring n, 0): s₁ ≠ s₂ (Bool component differs, C4)
--   but algorithm1_query n s₁ = algorithm1_query n s₂ = all_zeros_bitstring n.
-- 
-- P2 not-random-search:
--   nextQuery = xorBitstring current_best (rand_bits_of_rand2 n (1/(n+1)) rand): the mask bias is
--   1/(n+1) ≠ 1/2 for n > 2 (one_div_succ_ne_half), and the result is centred on the state component
--   current_best; it is neither rand_bits_of_rand2 n (1/2) rand nor a relabelling of it (its distribution
--   puts mass (n/(n+1))^n ≈ 1/e on current_best itself instead of 2⁻ⁿ).
-- 
-- P3 completeness1 (O1):
--   nextQuery as a function of rand: rand ↦ xorBitstring b (rand_bits_of_rand2 n ((1:ENNReal)/(n+1)) rand),
--   where b := current_best (determined by state and f, independent of rand).
--   Seed for arbitrary target x: S := xorBitstring b x, rand := rand_of_bitstring n S.
--   Chain: xorBitstring b (rand_bits_of_rand2 n (1/(n+1)) (rand_of_bitstring n (xorBitstring b x)))
--        = xorBitstring b (xorBitstring b x)      -- rand_inverse_general' n _ (one_div_succ_lt_one n) _
--        = x                                      -- xor_bitstring_xxy
--   Holds for EVERY state and every f (no reachability needed: the bias is a constant < 1).
-- 
-- P4 non-absorbing:
--   For every state and f, with b := current_best: rand₁ := rand_of_bitstring n (all_zeros_bitstring n)
--   and rand₂ := rand_of_bitstring n (all_ones_bitstring n) give next queries
--   xorBitstring b all_zeros = b and xorBitstring b all_ones, which differ (by P3 they equal the targets
--   x₁ := b and x₂ := xorBitstring b (all_ones_bitstring n), and the masks differ by all_ones_ne_all_zeros,
--   so xor_bitstring_reduce / cancellation gives x₁ ≠ x₂).
-- 
-- P5 adaptive:
--   The comparison fx' ≥ fx (when isInitialised) decides whether current_best := x' (the evaluated query)
--   or stays x; the next query is then drawn around current_best, so the fitness comparison changes both
--   the next state and the next query distribution.
-- 
-- P6 search-not-decoding:
--   bestSoFar holds the best point VISITED by the run so far (a statistic of the run's own trajectory:
--   argmax of observed fitness), bestFitnessSoFar holds its observed fitness. Neither stores the instance z
--   or any reconstruction of its bits. nextQuery is obtained by SAMPLING a sparse random perturbation of
--   bestSoFar; no solver, enumeration, or probe phase exists — every query is a candidate solution near the
--   best point seen.
-- 
-- DRIFT STORY:
--   what the potential should MEASURE:
--     the fitness-level rank of the best point known to the state, max(F z (query s), bestFitnessSoFar)
--     (for a reachable state bestFitnessSoFar is the true fitness of bestSoFar), normalised into (0,1] and
--     DECREASING in that fitness, and forced to 0 exactly when the current query is optimal — i.e. how many
--     fitness levels the run still has to climb. It falls because the queries get better (higher fitness),
--     not because more of z becomes known.
--   which STATE COMPONENT the potential should read:
--     bestSoFar / bestFitnessSoFar (and the query, which the next step folds into them).
--   update statement:
--     elitist: current_best := x' if fx' ≥ fx else x; so max(F(query), bestFitness) never decreases along
--     reachable (true-fitness) trajectories — Worsen = ∅ and BigWorsen = ∅.
--   drift story:
--     From a best point y with m = onemax(y xor z):
--       · m < n - k (slope region): any one of the n - m ≥ k+1 zero bits of y xor z flipped alone gives
--         fitness +1: probability ≥ (n-m)·(1/(n+1))·(n/(n+1))^(n-1) ≥ Ω(1/e).
--       · n - k < m < n (gap region, fitness n - m ≥ 1): flipping one of the m one bits alone decreases m,
--         increasing fitness: probability ≥ Ω(1/e).
--       · m = n - k (local optimum, fitness n): the only strictly better point is the global optimum;
--         flipping exactly the k missing bits: probability (1/(n+1))^k (n/(n+1))^(n-k) ≥ (n+1)^(-k)/e.
--     With ~n+k fitness levels, ε ≈ 1/(n+k+1) per level; p ≈ (n+1)^(-k)/e; runtime O(n^(k+1)) vs 2ⁿ.
--     Jump set: the draw whose mask equals xorBitstring current_best (bitstringCompl z) reaches the optimum
--     from every reachable state with probability ≥ (1/(n+1))^n > 0 = pj.
--   what could make it FAIL (weakness for the successor):
--     The worst reachable non-optimal state is a best point on the LOCAL optimum onemax(y xor z) = n - k
--     (fitness exactly n). There the fixed mask rate 1/(n+1) makes the only improving draw — flipping exactly
--     the k missing bits and nothing else — have probability ≈ n^(-k)/e, so p is n^(-k) and dominates
--     ε·p ≈ n^(-(k+1)). The rate is not adapted to stagnation (the ideal rate there is ≈ k/n, giving
--     ≈ (k/(e n))^k), and elitism means the gap region is never used as a stepping stone. Also the mask bias
--     1/(n+1) equals 1/2 for n = 1, so O3 needs n > 2. A successor should add a state component that raises
--     the flip rate (or makes it heavy-tailed) while the best fitness stagnates, and let the potential reward
--     that stagnation counter so the worst-case p is taken at the adapted rate.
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
  let (current_best, current_best_fitness) :=
    if isInitialised then
      (if fx' ≥ fx then (x', fx') else (x, fx))
    else
      (x', fx')
  let nextQuery := xorBitstring current_best (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) rand)
  (nextQuery, true, current_best, current_best_fitness)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    have h2 : Measurable (fun a => (f a, g a)) := by
      first
      | exact hf.prodMk hg
      | exact hf.prod_mk hg
    exact (measurable_of_countable
      (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp h2
  let sel : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n × ℝ := fun p =>
    if p.2.1.2.1 = true then
      (if p.2.2 ≥ p.2.1.2.2.2 then (p.2.1.1, p.2.2) else (p.2.1.2.2.1, p.2.1.2.2.2))
    else (p.2.1.1, p.2.2)
  have hsel : Measurable sel := by
    show Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then
        (if p.2.2 ≥ p.2.1.2.2.2 then (p.2.1.1, p.2.2) else (p.2.1.2.2.1, p.2.1.2.2.2))
      else (p.2.1.1, p.2.2))
    measurable_tuple
  have key : algorithm1_step n = fun p =>
      (xorBitstring (sel p).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) p.1),
        true, (sel p).1, (sel p).2) := by
    funext p
    rfl
  rw [key]
  have h1 : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => (sel p).1) :=
    measurable_fst.comp hsel
  have h2 : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => (sel p).2) :=
    measurable_snd.comp hsel
  have h3 : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) p.1) :=
    (measurable_rand_bits_of_rand2 n _).comp measurable_fst
  have h4 := hxor h1 h3
  first
  | exact h4.prodMk (measurable_const.prodMk (h1.prodMk h2))
  | exact h4.prod_mk (measurable_const.prod_mk (h1.prod_mk h2))

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, b, best, fb⟩ := state
  let parent : Bitstring n :=
    (if b = true then (if (0:ℝ) ≥ fb then (q, (0:ℝ)) else (best, fb)) else (q, (0:ℝ))).1
  refine ⟨rand_of_bitstring n (xorBitstring parent x), 0, ?_⟩
  show xorBitstring parent
      (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1))
        (rand_of_bitstring n (xorBitstring parent x))) = x
  rw [rand_inverse_general']
  · exact xor_bitstring_xxy _ _
  · first
    | exact one_div_succ_lt_one _
    | exact enn_real_ratio_lt_one (by norm_num)
    | simp [enn_real_ratio_lt_one]

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  obtain ⟨q, b, best, fb⟩ := state
  let parent : Bitstring n :=
    (if b = true then (if f ≥ fb then (q, f) else (best, fb)) else (q, f)).1
  have hlt : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    first
    | exact one_div_succ_lt_one _
    | exact enn_real_ratio_lt_one (by norm_num)
    | simp [enn_real_ratio_lt_one]
  have hq : ∀ y : Bitstring n,
      algorithm1_query n (algorithm1_step n
        (rand_of_bitstring n (xorBitstring parent y), (q, b, best, fb), f)) = y := by
    intro y
    show xorBitstring parent
        (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1))
          (rand_of_bitstring n (xorBitstring parent y))) = y
    rw [rand_inverse_general' n _ hlt]
    exact xor_bitstring_xxy _ _
  refine ⟨rand_of_bitstring n (xorBitstring parent (all_zeros_bitstring n)),
    rand_of_bitstring n (xorBitstring parent (all_ones_bitstring n)), ?_⟩
  rw [hq, hq]
  exact (all_ones_ne_all_zeros n).symm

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
  have hlt : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    first
    | exact one_div_succ_lt_one _
    | exact enn_real_ratio_lt_one (by norm_num)
    | simp [enn_real_ratio_lt_one]
  have hne : (1:ENNReal) / ((n:ENNReal) + 1) ≠ 1/2 := one_div_succ_ne_half _ n_gt_two
  have hhalf : (1/2 : ENNReal) ≤ 1 := by
    first
    | (rw [one_div]; exact my_half_le_one)
    | norm_num
    | exact le_of_lt (by norm_num)
  obtain ⟨rand, hrand⟩ :=
    rand_bits_of_rand2_neq n ((1:ENNReal) / ((n:ENNReal) + 1)) (1/2) hne (le_of_lt hlt) hhalf
  let r0 := rand_of_bitstring n (all_zeros_bitstring n)
  have hq : algorithm1_query n (algorithm1_step n (rand, algorithm1_init n r0, 0))
      = rand_bits_of_rand2 n ((1:ENNReal) / ((n:ENNReal) + 1)) rand := by
    show xorBitstring (rand_bits_of_rand2 n (1/2) r0)
      (rand_bits_of_rand2 n ((1:ENNReal) / ((n:ENNReal) + 1)) rand) = _
    rw [rand_inverse' n (all_zeros_bitstring n), xor_bitstring_symm, xor_bitstring_all_zeros]
  exact ⟨rand, algorithm1_init n r0, 0, ReachableState.base r0, by rw [hq]; exact hrand⟩

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hlt : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    first
    | exact one_div_succ_lt_one _
    | exact enn_real_ratio_lt_one (by norm_num)
    | simp [enn_real_ratio_lt_one]
  have hq : ∀ (r0 rand rand' : ℕ → Set.Icc (0:ℝ) 1) (f1 : ℝ),
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, algorithm1_init n r0, f1), 0))
      = xorBitstring
          (if (0:ℝ) ≥ f1 then
              (xorBitstring (rand_bits_of_rand2 n (1/2) r0)
                (rand_bits_of_rand2 n ((1:ENNReal) / ((n:ENNReal) + 1)) rand), (0:ℝ))
            else (rand_bits_of_rand2 n (1/2) r0, f1)).1
          (rand_bits_of_rand2 n ((1:ENNReal) / ((n:ENNReal) + 1)) rand') := by
    intro r0 rand rand' f1
    rfl
  refine ⟨algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)),
    ReachableState.base _,
    rand_of_bitstring n (all_ones_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
    1, -1, 0, ?_⟩
  rw [hq, hq, if_neg (by norm_num), if_pos (by norm_num)]
  simp only []
  rw [rand_inverse' n (all_zeros_bitstring n),
    rand_inverse_general' n _ hlt (all_ones_bitstring n),
    rand_inverse_general' n _ hlt (all_zeros_bitstring n)]
  rw [xor_bitstring_all_zeros, xor_bitstring_all_zeros, xor_bitstring_symm,
    xor_bitstring_all_zeros]
  exact (all_ones_ne_all_zeros n).symm

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  simp at h2

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := by
  first | exact Prod.instMeasurableSpace | infer_instance

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := by
  first | exact instTopologicalSpaceProd | infer_instance

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by
  first | exact pseudoMetrizableSpace_prod | infer_instance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by
  first | exact Prod.borelSpace | infer_instance

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by
  first | exact instSecondCountableTopologyProd | infer_instance

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  have h1 : Measurable (rand_bits_of_rand2 n (1/2)) := measurable_rand_bits_of_rand2 n (1/2)
  have key : algorithm1_init n = fun rand =>
      (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, (0:ℝ)) := by
    funext rand; rfl
  rw [key]
  first
  | exact h1.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))
  | exact h1.prod_mk (measurable_const.prod_mk (measurable_const.prod_mk measurable_const))
  | measurability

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
-- /- POTENTIAL PROPOSALS (Stage 9a)
-- 
-- Notation. s = (q, b, best, fb) : Alg1State n. F := (problemClass n).F z. K := (param_k : ℝ),
-- N := (n : ℝ) + K. The "level" of a state is
--     L z s := if b = true then max (F q) fb else F q
-- i.e. exactly the bestFitnessSoFar that the NEXT step will store (fb' = L z s when the step is fed the
-- true fitness F q — this is definitional from the selection rule, no invariant needed).
-- Clamped level: Lc z s := max 0 (min (L z s) N).
-- Facts about F used below (to be proved from value_v): F takes values in {1,…,N} and its unique maximum is
-- N = F z (bitstringCompl z.val) (obj_optimality); on a non-optimal point F ≤ n (plateau/local optimum) or
-- F ≤ K-1 (gap), and F is integer valued (k + onemax or n − onemax).
-- 
-- ──────── CANDIDATE 1 (level potential with optimality guard) ────────
--   g z s = if F q = F (bitstringCompl z.val) then 0 else (N + 1 − Lc z s) / (N + 1)
--   state components read: q (query), b, fb [LEARNED]  (best [LEARNED] enters through the next query).
--   R1 OPT-IFF:
--     (→) g ≤ 0 forces the guard branch (the else branch is ≥ 1/(N+1) > 0 since Lc ≤ N), so
--         F q = F(compl z); by obj_optimality (←, x := compl z) every y has F y ≤ F(compl z) = F q: q is
--         fitness-maximal.
--     (←) if q is fitness-maximal, obj_optimality (→) gives q = bitstringCompl z.val, so the guard holds
--         and g = 0.
--     Zero-set claim: g z s ≤ 0 exactly when the query is fitness-maximal, for EVERY s of the type and
--     every n (the clamp makes the else branch ≥ 1/(N+1) for arbitrary, unreachable fb; no 2 < n used).
--   R2 BOUNDS: guard branch 0. Else branch: 0 ≤ Lc ≤ N by the max/min clamp, hence
--     1/(N+1) ≤ (N+1−Lc)/(N+1) ≤ 1; N+1 > 0 from Nat.cast_nonneg and param_k ≥ 0.
--   R3 MEASURABILITY: term-mode; one real-equality guard (Measurable.ite_eq_real) whose sides are
--     F z ∘ (projection to q) — a function out of the countable Bitstring n, closed by
--     measurable_of_countable composed with measurable_proj — and a constant; then a Bool guard on b
--     (ite_bool), max/min/sub/div of a projection fb and constants. Leaves: `F z (s.1)` (countable-domain
--     composition) and projections.
--   R4 DRIFT: the [LEARNED] reference point best (with fb) is updated elitistically, so for the true
--     fitness fed to step, L z s' = max (F q') fb' ≥ fb' = L z s: Lc never decreases, hence along the
--     non-optimal branch g never increases (Worsen = BigWorsen = ∅); the only other transition is to the
--     guard branch, i.e. g = 0. Good s := draws u whose mask makes q' = xorBitstring best' (mask u) have
--     F q' ≥ L z s + 1 (an integer step up) or q' optimal: every such draw lowers g by ≥ ε = 1/(N+1).
--     Mass: slope region (m = onemax(best' xor z) < n−k): a single 0-bit flip, prob ≥ (n−m)/(n+1)·(n/(n+1))^(n−1);
--     gap region: a single 1-bit flip, prob ≥ m/(n+1)·(n/(n+1))^(n−1); local optimum m = n−k (fitness n):
--     exactly the k missing bits, prob = (1/(n+1))^k (n/(n+1))^(n−k); best already optimal but q not:
--     zero mask, prob (n/(n+1))^n ≥ 1/e·… So pGood ≈ (n+1)^(−k)·(n/(n+1))^n (worst: the local optimum),
--     ε ≈ 1/(n+k+1): ε·p ≈ n^(−(k+1)), versus 2^(−n) for algorithm0. Jump set: the mask
--     xorBitstring best' (bitstringCompl z.val), prob ≥ (1/(n+1))^n, lands q' on the optimum, g = 0.
--   R5 FINE-GRAINED: on problemWitness n (z = 0ⁿ, optimum 1ⁿ), at s = (all_zeros_bitstring n, false,
--     all_zeros_bitstring n, 0): F q = K (obj_witness_F_zeros) ≠ N, L = K, Lc = K, so
--     g = (n + 1)/(n + K + 1) ∈ (0,1) (strict since K ≥ 2 > 0 and n ≥ 1).
-- 
-- ──────── CANDIDATE 2 ────────
--   Critique of #1: it reads the STORED fitness fb rather than recomputing the fitness of best, which is
--   what makes monotonicity free (no invariant), but R4's mass bound then needs the invariant
--   "fb = F best whenever b" to locate the improving mask; the potential and the invariant are split.
--   Alternative that reads best directly:
--   g z s = if F q = F (bitstringCompl z.val) then 0 else (N + 1 − max 0 (min Lb N)) / (N + 1),
--     with Lb := if b = true then max (F q) (F best) else F q.
--   components: q, b, best [LEARNED].
--   R1: identical guard argument as #1 (both directions, all s, all n).
--   R2: identical clamp, values in [1/(N+1), 1] off the guard.
--   R3: two countable-domain leaves F z ∘ proj (q and best), Bool guard, max/min arithmetic.
--   R4: drift is the same order as #1 on reachable states, BUT monotonicity now needs the invariant
--     fb = F best (the step compares against fb, not F best); for an arbitrary state reachable via
--     ReachableWith this holds, so it is provable, but every pointwise obligation (improves/worsens)
--     pays for an induction instead of #1's definitional identity fb' = L z s.
--   R5: same witness state, g = (n+1)/(N+1).
-- 
-- ──────── CANDIDATE 3 ────────
--   Critique of #1/#2: both measure progress by fitness level, which on this objective has ≈ N+1 levels
--   and a deceptive gap; one might instead measure Hamming progress of the reference point toward the
--   optimum, which has only n+1 levels (larger ε).
--   g z s = if q = bitstringCompl z.val then 0 else (n + 1 − onemax (xorBitstring best z.val)) / (n + 2)
--   components: q, best [LEARNED].
--   R1: guard is exactly the optimum (obj_optimality both ways); else branch ≥ 1/(n+2) > 0. Passes.
--   R2: 0 ≤ onemax ≤ n gives values in [1/(n+2), (n+1)/(n+2)]. Passes.
--   R3: countable-equality guard + onemax of a countable-domain function; passes.
--   R4: FAILS. The elitist selection is by FITNESS, and in the gap region fitness n − m INCREASES as the
--     Hamming progress m DECREASES; from the gap the algorithm accepts moves toward the local optimum
--     that increase this g, so Worsen has mass Θ(1) ≫ p/2. The learned component does not drive this g
--     down monotonically; it contradicts the Stage-0 drift story.
--   R5: passes (e.g. g = (n+1)/(n+2) at best = z).
-- 
-- RANKED SHORTLIST (passing R1–R5):
--   1. Candidate 1 — monotone by definition (fb' = L z s), Worsen = ∅, ε = 1/(N+1),
--      pGood ≈ (n+1)^(−k)(n/(n+1))^n at the local optimum; the fb = F best invariant is needed only in
--      the mass stage.
--   2. Candidate 2 — same drift constants, but the invariant fb = F best is needed in the pointwise
--      stages as well.
--   (Candidate 3 fails R4 and is not shortlisted.)
-- -/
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
  if (problemClass n).F z state.1 = (problemClass n).F z (bitstringCompl z.val) then 0
  else ((n:ℝ) + (param_k:ℝ) + 1
          - max 0 (min (if state.2.1 = true then max ((problemClass n).F z state.1) state.2.2.2
                        else (problemClass n).F z state.1)
                       ((n:ℝ) + (param_k:ℝ))))
        / ((n:ℝ) + (param_k:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ X : ℝ, 0 ≤ ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min X ((n:ℝ) + (param_k:ℝ))))
      / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro X
    apply div_nonneg
    · have h2 : max 0 (min X ((n:ℝ) + (param_k:ℝ))) ≤ (n:ℝ) + (param_k:ℝ) :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · linarith
  unfold potential1_fun
  split_ifs
  all_goals first
    | exact le_refl _
    | exact key _

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ X : ℝ, ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min X ((n:ℝ) + (param_k:ℝ))))
      / ((n:ℝ) + (param_k:ℝ) + 1) ≤ 1 := by
    intro X
    rw [div_le_one (by linarith)]
    have h1 : (0:ℝ) ≤ max 0 (min X ((n:ℝ) + (param_k:ℝ))) := le_max_left _ _
    linarith
  unfold potential1_fun
  split_ifs
  all_goals first
    | exact key _
    | norm_num

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ X : ℝ, 0 < ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min X ((n:ℝ) + (param_k:ℝ))))
      / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro X
    apply div_pos
    · have h2 : max 0 (min X ((n:ℝ) + (param_k:ℝ))) ≤ (n:ℝ) + (param_k:ℝ) :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · linarith
  have hall : ∀ y : Bitstring n,
      (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) := by
    first
    | exact (obj_optimality n z (bitstringCompl z.val)).mpr rfl
    | exact (obj_optimality z (bitstringCompl z.val)).mpr rfl
    | exact (obj_optimality _ _ _).mpr rfl
  constructor
  · intro hg y
    by_cases h : (problemClass n).F z s.1 = (problemClass n).F z (bitstringCompl z.val)
    · rw [h]; exact hall y
    · exfalso
      unfold potential1_fun at hg
      rw [if_neg h] at hg
      exact absurd hg (not_le.mpr (key _))
  · intro hall'
    have hs : s.1 = bitstringCompl z.val := by
      first
      | exact (obj_optimality n z s.1).mp hall'
      | exact (obj_optimality z s.1).mp hall'
      | exact (obj_optimality _ _ _).mp hall'
    have h : (problemClass n).F z s.1 = (problemClass n).F z (bitstringCompl z.val) := by
      rw [hs]
    unfold potential1_fun
    rw [if_pos h]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n,
    ((all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ)) : Alg1State n), ?_⟩
  have hF : (problemClass n).F (problemWitness n) (all_zeros_bitstring n) = (param_k:ℝ) :=
    obj_witness_F_zeros n
  have hall : ∀ y : Bitstring n, (problemClass n).F (problemWitness n) y ≤
      (problemClass n).F (problemWitness n) (bitstringCompl (problemWitness n).val) := by
    first
    | exact (obj_optimality n (problemWitness n) _).mpr rfl
    | exact (obj_optimality (problemWitness n) _).mpr rfl
    | exact (obj_optimality _ _ _).mpr rfl
  have hne : (problemClass n).F (problemWitness n) (all_zeros_bitstring n) ≠
      (problemClass n).F (problemWitness n) (bitstringCompl (problemWitness n).val) := by
    intro h
    have hopt : ∀ y : Bitstring n, (problemClass n).F (problemWitness n) y ≤
        (problemClass n).F (problemWitness n) (all_zeros_bitstring n) := by
      intro y; rw [h]; exact hall y
    have heq : all_zeros_bitstring n = bitstringCompl (problemWitness n).val := by
      first
      | exact (obj_optimality n (problemWitness n) _).mp hopt
      | exact (obj_optimality (problemWitness n) _).mp hopt
      | exact (obj_optimality _ _ _).mp hopt
    have h1 := xor_complement ((problemWitness n).val)
    rw [← heq] at h1
    have hv : (problemWitness n).val = all_zeros_bitstring n := rfl
    rw [hv, xor_bitstring_all_zeros] at h1
    exact all_ones_ne_all_zeros n h1.symm
  have hne2 : (param_k:ℝ) ≠
      (problemClass n).F (problemWitness n) (bitstringCompl (problemWitness n).val) := by
    rw [← hF]; exact hne
  have hk2 : (2:ℝ) ≤ (param_k:ℝ) := by exact_mod_cast two_le_param_k
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hval : potential1_fun n (problemWitness n)
      ((all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ)) : Alg1State n)
      = ((n:ℝ) + (param_k:ℝ) + 1 - (param_k:ℝ)) / ((n:ℝ) + (param_k:ℝ) + 1) := by
    show (if (problemClass n).F (problemWitness n) (all_zeros_bitstring n) =
          (problemClass n).F (problemWitness n) (bitstringCompl (problemWitness n).val) then (0:ℝ)
        else ((n:ℝ) + (param_k:ℝ) + 1
          - max 0 (min (if false = true then
                          max ((problemClass n).F (problemWitness n) (all_zeros_bitstring n)) (0:ℝ)
                        else (problemClass n).F (problemWitness n) (all_zeros_bitstring n))
                       ((n:ℝ) + (param_k:ℝ))))
          / ((n:ℝ) + (param_k:ℝ) + 1)) = _
    rw [if_neg hne, if_neg (by decide), hF, min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [hval]
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]; linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hF : Measurable (fun s : (algorithm1 n).State => (problemClass n).F z s.1) :=
    (measurable_of_countable ((problemClass n).F z)).comp measurable_fst
  have hb : Measurable (fun s : (algorithm1 n).State => s.2.1) :=
    measurable_fst.comp measurable_snd
  have hfb : Measurable (fun s : (algorithm1 n).State => s.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hL : Measurable (fun s : (algorithm1 n).State =>
      if s.2.1 = true then max ((problemClass n).F z s.1) s.2.2.2
      else (problemClass n).F z s.1) :=
    Measurable.ite (hb (measurableSet_singleton true)) (hF.max hfb) hF
  have hE : Measurable (fun s : (algorithm1 n).State =>
      ((n:ℝ) + (param_k:ℝ) + 1
          - max 0 (min (if s.2.1 = true then max ((problemClass n).F z s.1) s.2.2.2
                        else (problemClass n).F z s.1)
                       ((n:ℝ) + (param_k:ℝ))))
        / ((n:ℝ) + (param_k:ℝ) + 1)) :=
    (measurable_const.sub (measurable_const.max (hL.min measurable_const))).div_const _
  unfold potential1_fun
  exact Measurable.ite (hF (measurableSet_singleton _)) measurable_const hE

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
-- /- DRIFT DESIGN (Stage 10a)
-- 
-- Notation: F := (problemClass n).F z, K := (param_k:ℝ), N := (n:ℝ) + K, p := 1/((n:ℝ)+1)
-- (the mask bias; (1/(n+1):ENNReal).toReal = p by one_div_succ_toReal). For a state s = (q, b, best, fb):
--   step input fitness is the TRUE fitness F q (all obligations feed `P.F i (bbalg.query s)`),
--   best'(s) := if b then (if F q ≥ fb then q else best) else q          (the selected parent),
--   L(s)     := if b then max (F q) fb else F q,  Lc(s) := max 0 (min L(s) N),
--   mask(u)  := rand_bits_of_rand2 n (1/(n+1)) u,  q'(u) := xorBitstring best'(s) (mask u).
-- Definitional facts: fb' = L(s) and b' = true after one step, so L(step) = max (F q') L(s) ≥ L(s).
-- 
-- 1. RECALL.
--   g z s = potential1_fun n z s =
--     if F s.1 = F (bitstringCompl z.val) then 0
--     else (N + 1 − max 0 (min (if s.2.1 = true then max (F s.1) s.2.2.2 else F s.1) N)) / (N + 1)
--   [LEARNED] component read: bestFitnessSoFar fb (and the query, which the next step folds into best/fb);
--   bestSoFar is the parent of the next query.
--   Sampler: SCALAR rand_bits_of_rand2 n ((1:ENNReal)/(n+1)) composed with xorBitstring best'.
-- 
-- 2. GOOD SET AND ε1.
--   Good1 n z s = { u | potential1_fun n z (algorithm1_step n (u, s, F (algorithm1_query n s)))
--                         ≤ potential1_fun n z s − ε1 n }
--   ε1 n = 1 / ((n:ℝ) + (param_k:ℝ) + 1)
--   WHY: by definition of the set (Stage 10f `improves` is `fun s _ _ u hu => hu`). All the content is
--   moved to the mass stage 10h, which must exhibit, for every reachable non-optimal s, one mask D(s) with
--   step(D(s)) ∈ Good1 (see 3).
--   Worst case: best' on the LOCAL OPTIMUM onemax(best' xor z) = n − k (fitness n), where the only
--   improvement is the jump to the optimum (k specific bits).
-- 
-- 3. pGood1.
--   pGood1 n = (1/((n:ℝ)+1))^(param_k + 1)
--   Computation. Invariant (by induction on ReachableWith, base b = false vacuous):
--     b = true → fb = F best. Hence F best'(s) = L(s), and 0 ≤ L(s) ≤ N (range of value_v), so Lc(s) = L(s)
--     and for non-optimal s, g(s) = (N+1−L(s))/(N+1) ≥ 1/(N+1) = ε1.
--   Let y := xorBitstring best' z.val, m := onemax y. Two cases:
--    (a) m < ((n − param_k : ℕ) : ℝ) (slope): F best' = K + m. Pick i with getBit y i = false (exists,
--        m < n). D := flipBit (all_zeros_bitstring n) i, so q'(D) = flipBit best' i (xor_flipBit),
--        onemax(q' xor z) = m + 1 ≤ n − k, F q' = K + m + 1 = L(s) + 1; hence L(step) ≥ L(s)+1,
--        Lc(step) ≥ Lc(s) + 1 (L(s)+1 ≤ N), so g(step) ≤ (N+1−L(s)−1)/(N+1) = g(s) − ε1 (or g(step) = 0).
--        |D| = 1 ≤ param_k.
--    (b) m ≥ (n − param_k : ℕ) (gap, local optimum, or best' already optimal): D := xorBitstring best'
--        (bitstringCompl z.val), q'(D) = bitstringCompl z.val (xor_bitstring_xxy), so g(step) = 0 ≤ g(s) − ε1.
--        |D| = #{i | getBit y i = false} = n − m ≤ param_k (if k ≤ n: n − m ≤ k; if k > n: n − m ≤ n < k).
--   Probability. prob_rand_bits_of_unif3_toReal (p := 1/(n+1), hp from one_div_succ_toReal):
--     μ{mask = D}.toReal = ∏ i, (if getBit D i then p else 1 − p) = p^|D| · (1−p)^(n−|D|)
--       ≥ p^k · (1−p)^n ≥ p^k · (1 − n p) = p^k · p = p^(k+1)
--   (Finset.prod_ite + prod_const; p ≤ 1 so p^|D| ≥ p^k for |D| ≤ k; 1−p ≤ 1 so (1−p)^(n−|D|) ≥ (1−p)^n;
--    Bernoulli one_add_mul_le_pow with a = −p). Monotonicity μ{mask = D} ≤ μ(Good1) by measure_mono since
--   {mask = D} ⊆ Good1.
-- 
-- 4. NEGATIVE SETS.
--   Can g increase? NO. If g(s) > 0 then s is non-optimal and g(s) = (N+1−Lc(s))/(N+1); after the step
--   g(step) is either 0 or (N+1−Lc(step))/(N+1) with Lc(step) ≥ Lc(s), because fb' = L(s) definitionally
--   and L(step) = max (F q') fb' ≥ fb' (clamp is monotone). No invariant needed.
--   Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--   "a draw that increases g would contradict L(step) = max (F q') L(s) ≥ L(s) (elitist selection: the
--    stored best fitness never decreases) together with the monotone clamp."
--   q_mass/r_mass: μ ∅ = 0 ≤ p/2, ≤ ε p / 4.
-- 
-- 5. JUMP SET AND pj1.
--   Jump1 n z s = { u | potential1_fun n z (algorithm1_step n (u, s, F (algorithm1_query n s))) = 0 }
--   pj1 n = (1/((n:ℝ)+1))^(n:ℕ)      (0 < pj1 < 1 since 0 < 1/(n+1) < 1 and n ≥ 1)
--   Why g = 0: by definition of the set (`jumps` is `fun s _ u hu => hu`).
--   Mass for EVERY reachable s (no optimality hypothesis, no invariant needed): D0 := xorBitstring
--   best'(s) (bitstringCompl z.val) gives q' = bitstringCompl z.val (xor_bitstring_xxy), whose fitness
--   is the optimum, so the guard of g holds and g(step) = 0; {mask = D0} ⊆ Jump1 and
--   μ{mask = D0}.toReal = ∏ i (if getBit D0 i then p else 1−p) ≥ ∏ i p = p^n, since p ≤ 1 − p
--   (p = 1/(n+1) ≤ 1/2 for n ≥ 1). Uniform in s because every factor is ≥ p.
-- 
-- 6. SPEEDUP CERTIFICATE.
--   ε1 n * pGood1 n = 1 / ((n + k + 1) · (n+1)^(k+1)).
--   δ = 1: need 2 · 2^(−n) < 1/((n+k+1)(n+1)^(k+1)), i.e. 2 (n+k+1)(n+1)^(k+1) < 2^n.
--   Polynomial (degree k+2 in n, k a fixed constant) vs exponential: holds for all n > n0(k). The ∃ n0 is
--   obtained non-constructively from tendsto_pow_const_div_const_pow_of_one_lt (n^(k+2)/2^n → 0) with
--   (n+k+1)(n+1)^(k+1) ≤ (k+2)·(2n)^(k+2)/… for n ≥ 1, or explicitly e.g. n0 = 16 (k+2)^2 via induction
--   (base case n0, step doubling 2^n vs factor ((n+2)/(n+1))^(k+2) ≤ 2). Crossover grows with k; for k = 2
--   it is around n ≈ 30. This is the hardest arithmetic obligation; k is opaque, so n0 must be given as a
--   function of param_k (or obtained by an eventually/atTop argument).
-- 
-- 7. LEAN PROVABILITY.
--   10e: Good1 and Jump1 are neither idiom (ii) nor (iii); they are sublevel/level sets of the
--     measurable map Φ(s,u) := potential1_fun n z (algorithm1_step n (u, s, F (algorithm1_query n s))):
--     Good1: measurableSet_le Φ-measurable (potential1_measurable.comp measurable_fst |>.sub_const);
--     Jump1: Φ-measurable (measurableSet_singleton 0). Φ measurable = potential1_measurable ∘
--     algorithm1_step_meas ∘ (measurable_snd, measurable_fst, (measurable_of_countable F) ∘
--     algorithm1_query_meas ∘ measurable_fst). Worsen1, BigWorsen1: idiom (i) MeasurableSet.const False / ∅.
--   10f: improves / jumps by definition of the sets; worsens / bigworsens: the monotonicity L(step) ≥ L(s)
--     (no invariant). No reachability needed.
--   10h: Good1_mass via prob_rand_bits_of_unif3_toReal (scalar bias 1/(n+1), hp from
--     one_div_succ_toReal: p ∈ [0,1]); needs the invariant b = true → fb = F best (induction on
--     ReachableWith, not a Stage-2 lemma) plus the onemax bookkeeping of case (a)/(b).
--   10i: Jump1_mass via prob_rand_bits_of_unif3_toReal; uniform because each factor ≥ p; no invariant.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := (1 / ((n:ℝ) + 1)) ^ (param_k + 1)

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 1)) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  apply div_pos one_pos
  linarith

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  apply pow_pos
  apply div_pos one_pos
  linarith

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  apply pow_pos
  apply div_pos one_pos
  linarith

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := le_of_lt (div_pos one_pos (by linarith))
  have h1 : 1 / ((n:ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h2 : (n:ℕ) ≠ 0 := PNat.ne_zero n
  first
  | exact pow_lt_one₀ h0 h1 h2
  | exact pow_lt_one h0 h1 h2

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have hK : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (param_k + 2) (by norm_num : (1:ℝ) < 2)
  have hc : (0:ℝ) < 1 / (4 * ((param_k:ℝ) + 1)) := by positivity
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hc))
  refine ⟨1, one_pos, ⟨M + 1, Nat.succ_pos M⟩, ?_⟩
  intro n hn
  have hn' : M + 1 < (n:ℕ) := by
    first
    | exact hn
    | exact (PNat.coe_lt_coe _ _).mpr hn
  have h0 : ε0 n * p0 n = 1 / (2:ℝ) ^ (n:ℕ) := by
    unfold ε0 p0
    simp only [one_mul]
    unfold punif_n
    first
    | simp [one_div_pow, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv]
    | norm_num [one_div_pow, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv]
    | skip
  have hMn := hM ((n:ℕ) + 1) (by omega)
  push_cast at hMn
  set x : ℝ := (n:ℝ) + 1 with hxdef
  set A : ℝ := (2:ℝ) ^ (n:ℕ) with hAdef
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hx : 0 < x := by rw [hxdef]; linarith
  have hA : 0 < A := by positivity
  have h2A : (2:ℝ) ^ ((n:ℕ) + 1) = 2 * A := by rw [hAdef, pow_succ]; ring
  rw [h2A] at hMn
  have hM2 : x ^ (param_k + 2) * (4 * ((param_k:ℝ) + 1)) < 1 * (2 * A) := by
    first
    | exact (div_lt_div_iff (by positivity) (by positivity)).mp hMn
    | exact (div_lt_div_iff_of_pos (by positivity) (by positivity)).mp hMn
  have h1 : (n:ℝ) + (param_k:ℝ) + 1 ≤ ((param_k:ℝ) + 1) * x := by
    rw [hxdef]; nlinarith
  have hxk : 0 < x ^ (param_k + 1) := pow_pos hx _
  have key : 2 * (((n:ℝ) + (param_k:ℝ) + 1) * x ^ (param_k + 1)) < A := by
    have e : x ^ (param_k + 2) = x ^ (param_k + 1) * x := pow_succ x (param_k + 1)
    rw [e] at hM2
    calc 2 * (((n:ℝ) + (param_k:ℝ) + 1) * x ^ (param_k + 1))
        ≤ 2 * ((((param_k:ℝ) + 1) * x) * x ^ (param_k + 1)) := by
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hxk)
          linarith
      _ < A := by nlinarith
  rw [h0]
  unfold ε1 pGood1
  rw [← hxdef, one_div_pow, _root_.div_mul_div_comm, one_mul]
  have hB : 0 < ((n:ℝ) + (param_k:ℝ) + 1) * x ^ (param_k + 1) := by positivity
  rw [show (1 + (1:ℝ)) * (1 / A) = 2 / A by ring]
  first
  | exact (div_lt_div_iff hA hB).mpr (by linarith)
  | exact (div_lt_div_iff_of_pos hA hB).mpr (by linarith)

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s)))
          ≤ potential1_fun n z s - ε1 n }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s)))
          = 0 }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hQ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm1_query n q.1)) :=
    (measurable_of_countable ((problemClass n).F z)).comp
      ((algorithm1_query_meas n).comp measurable_fst)
  have hArg : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1))) := by
    first
    | exact measurable_snd.prodMk (measurable_fst.prodMk hQ)
    | exact measurable_snd.prod_mk (measurable_fst.prod_mk hQ)
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      potential1_fun n z (algorithm1_step n (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1)))) :=
    (potential1_measurable n z).comp ((algorithm1_step_meas n).comp hArg)
  have hR : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      potential1_fun n z q.1 - ε1 n) :=
    ((potential1_measurable n z).comp measurable_fst).sub_const _
  unfold Good1
  simp only [Set.mem_setOf_eq]
  exact measurableSet_le hΦ hR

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
      (problemClass n).F z (algorithm1_query n q.1)) :=
    (measurable_of_countable ((problemClass n).F z)).comp
      ((algorithm1_query_meas n).comp measurable_fst)
  have hArg : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1))) := by
    first
    | exact measurable_snd.prodMk (measurable_fst.prodMk hQ)
    | exact measurable_snd.prod_mk (measurable_fst.prod_mk hQ)
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      potential1_fun n z (algorithm1_step n (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1)))) :=
    (potential1_measurable n z).comp ((algorithm1_step_meas n).comp hArg)
  unfold Jump1
  simp only [Set.mem_setOf_eq]
  exact hΦ (measurableSet_singleton 0)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s _hreach _hpos u hu
  exact hu

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hK : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ X : ℝ, 0 ≤ ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min X ((n:ℝ) + (param_k:ℝ))))
      / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro X
    apply div_nonneg
    · have h2 : max 0 (min X ((n:ℝ) + (param_k:ℝ))) ≤ (n:ℝ) + (param_k:ℝ) :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · linarith
  have Gmono : ∀ A B : ℝ, A ≤ B →
      ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min B ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)
        ≤ ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min A ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro A B hAB
    have h1 : max 0 (min A ((n:ℝ) + (param_k:ℝ))) ≤ max 0 (min B ((n:ℝ) + (param_k:ℝ))) :=
      max_le_max (le_refl 0) (min_le_min_right _ hAB)
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hfb : ∀ s : Alg1State n,
      (if s.2.1 = true then
          (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
           else (s.2.2.1, s.2.2.2))
        else (s.1, (problemClass n).F z s.1)).2
      = (if s.2.1 = true then max ((problemClass n).F z s.1) s.2.2.2
         else (problemClass n).F z s.1) := by
    intro s
    split_ifs with hb hc
    · exact (max_eq_left hc).symm
    · exact (max_eq_right (le_of_lt (not_le.mp hc))).symm
    · rfl
  have hpot : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      = if (problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u)) = (problemClass n).F z (bitstringCompl z.val) then 0
        else (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (max ((problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u))) (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := fun s u => rfl
  have fin : ∀ (c : Prop) (dc : Decidable c) (A Lold : ℝ), Lold ≤ A →
      @ite ℝ c dc 0 (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (A) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) ≤ (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (Lold) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := by
    intro c dc A Lold h
    split_ifs
    · exact key _
    · exact Gmono _ _ h
  have hle : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      0 < potential1_fun n z s →
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
        ≤ potential1_fun n z s := by
    intro s u hpos
    have hguard : ¬ ((problemClass n).F z s.1 = (problemClass n).F z (bitstringCompl z.val)) := by
      intro h
      have h0 : potential1_fun n z s = 0 := by
        unfold potential1_fun; exact if_pos h
      linarith
    rw [hpot s u]
    unfold potential1_fun
    rw [if_neg hguard]
    exact fin _ _ _ _ (le_trans (le_of_eq (hfb s).symm) (le_max_right _ _))
  intro s _hreach hpos u hlt
  exact absurd hlt (not_lt.mpr (hle s u hpos))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hK : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ X : ℝ, 0 ≤ ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min X ((n:ℝ) + (param_k:ℝ))))
      / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro X
    apply div_nonneg
    · have h2 : max 0 (min X ((n:ℝ) + (param_k:ℝ))) ≤ (n:ℝ) + (param_k:ℝ) :=
        max_le (by linarith) (min_le_right _ _)
      linarith
    · linarith
  have Gmono : ∀ A B : ℝ, A ≤ B →
      ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min B ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)
        ≤ ((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min A ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1) := by
    intro A B hAB
    have h1 : max 0 (min A ((n:ℝ) + (param_k:ℝ))) ≤ max 0 (min B ((n:ℝ) + (param_k:ℝ))) :=
      max_le_max (le_refl 0) (min_le_min_right _ hAB)
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hfb : ∀ s : Alg1State n,
      (if s.2.1 = true then
          (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
           else (s.2.2.1, s.2.2.2))
        else (s.1, (problemClass n).F z s.1)).2
      = (if s.2.1 = true then max ((problemClass n).F z s.1) s.2.2.2
         else (problemClass n).F z s.1) := by
    intro s
    split_ifs with hb hc
    · exact (max_eq_left hc).symm
    · exact (max_eq_right (le_of_lt (not_le.mp hc))).symm
    · rfl
  have hpot : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      = if (problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u)) = (problemClass n).F z (bitstringCompl z.val) then 0
        else (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (max ((problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u))) (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := fun s u => rfl
  have fin : ∀ (c : Prop) (dc : Decidable c) (A Lold : ℝ), Lold ≤ A →
      @ite ℝ c dc 0 (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (A) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) ≤ (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (Lold) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := by
    intro c dc A Lold h
    split_ifs
    · exact key _
    · exact Gmono _ _ h
  have hle : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      0 < potential1_fun n z s →
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
        ≤ potential1_fun n z s := by
    intro s u hpos
    have hguard : ¬ ((problemClass n).F z s.1 = (problemClass n).F z (bitstringCompl z.val)) := by
      intro h
      have h0 : potential1_fun n z s = 0 := by
        unfold potential1_fun; exact if_pos h
      linarith
    rw [hpot s u]
    unfold potential1_fun
    rw [if_neg hguard]
    exact fin _ _ _ _ (le_trans (le_of_eq (hfb s).symm) (le_max_right _ _))
  have heps : 0 < ε1 n := by
    unfold ε1
    apply div_pos one_pos
    linarith
  intro s _hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ heps) hlt) (not_lt.mpr (hle s u hpos))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s _hreach u hu
  exact hu

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  have hK : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hk2 : 2 ≤ param_k := two_le_param_k
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = (n:ℕ) := by simp
  -- ── the potential after one step, and the selection facts ──
  have hfb : ∀ s : Alg1State n,
      (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2
      = (if s.2.1 = true then max ((problemClass n).F z s.1) s.2.2.2 else (problemClass n).F z s.1) := by
    intro s
    split_ifs with hb hc
    · exact (max_eq_left hc).symm
    · exact (max_eq_right (le_of_lt (not_le.mp hc))).symm
    · rfl
  have hpot : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      = if (problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u)) = (problemClass n).F z (bitstringCompl z.val) then 0
        else (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (max ((problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u))) (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := fun s u => rfl
  have hselfgen : ∀ s : Alg1State n, (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) →
      (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2 = (problemClass n).F z (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 := by
    intro s ih
    by_cases hb : s.2.1 = true
    · by_cases hc : (problemClass n).F z s.1 ≥ s.2.2.2
      · rw [if_pos hb, if_pos hc]
      · rw [if_pos hb, if_neg hc]; exact ih hb
    · rw [if_neg hb]
  have hinv : ∀ s : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base r =>
      intro h
      simp [algorithm1, algorithm1_init] at h
    | @next s0 r _ ih =>
      intro _
      exact hselfgen s0 ih
  -- ── G facts ──
  have Glow : ∀ X : ℝ, ε1 n ≤ (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (X) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := by
    intro X
    unfold ε1
    apply div_le_div_of_nonneg_right _ (by linarith)
    have h2 : max 0 (min X ((n:ℝ) + (param_k:ℝ))) ≤ ((n:ℝ) + (param_k:ℝ)) := max_le (by linarith) (min_le_right _ _)
    linarith
  have Gstep : ∀ L : ℝ, 0 ≤ L → L + 1 ≤ ((n:ℝ) + (param_k:ℝ)) → (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (L + 1) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) = (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (L) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) - ε1 n := by
    intro L h0 h1
    rw [min_eq_left h1, min_eq_left (show L ≤ ((n:ℝ) + (param_k:ℝ)) by linarith),
      max_eq_right (show (0:ℝ) ≤ L + 1 by linarith), max_eq_right h0]
    unfold ε1
    rw [div_sub_div_same]
    congr 1
    ring
  -- ── onemax as a cardinality ──
  have hbr : ∀ b : Bool, bool_to_real b = if b = true then (1:ℝ) else 0 := by
    intro b; cases b <;> simp [bool_to_real]
  have hom : ∀ y : Bitstring n, onemax y = (((Finset.univ.filter (fun k0 => getBit y k0 = true)).card : ℕ) : ℝ) := by
    intro y
    unfold onemax
    simp only [hbr]
    first
    | rw [Finset.sum_boole]
    | simp [Finset.sum_boole]
  have hcard_le : ∀ y : Bitstring n, (Finset.univ.filter (fun k0 => getBit y k0 = true)).card ≤ (n:ℕ) := by
    intro y
    exact (Finset.card_filter_le _ _).trans (le_of_eq hcard_univ)
  have hvalue_low : ∀ y : Bitstring n, (Finset.univ.filter (fun k0 => getBit y k0 = true)).card ≤ (n:ℕ) - param_k →
      value_v n y = (param_k:ℝ) + (((Finset.univ.filter (fun k0 => getBit y k0 = true)).card : ℕ) : ℝ) := by
    intro y h
    unfold value_v
    rw [if_pos (Or.inl (by rw [hom]; exact_mod_cast h)), hom]
  have hcompl : ∀ i : Fin n, getBit (bitstringCompl z.val) i = !getBit z.val i := by
    intro i
    have h := congrArg (fun x => getBit x i) (xor_complement z.val)
    simp only [getBit_xorBitstring, getBit_all_ones] at h
    revert h
    cases getBit (bitstringCompl z.val) i <;> cases getBit z.val i <;> decide
  -- ── the combinatorial core ──
  have core : ∀ (b' : Bitstring n) (v : ℝ), v = (problemClass n).F z b' →
      ∃ D : Bitstring n, (Finset.univ.filter (fun k0 => getBit D k0 = true)).card ≤ param_k ∧
        ((if (problemClass n).F z (xorBitstring b' D) = (problemClass n).F z (bitstringCompl z.val) then (0:ℝ)
          else (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (max ((problemClass n).F z (xorBitstring b' D)) v) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1))) ≤ (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (v) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) - ε1 n) := by
    intro b' v hv
    by_cases hm : (Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card < (n:ℕ) - param_k
    · -- slope: flip one bit on which b' agrees with z
      obtain ⟨i, hi⟩ : ∃ i : Fin n, ¬ getBit (xorBitstring b' z.val) i = true := by
        by_contra hne
        push_neg at hne
        have hall : (Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card = (n:ℕ) := by
          rw [Finset.filter_true_of_mem (fun i _ => hne i)]
          exact hcard_univ
        omega
      have hQ : xorBitstring b' (flipBit (all_zeros_bitstring n) i) = flipBit b' i := by
        apply (bitstring_ext_iff _ _).mp
        intro j
        by_cases hj : i = j
        · subst hj
          cases h : getBit b' i <;>
            simp [getBit_xorBitstring, getBit_flipBit_same, getBit_all_zeros, h]
        · rw [getBit_xorBitstring, getBit_flipBit_ne _ _ _ hj, getBit_flipBit_ne _ _ _ hj,
            getBit_all_zeros]
          simp
      have hfl : Finset.univ.filter (fun j => getBit (flipBit (xorBitstring b' z.val) i) j = true)
          = insert i (Finset.univ.filter (fun j => getBit (xorBitstring b' z.val) j = true)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hj : i = j
        · subst hj
          simp only [Bool.not_eq_true] at hi
          simp [getBit_flipBit_same, hi]
        · rw [getBit_flipBit_ne _ _ _ hj]
          simp [Ne.symm hj]
      have hnotin : i ∉ Finset.univ.filter (fun j => getBit (xorBitstring b' z.val) j = true) := by
        intro hmem
        exact hi (Finset.mem_filter.mp hmem).2
      have hAflip : (Finset.univ.filter (fun k0 => getBit (flipBit (xorBitstring b' z.val) i) k0 = true)).card
          = (Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card + 1 := by
        rw [hfl]
        first
        | exact Finset.card_insert_of_not_mem hnotin
        | exact Finset.card_insert_of_notMem hnotin
      have hD1 : (Finset.univ.filter (fun k0 => getBit (flipBit (all_zeros_bitstring n) i) k0 = true)).card = 1 := by
        have : Finset.univ.filter (fun j => getBit (flipBit (all_zeros_bitstring n) i) j = true)
            = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hj : i = j
          · subst hj; simp [getBit_flipBit_same, getBit_all_zeros]
          · rw [getBit_flipBit_ne _ _ _ hj, getBit_all_zeros]; simp [Ne.symm hj]
        rw [this, Finset.card_singleton]
      have hv' : v = (param_k:ℝ) + (((Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card : ℕ) : ℝ) := by
        rw [hv]
        exact hvalue_low _ (le_of_lt hm)
      have hFQ : (problemClass n).F z (flipBit b' i) = v + 1 := by
        show value_v n (xorBitstring (flipBit b' i) z.val) = v + 1
        rw [xor_flipBit, hvalue_low _ (by rw [hAflip]; omega), hAflip, hv']
        push_cast
        ring
      have hv0 : 0 ≤ v := by rw [hv']; positivity
      have hv1 : v + 1 ≤ ((n:ℝ) + (param_k:ℝ)) := by
        have hc : (Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card + 1 ≤ (n:ℕ) := by omega
        have hc' : (((Finset.univ.filter (fun k0 => getBit (xorBitstring b' z.val) k0 = true)).card : ℕ) : ℝ) + 1 ≤ (n:ℝ) := by
          exact_mod_cast hc
        rw [hv']; linarith
      refine ⟨flipBit (all_zeros_bitstring n) i, by rw [hD1]; omega, ?_⟩
      rw [hQ, hFQ, max_eq_left (show v ≤ v + 1 by linarith)]
      split_ifs
      · exact sub_nonneg.mpr (Glow v)
      · exact le_of_eq (Gstep v hv0 hv1)
    · -- gap / local optimum / optimum: jump straight to the optimum
      have hDi : ∀ i : Fin n, getBit (xorBitstring b' (bitstringCompl z.val)) i = true ↔
          ¬ getBit (xorBitstring b' z.val) i = true := by
        intro i
        rw [getBit_xorBitstring, hcompl, getBit_xorBitstring]
        cases getBit b' i <;> cases getBit z.val i <;> decide
      have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (Finset.univ : Finset (Fin n))) (fun i => getBit (xorBitstring b' z.val) i = true)
      have hcongr : Finset.univ.filter (fun i => getBit (xorBitstring b' (bitstringCompl z.val)) i = true)
          = Finset.univ.filter (fun i => ¬ getBit (xorBitstring b' z.val) i = true) :=
        Finset.filter_congr (fun i _ => hDi i)
      have hADb : (Finset.univ.filter (fun k0 => getBit (xorBitstring b' (bitstringCompl z.val)) k0 = true)).card ≤ param_k := by
        rw [hcongr]
        rw [hcard_univ] at hsplit
        omega
      refine ⟨xorBitstring b' (bitstringCompl z.val), hADb, ?_⟩
      rw [xor_bitstring_xxy, if_pos rfl]
      exact sub_nonneg.mpr (Glow v)
  -- ── the probability of one explicit mask ──
  have PROB : ∀ D : Bitstring n, (Finset.univ.filter (fun k0 => getBit D k0 = true)).card ≤ param_k →
      pGood1 n ≤ ∏ i : Fin n, (if getBit D i = true then 1 / ((n:ℝ) + 1) else 1 - 1 / ((n:ℝ) + 1)) := by
    intro D hD
    unfold pGood1
    have hpr0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
    have hpr1 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (1 / ((n:ℝ) + 1)) ^ param_k ≤ (1 / ((n:ℝ) + 1)) ^ (Finset.univ.filter (fun k0 => getBit D k0 = true)).card :=
      pow_le_pow_of_le_one hpr0 hpr1 hD
    have h2 : (1 - 1 / ((n:ℝ) + 1)) ^ (n:ℕ)
        ≤ (1 - 1 / ((n:ℝ) + 1)) ^ (Finset.univ.filter (fun i => ¬ getBit D i = true)).card :=
      pow_le_pow_of_le_one (by linarith) (by linarith)
        ((Finset.card_filter_le _ _).trans (le_of_eq hcard_univ))
    have h3 : 1 / ((n:ℝ) + 1) ≤ (1 - 1 / ((n:ℝ) + 1)) ^ (n:ℕ) := by
      have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1 / ((n:ℝ) + 1)) by linarith) (n:ℕ)
      have he : 1 + (n:ℝ) * -(1 / ((n:ℝ) + 1)) = 1 / ((n:ℝ) + 1) := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [he, ← sub_eq_add_neg] at hb
      exact hb
    rw [pow_succ]
    exact mul_le_mul h1 (le_trans h3 h2) hpr0 (pow_nonneg hpr0 _)
  -- ── assemble ──
  intro t s hreach hpos
  have hpos' : 0 < potential1_fun n z s := hpos
  have hguard : ¬ ((problemClass n).F z s.1 = (problemClass n).F z (bitstringCompl z.val)) := by
    intro h
    have h0 : potential1_fun n z s = 0 := by
      unfold potential1_fun; exact if_pos h
    linarith
  have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min ((if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := by
    unfold potential1_fun
    rw [if_neg hguard, ← hfb s]
  have hself := hselfgen s (hinv s hreach)
  obtain ⟨D, hDcard, hDgood⟩ := core _ _ hself
  have hsub : {ω | rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω) = D}
      ⊆ {ω | rand (t+1) ω ∈ Good1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω) = D := hω
    show potential1_fun n z (algorithm1_step n (rand (t+1) ω, s, (problemClass n).F z s.1))
      ≤ potential1_fun n z s - ε1 n
    rw [hpot s (rand (t+1) ω), hω', hgs]
    exact hDgood
  have hp : ((1:ENNReal) / (n + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [one_div_succ_toReal]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  have hprob := prob_rand_bits_of_unif3_toReal n ((1:ENNReal) / (n + 1)) hp rand h_rand (t+1) D
  rw [one_div_succ_toReal] at hprob
  have huniv : μ Set.univ = 1 := by
    have h0 := h_rand.2.2 0 ∅ (fun _ => ⟨0, by norm_num⟩) (fun _ => true)
    simpa [randBox] using h0
  have hfin : μ {ω | rand (t+1) ω ∈ Good1 n z s} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
  calc pGood1 n
      ≤ ∏ i : Fin n, (if getBit D i = true then 1 / ((n:ℝ) + 1) else 1 - 1 / ((n:ℝ) + 1)) :=
        PROB D hDcard
    _ = (μ {ω | rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω) = D}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hp : 0 ≤ pGood1 n := by
    unfold pGood1; apply pow_nonneg; apply div_nonneg zero_le_one; linarith
  rw [h]; simp
  linarith

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hK : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ pGood1 n := by
    unfold pGood1; apply pow_nonneg; apply div_nonneg zero_le_one; linarith
  have he : 0 ≤ ε1 n := by
    unfold ε1; apply div_nonneg zero_le_one; linarith
  rw [h]; simp
  positivity

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  have hpot : ∀ (s : Alg1State n) (u : ℕ → Set.Icc (0:ℝ) 1),
      potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      = if (problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u)) = (problemClass n).F z (bitstringCompl z.val) then 0
        else (((n:ℝ) + (param_k:ℝ) + 1 - max 0 (min (max ((problemClass n).F z (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) u))) (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).2) ((n:ℝ) + (param_k:ℝ)))) / ((n:ℝ) + (param_k:ℝ) + 1)) := fun s u => rfl
  intro t s _hreach
  have hsub : {ω | rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω)
        = xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (bitstringCompl z.val)}
      ⊆ {ω | rand (t+1) ω ∈ Jump1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω)
        = xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (bitstringCompl z.val) := hω
    show potential1_fun n z (algorithm1_step n (rand (t+1) ω, s, (problemClass n).F z s.1)) = 0
    rw [hpot s (rand (t+1) ω), hω', xor_bitstring_xxy, if_pos rfl]
  have hp : ((1:ENNReal) / (n + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [one_div_succ_toReal]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith
  have hprob := prob_rand_bits_of_unif3_toReal n ((1:ENNReal) / (n + 1)) hp rand h_rand (t+1)
    (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (bitstringCompl z.val))
  rw [one_div_succ_toReal] at hprob
  have huniv : μ Set.univ = 1 := by
    have h0 := h_rand.2.2 0 ∅ (fun _ => ⟨0, by norm_num⟩) (fun _ => true)
    simpa [randBox] using h0
  have hfin : μ {ω | rand (t+1) ω ∈ Jump1 n z s} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
  have hpr0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
  have hhalf : 1 / ((n:ℝ) + 1) ≤ 1 - 1 / ((n:ℝ) + 1) := by
    have h2 : 1 / ((n:ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hite : ∀ (c : Prop) (dc : Decidable c),
      1 / ((n:ℝ) + 1) ≤ @ite ℝ c dc (1 / ((n:ℝ) + 1)) (1 - 1 / ((n:ℝ) + 1)) := by
    intro c dc
    split_ifs
    · exact le_refl _
    · exact hhalf
  calc pj1 n
      = ∏ _i : Fin n, 1 / ((n:ℝ) + 1) := by
        unfold pj1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin n, (if getBit (xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (bitstringCompl z.val)) i = true
            then 1 / ((n:ℝ) + 1) else 1 - 1 / ((n:ℝ) + 1)) := by
        apply Finset.prod_le_prod
        · intro i _; exact hpr0
        · intro i _
          exact hite _ _
    _ = (μ {ω | rand_bits_of_rand2 n ((1:ENNReal) / (n + 1)) (rand (t+1) ω)
            = xorBitstring (if s.2.1 = true then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (s.1, (problemClass n).F z s.1)
                 else (s.2.2.1, s.2.2.2))
              else (s.1, (problemClass n).F z s.1)).1 (bitstringCompl z.val)}).toReal := hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal :=
        ENNReal.toReal_mono hfin (measure_mono hsub)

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
  · exact Good1_improves n n_gt_two z
  · exact Worsen1_worsens n n_gt_two z
  · exact BigWorsen1_bigworsens n n_gt_two z
  · exact Jump1_jumps n n_gt_two z
  · exact pj1_pos n n_gt_two
  · exact pj1_lt_one n n_gt_two
  · exact Good1_mass n n_gt_two z rand h_rand
  · exact Worsen1_mass n n_gt_two z rand h_rand
  · exact BigWorsen1_mass n n_gt_two z rand h_rand
  · exact Jump1_mass n n_gt_two z rand h_rand