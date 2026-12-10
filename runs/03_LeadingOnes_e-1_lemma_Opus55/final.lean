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
import Leanec4.RandomSearch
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
-- THE OBJECTIVE. The hidden instance carries TWO things: a bitstring z : Bitstring n and a
-- permutation p : Equiv.Perm (Fin n) of the positions. A search point is a bitstring
-- x : Bitstring n. We maximise, over x,
--   F i x := value_v n (permBitstring i.p (xorBitstring x i.z))                (a real number)
-- where
--   structure Inst (n : PNat) where
--     z : Bitstring n
--     p : Equiv.Perm (Fin n)
--   def permBitstring (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
--     bitstring_ofFn (fun i => getBit x (p i))
--   def value_v (n : PNat) (x : Bitstring n) : ℝ :=
--     ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)
-- and `bool_to_real b` is `1` for `true` and `0` for `false`.
--
-- BOTH COMPONENTS OF THE INSTANCE ARE HIDDEN. They are vocabulary for the ANALYSIS only, never
-- available to `query`/`step`, which observe fitness values alone. In particular the algorithm
-- cannot compute `p i` or `p.symm i` for any i: the ORDER in which positions matter to the
-- objective is not observable, only the fitness values it produces. An argument that has the
-- algorithm act on a particular position BECAUSE of where it sits in `p` is not implementable.
--
-- The class (`objClass n`) has
--   indexType := Inst n                       -- fields z, p
--   Instances := Set.univ                     -- EVERY (z, p) pair qualifies
--   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
--   abbrev problemClass (n : PNat) := objClass n
--   def problemWitness (n : PNat) : (problemClass n).Instances :=
--     ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩
-- There is no further parameter and no extra typeclass: `n` is the only argument.
--
-- `(problemClass n).F i x` is DEFINITIONALLY the expression above (`objClass` and `problemClass`
-- are both `abbrev`s), so `rfl` and `show` see through it, and
--   lemma obj_F_eq (n) (i) (x) : F i x = value_v n (permBitstring i.val.p (xorBitstring x i.val.z))
-- is that equation as a rewrite rule. In term position write `i.val.z` and `i.val.p`, not `↑i`
-- (see the coercion warning above) — the length index is a metavariable there and a bare `↑i`
-- will hang. F abbreviates `(problemClass n).F` throughout this block.
--
-- OPTIMALITY (this is what Stage 9c's opt-iff is stated against):
--   lemma obj_optimality (n) (i : (problemClass n).Instances) (x : Bitstring n) :
--     (∀ y : Bitstring n, F i y ≤ F i x) ↔ x = bitstringCompl i.val.z
-- Its LEFT-hand side is exactly the `is_optimal` condition, so this lemma rewrites any statement
-- about the query being optimal into an equation between bitstrings in one step. The permutation
-- does not appear: it fixes the all-ones string, so it does not move the optimum.
--   ⚠ UNIQUENESS IS SPECIFIC TO THIS RUN'S PROBLEM. Other classes have many optima and no such
--     lemma. Using it is fine — it is listed here for that purpose — but a design whose CORRECTNESS
--     argument needs a single named optimum does not survive a change of problem, so prefer a
--     zero-set argument phrased as "the query is fitness-maximal" where both work equally well.
--
-- THE WITNESS. On `problemWitness n` both the shift and the reindexing are trivial, so the
-- objective is `value_v n x`:
--   lemma obj_witness_F (n) (x) : F (problemWitness n) x = value_v n x
-- and a point of strictly intermediate fitness on it, for the Stage-9d existential:
--   lemma obj_witness_F_flip_zero (n) :
--     F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1
-- ⚠ The witness is ONE instance and its permutation is the identity. Nothing else in the class
--   has that shape, so a fact proved about the witness is not a fact about the class.
--
-- GENERIC HELPERS (about bitstrings, not about this objective):
--   `getBit_permBitstring (p) (x) (i) : getBit (permBitstring p x) i = getBit x (p i)`
--   `permBitstring_refl (x) : permBitstring (Equiv.refl (Fin n)) x = x`
--   `permBitstring_eq_all_ones_iff (p) (x) :
--       permBitstring p x = all_ones_bitstring n ↔ x = all_ones_bitstring n`
--   `permBitstring_flipBit (p) (x) (i) :
--       permBitstring p (flipBit x i) = flipBit (permBitstring p x) (p.symm i)`
--   `getBit_xorBitstring (x y) (i) : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)`
--   `getBit_flipBit_same (x) (i) : getBit (flipBit x i) i = ! getBit x i`
--   `getBit_flipBit_ne (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j`
--   `getBit_ofFn (f) (i) : getBit (bitstring_ofFn f) i = f i`
--   `xor_flipBit (y z) (i) : xorBitstring (flipBit y i) z = flipBit (xorBitstring y z) i`
--   `xor_complement (x) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n`
--   `xor_bitstring_all_zeros (x) : xorBitstring x (all_zeros_bitstring n) = x`
--   `xor_bitstring_reduce (x y z) (h : xorBitstring x z = xorBitstring y z) : x = y`
--   `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`
--   `bool_to_real_nonneg (b) : 0 ≤ bool_to_real b`
--   `bool_to_real_le_one (b) : bool_to_real b ≤ 1`
--   `all_ones_bitstring_i (n) (i) : getBit (all_ones_bitstring n) i = true`
--   `getBit_all_zeros (n) (i) : getBit (all_zeros_bitstring n) i = false`
--
-- GENERIC ANALYTIC HELPERS (about real arithmetic; nothing to do with this objective). These are
-- the usual route from a per-draw probability to a bound that survives being raised to a power —
-- the only analytic input is `Real.add_one_le_exp : t + 1 ≤ Real.exp t`:
--   `exp_neg_le_one_sub_inv (r) (hr : 1 < r) : Real.exp (-(1/(r-1))) ≤ 1 - 1/r`
--   `exp_neg_le_pow_one_sub_inv (r) (hr : 1 < r) (m : ℕ) :
--       Real.exp (-(m/(r-1))) ≤ (1 - 1/r)^m`
--   `exp_neg_ratio_le_pow (n) (r) (hr : 1 < r) (hnr : (n:ℝ) ≤ r) :
--       Real.exp (-(r/n)) ≤ (1 - 1/r)^(n-1)`
--   `exp_neg_one_le_pow_one_sub_inv (n) (hn : 2 ≤ (n:ℕ)) :
--       Real.exp (-1) ≤ (1 - 1/(n:ℝ))^(n-1)`
--   ⚠ `exp_neg_ratio_le_pow` NEEDS `(n:ℝ) ≤ r`: at r = 2, n = 100 the left side is 2⁻⁹⁹ and the
--     right side is about 0.98, so the inequality is false without it. The last lemma is the
--     r = n instance, and is the one that applies to a per-bit rate of 1/n.
--
-- THAT IS THE COMPLETE LIST OF SUPPLIED FACTS ABOUT THIS OBJECTIVE. Anything else you need about
-- it — how F ranges, what its possible values are, how F responds to a single bit flip, which
-- search points realise which values, what role the permutation plays — is TRUE BUT NOT GIVEN,
-- and you must state and prove it yourself from the definitions above before using it.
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
/-- An instance on `Fin n`: a hidden bitstring and a hidden permutation of the positions. -/
structure Inst (n : PNat) where
  z : Bitstring n
  p : Equiv.Perm (Fin n)

/-- `permBitstring p x` — the bitstring whose bit at position `i` is the bit of `x` at `p i`. -/
def permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) : Bitstring n :=
  bitstring_ofFn (fun i => getBit x (p i))

lemma getBit_permBitstring {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) (i : Fin n) :
    getBit (permBitstring p x) i = getBit x (p i) := getBit_ofFn _ _

lemma permBitstring_refl {n : ℕ} (x : Bitstring n) :
    permBitstring (Equiv.refl (Fin n)) x = x := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  rw [getBit_permBitstring]; rfl

lemma permBitstring_eq_all_ones_iff {n : PNat} (p : Equiv.Perm (Fin n)) (x : Bitstring n) :
    permBitstring p x = all_ones_bitstring n ↔ x = all_ones_bitstring n := by
  constructor
  · intro h
    refine (bitstring_ext_iff _ _).mp (fun j => ?_)
    have := congrArg (fun y => getBit y (p.symm j)) h
    simp only [getBit_permBitstring, Equiv.apply_symm_apply] at this
    simp [this, all_ones_bitstring_i]
  · intro h; subst h
    refine (bitstring_ext_iff _ _).mp (fun j => ?_)
    rw [getBit_permBitstring, all_ones_bitstring_i, all_ones_bitstring_i]

/-- `value_v n x` — the objective on one bitstring. -/
def value_v (n : PNat) (x : Bitstring n) : ℝ :=
  ∑ i : Fin n, ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)

abbrev objClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Inst n
  Instances := Set.univ
  nonempty := ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

  F i x := value_v n (permBitstring i.val.p (xorBitstring x i.val.z))

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

-- The pipeline contract fixes the arity: every stage says `problemClass n` and `problemWitness n`,
-- with `n : PNat` the only parameter.
abbrev problemClass (n : PNat) := objClass n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨⟨all_zeros_bitstring n, Equiv.refl _⟩, Set.mem_univ _⟩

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

/-- A bit flip at position `i` becomes a bit flip at position `p⁻¹ i` after reindexing. -/
lemma permBitstring_flipBit {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Bitstring n) (i : Fin n) :
    permBitstring p (flipBit x i) = flipBit (permBitstring p x) (p.symm i) := by
  refine (bitstring_ext_iff _ _).mp (fun j => ?_)
  by_cases h : p.symm i = j
  · subst h
    simp [getBit_permBitstring, getBit_flipBit_same]
  · have hij : i ≠ p j := by
      intro hc; exact h (by rw [hc, Equiv.symm_apply_apply])
    rw [getBit_permBitstring, getBit_flipBit_ne _ _ _ hij, getBit_flipBit_ne _ _ _ h,
      getBit_permBitstring]

lemma bool_to_real_le_one (b : Bool) : bool_to_real b ≤ 1 := by
  cases b <;> simp [bool_to_real]

-- ---------------------------------------------------------------------------------------------
-- Generic analytic facts (about real arithmetic; nothing problem-specific).  The only input is
-- `Real.add_one_le_exp : t + 1 ≤ exp t`.
-- ---------------------------------------------------------------------------------------------

/-- `1 - 1/r ≥ exp(-1/(r-1))`, from `exp t ≥ 1 + t` at `t = 1/(r-1)`. -/
lemma exp_neg_le_one_sub_inv (r : ℝ) (hr : 1 < r) :
    Real.exp (-(1 / (r - 1))) ≤ 1 - 1 / r := by
  have hr1 : (0:ℝ) < r - 1 := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have h1 : (1 / (r - 1)) + 1 ≤ Real.exp (1 / (r - 1)) := Real.add_one_le_exp _
  have h2 : (1 / (r - 1)) + 1 = r / (r - 1) := by field_simp
  have h3 : r / (r - 1) ≤ Real.exp (1 / (r - 1)) := by rw [← h2]; exact h1
  have h4 : (0:ℝ) < Real.exp (1 / (r - 1)) := Real.exp_pos _
  have hc : (0:ℝ) < 1 - 1 / r := by
    rw [sub_pos, div_lt_one hr0]; linarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff h4]
  calc (1:ℝ) = (1 - 1 / r) * (r / (r - 1)) := by field_simp
    _ ≤ (1 - 1 / r) * Real.exp (1 / (r - 1)) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hc)

/-- The same, raised to a natural power: `(1 - 1/r)^m ≥ exp(-m/(r-1))`. -/
lemma exp_neg_le_pow_one_sub_inv (r : ℝ) (hr : 1 < r) (m : ℕ) :
    Real.exp (-(m / (r - 1))) ≤ (1 - 1 / r) ^ m := by
  have hsplit : Real.exp (-(m / (r - 1))) = (Real.exp (-(1 / (r - 1)))) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hsplit]
  exact pow_le_pow_left (le_of_lt (Real.exp_pos _)) (exp_neg_le_one_sub_inv r hr) m

/-- `(1 - 1/r)^(n-1) ≥ exp(-r/n)`.  The hypothesis `n ≤ r` is REQUIRED, not a convenience: at
`r = 2, n = 100` the left side is 2⁻⁹⁹ and the right side is about 0.98.  At `r = n` the two sides
are `(1 - 1/n)^(n-1)` and `1/e`, which is the classical instance below. -/
lemma exp_neg_ratio_le_pow (n : PNat) (r : ℝ) (hr : 1 < r) (hnr : (n : ℝ) ≤ r) :
    Real.exp (-(r / n)) ≤ (1 - 1 / r) ^ ((n : ℕ) - 1) := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hr1 : (0:ℝ) < r - 1 := by linarith
  have hcast : (((n : ℕ) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have h1n : (1:ℕ) ≤ (n : ℕ) := n.pos
    push_cast [Nat.cast_sub h1n]
    ring
  have hkey : ((n : ℝ) - 1) / (r - 1) ≤ r / n := by
    rw [div_le_div_iff hr1 hn0]
    nlinarith [hnr, hn0]
  calc Real.exp (-(r / n)) ≤ Real.exp (-(((n : ℝ) - 1) / (r - 1))) := by
        rw [Real.exp_le_exp]; linarith
    _ = Real.exp (-((((n : ℕ) - 1 : ℕ) : ℝ) / (r - 1))) := by rw [hcast]
    _ ≤ (1 - 1 / r) ^ ((n : ℕ) - 1) := exp_neg_le_pow_one_sub_inv r hr _

/-- The classical instance `r = n`: `(1 - 1/n)^(n-1) ≥ 1/e`. -/
lemma exp_neg_one_le_pow_one_sub_inv (n : PNat) (hn : 2 ≤ (n : ℕ)) :
    Real.exp (-1) ≤ (1 - 1 / (n : ℝ)) ^ ((n : ℕ) - 1) := by
  have hn1 : (1:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := exp_neg_ratio_le_pow n (n : ℝ) hn1 le_rfl
  have hn0 : ((n : ℝ)) ≠ 0 := by positivity
  rwa [div_self hn0] at h

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED.  Exactly these appear in the `@problem_facts` block below.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- The objective, unfolded.  `objClass` and `problemClass` are `abbrev`s, so this is `rfl`. -/
lemma obj_F_eq (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F i x = value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := rfl

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- WITHHELD.  Proved so that this card is a self-contained consistency check, and so that any of
-- them can be promoted by editing the facts block alone.  NOT advertised: the ablation is about
-- whether the model derives these unaided.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

section Withheld

variable (n : PNat)

lemma value_v_term_nonneg (x : Bitstring n) (i : Fin n) :
    0 ≤ ∏ j ∈ Finset.Iic i, bool_to_real (getBit x j) :=
  Finset.prod_nonneg (fun _ _ => bool_to_real_nonneg _)

lemma value_v_term_le_one (x : Bitstring n) (i : Fin n) :
    (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) ≤ 1 :=
  Finset.prod_le_one (fun _ _ => bool_to_real_nonneg _) (fun _ _ => bool_to_real_le_one _)

lemma value_v_lb (x : Bitstring n) : 0 ≤ value_v n x :=
  Finset.sum_nonneg (fun i _ => value_v_term_nonneg n x i)

lemma value_v_ub (x : Bitstring n) : value_v n x ≤ n := by
  calc value_v n x ≤ ∑ _i : Fin n, (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => value_v_term_le_one n x i)
    _ = n := by simp

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_a (x : Bitstring n) (i : Fin n)
    (hlt : ∀ j : Fin n, j < i → getBit x j = true) (hi : getBit x i = false) :
    value_v n x = (i : ℕ) := by
  have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit x j))
      = if k ∈ Finset.Iio i then 1 else 0 := by
    intro k
    by_cases hk : k < i
    · rw [if_pos (Finset.mem_Iio.mpr hk)]
      refine Finset.prod_eq_one (fun j hj => ?_)
      rw [hlt j (lt_of_le_of_lt (Finset.mem_Iic.mp hj) hk)]
      simp [bool_to_real]
    · rw [if_neg (by simpa [Finset.mem_Iio] using hk)]
      exact Finset.prod_eq_zero (Finset.mem_Iic.mpr (not_lt.mp hk))
        (by rw [hi]; simp [bool_to_real])
  unfold value_v
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]

/-- Withheld; see the decode table in this file's header. -/
lemma value_v_fact_b (i : Fin n) :
    value_v n (flipBit (all_ones_bitstring n) i) = (i : ℕ) := by
  refine value_v_fact_a n _ i (fun j hj => ?_) ?_
  · rw [getBit_flipBit_ne _ _ _ (ne_of_gt hj)]; exact all_ones_bitstring_i _ j
  · rw [getBit_flipBit_same, all_ones_bitstring_i]; rfl

/-- Withheld; see the decode table in this file's header. -/
lemma obj_fact_c (i : (problemClass n).Instances) (j : Fin n) :
    (problemClass n).F i (flipBit (bitstringCompl i.val.z) j) = (i.val.p.symm j : ℕ) := by
  rw [obj_F_eq, xor_flipBit, xor_complement, permBitstring_flipBit,
    (permBitstring_eq_all_ones_iff i.val.p (all_ones_bitstring n)).mpr rfl]
  exact value_v_fact_b n _

lemma obj_F_lb (i : (problemClass n).Instances) (x : Bitstring n) :
    0 ≤ (problemClass n).F i x := value_v_lb n _

lemma obj_F_ub (i : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F i x ≤ n := value_v_ub n _

end Withheld

-- Needed by the advertised optimality lemma below, so proved here; not advertised.
lemma value_v_all_true (n : PNat) (x : Bitstring n) (h : ∀ i, getBit x i = true) :
    value_v n x = n := by
  have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) = 1 := by
    intro k
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [h j]; simp [bool_to_real]
  unfold value_v
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

lemma value_v_all_ones (n : PNat) : value_v n (all_ones_bitstring n) = n :=
  value_v_all_true n _ (fun i => all_ones_bitstring_i _ i)

lemma value_v_eq_n_iff (n : PNat) (x : Bitstring n) :
    value_v n x = n ↔ x = all_ones_bitstring n := by
  constructor
  · intro h
    have key : ∀ i : Fin n, (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) = 1 := by
      intro i
      by_contra hne
      have hlt : value_v n x < (n:ℝ) := by
        have := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun k => ∏ j ∈ Finset.Iic k, bool_to_real (getBit x j)) (g := fun _ => (1:ℝ))
          (fun k _ => value_v_term_le_one n x k)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (value_v_term_le_one n x i) hne⟩
        simpa [value_v] using this
      rw [h] at hlt; exact lt_irrefl _ hlt
    have hall : ∀ i, getBit x i = true := by
      intro i
      by_contra hb
      have hfalse : getBit x i = false := by simpa using hb
      have hzero : (∏ j ∈ Finset.Iic i, bool_to_real (getBit x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Iic.mpr le_rfl) (by rw [hfalse]; simp [bool_to_real])
      rw [key i] at hzero; norm_num at hzero
    exact (bitstring_ext_iff x (all_ones_bitstring n)).mp
      (fun i => by rw [hall i, all_ones_bitstring_i])
  · intro h; subst h; exact value_v_all_ones n

-- ═══════════════════════════════════════════════════════════════════════════════════════════
-- ADVERTISED (continued): the Stage-9c optimality characterisation and the Stage-9d witness.
-- ═══════════════════════════════════════════════════════════════════════════════════════════

/-- OPTIMALITY: `x` is fitness-maximal iff it is the complement of the hidden bitstring.  The
hidden permutation does not move the optimum: it fixes the all-ones string. -/
lemma obj_optimality (n : PNat) (i : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y : Bitstring n, (problemClass n).F i y ≤ (problemClass n).F i x)
      ↔ x = bitstringCompl i.val.z := by
  constructor
  · intro h
    have h2 : (n:ℝ) ≤ value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := by
      calc (n:ℝ) = value_v n (all_ones_bitstring n) := (value_v_all_ones n).symm
        _ = value_v n (permBitstring i.val.p
              (xorBitstring (bitstringCompl i.val.z) i.val.z)) := by
              rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.p _).mpr rfl]
        _ ≤ value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) := h (bitstringCompl i.val.z)
    have h4 : value_v n (permBitstring i.val.p (xorBitstring x i.val.z)) = n :=
      le_antisymm (value_v_ub n _) h2
    have h5 : xorBitstring x i.val.z = all_ones_bitstring n :=
      (permBitstring_eq_all_ones_iff i.val.p _).mp ((value_v_eq_n_iff n _).mp h4)
    refine xor_bitstring_reduce x (bitstringCompl i.val.z) i.val.z ?_
    rw [h5, xor_complement]
  · intro h; subst h
    intro y
    show value_v n (permBitstring i.val.p (xorBitstring y i.val.z))
        ≤ value_v n (permBitstring i.val.p (xorBitstring (bitstringCompl i.val.z) i.val.z))
    rw [xor_complement, (permBitstring_eq_all_ones_iff i.val.p _).mpr rfl, value_v_all_ones]
    exact value_v_ub n _

/-- On the witness both the shift and the reindexing are trivial, so the objective is
`value_v n x`. -/
lemma obj_witness_F (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = value_v n x := by
  rw [obj_F_eq]
  show value_v n (permBitstring (Equiv.refl (Fin n)) (xorBitstring x (all_zeros_bitstring n)))
      = value_v n x
  rw [permBitstring_refl, xor_bitstring_all_zeros]

/-- A point of strictly intermediate fitness on the witness: value `1`, strictly between the
value `0` at the all-zeros string and the value `n` at the optimum, once `n ≥ 2`. -/
lemma obj_witness_F_flip_zero (n : PNat) :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1 := by
  rw [obj_witness_F]
  unfold value_v
  rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
  · refine Finset.prod_eq_one (fun j hj => ?_)
    have hj0 : j = (⟨0, n.pos⟩ : Fin n) :=
      Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (Finset.mem_Iic.mp hj)))
    rw [hj0, getBit_flipBit_same, getBit_all_zeros]
    simp [bool_to_real]
  · intro k _ hk
    exact Finset.prod_eq_zero (Finset.mem_Iic.mpr le_rfl)
      (by rw [getBit_flipBit_ne _ _ _ (Ne.symm hk), getBit_all_zeros]; simp [bool_to_real])
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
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
-- DESIGN-LOCK FORM — algorithm1 (generation 1)
-- 
-- 0's step rule, in one sentence:
--   algorithm0 draws every query as a fresh unbiased 1/2 bitstring independent of the state, and only
--   bookkeeps the best-so-far point and its fitness (which never influence the draw).
-- 
-- WHERE 0 LOSES ε·p:
--   Everywhere, and worst exactly at states close to the optimum (e.g. best-so-far has n-1 leading
--   correct positions): the probability that the next query improves is still ≈ 2⁻ⁿ·(#better points),
--   because the draw never reads best-so-far. The information that the stored best already has a long
--   correct prefix (in permuted order) is thrown away at every step.
-- 
-- THE CHANGE that raises ε·p at exactly that state:
--   (1) change the QUERY SHAPE: nextQuery := xorBitstring best (mask) — a full-support perturbation of
--       the elitist best-so-far point instead of a fresh uniform point; and
--   (2) (sampled with the per-bit sampler rand_bits_of_rand2_vec and a rate vector recomputed every
--       step, so the measurability/inversion lemmas for state-dependent biases apply directly)
--   (3) change the UPDATE RULE of the draw's parameter: the mask's per-bit rate is a FITNESS-DRIVEN
--       quantity c(fbest) = 1/(max fbest 0 + 2), recomputed each step from the best fitness observed,
--       so a state whose best has a long correct prefix flips fewer bits (protecting the prefix) while
--       a poor state flips more.
--   An improving draw at a state whose best has value m then needs only: the mask leaves the m
--   prefix positions untouched and flips the (m+1)-th position — probability c(1-c)^m, which with
--   c = 1/(m+2) is ≥ 1/(e(m+2)) ≥ 1/(e(n+1)).
-- 
-- WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--   Kept: the state layout (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar), init (uniform 1/2
--   first query, all_zeros placeholder best, fitness 0), the positive-guard selection rule
--   `if isInitialised then (if fx' ≥ fx then (x', fx') else (x, fx)) else (x', fx')`, and query = state.1.
--   From these I inherit P1 (non-injective query, same witness pattern) and the elitist monotonicity of
--   the stored best fitness.
--   Redesigned: the query shape (XOR-composition with the stored best — O1 is re-argued via the XOR
--   inverse), and the draw's bias (fitness-dependent rate instead of constant 1/2 — carries O3/O4).
-- 
-- ALTERNATIVE SKETCHED (different structural element): a per-bit bias vector ps : Fin n → ENNReal
--   (cGA-style), updated toward the winner of (query, best) with a clamp to [1/n, 1-1/n], and the query
--   drawn directly as rand_bits_of_rand2_vec n ps rand. Rejected: on this permuted leading-prefix class
--   the vector update can regress on the prefix (non-empty Worsen set with hard-to-bound mass), and the
--   worst-case p is governed by the clamp, not by the prefix structure. The XOR/elitist design has
--   Worsen = ∅ and a clean combinatorial Good set.
-- 
-- EXPECTED EFFECT on ε·p:  2⁻ⁿ → Θ(1/n²)  (ε ≈ 1/(n+1), p ≈ 1/(e(n+1)) at the worst state).
-- 
-- STATE tuple + meaning of each component:
--   abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
--     .1       nextQuery        : the point queried next
--     .2.1     isInitialised    : false only before the first fitness has been observed
--     .2.2.1   bestSoFar        [LEARNED] best queried point so far (elitist); D is centred on it
--     .2.2.2   bestFitnessSoFar [LEARNED] its fitness; D's per-bit flip rate is 1/(max · 0 + 2)
-- 
-- query expression:
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
-- init expression:
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
-- 
-- step expression:
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx) := state
--     let (current_best, current_best_fitness) :=
--       if isInitialised then
--         (if fx' ≥ fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     let nextQuery := xorBitstring current_best
--       (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max current_best_fitness 0 + 2))) rand)
--     (nextQuery, true, current_best, current_best_fitness)
-- 
-- P1 non-injective query — witnessing pair:
--   (all_zeros_bitstring n, false, all_zeros_bitstring n, 0) and
--   (all_zeros_bitstring n, true,  all_zeros_bitstring n, 0): distinct states, same query.
-- 
-- P2 not-random-search:
--   nextQuery = xorBitstring current_best (rand_bits_of_rand2_vec n (fun _ => c) rand) with c = 1/(max f 0 + 2) ≤ 1/2,
--   and c < 1/2 whenever the best fitness is > 0; so the distribution of nextQuery is concentrated
--   around current_best (probability of current_best itself is (1-c)^n > 2⁻ⁿ), not uniform.
-- 
-- P3 completeness1:
--   Let c := ENNReal.ofReal (1 / (max cf 0 + 2)); c < 1 because 1/(max cf 0 + 2) ≤ 1/2 < 1
--   (ENNReal.ofReal_lt_one.mpr) — no reachability needed (CASE A, clamp at the point of use).
--   Seed: S := xorBitstring cb x, rand := rand_of_bitstring n S. Chain:
--     nextQuery = xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => c) (rand_of_bitstring n (xorBitstring cb x)))
--               = xorBitstring cb (xorBitstring cb x)        -- rand_inverse_vec n (fun _ => c) (fun _ => hc) _
--               = x                                          -- xor_bitstring_xxy
-- 
-- P4 non-absorbing:
--   rand1 := rand_of_bitstring n (all_zeros_bitstring n), rand2 := rand_of_bitstring n (all_ones_bitstring n).
--   Next queries: xorBitstring cb all_zeros = cb and xorBitstring cb all_ones ≠ cb (they differ at every
--   bit), for every state and every f.
-- 
-- P5 adaptive:
--   `fx' ≥ fx` (when initialised) decides whether the new best and best fitness are (x', fx') or kept;
--   both the centre of the next draw and its flip rate depend on that outcome.
-- 
-- P6 search-not-decoding:
--   bestSoFar: the best point the run itself has queried (a trajectory statistic, not the hidden z or p).
--   bestFitnessSoFar: the best fitness value observed (a trajectory statistic).
--   nextQuery is always a SAMPLE (random XOR perturbation) around bestSoFar; no reconstruction of the
--   instance is stored, no probe phase, no solver or enumeration.
-- 
-- DRIFT STORY:
--   what the potential should MEASURE: the fitness shortfall of the best point known to the state
--     (max of the pending query's value and bestSoFar's value once initialised), normalised to [0,1],
--     forced to 0 exactly when the pending query is optimal.
--   which STATE COMPONENT: bestSoFar (together with the pending nextQuery), both [LEARNED]/fitness-selected.
--   update statement: bestSoFar ← better of (previous query, bestSoFar) by the observed f; rate ← 1/(f_best+2).
--   drift story: elitist selection means the potential never increases (Worsen = ∅). An improving draw
--     needs only "keep the prefix, flip the next position": probability ≥ c(1-c)^m with c = 1/(m+2),
--     i.e. ≥ 1/(e(n+1)) instead of ≈ 2⁻ⁿ, and each improvement lowers the potential by ≥ 1/(n+1).
--     Jump: the single mask xorBitstring best (optimum) has probability ≥ (1/(n+1))^n > 0 from every state.
--   what could make it FAIL: the late phase m ≈ n-1, where p ≈ 1/(e(n+1)) is minimal; and the analysis
--     needs the invariant bestFitnessSoFar = F(bestSoFar) on reachable (true-fitness) states to tie the
--     rate to the prefix length. The jump probability is only (n+1)^{-n}, and the potential ignores the
--     free (non-prefix) bits, so a design exploiting those bits could improve p further.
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
  let nextQuery := xorBitstring current_best
    (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max current_best_fitness 0 + 2))) rand)
  (nextQuery, true, current_best, current_best_fitness)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hxor : ∀ {f g : ((ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) :=
    fun hf hg =>
      (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp
        (hf.prod_mk hg)
  have hsel : Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      (if a.2.1.2.1 then (if a.2.2 ≥ a.2.1.2.2.2 then (a.2.1.1, a.2.2) else (a.2.1.2.2.1, a.2.1.2.2.2))
        else (a.2.1.1, a.2.2) : Bitstring n × ℝ)) := by
    measurable_tuple
  unfold algorithm1_step
  dsimp only
  refine Measurable.prod_mk ?_ (Measurable.prod_mk measurable_const (Measurable.prod_mk ?_ ?_))
  · refine hxor (measurable_fst.comp hsel) ?_
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_fst
    refine measurable_pi_lambda _ (fun _ => ?_)
    exact ENNReal.measurable_ofReal.comp (measurable_const.div
      (((measurable_snd.comp hsel).max measurable_const).add measurable_const))
  · exact measurable_fst.comp hsel
  · exact measurable_snd.comp hsel

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, best, fbest⟩ := state
  have hc : ∀ r : ℝ, ENNReal.ofReal (1 / (max r 0 + 2)) < 1 := by
    intro r
    rw [ENNReal.ofReal_lt_one]
    have h0 : 0 ≤ max r 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨rand_of_bitstring n (xorBitstring q x), fbest, ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  rw [rand_inverse_vec]
  · cases isInit <;> (try simp) <;> exact xor_bitstring_xxy q x
  · intro i
    exact hc _

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have hc : ∀ r : ℝ, ENNReal.ofReal (1 / (max r 0 + 2)) < 1 := by
    intro r
    rw [ENNReal.ofReal_lt_one]
    have h0 : 0 ≤ max r 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  have key : ∀ C : Bitstring n,
      xorBitstring C (all_zeros_bitstring n) ≠ xorBitstring C (all_ones_bitstring n) := by
    intro C h
    have h2 := congrArg (xorBitstring C) h
    rw [xor_bitstring_xxy, xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i; exact hc _)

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
  have hc : ∀ r : ℝ, ENNReal.ofReal (1 / (max r 0 + 2)) < 1 := by
    intro r
    rw [ENNReal.ofReal_lt_one]
    have h0 : 0 ≤ max r 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  unfold algorithm1_query algorithm1_step algorithm1_init
  dsimp only
  rw [rand_inverse_vec, rand_inverse', rand_inverse']
  all_goals first
    | (intro i; exact hc _)
    | simpa [xor_bitstring_all_zeros] using all_ones_ne_all_zeros n

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hc : ∀ r : ℝ, ENNReal.ofReal (1 / (max r 0 + 2)) < 1 := by
    intro r
    rw [ENNReal.ofReal_lt_one]
    have h0 : 0 ≤ max r 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  have hinv : ∀ (r : ℝ) (y : Bitstring n),
      rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max r 0 + 2))) (rand_of_bitstring n y) = y :=
    fun r y => rand_inverse_vec n _ (fun _ => hc r) y
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hs1 : algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)
      = (xorBitstring (all_ones_bitstring n) (all_ones_bitstring n), true, all_ones_bitstring n, 0) := by
    unfold algorithm1_init
    rw [hfalse, rand_inverse', hinv]
  refine ⟨algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0),
    ReachableState.next _ _ (ReachableState.base _),
    rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
    1, -1, -5, ?_⟩
  rw [hs1]
  rw [hge _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 1), hlt _ _ _ _ _ (by norm_num : (-1:ℝ) < 0)]
  rw [hlt _ _ _ _ _ (by norm_num : (-5:ℝ) < 1), hlt _ _ _ _ _ (by norm_num : (-5:ℝ) < 0)]
  simp only [algorithm1_query, hinv]
  intro h
  have h0 := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h0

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
  exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk
    (measurable_const.prod_mk (measurable_const.prod_mk measurable_const))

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
-- Notation. State s = (q, isInit, best, fbest) (q = nextQuery = algorithm1_query n s). F := (problemClass n).F z,
-- F z x = value_v n (permBitstring z.val.p (xorBitstring x z.val.z)) ∈ {0,1,…,n} (leading-ones length in the
-- hidden order). opt := bitstringCompl z.val.z (the unique optimum, obj_optimality).
-- M(s) := if isInit then max (F z q) (F z best) else F z q   (best fitness value known to the state).
-- 
-- CANDIDATE 1
--   g z s = if q = bitstringCompl z.val.z then 0
--           else ((n:ℝ) + 1 - (if isInit then max (F z q) (F z best) else F z q)) / ((n:ℝ) + 1)
--   state components read: q (nextQuery, sampled around the [LEARNED] best), isInit, best [LEARNED].
--   R1 OPT-IFF:
--     (→) if g ≤ 0 then q = opt: in the else-branch M ≤ n (value_v ≤ n) so g ≥ 1/(n+1) > 0; hence g ≤ 0 forces
--         the then-branch, i.e. q = bitstringCompl z.val.z, which is optimal by obj_optimality (←).
--     (←) if q is optimal then q = bitstringCompl z.val.z (obj_optimality →), so the then-branch gives g = 0.
--     Holds for every state of the type and every n ≥ 1 (only uses 0 ≤ F ≤ n, true for all x).
--   R2 BOUNDS: 0 ≤ value_v ≤ n (a sum of n products of bool_to_real ∈ [0,1]; to be proved from
--     bool_to_real_nonneg / bool_to_real_le_one), hence M ∈ [0,n] and (n+1-M)/(n+1) ∈ [1/(n+1), 1].
--   R3 MEASURABILITY: atomic guard `q = bitstringCompl z.val.z` (equality in a countable type), Bool guard
--     isInit, max, +, -, / of real leaves `F z q`, `F z best` (measurable by (problemClass n).measurable z
--     composed with a projection), constants.
--   R4 DRIFT: at a reachable state (fbest = F best when initialised, true fitness fed in) the step keeps
--     cb = argmax of (q, best) with cf = F cb = M(s) and samples q' = xor cb mask; then M(s') = max(F q', F cb)
--     ≥ M(s), so g never increases (Worsen = BigWorsen = ∅). If the mask leaves the m = M(s) prefix positions
--     (in hidden order) unflipped and flips position m (or, if m = n, is all-zero) then F q' ≥ m+1 or q' = opt,
--     and g drops by ≥ 1/(n+1). That event has probability c(1-c)^m with c = 1/(m+2) ≥ e⁻¹/(n+1).
--     So ε ≈ 1/(n+1), p ≈ e⁻¹/(n+1), runtime bound O(n²) instead of 2ⁿ. Jump: mask = xor cb opt, probability
--     ≥ c^n ≥ (1/(n+2))^n.
--   R5 FINE-GRAINED: on problemWitness n (z = 0, p = id), the state (flipBit (all_zeros_bitstring n) ⟨0,_⟩,
--     false, all_zeros_bitstring n, 0) has F q = 1 (obj_witness_F_flip_zero) and q ≠ all_ones for n ≥ 2, so
--     g = n/(n+1) ∈ (0,1).
-- 
-- CANDIDATE 2 — critique of #1: #1 mixes q's own fitness into M only through the max; one could try the
--   simpler normalisation (n - M)/n. Proposal:
--   g z s = if q = bitstringCompl z.val.z then 0 else ((n:ℝ) - M(s)) / (n:ℝ)
--   R1 fails (→)-side positivity: a state with best = opt (M = n) but q ≠ opt has g = 0 while q is not
--   optimal — the opt-iff (→) direction is FALSE. Also the jump from such states would be the only way
--   down. Rejected on R1.
-- 
-- CANDIDATE 3 — critique of #1/#2: both measure only fitness levels; a structurally different choice reads
--   Hamming distance of q to the optimum:
--   g z s = (number of i with getBit q i ≠ getBit opt i) / n.
--   R1 holds (zero exactly at q = opt), R2 holds, R3 fine (Finset sum of getBit guards). R4 FAILS: the
--   mutation around cb freely flips non-prefix bits, so q' can be farther from opt than q with probability
--   ≈ 1/2 per step; the potential increases often (Worsen has mass ≫ p/2), and elitist selection by fitness
--   does not control Hamming distance. Rejected on R4.
-- 
-- RANKED SHORTLIST
--   1. Candidate 1 — passes R1–R5; monotone under elitist selection (Worsen = ∅), ε = 1/(n+1),
--      p ≥ e⁻¹/(n+1) from the fitness-dependent rate; opt-iff reduces to obj_optimality plus value_v ≤ n.
--   (Candidates 2 and 3 fail R1 and R4 respectively.)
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
  if state.1 = bitstringCompl z.val.z then 0
  else ((n:ℝ) + 1 - (if state.2.1 then
          max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
        else (problemClass n).F z state.1)) / ((n:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have h1 := hF s.1
  have h2 := hF s.2.2.1
  have hm1 : max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) ≤ n := max_le h1.2 h2.2
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_max_of_le_left h1.1
  unfold potential1_fun
  split_ifs
  all_goals first
    | (norm_num; done)
    | (apply div_nonneg <;> linarith)

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have h1 := hF s.1
  have h2 := hF s.2.2.1
  have hm1 : max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) ≤ n := max_le h1.2 h2.2
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_max_of_le_left h1.1
  unfold potential1_fun
  split_ifs
  all_goals first
    | (norm_num; done)
    | (rw [div_le_one (by linarith)]; linarith)

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have h1 := hF s.1
  have h2 := hF s.2.2.1
  have hm1 : max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) ≤ n := max_le h1.2 h2.2
  have key : (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) ↔
      s.1 = bitstringCompl z.val.z := by
    first
      | exact obj_optimality n z s.1
      | exact obj_optimality z s.1
      | exact obj_optimality _ _ _
      | exact obj_optimality _ _
  show potential1_fun n z s ≤ 0 ↔ ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  rw [key]
  constructor
  · intro h
    by_contra hne
    unfold potential1_fun at h
    rw [if_neg hne] at h
    have hpos : (0:ℝ) < (n:ℝ) + 1 := by linarith
    split_ifs at h
    · have := div_pos (show (0:ℝ) < (n:ℝ) + 1 -
          max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) by linarith) hpos
      linarith
    · have := div_pos (show (0:ℝ) < (n:ℝ) + 1 - (problemClass n).F z s.1 by linarith) hpos
      linarith
  · intro h
    unfold potential1_fun
    simp [h]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  have h2n : (2:ℕ) ≤ (n:ℕ) := by
    first
      | exact_mod_cast hn
      | exact hn
      | exact (PNat.coe_le_coe _ _).mpr hn
  have h1 : 1 < (n:ℕ) := by omega
  have hij : (⟨0, n.pos⟩ : Fin n) ≠ ⟨1, h1⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hF : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1 :=
    obj_witness_F_flip_zero n
  have hne : flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩ ≠ bitstringCompl (problemWitness n).val.z := by
    intro h
    have h2 : xorBitstring (bitstringCompl (problemWitness n).val.z) (problemWitness n).val.z
        = all_ones_bitstring n := xor_complement _
    rw [← h] at h2
    have hz : (problemWitness n).val.z = all_zeros_bitstring n := rfl
    rw [hz, xor_bitstring_all_zeros] at h2
    have hb : getBit (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) ⟨1, h1⟩
        = getBit (all_ones_bitstring n) ⟨1, h1⟩ := by rw [h2]
    rw [getBit_flipBit_ne _ _ _ hij, getBit_all_zeros, getBit_all_ones] at hb
    exact absurd hb (by decide)
  refine ⟨problemWitness n, (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0), ?_⟩
  have hg : potential1_fun n (problemWitness n)
      (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0)
      = (n:ℝ) / ((n:ℝ) + 1) := by
    unfold potential1_fun
    rw [if_neg hne, if_neg (by decide : ¬ (false = true)), hF]
    ring
  rw [hg]
  have hn0 : (0:ℝ) < n := by exact_mod_cast n.pos
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  have hq : Measurable (fun s : Alg1State n => (problemClass n).F z s.1) := hF.comp measurable_fst
  have hb : Measurable (fun s : Alg1State n => (problemClass n).F z s.2.2.1) :=
    hF.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hS1 : MeasurableSet {s : Alg1State n | s.1 = bitstringCompl z.val.z} :=
    measurable_fst (measurableSet_singleton _)
  have hS2 : MeasurableSet {s : Alg1State n | s.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  first
    | (unfold potential1_fun
       exact Measurable.ite hS1 measurable_const
         ((measurable_const.sub (Measurable.ite hS2 (hq.max hb) hq)).div_const _))
    | (dsimp [potential1_fun]
       measurable_tuple
       all_goals first
         | exact hq
         | exact hb
         | exact hF.comp measurable_fst
         | measurable_proj)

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
-- Notation: F := (problemClass n).F z; A := algorithm1 n; opt := bitstringCompl z.val.z.
-- For a state s = (q, isInit, best, fbest) write next s u := A.step (u, s, F (A.query s)) (the step fed with the
-- TRUE fitness, as in ReachableWith). By the step definition next s u = (xorBitstring cb (mask u), true, cb, cf)
-- where (cb, cf) = if isInit then (if F q ≥ fbest then (q, F q) else (best, fbest)) else (q, F q), and
-- mask u = rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u with c = 1/(max cf 0 + 2).
-- 
-- REACHABILITY INVARIANT (used in 10f/10g/10h/10i, proved by induction on ReachableWith):
--   INV(s): s.2.1 = true → s.2.2.2 = F s.2.2.1   (stored best fitness is the true fitness of stored best).
--   base: init has isInit = false (vacuous). next: the new state has isInit = true, best = cb, fbest = cf and
--   cf = F cb in every branch (branch q: cf = F q; branch best: cf = fbest = F best by IH).
--   Consequences at every reachable s: cf = F cb ∈ [0,n] (0 ≤ value_v ≤ n), hence c = 1/(F cb + 2) ∈ [1/(n+2), 1/2],
--   and M(s) = F cb, where M(s) := if isInit then max (F q) (F best) else F q is the quantity read by g.
--   (If isInit: F q ≥ fbest = F best ⇒ cb = q, M = F q = F cb; else cb = best, M = F best = F cb.)
-- 
-- 1. RECALL
--    g z s = potential1_fun n z s = if s.1 = opt then 0
--            else ((n:ℝ) + 1 - (if s.2.1 then max (F s.1) (F s.2.2.1) else F s.1)) / ((n:ℝ) + 1)
--    [LEARNED] component read by g: s.2.2.1 (bestSoFar), together with the query s.1 sampled around it.
--    sampler: per-bit rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1/(max cf 0 + 2))) composed with
--    xorBitstring cb.
-- 
-- 2. GOOD SET AND ε1
--    Good1 n z s = { u | (next s u).1 = opt ∨ F (next s u).2.2.1 + 1 ≤ F (next s u).1 }
--    ε1 n = 1 / ((n:ℝ) + 1)
--    WHY: let s be reachable with g z s > 0 (so s.1 ≠ opt and g z s = (n+1-M(s))/(n+1) = (n+1-F cb)/(n+1) by INV).
--    next s u = (q', true, cb, cf). If q' = opt then g(next) = 0 ≤ (n - F cb)/(n+1) = g z s − ε1 (as F cb ≤ n).
--    Otherwise g(next) = (n+1 − max (F q') (F cb))/(n+1) ≤ (n+1 − (F cb + 1))/(n+1) = g z s − ε1.
--    Worst case: F cb = n with q ≠ opt (best already optimal): then only the opt-disjunct can occur, and it
--    gives g = 0 = g z s − ε1 exactly. The inequality holds uniformly.
-- 
-- 3. pGood1
--    pGood1 n = Real.exp (-1) / ((n:ℝ) + 2)
--    Computation: put y := permBitstring z.val.p (xorBitstring cb z.val.z), m := F cb = value_v n y.
--    value_v n y = #{k | ∀ j ≤ k, getBit y j = true} = m (length of the leading-ones prefix in hidden order).
--    Let Aidx = {i : Fin n | ∀ k ≤ z.val.p.symm i, getBit y k = true} (the m prefix positions, as original
--    indices, |Aidx| = m) and Bidx = {i | getBit y (p.symm i) = false ∧ ∀ k < p.symm i, getBit y k = true}
--    (the first wrong position; |Bidx| ≤ 1, = 1 iff m < n). The draw box
--      Box(s) = randBox ((Aidx ∪ Bidx).image val) (fun _ => ⟨c, _⟩) (fun j => decide (j ∈ Bidx.image val))
--    (mask bit 0 on every prefix position, mask bit 1 on the first wrong position) is contained in Good1 n z s:
--    on Box(s), y' := permBitstring p (xorBitstring q' z) agrees with y on the prefix and has a 1 at the first
--    wrong position, so value_v y' ≥ m + 1; if Bidx = ∅ then y = all ones, mask = 0, q' = cb = opt
--    (permBitstring_eq_all_ones_iff, xor_complement, xor_bitstring_reduce).
--    By rand_unif3's h_rand.2.2, μ{rand (t+1) ∈ Box(s)} = ofReal(c^|Bidx| (1−c)^m) ≥ c(1−c)^m, and with
--    c = 1/(m+2):  (1 − 1/(m+2))^m ≥ exp(−m/(m+1)) ≥ exp(−1)   (exp_neg_le_pow_one_sub_inv with r = m+2),
--    and 1/(m+2) ≥ 1/(n+2) (m ≤ n). Hence P[Good1] ≥ exp(−1)/(n+2) = pGood1 n for every reachable non-optimal s
--    (worst case m = n or m = n−1; the bound is uniform). pGood1 is a clean lower bound, not the exact value.
-- 
-- 4. NEGATIVE SETS
--    Can g increase? NO. At a reachable s with g > 0: g(next s u) is 0 or (n+1 − max (F q') (F cb))/(n+1)
--    ≤ (n+1 − F cb)/(n+1) = g z s by INV (elitist selection keeps the better of query and stored best, and g
--    reads exactly that best value).
--    Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--    "a draw that increases g would contradict max (F q') (F cb) ≥ F cb = M(s) (INV + selection rule)".
--    Masses 0 ≤ pGood1/2 and 0 ≤ ε1·pGood1/4 trivially.
-- 
-- 5. JUMP SET AND pj1
--    Jump1 n z s = { u | (next s u).1 = opt }
--    pj1 n = (1 / ((n:ℝ) + 2)) ^ (n:ℕ)          (0 < pj1 n < 1 for n ≥ 1)
--    Every u ∈ Jump1 gives g = 0 by the then-branch of g (query = opt).
--    Mass: (next s u).1 = xorBitstring cb (mask u) = opt ⇔ mask u = xorBitstring cb opt, so by
--    prob_rand_bits_vec_of_unif3_toReal the mass is ∏_i (if bit then c else 1−c) ≥ c^n, since c ≤ 1/2 ≤ 1−c,
--    and c = 1/(max cf 0 + 2) ≥ 1/(n+2) because 0 ≤ cf ≤ n at EVERY reachable state (INV gives cf = F cb, including
--    the uninitialised init state where cf = F q). No `0 < g` guard needed: holds at optimal states too.
-- 
-- 6. SPEEDUP CERTIFICATE
--    ε1 n * pGood1 n = Real.exp (-1) / (((n:ℝ)+1) * ((n:ℝ)+2)).
--    δ = 1, n0 = 9: for all n > 9,  2 * (1/2)^n < exp(−1)/((n+1)(n+2)).
--    Argument: exp(1) < 3 (Real.exp_one_lt_d9), so it suffices that 6 (n+1)(n+2) < 2^n for n ≥ 10.
--    Base case n = 10: 6·11·12 = 792 < 1024. Step: 6(n+2)(n+3) ≤ 2·6(n+1)(n+2) since n+3 ≤ 2(n+1) (n ≥ 1),
--    and 2^(n+1) = 2·2^n. Crossover is exactly between 9 (660 > 512) and 10. This is the
--    polynomial-vs-exponential obligation; induction on n from base 10.
-- 
-- 7. LEAN PROVABILITY CHECK
--    10e: Worsen/BigWorsen: idiom (i) (MeasurableSet.const False / empty). Good and Jump are preimages under the
--      measurable map q ↦ A.step (q.2, q.1, F (A.query q.1)) (algorithm1_step_meas, algorithm1_query_meas,
--      (problemClass n).measurable z): Jump via measurableSet_eq_fun_of_countable / singleton preimage
--      (idiom (ii)/(iii) shape), Good as a union of that with measurableSet_le of two measurable real maps.
--    10f: needs INV, obtained by induction on the ReachableWith hypothesis (or via reachableState_of_reachableWith
--      plus induction); plus 0 ≤ F ≤ n.
--    10h: rand_unif3's h_rand.2.2 on randBox (measure_mono from Box(s) ⊆ Good1) — the hps/threshold condition
--      c ∈ [0,1] comes from the built-in clamp c = 1/(max cf 0 + 2) ∈ (0, 1/2]; INV gives c = 1/(m+2).
--    10i: prob_rand_bits_vec_of_unif3_toReal with hps from the same clamp; uniform lower bound from INV (cf ≤ n).
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := Real.exp (-1) / ((n : ℝ) + 2)

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n : ℝ) + 2)) ^ (n : ℕ)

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
  have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
  have ha1 : 1 / ((n:ℝ) + 2) < 1 := by
    have : (0:ℝ) ≤ n := by positivity
    rw [div_lt_one (by positivity)]
    linarith
  have hn0 : (n:ℕ) ≠ 0 := n.ne_zero
  first
    | exact pow_lt_one₀ ha0 ha1 hn0
    | exact pow_lt_one ha0 ha1 hn0

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have key : ∀ k : ℕ, 10 ≤ k → 6 * (k + 1) * (k + 2) < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 6 * (k + 1 + 1) * (k + 1 + 2) ≤ 2 * (6 * (k + 1) * (k + 2)) := by nlinarith
      have h2 : 2 * (6 * (k + 1) * (k + 2)) < 2 * 2 ^ k := by linarith
      have h3 : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      omega
  have hexp : (1:ℝ) / 3 < Real.exp (-1) := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hp1 := Real.exp_pos 1
    have hp2 := Real.exp_pos (-1)
    nlinarith
  refine ⟨1, by norm_num, 9, ?_⟩
  intro n hn
  have h9 : (9:ℕ) < (n:ℕ) := by
    first
      | exact_mod_cast hn
      | exact hn
      | exact (PNat.coe_lt_coe _ _).mpr hn
  have hk := key (n:ℕ) (by omega)
  have hkR : (6:ℝ) * ((n:ℝ) + 1) * ((n:ℝ) + 2) < 2 ^ (n:ℕ) := by exact_mod_cast hk
  have hp : ε0 n * p0 n = 1 / 2 ^ (n:ℕ) := by
    first
      | (unfold ε0 p0; simp; done)
      | (simp [ε0, p0]; done)
      | (unfold ε0 p0; norm_num; done)
      | (unfold ε0 p0; simp [Real.rpow_neg, Real.rpow_natCast]; done)
      | (unfold ε0 p0; field_simp; done)
      | (simp [ε0, p0, punif_n]; done)
      | (unfold ε0 p0 punif_n; simp; done)
      | (simp [ε0, p0, punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div]; done)
      | (unfold ε0 p0; simp [punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div]; done)
      | (unfold ε0 p0; simp [punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div])
      | (unfold ε0 p0)
  have hA : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hB : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have hP : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  have lhs : (1 + 1 : ℝ) * (1 / 2 ^ (n:ℕ)) = 2 / 2 ^ (n:ℕ) := by ring
  have rhs : 1 / ((n:ℝ) + 1) * (Real.exp (-1) / ((n:ℝ) + 2))
      = Real.exp (-1) / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by
    field_simp
  unfold ε1 pGood1
  rw [hp, lhs, rhs, div_lt_div_iff hP (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hexp) hP]

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
          = bitstringCompl z.val.z ∨
        (problemClass n).F z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 + 1
          ≤ (problemClass n).F z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
          = bitstringCompl z.val.z }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  have hN : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    (algorithm1 n).ms_step.comp (measurable_snd.prod_mk (measurable_fst.prod_mk
      ((hF.comp (algorithm1 n).ms_query).comp measurable_fst)))
  have h1 : MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
      ((algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))).1
        = bitstringCompl z.val.z} :=
    (measurable_fst.comp hN) (measurableSet_singleton _)
  have h2 : MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
      (problemClass n).F z
          ((algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))).2.2.1 + 1
        ≤ (problemClass n).F z
          ((algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))).1} :=
    measurableSet_le
      ((hF.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hN)))).add_const 1)
      (hF.comp (measurable_fst.comp hN))
  first
    | exact h1.union h2
    | (simp only [Good1, Set.mem_setOf_eq]; rw [Set.setOf_or]; exact h1.union h2)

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
  have hF : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  have hN : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).step (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    (algorithm1 n).ms_step.comp (measurable_snd.prod_mk (measurable_fst.prod_mk
      ((hF.comp (algorithm1 n).ms_query).comp measurable_fst)))
  exact (measurable_fst.comp hN) (measurableSet_singleton _)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have INV : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      first
        | exact absurd h (by decide)
        | (simp [algorithm1, algorithm1_init] at h)
        | cases h
    | @next s rand hs ih =>
      intro _
      obtain ⟨q, b, best, fb⟩ := s
      cases b with
      | false =>
        have h := hfalse rand q best fb ((problemClass n).F z q)
        exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
      | true =>
        by_cases hc : fb ≤ (problemClass n).F z q
        · have h := hge rand q best fb ((problemClass n).F z q) hc
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
        · have h := hlt rand q best fb ((problemClass n).F z q) (lt_of_not_le hc)
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr
            (ih rfl)
  have hG : ∀ (s : (algorithm1 n).State) (u : ℕ → Set.Icc (0:ℝ) 1), u ∈ Good1 n z s ↔
      (((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
          = bitstringCompl z.val.z ∨
        (problemClass n).F z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 + 1
          ≤ (problemClass n).F z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) :=
    fun s u => Iff.rfl
  have close : ∀ (q' cb : Bitstring n) (cf gs : ℝ),
      gs = ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) →
      (q' = bitstringCompl z.val.z ∨ (problemClass n).F z cb + 1 ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, cb, cf) ≤ gs - ε1 n := by
    intro q' cb cf gs hgs hu
    have hform : potential1_fun n z (q', true, cb, cf) =
        if q' = bitstringCompl z.val.z then 0
        else ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1) := by
      unfold potential1_fun
      rfl
    have hcb := hF cb
    have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [hform, hgs]
    unfold ε1
    by_cases hq' : q' = bitstringCompl z.val.z
    · rw [if_pos hq']
      have e : ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1)
          = ((n:ℝ) - (problemClass n).F z cb) / ((n:ℝ) + 1) := by ring
      rw [e]
      exact div_nonneg (by linarith [hcb.2]) hN.le
    · rw [if_neg hq']
      have hle : (problemClass n).F z cb + 1 ≤ (problemClass n).F z q' := hu.resolve_left hq'
      have hmax : (problemClass n).F z q' ≤ max ((problemClass n).F z q') ((problemClass n).F z cb) :=
        le_max_left _ _
      rw [← sub_nonneg]
      have e : ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1)
          - ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1)
          = (max ((problemClass n).F z q') ((problemClass n).F z cb) - (problemClass n).F z cb - 1)
            / ((n:ℝ) + 1) := by ring
      rw [e]
      exact div_nonneg (by linarith) hN.le
  intro s hreach hpos u hu
  have inv := INV s hreach
  obtain ⟨q, b, best, fb⟩ := s
  change 0 < potential1_fun n z (q, b, best, fb) at hpos
  change potential1_fun n z ((algorithm1 n).step (u, (q, b, best, fb),
      (problemClass n).F z ((algorithm1 n).query (q, b, best, fb))))
    ≤ potential1_fun n z (q, b, best, fb) - ε1 n
  rw [hG] at hu
  cases b with
  | false =>
    have hgS : potential1_fun n z (q, false, best, fb) =
        if q = bitstringCompl z.val.z then 0
        else ((n:ℝ) + 1 - (problemClass n).F z q) / ((n:ℝ) + 1) := by
      unfold potential1_fun
      rfl
    have hqne : q ≠ bitstringCompl z.val.z := by
      intro h
      rw [hgS, if_pos h] at hpos
      exact lt_irrefl _ hpos
    have hstep : (algorithm1 n).step (u, (q, false, best, fb),
        (problemClass n).F z ((algorithm1 n).query (q, false, best, fb))) = _ :=
      hfalse u q best fb ((problemClass n).F z q)
    rw [hstep] at hu ⊢
    exact close _ _ _ _ (by rw [hgS, if_neg hqne]) hu
  | true =>
    have hgS : potential1_fun n z (q, true, best, fb) =
        if q = bitstringCompl z.val.z then 0
        else ((n:ℝ) + 1 - max ((problemClass n).F z q) ((problemClass n).F z best)) / ((n:ℝ) + 1) := by
      unfold potential1_fun
      rfl
    have hqne : q ≠ bitstringCompl z.val.z := by
      intro h
      rw [hgS, if_pos h] at hpos
      exact lt_irrefl _ hpos
    have hfb : fb = (problemClass n).F z best := inv rfl
    by_cases hc : fb ≤ (problemClass n).F z q
    · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
        hge u q best fb ((problemClass n).F z q) hc
      rw [hstep] at hu ⊢
      exact close _ _ _ _ (by
        rw [hgS, if_neg hqne, max_eq_left (by linarith : (problemClass n).F z best ≤ (problemClass n).F z q)]) hu
    · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
        hlt u q best fb ((problemClass n).F z q) (lt_of_not_le hc)
      rw [hstep] at hu ⊢
      exact close _ _ _ _ (by
        rw [hgS, if_neg hqne, max_eq_right (by linarith : (problemClass n).F z q ≤ (problemClass n).F z best)]) hu

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have INV : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      first
        | exact absurd h (by decide)
        | (simp [algorithm1, algorithm1_init] at h)
        | cases h
    | @next s rand hs ih =>
      intro _
      obtain ⟨q, b, best, fb⟩ := s
      cases b with
      | false =>
        have h := hfalse rand q best fb ((problemClass n).F z q)
        exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
      | true =>
        by_cases hc : fb ≤ (problemClass n).F z q
        · have h := hge rand q best fb ((problemClass n).F z q) hc
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
        · have h := hlt rand q best fb ((problemClass n).F z q) (lt_of_not_le hc)
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr
            (ih rfl)
  have close : ∀ (q' cb : Bitstring n) (cf gs : ℝ),
      gs = ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) →
      potential1_fun n z (q', true, cb, cf) ≤ gs := by
    intro q' cb cf gs hgs
    have hform : potential1_fun n z (q', true, cb, cf) =
        if q' = bitstringCompl z.val.z then 0
        else ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1) := by
      unfold potential1_fun
      rfl
    have hcb := hF cb
    have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [hform, hgs]
    by_cases hq' : q' = bitstringCompl z.val.z
    · rw [if_pos hq']
      exact div_nonneg (by linarith [hcb.2]) hN.le
    · rw [if_neg hq']
      have hmax : (problemClass n).F z cb ≤ max ((problemClass n).F z q') ((problemClass n).F z cb) :=
        le_max_right _ _
      rw [← sub_nonneg]
      have e : ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1)
          - ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1)
          = (max ((problemClass n).F z q') ((problemClass n).F z cb) - (problemClass n).F z cb)
            / ((n:ℝ) + 1) := by ring
      rw [e]
      exact div_nonneg (by linarith) hN.le
  have NI : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have inv := INV s hreach
    obtain ⟨q, b, best, fb⟩ := s
    change 0 < potential1_fun n z (q, b, best, fb) at hpos
    change potential1_fun n z ((algorithm1 n).step (u, (q, b, best, fb),
        (problemClass n).F z ((algorithm1 n).query (q, b, best, fb))))
      ≤ potential1_fun n z (q, b, best, fb)
    cases b with
    | false =>
      have hgS : potential1_fun n z (q, false, best, fb) =
          if q = bitstringCompl z.val.z then 0
          else ((n:ℝ) + 1 - (problemClass n).F z q) / ((n:ℝ) + 1) := by
        unfold potential1_fun
        rfl
      have hqne : q ≠ bitstringCompl z.val.z := by
        intro h
        rw [hgS, if_pos h] at hpos
        exact lt_irrefl _ hpos
      have hstep : (algorithm1 n).step (u, (q, false, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, false, best, fb))) = _ :=
        hfalse u q best fb ((problemClass n).F z q)
      rw [hstep]
      exact close _ _ _ _ (by rw [hgS, if_neg hqne])
    | true =>
      have hgS : potential1_fun n z (q, true, best, fb) =
          if q = bitstringCompl z.val.z then 0
          else ((n:ℝ) + 1 - max ((problemClass n).F z q) ((problemClass n).F z best)) / ((n:ℝ) + 1) := by
        unfold potential1_fun
        rfl
      have hqne : q ≠ bitstringCompl z.val.z := by
        intro h
        rw [hgS, if_pos h] at hpos
        exact lt_irrefl _ hpos
      have hfb : fb = (problemClass n).F z best := inv rfl
      by_cases hc : fb ≤ (problemClass n).F z q
      · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
          hge u q best fb ((problemClass n).F z q) hc
        rw [hstep]
        exact close _ _ _ _ (by
          rw [hgS, if_neg hqne, max_eq_left (by linarith : (problemClass n).F z best ≤ (problemClass n).F z q)])
      · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
          hlt u q best fb ((problemClass n).F z q) (lt_of_not_le hc)
        rw [hstep]
        exact close _ _ _ _ (by
          rw [hgS, if_neg hqne, max_eq_right (by linarith : (problemClass n).F z q ≤ (problemClass n).F z best)])
  intro s hreach hpos u hlt'
  exact absurd hlt' (not_lt.mpr (NI s hreach hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have INV : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      first
        | exact absurd h (by decide)
        | (simp [algorithm1, algorithm1_init] at h)
        | cases h
    | @next s rand hs ih =>
      intro _
      obtain ⟨q, b, best, fb⟩ := s
      cases b with
      | false =>
        have h := hfalse rand q best fb ((problemClass n).F z q)
        exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
      | true =>
        by_cases hc : fb ≤ (problemClass n).F z q
        · have h := hge rand q best fb ((problemClass n).F z q) hc
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
        · have h := hlt rand q best fb ((problemClass n).F z q) (lt_of_not_le hc)
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr
            (ih rfl)
  have close : ∀ (q' cb : Bitstring n) (cf gs : ℝ),
      gs = ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) →
      potential1_fun n z (q', true, cb, cf) ≤ gs := by
    intro q' cb cf gs hgs
    have hform : potential1_fun n z (q', true, cb, cf) =
        if q' = bitstringCompl z.val.z then 0
        else ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1) := by
      unfold potential1_fun
      rfl
    have hcb := hF cb
    have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [hform, hgs]
    by_cases hq' : q' = bitstringCompl z.val.z
    · rw [if_pos hq']
      exact div_nonneg (by linarith [hcb.2]) hN.le
    · rw [if_neg hq']
      have hmax : (problemClass n).F z cb ≤ max ((problemClass n).F z q') ((problemClass n).F z cb) :=
        le_max_right _ _
      rw [← sub_nonneg]
      have e : ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1)
          - ((n:ℝ) + 1 - max ((problemClass n).F z q') ((problemClass n).F z cb)) / ((n:ℝ) + 1)
          = (max ((problemClass n).F z q') ((problemClass n).F z cb) - (problemClass n).F z cb)
            / ((n:ℝ) + 1) := by ring
      rw [e]
      exact div_nonneg (by linarith) hN.le
  have NI : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have inv := INV s hreach
    obtain ⟨q, b, best, fb⟩ := s
    change 0 < potential1_fun n z (q, b, best, fb) at hpos
    change potential1_fun n z ((algorithm1 n).step (u, (q, b, best, fb),
        (problemClass n).F z ((algorithm1 n).query (q, b, best, fb))))
      ≤ potential1_fun n z (q, b, best, fb)
    cases b with
    | false =>
      have hgS : potential1_fun n z (q, false, best, fb) =
          if q = bitstringCompl z.val.z then 0
          else ((n:ℝ) + 1 - (problemClass n).F z q) / ((n:ℝ) + 1) := by
        unfold potential1_fun
        rfl
      have hqne : q ≠ bitstringCompl z.val.z := by
        intro h
        rw [hgS, if_pos h] at hpos
        exact lt_irrefl _ hpos
      have hstep : (algorithm1 n).step (u, (q, false, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, false, best, fb))) = _ :=
        hfalse u q best fb ((problemClass n).F z q)
      rw [hstep]
      exact close _ _ _ _ (by rw [hgS, if_neg hqne])
    | true =>
      have hgS : potential1_fun n z (q, true, best, fb) =
          if q = bitstringCompl z.val.z then 0
          else ((n:ℝ) + 1 - max ((problemClass n).F z q) ((problemClass n).F z best)) / ((n:ℝ) + 1) := by
        unfold potential1_fun
        rfl
      have hqne : q ≠ bitstringCompl z.val.z := by
        intro h
        rw [hgS, if_pos h] at hpos
        exact lt_irrefl _ hpos
      have hfb : fb = (problemClass n).F z best := inv rfl
      by_cases hc : fb ≤ (problemClass n).F z q
      · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
          hge u q best fb ((problemClass n).F z q) hc
        rw [hstep]
        exact close _ _ _ _ (by
          rw [hgS, if_neg hqne, max_eq_left (by linarith : (problemClass n).F z best ≤ (problemClass n).F z q)])
      · have hstep : (algorithm1 n).step (u, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ :=
          hlt u q best fb ((problemClass n).F z q) (lt_of_not_le hc)
        rw [hstep]
        exact close _ _ _ _ (by
          rw [hgS, if_neg hqne, max_eq_right (by linarith : (problemClass n).F z q ≤ (problemClass n).F z best)])
  have hε : 0 < ε1 n := by
    unfold ε1
    positivity
  intro s hreach hpos u hlt'
  exact absurd (lt_trans (lt_add_of_pos_right _ hε) hlt') (not_lt.mpr (NI s hreach hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s hreach u hu
  have hu' : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
      = bitstringCompl z.val.z := hu
  show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0
  unfold potential1_fun
  exact if_pos hu'

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have INV : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      first
        | exact absurd h (by decide)
        | (simp [algorithm1, algorithm1_init] at h)
        | cases h
    | @next s rand hs ih =>
      intro _
      obtain ⟨q, b, best, fb⟩ := s
      cases b with
      | false =>
        have h := hfalse rand q best fb ((problemClass n).F z q)
        exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
      | true =>
        by_cases hc : fb ≤ (problemClass n).F z q
        · have h := hge rand q best fb ((problemClass n).F z q) hc
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
        · have h := hlt rand q best fb ((problemClass n).F z q) (lt_of_not_le hc)
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr
            (ih rfl)
  have KEY : ∀ (cb : Bitstring n) (r : ℝ) (t : ℕ), r = 1 / (max ((problemClass n).F z cb) 0 + 2) →
      pGood1 n ≤ (μ {ω | xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω))
            = bitstringCompl z.val.z ∨
          (problemClass n).F z cb + 1 ≤ (problemClass n).F z
            (xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω)))}).toReal := by
    intro cb r t hr
    have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
      intro x
      rw [obj_F_eq]
      unfold value_v
      constructor
      · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
      · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
          (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
        simp
    -- value_v counts the leading-ones prefix
    have hval : ∀ w : Bitstring n, value_v n w
        = ((Finset.univ.filter (fun k : Fin n => ∀ j ≤ k, getBit w j = true)).card : ℝ) := by
      intro w
      unfold value_v
      have hterm : ∀ k : Fin n, (∏ j ∈ Finset.Iic k, bool_to_real (getBit w j))
          = if k ∈ Finset.univ.filter (fun k : Fin n => ∀ j ≤ k, getBit w j = true) then 1 else 0 := by
        intro k
        by_cases hk : ∀ j ≤ k, getBit w j = true
        · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)]
          exact Finset.prod_eq_one (fun j hj => by rw [hk j (Finset.mem_Iic.mp hj)]; simp [bool_to_real])
        · rw [if_neg (fun hm => hk (Finset.mem_filter.mp hm).2)]
          push_neg at hk
          obtain ⟨j, hj, hjf⟩ := hk
          have hj' : getBit w j = false := by simpa using hjf
          exact Finset.prod_eq_zero (Finset.mem_Iic.mpr hj) (by rw [hj']; simp [bool_to_real])
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hFcb := hF cb
    have hmax : max ((problemClass n).F z cb) 0 = (problemClass n).F z cb := max_eq_left hFcb.1
    have hr' : r = 1 / ((problemClass n).F z cb + 2) := by rw [hr, hmax]
    have hr0 : 0 ≤ r := by rw [hr']; exact div_nonneg zero_le_one (by linarith)
    have hr1 : r ≤ 1 / 2 := by
      rw [hr', div_le_div_iff (by linarith) (by norm_num)]
      linarith
    have hmask : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (i : Fin n),
        getBit (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) u) i = decide ((u i : ℝ) ≤ r) := by
      intro u i
      rw [rand_bits_of_rand2_vec_const]
      unfold rand_bits_of_rand2
      rw [getBit_ofFn, ENNReal.toReal_ofReal hr0]
      by_cases h : ((u i : ℝ) ≤ r) <;> simp [h]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = permBitstring z.val.p (xorBitstring cb z.val.z) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : Finset (Fin n),
        L = Finset.univ.filter (fun k : Fin n => ∀ j ≤ k, getBit Y j = true) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n),
        E = Finset.univ.filter (fun k : Fin n => getBit Y k = false ∧ ∀ j < k, getBit Y j = true) :=
      ⟨_, rfl⟩
    have hLm : ∀ k, k ∈ L ↔ ∀ j ≤ k, getBit Y j = true := by
      intro k; rw [hL]; simp
    have hEm : ∀ k, k ∈ E ↔ getBit Y k = false ∧ ∀ j < k, getBit Y j = true := by
      intro k; rw [hE]; simp
    have hFcbL : (problemClass n).F z cb = (L.card : ℝ) := by
      rw [obj_F_eq, ← hY, hval, ← hL]
    have hcardE : E.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      rcases lt_trichotomy a b with h | h | h
      · have h1 := ((hEm b).mp hb).2 a h
        have h2 := ((hEm a).mp ha).1
        rw [h1] at h2
        exact absurd h2 (by decide)
      · exact h
      · have h1 := ((hEm a).mp ha).2 b h
        have h2 := ((hEm b).mp hb).1
        rw [h1] at h2
        exact absurd h2 (by decide)
    have hdisj : Disjoint L E := by
      refine Finset.disjoint_left.mpr (fun k hkL hkE => ?_)
      have h1 := (hLm k).mp hkL k le_rfl
      have h2 := ((hEm k).mp hkE).1
      rw [h1] at h2
      exact absurd h2 (by decide)
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin n → ℕ, ∀ k, idx k = ((z.val.p k : Fin n) : ℕ) := ⟨_, fun _ => rfl⟩
    have hinj : Function.Injective idx := by
      intro a b h
      rw [hidx, hidx] at h
      exact z.val.p.injective (Fin.ext h)
    obtain ⟨pth, hpth⟩ : ∃ pth : ℕ → Set.Icc (0:ℝ) 1, ∀ j, (pth j : ℝ) = r :=
      ⟨fun _ => ⟨r, hr0, by linarith⟩, fun _ => rfl⟩
    obtain ⟨bb, hbb⟩ : ∃ bb : ℕ → Bool, ∀ k : Fin n, bb (idx k) = decide (k ∈ E) :=
      ⟨fun j => decide (j ∈ E.image idx), fun k => by simp [hinj.mem_finset_image]⟩
    have hprob : μ {ω | rand (t+1) ω ∈ randBox ((L ∪ E).image idx) pth bb}
        = ENNReal.ofReal ((1 - r) ^ L.card * r ^ E.card) := by
      rw [h_rand.2.2 (t+1) ((L ∪ E).image idx) pth bb]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h => hinj h), Finset.prod_union hdisj]
      have h1 : ∀ k ∈ L, (if bb (idx k) then (pth (idx k) : ℝ) else 1 - (pth (idx k) : ℝ)) = 1 - r := by
        intro k hk
        have hkE : k ∉ E := Finset.disjoint_left.mp hdisj hk
        rw [hbb, hpth]
        simp [hkE]
      have h2 : ∀ k ∈ E, (if bb (idx k) then (pth (idx k) : ℝ) else 1 - (pth (idx k) : ℝ)) = r := by
        intro k hk
        rw [hbb, hpth]
        simp [hk]
      rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_const, Finset.prod_const]
    have hsub : {ω | rand (t+1) ω ∈ randBox ((L ∪ E).image idx) pth bb} ⊆
        {ω | xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω))
              = bitstringCompl z.val.z ∨
            (problemClass n).F z cb + 1 ≤ (problemClass n).F z
              (xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω)))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      generalize rand (t+1) ω = u at hω ⊢
      have hbx : ∀ k ∈ L ∪ E, (bb (idx k) = true → (u (idx k) : ℝ) ≤ r) ∧
          (bb (idx k) = false → r < (u (idx k) : ℝ)) := by
        intro k hk
        have hi : idx k ∈ (L ∪ E).image idx := Finset.mem_image_of_mem idx hk
        have hmem := Set.mem_iInter₂.mp hω (idx k) hi
        constructor
        · intro hb
          rw [if_pos hb] at hmem
          rw [← hpth (idx k)]
          exact Subtype.coe_le_coe.mpr hmem
        · intro hb
          rw [if_neg (by simp [hb])] at hmem
          rw [← hpth (idx k)]
          exact Subtype.coe_lt_coe.mpr hmem
      have hL1 : ∀ k ∈ L, getBit (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) u) (z.val.p k) = false := by
        intro k hk
        have hkE : k ∉ E := Finset.disjoint_left.mp hdisj hk
        have hlt := (hbx k (Finset.mem_union_left _ hk)).2 (by rw [hbb]; simp [hkE])
        rw [hidx] at hlt
        rw [hmask]
        simp [not_le.mpr hlt]
      have hE1 : ∀ k ∈ E, getBit (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) u) (z.val.p k) = true := by
        intro k hk
        have hle := (hbx k (Finset.mem_union_right _ hk)).1 (by rw [hbb]; simp [hk])
        rw [hidx] at hle
        rw [hmask]
        simp [hle]
      obtain ⟨M, hM⟩ : ∃ M, M = rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) u := ⟨_, rfl⟩
      rw [← hM] at hL1 hE1 ⊢
      have hbit : ∀ k, getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)) k
          = xor (getBit Y k) (getBit M (z.val.p k)) := by
        intro k
        rw [hY, getBit_permBitstring, getBit_permBitstring, getBit_xorBitstring, getBit_xorBitstring,
          getBit_xorBitstring]
        cases getBit cb (z.val.p k) <;> cases getBit M (z.val.p k) <;> cases getBit z.val.z (z.val.p k) <;> rfl
      have hY'L : ∀ k ∈ L ∪ E, ∀ j ≤ k,
          getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)) j = true := by
        intro k hk j hj
        rcases Finset.mem_union.mp hk with hkL | hkE
        · have hjL : j ∈ L := (hLm j).mpr (fun i hi => (hLm k).mp hkL i (le_trans hi hj))
          rw [hbit, (hLm j).mp hjL j le_rfl, hL1 j hjL]
          rfl
        · rcases lt_or_eq_of_le hj with hlt | heq
          · have hjL : j ∈ L := (hLm j).mpr (fun i hi => ((hEm k).mp hkE).2 i (lt_of_le_of_lt hi hlt))
            rw [hbit, (hLm j).mp hjL j le_rfl, hL1 j hjL]
            rfl
          · subst heq
            rw [hbit, ((hEm j).mp hkE).1, hE1 j hkE]
            rfl
      by_cases hEe : E = ∅
      · left
        have hallY : ∀ k, getBit Y k = true := by
          by_contra hne
          push_neg at hne
          obtain ⟨k, hk⟩ := hne
          have hkf : getBit Y k = false := by simpa using hk
          have hSne : (Finset.univ.filter (fun k : Fin n => getBit Y k = false)).Nonempty :=
            ⟨k, by simp [hkf]⟩
          have hk0m := Finset.min'_mem _ hSne
          have hk0f : getBit Y ((Finset.univ.filter (fun k : Fin n => getBit Y k = false)).min' hSne)
              = false := by simpa using hk0m
          have hk0lt : ∀ j < (Finset.univ.filter (fun k : Fin n => getBit Y k = false)).min' hSne,
              getBit Y j = true := by
            intro j hj
            by_contra hjn
            have hjf : getBit Y j = false := by simpa using hjn
            have := Finset.min'_le (Finset.univ.filter (fun k : Fin n => getBit Y k = false)) j
              (by simp [hjf])
            exact absurd hj (not_lt.mpr this)
          have hin := (hEm _).mpr ⟨hk0f, hk0lt⟩
          rw [hEe] at hin
          exact absurd hin (Finset.not_mem_empty _)
        have hLu : ∀ k, k ∈ L := fun k => (hLm k).mpr (fun j _ => hallY j)
        have hperm : permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)
            = all_ones_bitstring n :=
          (bitstring_ext_iff _ _).mp (fun k => by
            rw [hY'L k (Finset.mem_union_left _ (hLu k)) k le_rfl, getBit_all_ones])
        have hx := (permBitstring_eq_all_ones_iff _ _).mp hperm
        exact xor_bitstring_reduce _ _ z.val.z (by rw [hx, xor_complement])
      · right
        have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEe
        have hsubL : L ∪ E ⊆ Finset.univ.filter (fun k : Fin n =>
            ∀ j ≤ k, getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)) j = true) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hY'L k hk
        have hc1 := Finset.card_le_card hsubL
        rw [Finset.card_union_of_disjoint hdisj] at hc1
        have hc2 := Finset.card_pos.mpr hEne
        have hFq : (problemClass n).F z (xorBitstring cb M) = ((Finset.univ.filter (fun k : Fin n =>
            ∀ j ≤ k, getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)) j = true)).card : ℝ) := by
          rw [obj_F_eq, hval]
        first
          | rw [hFq, hFcbL]
          | rw [← hY, hval Y, hval, ← hL]
        have : L.card + 1 ≤ (Finset.univ.filter (fun k : Fin n =>
            ∀ j ≤ k, getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb M) z.val.z)) j = true)).card := by
          omega
        exact_mod_cast this
    have huniv : μ Set.univ = 1 := by
      have h0 := h_rand.2.2 0 ∅ pth bb
      have hs : {ω | rand 0 ω ∈ randBox ∅ pth bb} = Set.univ := by
        ext ω
        simp [randBox]
      rw [hs] at h0
      rw [h0]
      simp
    have hfin : μ {ω | xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω))
              = bitstringCompl z.val.z ∨
            (problemClass n).F z cb + 1 ≤ (problemClass n).F z
              (xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω)))} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := μ Set.univ) ?_ (measure_mono (Set.subset_univ _))
      rw [huniv]
      exact ENNReal.one_ne_top
    have hmono := ENNReal.toReal_mono hfin (measure_mono hsub)
    have hnn : 0 ≤ (1 - r) ^ L.card * r ^ E.card :=
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hr0 _)
    rw [hprob, ENNReal.toReal_ofReal hnn] at hmono
    refine le_trans ?_ hmono
    unfold pGood1
    have hmR : (problemClass n).F z cb = ((L.card : ℕ) : ℝ) := hFcbL
    have hm0 : (0:ℝ) ≤ ((L.card : ℕ) : ℝ) := by positivity
    have hmn : ((L.card : ℕ) : ℝ) ≤ n := by rw [← hmR]; exact hFcb.2
    have hr2 : r = 1 / (((L.card : ℕ) : ℝ) + 2) := by rw [hr', hmR]
    have hpow : Real.exp (-1) ≤ (1 - r) ^ L.card := by
      have h1 := exp_neg_le_pow_one_sub_inv (((L.card : ℕ) : ℝ) + 2) (by linarith) L.card
      rw [hr2]
      refine le_trans ?_ h1
      rw [Real.exp_le_exp]
      have : ((L.card : ℕ) : ℝ) / (((L.card : ℕ) : ℝ) + 2 - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      linarith
    have hrE : r ≤ r ^ E.card := by
      rcases Nat.lt_or_ge E.card 1 with h | h
      · have : E.card = 0 := by omega
        rw [this, pow_zero]
        linarith
      · have : E.card = 1 := by omega
        rw [this, pow_one]
    have hrn : 1 / ((n:ℝ) + 2) ≤ r := by
      rw [hr2]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    calc Real.exp (-1) / ((n:ℝ) + 2) = Real.exp (-1) * (1 / ((n:ℝ) + 2)) := by ring
      _ ≤ (1 - r) ^ L.card * r :=
          mul_le_mul hpow hrn (by positivity) (pow_nonneg (by linarith) _)
      _ ≤ (1 - r) ^ L.card * r ^ E.card :=
          mul_le_mul_of_nonneg_left hrE (pow_nonneg (by linarith) _)
  intro t s hreach hpos
  have inv := INV s hreach
  obtain ⟨q, b, best, fb⟩ := s
  cases b with
  | false =>
    have hset : {ω | rand (t+1) ω ∈ Good1 n z (q, false, best, fb)} =
        {ω | xorBitstring q (rand_bits_of_rand2_vec n
              (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω))
            = bitstringCompl z.val.z ∨
          (problemClass n).F z q + 1 ≤ (problemClass n).F z
            (xorBitstring q (rand_bits_of_rand2_vec n
              (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω)))} := by
      ext ω
      have h : (algorithm1 n).step (rand (t+1) ω, (q, false, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, false, best, fb))) = _ := hfalse (rand (t+1) ω) q best fb ((problemClass n).F z q)
      exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z ∨ (problemClass n).F z X.2.2.1 + 1 ≤ (problemClass n).F z X.1) h)
    rw [hset]
    exact KEY q _ t rfl
  | true =>
    have hfb : fb = (problemClass n).F z best := inv rfl
    by_cases hc : fb ≤ (problemClass n).F z q
    · have hset : {ω | rand (t+1) ω ∈ Good1 n z (q, true, best, fb)} =
          {ω | xorBitstring q (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω))
              = bitstringCompl z.val.z ∨
            (problemClass n).F z q + 1 ≤ (problemClass n).F z
              (xorBitstring q (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω)))} := by
        ext ω
        have h : (algorithm1 n).step (rand (t+1) ω, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ := hge (rand (t+1) ω) q best fb ((problemClass n).F z q) hc
        exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z ∨ (problemClass n).F z X.2.2.1 + 1 ≤ (problemClass n).F z X.1) h)
      rw [hset]
      exact KEY q _ t rfl
    · subst hfb
      have hset : {ω | rand (t+1) ω ∈ Good1 n z (q, true, best, (problemClass n).F z best)} =
          {ω | xorBitstring best (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z best) 0 + 2))) (rand (t+1) ω))
              = bitstringCompl z.val.z ∨
            (problemClass n).F z best + 1 ≤ (problemClass n).F z
              (xorBitstring best (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z best) 0 + 2))) (rand (t+1) ω)))} := by
        ext ω
        have h : (algorithm1 n).step (rand (t+1) ω, (q, true, best, (problemClass n).F z best),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, (problemClass n).F z best))) = _ := hlt (rand (t+1) ω) q best _ ((problemClass n).F z q) (lt_of_not_le hc)
        exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z ∨ (problemClass n).F z X.2.2.1 + 1 ≤ (problemClass n).F z X.1) h)
      rw [hset]
      exact KEY best _ t rfl

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp only [measure_empty, ENNReal.zero_toReal]
  unfold pGood1
  positivity

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp only [measure_empty, ENNReal.zero_toReal]
  unfold ε1 pGood1
  positivity

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  have hfalse : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ),
      algorithm1_step n (rand, (q, false, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intros
    rfl
  have hge : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fb ≤ fx →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fx 0 + 2))) rand), true, q, fx) := by
    intro rand q best fb fx h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_pos h]
      | simp only [ge_iff_le, if_pos h]
    try rfl
  have hlt : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q best : Bitstring n) (fb fx : ℝ), fx < fb →
      algorithm1_step n (rand, (q, true, best, fb), fx)
        = (xorBitstring best (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max fb 0 + 2))) rand), true, best, fb) := by
    intro rand q best fb fx h
    have h' : ¬ fb ≤ fx := not_le.mpr h
    unfold algorithm1_step
    dsimp only
    first
      | rw [if_neg h']
      | simp only [ge_iff_le, if_neg h']
    try rfl
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · exact Finset.sum_nonneg (fun i _ => Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _))
    · refine le_trans (Finset.sum_le_sum (fun i _ => Finset.prod_le_one
        (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _))) ?_
      simp
  have INV : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      (s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1) := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      first
        | exact absurd h (by decide)
        | (simp [algorithm1, algorithm1_init] at h)
        | cases h
    | @next s rand hs ih =>
      intro _
      obtain ⟨q, b, best, fb⟩ := s
      cases b with
      | false =>
        have h := hfalse rand q best fb ((problemClass n).F z q)
        exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
      | true =>
        by_cases hc : fb ≤ (problemClass n).F z q
        · have h := hge rand q best fb ((problemClass n).F z q) hc
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr rfl
        · have h := hlt rand q best fb ((problemClass n).F z q) (lt_of_not_le hc)
          exact (congrArg (fun t : Alg1State n => t.2.2.2 = (problemClass n).F z t.2.2.1) h).mpr
            (ih rfl)
  have KEYJ : ∀ (cb : Bitstring n) (cf r : ℝ) (t : ℕ), r = 1 / (max cf 0 + 2) → 0 ≤ cf → cf ≤ n →
      pj1 n ≤ (μ {ω | xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω))
            = bitstringCompl z.val.z}).toReal := by
    intro cb cf r t hr hcf0 hcfn
    have hmax : max cf 0 = cf := max_eq_left hcf0
    have hr' : r = 1 / (cf + 2) := by rw [hr, hmax]
    have hr0 : 0 ≤ r := by rw [hr']; exact div_nonneg zero_le_one (by linarith)
    have hr1 : r ≤ 1 / 2 := by
      rw [hr', div_le_div_iff (by linarith) (by norm_num)]
      linarith
    have hrn : 1 / ((n:ℝ) + 2) ≤ r := by
      rw [hr']
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hset : {ω | xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω))
          = bitstringCompl z.val.z}
        = {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal r) (rand (t+1) ω)
          = xorBitstring cb (bitstringCompl z.val.z)} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h
        rw [← h, xor_bitstring_xxy]
      · intro h
        rw [h, xor_bitstring_xxy]
    have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal r) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
      intro i
      simp only [ENNReal.toReal_ofReal hr0]
      exact ⟨hr0, by linarith⟩
    rw [hset, prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal r) hps rand h_rand (t+1)
      (xorBitstring cb (bitstringCompl z.val.z))]
    simp only [ENNReal.toReal_ofReal hr0]
    unfold pj1
    calc (1 / ((n:ℝ) + 2)) ^ (n:ℕ) = ∏ _i : Fin n, (1 / ((n:ℝ) + 2)) := (Fin.prod_const _ _).symm
      _ ≤ ∏ i : Fin n, (if getBit (xorBitstring cb (bitstringCompl z.val.z)) i then r else 1 - r) := by
        refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
        split_ifs
        · exact hrn
        · linarith
  intro t s hreach
  have inv := INV s hreach
  obtain ⟨q, b, best, fb⟩ := s
  cases b with
  | false =>
    have hset : {ω | rand (t+1) ω ∈ Jump1 n z (q, false, best, fb)} =
        {ω | xorBitstring q (rand_bits_of_rand2_vec n
              (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω))
            = bitstringCompl z.val.z} := by
      ext ω
      have h : (algorithm1 n).step (rand (t+1) ω, (q, false, best, fb),
          (problemClass n).F z ((algorithm1 n).query (q, false, best, fb))) = _ := hfalse (rand (t+1) ω) q best fb ((problemClass n).F z q)
      exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z) h)
    rw [hset]
    exact KEYJ q ((problemClass n).F z q) _ t rfl (hF q).1 (hF q).2
  | true =>
    have hfb : fb = (problemClass n).F z best := inv rfl
    by_cases hc : fb ≤ (problemClass n).F z q
    · have hset : {ω | rand (t+1) ω ∈ Jump1 n z (q, true, best, fb)} =
          {ω | xorBitstring q (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) (rand (t+1) ω))
              = bitstringCompl z.val.z} := by
        ext ω
        have h : (algorithm1 n).step (rand (t+1) ω, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ := hge (rand (t+1) ω) q best fb ((problemClass n).F z q) hc
        exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z) h)
      rw [hset]
      exact KEYJ q ((problemClass n).F z q) _ t rfl (hF q).1 (hF q).2
    · have hset : {ω | rand (t+1) ω ∈ Jump1 n z (q, true, best, fb)} =
          {ω | xorBitstring best (rand_bits_of_rand2_vec n
                (fun _ => ENNReal.ofReal (1 / (max (fb) 0 + 2))) (rand (t+1) ω))
              = bitstringCompl z.val.z} := by
        ext ω
        have h : (algorithm1 n).step (rand (t+1) ω, (q, true, best, fb),
            (problemClass n).F z ((algorithm1 n).query (q, true, best, fb))) = _ := hlt (rand (t+1) ω) q best fb ((problemClass n).F z q) (lt_of_not_le hc)
        exact Iff.of_eq (congrArg (fun X : Alg1State n => X.1 = bitstringCompl z.val.z) h)
      rw [hset]
      exact KEYJ best (fb) _ t rfl (by rw [hfb]; exact (hF best).1) (by rw [hfb]; exact (hF best).2)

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