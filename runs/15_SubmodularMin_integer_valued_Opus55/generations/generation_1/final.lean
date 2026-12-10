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
--
-- The problem is submodular minimisation over INTEGER-VALUED functions of BOUNDED RANGE: for at
-- least one x the value is 0, every value is at most B = n^c, and every value is an integer.
-- The constant c ≥ 1 is fixed for the whole class. The fitness function itself is real-valued, as
-- the framework requires; integrality is a side condition on the instance.
--
-- Note that this is a challenging problem domain where naive algorithmic designs, such as
-- elitist hill-climbing with a single individual, are unlikely to succeed.
-- Current efforts in designing efficient evolutionary algorithms for this problem are ongoing, so
-- your design must be innovative and well-justified. You need to carefully
-- consider the properties of submodular functions and how to exploit them in your algorithm design.
-- Note that the minimisatiof sub-modular functions is a well-studied problem in combinatorial optimisation
-- which allows for polynomial time algorithms.
--
-- The set of problem instances is defined as
--    { f  : Bitstring n → ℝ | isSubmodular n f ∧ isIntegerValued n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ (rangeBound n : ℝ)) ∧ ∃ x , f x = 0}
--
-- where we have defined
--
-- def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
--  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y
--
-- def isIntegerValued (n : PNat) (f : Bitstring n → ℝ) : Prop :=
--  ∀ x : Bitstring n, ∃ k : ℤ, f x = (k : ℝ)
--
-- def rangeExp : ℕ            -- the exponent c, a constant of the class, with 1 ≤ c
-- def rangeBound (n : PNat) : ℕ := (n : ℕ) ^ rangeExp     -- B = n^c
--
-- The objective function is defined as follows:
--
--  F f x := - (f.val x)
--
-- where f is the submodular function and x is a bitstring of length n. The goal is to find the bitstring x that minimises the function f.
-- Note that we apply negation because our framework is maximisation-based, so we convert the minimisation problem into a maximisation problem.
--
-- We have the following immediate facts about the problem:
--
--   lemma submod_optimality (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
--       (∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) ↔ f.val x = 0
--
-- The range of the objective function is [-(rangeBound n : ℝ), 0], as shown by the following lemmas:
-- lemma submod_F_ub (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : (problemClass n).F f x ≤ 0
-- lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : -(rangeBound n : ℝ) ≤ (problemClass n).F f x
--
-- ⚠ `rangeExp` IS OPAQUE: c is a fixed but unspecified constant, so `rangeBound n` does NOT
--   reduce to a numeral and `decide` / `norm_num` / `rfl` will not evaluate it. Every argument
--   must be uniform in c. These are the only facts about it, and they are enough:
--     lemma one_le_rangeExp : 1 ≤ rangeExp
--     lemma rangeBound_pos (n : PNat) : 0 < rangeBound n
--     lemma one_le_rangeBound (n : PNat) : (1:ℝ) ≤ (rangeBound n : ℝ)
--     lemma n_le_rangeBound (n : PNat) : (n:ℝ) ≤ (rangeBound n : ℝ)
--     lemma rangeBound_cast (n : PNat) : ((rangeBound n : ℕ) : ℝ) = (n:ℝ) ^ rangeExp
--   In particular `rangeBound n` is strictly positive, so dividing by it is safe, and any
--   quantity derived from the objective and normalised by it lands in [0,1]. This block says what
--   is TRUE of the objective; it does not say what to build from it.
--
-- INTEGRALITY gives the objective a DISCRETE range: every value of F is an integer in
-- {-(rangeBound n), …, 0}, a non-optimal point has objective value at most -1, and two distinct
-- objective values are at least 1 apart. So there are at most rangeBound n + 1 fitness levels and
-- at most rangeBound n improving steps.
-- lemma submod_int_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℤ, f.val x = (k : ℝ)
-- lemma submod_F_int (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℤ, (problemClass n).F f x = (k : ℝ)
-- lemma submod_nat_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) : ∃ k : ℕ, f.val x = (k : ℝ) ∧ k ≤ rangeBound n
-- lemma submod_one_le_of_ne_zero (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) (h : f.val x ≠ 0) : 1 ≤ f.val x
-- lemma submod_F_le_neg_one_of_not_optimal (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n)
--     (h : ¬ ∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) : (problemClass n).F f x ≤ -1
-- lemma submod_F_gap (n : PNat) (f : (problemClass n).Instances) (x y : Bitstring n)
--     (h : (problemClass n).F f x < (problemClass n).F f y) : (problemClass n).F f x + 1 ≤ (problemClass n).F f y
--
-- THE WITNESS is onemax, which is MINIMISED here, so its optimum is the ALL-ZEROS string (not the
-- all-ones string), with objective value 0. Its range only reaches n, well inside [0, n^c].
-- lemma submod_witness_eval (n : PNat) (x : Bitstring n) : (problemClass n).F (problemWitness n) x = -(onemax x)
-- lemma submod_witness_intermediate (n : PNat) : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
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
-- =========================================================================
-- THE VALUE RANGE OF AN INSTANCE:  B = n^c,  c ≥ 1 a constant of the class.
-- =========================================================================
-- `c` is deliberately OPAQUE: only `one_le_rangeExp` escapes, so every statement about the class
-- is uniform in `c` and no proof can be closed by computing with the particular value fixed here.
-- To retarget the class, change the witness inside `rangeExpImpl` (and nothing else).
opaque rangeExpImpl : {k : ℕ // 1 ≤ k} := ⟨2, by norm_num⟩

/-- The exponent `c ≥ 1` of the range bound `B = n^c`. -/
def rangeExp : ℕ := rangeExpImpl.val

lemma one_le_rangeExp : 1 ≤ rangeExp := rangeExpImpl.property

/-- `B = n^c`: the uniform upper bound on the values an instance may take. -/
def rangeBound (n : PNat) : ℕ := (n : ℕ) ^ rangeExp

lemma rangeBound_pos (n : PNat) : 0 < rangeBound n := Nat.pos_pow_of_pos _ n.pos

lemma one_le_rangeBound (n : PNat) : (1:ℝ) ≤ (rangeBound n : ℝ) := by
  exact_mod_cast rangeBound_pos n

/-- `n ≤ B`, because `c ≥ 1`.  This is what keeps `onemax` inside the class. -/
lemma n_le_rangeBound (n : PNat) : (n:ℝ) ≤ (rangeBound n : ℝ) := by
  have : (n:ℕ) ≤ rangeBound n := Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp one_le_rangeExp) _
  exact_mod_cast this

/-- The cast form, for `push_cast`-style rearrangement. -/
lemma rangeBound_cast (n : PNat) : ((rangeBound n : ℕ) : ℝ) = (n:ℝ) ^ rangeExp := by
  unfold rangeBound; push_cast; ring

def isSubmodular (n : PNat) (f : Bitstring n → ℝ) : Prop :=
  ∀ x y : Bitstring n, f (andBitstring x y) + f (orBitstring x y) ≤ f x + f y

/-- `f` is integer-valued: it is real-valued, as the framework requires, but every value it
    takes is the image of an integer. -/
def isIntegerValued (n : PNat) (f : Bitstring n → ℝ) : Prop :=
  ∀ x : Bitstring n, ∃ k : ℤ, f x = (k : ℝ)

lemma onemaxIsSubmodular (n : PNat) : isSubmodular n onemax := by
  intro x y
  have h : ∀ a b : Bool, bool_to_real (and a b) + bool_to_real (or a b) ≤ bool_to_real a + bool_to_real b := by
    intro a b
    cases a <;> cases b <;> simp [bool_to_real]
  have h2 (x y : Bitstring n)( i : Fin n): (getBit (andBitstring x y) i) = ((getBit x i) && ((getBit y i) )) := by
    unfold getBit andBitstring; simp [bitstring_ofFn]
    unfold getBit
    simp[Bool.and_eq_true]
  have h3 (x y : Bitstring n)( i : Fin n): (getBit (orBitstring x y) i) = ((getBit x i) || ((getBit y i) )) := by
    unfold getBit orBitstring; simp [bitstring_ofFn]
    unfold getBit
    simp[Bool.or_eq_true]

  unfold onemax
  simp_rw[(Finset.sum_add_distrib).symm]
  apply Finset.sum_le_sum
  intro i _
  rw[(h2 x y i)]
  rw[(h3 x y i)]

  exact h _ _

lemma onemaxIsIntegerValued (n : PNat) : isIntegerValued n onemax := by
  intro x
  have key : ∀ s : Finset (Fin n), ∃ k : ℤ, ∑ i ∈ s, bool_to_real (getBit x i) = (k : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨k, hk⟩ := ih
        cases hb : getBit x a with
        | false => exact ⟨k, by rw [Finset.sum_insert ha, hk, hb]; simp [bool_to_real]⟩
        | true  => exact ⟨k + 1, by rw [Finset.sum_insert ha, hk, hb]; simp [bool_to_real, add_comm]⟩
  exact key Finset.univ

lemma onemaxBounds (n : PNat) : (∀ x : Bitstring n, 0 ≤ onemax x) ∧ (∀ x : Bitstring n, onemax x ≤ (rangeBound n : ℝ)) ∧ (∃ x : Bitstring n, onemax x = 0) := by
  refine ⟨onemax_lb, ?_, ?_⟩
  · intro x
    exact le_trans (onemax_ub x) (n_le_rangeBound n)
  · exact ⟨all_zeros_bitstring n, onemax_all_zeros n⟩

abbrev problemClass (n : PNat) : FunctionClass (Bitstring n) where
  indexType := (Bitstring n → ℝ)
  Instances := { f  : Bitstring n → ℝ | isSubmodular n f ∧ isIntegerValued n f ∧ (∀ x : Bitstring n, 0 ≤ f x) ∧ (∀ x : Bitstring n, f x ≤ (rangeBound n : ℝ)) ∧ ∃ x , f x = 0}
  nonempty := by
    exact ⟨onemax, onemaxIsSubmodular n, onemaxIsIntegerValued n, onemaxBounds n⟩

  F f x := - (f.val x)

  measurable := by exact fun i ⦃t⦄ a => trivial

def problemWitness (n : PNat) : (problemClass n).Instances := by
  use onemax
  simp only [Set.mem_setOf_eq]
  exact ⟨onemaxIsSubmodular n, onemaxIsIntegerValued n, onemaxBounds n⟩

lemma submod_optimality (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    (∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) ↔ f.val x = 0 := by
      obtain ⟨_, h2⟩ := f.property
      obtain ⟨_, lb, _, opt⟩ := h2
      obtain ⟨x_opt, hx_opt⟩ := opt
      have s (x : Bitstring n): (problemClass n).F f x = - f.val x := by exact rfl
      simp only [s, neg_le_neg_iff]
      constructor

      intro h
      apply le_antisymm
      exact le_of_le_of_eq (h x_opt) hx_opt
      exact lb x

      intro h
      intro y
      exact le_of_eq_of_le h (lb y)

-- RANGE of the objective (note the sign flip relative to the bounds on f)
lemma submod_F_ub (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    (problemClass n).F f x ≤ 0 := by
  have := f.property.2.2.1 x; show -(f.val x) ≤ 0; linarith

lemma submod_F_lb (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    -(rangeBound n : ℝ) ≤ (problemClass n).F f x := by
  have := f.property.2.2.2.1 x; show -(rangeBound n : ℝ) ≤ -(f.val x); linarith

-- INTEGRALITY of the instance, and of the objective
lemma submod_int_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℤ, f.val x = (k : ℝ) := f.property.2.1 x

lemma submod_F_int (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℤ, (problemClass n).F f x = (k : ℝ) := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  refine ⟨-k, ?_⟩
  show -(f.val x) = ((-k : ℤ) : ℝ)
  rw [hk]; push_cast; ring

-- f takes its values in {0, 1, …, B}
lemma submod_nat_valued (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n) :
    ∃ k : ℕ, f.val x = (k : ℝ) ∧ k ≤ rangeBound n := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  have hlb : (0:ℝ) ≤ (k:ℝ) := hk ▸ f.property.2.2.1 x
  have hub : (k:ℝ) ≤ (rangeBound n : ℝ) := hk ▸ f.property.2.2.2.1 x
  have hk0 : (0:ℤ) ≤ k := by exact_mod_cast hlb
  have hkn : k ≤ (rangeBound n : ℤ) := by exact_mod_cast hub
  refine ⟨k.toNat, ?_, ?_⟩
  · rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm
  · exact Int.toNat_le.mpr hkn

-- INTEGRALITY, in the form a drift argument wants it: the fitness of a non-optimal point is
-- bounded away from the optimal fitness by a whole unit.
lemma submod_one_le_of_ne_zero (n : PNat) (f : (problemClass n).Instances) (x : Bitstring n)
    (h : f.val x ≠ 0) : 1 ≤ f.val x := by
  obtain ⟨k, hk⟩ := submod_int_valued n f x
  have hnn : (0:ℝ) ≤ (k:ℝ) := hk ▸ f.property.2.2.1 x
  have hk0 : (0:ℤ) ≤ k := by exact_mod_cast hnn
  have hkne : k ≠ 0 := by
    intro h0; exact h (by rw [hk, h0]; norm_num)
  have : (1:ℤ) ≤ k := by omega
  have : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast this
  rw [hk]; exact this

lemma submod_F_le_neg_one_of_not_optimal (n : PNat) (f : (problemClass n).Instances)
    (x : Bitstring n) (h : ¬ ∀ y, (problemClass n).F f y ≤ (problemClass n).F f x) :
    (problemClass n).F f x ≤ -1 := by
  have hne : f.val x ≠ 0 := fun hx => h ((submod_optimality n f x).mpr hx)
  have := submod_one_le_of_ne_zero n f x hne
  show -(f.val x) ≤ -1; linarith

-- any two DISTINCT objective values are at least 1 apart
lemma submod_F_gap (n : PNat) (f : (problemClass n).Instances) (x y : Bitstring n)
    (h : (problemClass n).F f x < (problemClass n).F f y) :
    (problemClass n).F f x + 1 ≤ (problemClass n).F f y := by
  obtain ⟨a, ha⟩ := submod_int_valued n f x
  obtain ⟨b, hb⟩ := submod_int_valued n f y
  have hxy : f.val y < f.val x := by
    have h' : -(f.val x) < -(f.val y) := h
    linarith
  have hba : (b:ℝ) < (a:ℝ) := by rw [ha, hb] at hxy; exact hxy
  have : b < a := by exact_mod_cast hba
  have h1 : (b:ℝ) + 1 ≤ (a:ℝ) := by exact_mod_cast this
  show -(f.val x) + 1 ≤ -(f.val y)
  rw [ha, hb]; linarith

-- the WITNESS evaluates definitionally, so the model can compute with it
lemma submod_witness_eval (n : PNat) (x : Bitstring n) :
    (problemClass n).F (problemWitness n) x = -(onemax x) := rfl

-- a point of INTERMEDIATE fitness, for Stage 9d
lemma submod_witness_intermediate (n : PNat) :
    (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
  show -(onemax (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) = -1
  have h : onemax (flipBit (all_zeros_bitstring n) (⟨0, n.pos⟩ : Fin n)) = 1 := by
    unfold onemax
    rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
    · simp [getBit_flipBit_same, getBit_all_zeros, bool_to_real]
    · intro j _ hj
      simp [getBit_flipBit_ne _ _ _ (Ne.symm hj), getBit_all_zeros, bool_to_real]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h]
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
-- /- design_rationale — LEVEL-SET WALK WITH FITNESS-DIFFERENCE DESCENT ("LSW")
-- 
-- PRE-FORM (redesign of algorithm0)
--   0's step rule, in one sentence:
--      every step queries a fresh unbiased 1/2 draw that never reads the state, keeping best-so-far
--      only as bookkeeping.
--   WHERE 0 LOSES ε·p:
--      at EVERY non-optimal state, including states adjacent to the minimiser, the next query is
--      uniform, so the probability of improving (for a unique minimiser: of hitting it) is 2⁻ⁿ; the
--      stored best is never used to shape the draw, and submodularity (the only structure the class
--      has) is never exploited.
--   THE CHANGE:
--      the state carries a fractional point lam ∈ [0,1]ⁿ [LEARNED]. The run walks the chain of LEVEL
--      SETS of lam (∅ = S_0 ⊂ S_1 ⊂ … ⊂ S_n = V, S_k = the k coordinates of largest lam), queries
--      each level set (XOR'ed with a sparse Bernoulli(1/(n+1)) noise mask for full support), records
--      the fitness DIFFERENCE between consecutive level sets, and at the end of the walk moves lam
--      against that difference vector (projected onto [0,1]ⁿ). For a submodular f the difference
--      vector along the level-set chain of lam is a subgradient of the Lovász extension L_f at lam, and
--      L_f is CONVEX with min L_f = min f = 0 attained at every minimiser's indicator vector. So
--      Φ(lam) = ‖lam − 1_{y*}‖² falls by a fixed amount every round in which no level set is optimal
--      (every level set having f ≥ 1 forces L_f(lam) ≥ 1, by integrality) — a DETERMINISTIC, state-
--      independent improvement, not a 2⁻ⁿ lucky draw.
--      Alternative sketched and rejected: "lattice crossover" — keep best x and query x∧r or x∨r for a
--      random r (and a reference-point XOR for full support). Submodularity gives f(x∧y)+f(x∨y) ≤ f(x)
--      for a minimiser y, so one of x∧y, x∨y strictly improves; but hitting that specific point by a
--      random AND/OR mask costs 2^{-|x|} or 2^{-(n-|x|)}, which is 2^{-Θ(n)} in the worst state (e.g.
--      x = all-ones), so it does not raise the worst-case ε·p. The level-set walk does.
--   WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--      kept: nextQuery stored as state.1 (query = state.1), the isInitialised flag with the POSITIVE
--        guard; O2 is inherited in spirit (fresh randomness every step).
--      redesigned: state layout (new [LEARNED] point lam, chain index k, subgradient accumulator gacc,
--        previous clean fitness prevF, intended target tgt, found flag), query shape (level set of lam
--        XOR sparse mask instead of an unbiased draw), update rule (projected fitness-difference descent
--        at the end of each walk; retry on a noisy query; freeze on an observed optimum). O1, O3, O4 are
--        re-argued below.
--   EXPECTED EFFECT on ε·p: 2⁻ⁿ → 1/poly(n, B) = 1/poly(n) since B = n^c (order n^{-(3+2c)}·const at
--      the worst state; constants at Stage 10a).
-- 
-- DEFINITIONS (term mode; all guards atomic, positive Bool guards):
-- 
--   abbrev Alg1State (n : PNat) :=
--     (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)
--   -- (nextQuery, isInitialised, lam, k, gacc, prevF, tgt, found)
-- 
--   -- rank of coordinate i in lam (descending, ties broken by index); ranks are a bijection onto 0..n-1
--   def lswRank (n : PNat) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
--     ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
--                   else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
-- 
--   -- k-th level set of lam: the k coordinates of largest lam
--   def lswLevel (n : PNat) (lam : Fin n → ℝ) (k : ℝ) : Bitstring n :=
--     bitstring_ofFn (fun i => if lswRank n lam i < k then true else false)
-- 
--   def lswClamp (r : ℝ) : ℝ := if r > 1 then 1 else if r < 0 then 0 else r
-- 
--   def lswEta (n : PNat) : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
-- 
--   def lswMask (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Bitstring n :=
--     rand_bits_of_rand2 n (1 / ((n:ENNReal) + 1)) rand
-- 
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     let lam0 : Fin n → ℝ := fun _ => 1/2
--     let t0 := lswLevel n lam0 0                      -- = all_zeros_bitstring n
--     (xorBitstring t0 (lswMask n rand), false, lam0, 0, (fun _ => 0), 0, t0, false)
-- 
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
--     let mask := lswMask n rand
--     if isInitialised then
--       if found then
--         -- optimum already observed and stored in tgt: re-query it through the noise
--         (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, true)
--       else if fx' ≥ 0 then
--         -- the class has max F = 0, so fx' ≥ 0 certifies x' optimal: freeze on it
--         (xorBitstring x' mask, true, lam, k, gacc, prevF, x', true)
--       else if x' = tgt then
--         -- CLEAN observation of level set S_k; record the difference f(S_k) − f(S_{k-1}) = prevF − fx'
--         -- for the coordinate that entered at position k (rank k−1)
--         let gacc' : Fin n → ℝ := fun i => if lswRank n lam i + 1 = k then prevF - fx' else gacc i
--         if k < (n:ℝ) then
--           let S := lswLevel n lam (k + 1)
--           (xorBitstring S mask, true, lam, k + 1, gacc', fx', S, false)
--         else
--           -- walk complete (S_n observed): projected descent step, restart walk at S_0
--           let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta n * gacc' i)
--           let S := lswLevel n lam' 0
--           (xorBitstring S mask, true, lam', 0, (fun _ => 0), 0, S, false)
--       else
--         -- noisy query (mask ≠ 0): observation discarded, retry the same level set
--         (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, false)
--     else
--       -- first call: start the walk at S_0 of the current lam
--       let S := lswLevel n lam 0
--       (xorBitstring S mask, true, lam, 0, (fun _ => 0), 0, S, false)
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple + meaning of each component:
--      (nextQuery : Bitstring n)   the point queried this step;
--      (isInitialised : Bool)      false only at the init state;
--      (lam : Fin n → ℝ) [LEARNED] fractional point in [0,1]ⁿ — the descent iterate; the query is a
--                                   level set of lam, and lam is updated from observed fitness
--                                   differences;
--      (k : ℝ)                     position 0..n of the current level-set walk;
--      (gacc : Fin n → ℝ) [LEARNED] fitness differences f(S_j) − f(S_{j−1}) collected in this walk,
--                                   indexed by the coordinate that entered at position j (feeds lam);
--      (prevF : ℝ) [LEARNED]        fitness of the last CLEAN level-set query (feeds gacc);
--      (tgt : Bitstring n)          the intended level set (or the stored optimum once found);
--      (found : Bool)               an optimal fitness (F ≥ 0) has been observed.
--   query expression:  algorithm1_query n state = state.1
--   init expression:
--      (xorBitstring (lswLevel n (fun _ => 1/2) 0) (lswMask n rand), false, (fun _ => 1/2), 0,
--       (fun _ => 0), 0, lswLevel n (fun _ => 1/2) 0, false)
--   step expression for nextQuery (and the selection/update rule):
--      nextQuery = xorBitstring T (rand_bits_of_rand2 n (1/((n:ENNReal)+1)) rand) in EVERY branch, with
--      T (independent of rand) = tgt if found; x' if fx' ≥ 0; lswLevel n lam (k+1) after a clean
--      observation with k < n; lswLevel n lam' 0 after a clean observation with k = n, where
--      lam' i = lswClamp (lam i − lswEta n * gacc' i); tgt after a noisy observation; lswLevel n lam 0
--      on the first call (else-branch of the positive guard `if isInitialised`). Update rule as in the
--      definition above.
--   P1 non-injective query — witnessing pair of states:
--      s1 = (all_zeros_bitstring n, false, (fun _ => 1/2), 0, (fun _ => 0), 0, all_zeros_bitstring n, false)
--      s2 = (all_zeros_bitstring n, true,  (fun _ => 1/2), 0, (fun _ => 0), 0, all_zeros_bitstring n, false)
--      s1 ≠ s2 (Bool component) but algorithm1_query n s1 = algorithm1_query n s2 = all_zeros_bitstring n.
--   P2 not-random-search:
--      nextQuery = xorBitstring T (rand_bits_of_rand2 n (1/(n+1)) rand) with T a state/fitness-
--      dependent level set; the mask bias 1/(n+1) ≠ 1/2 (one_div_succ_ne_half, n > 2), so the draw
--      concentrates on T (mass ≥ (1 − 1/(n+1))ⁿ ≥ 1/e on T itself) instead of being uniform; e.g. from
--      the init state with T = all_zeros_bitstring n the query all_zeros has probability
--      (n/(n+1))ⁿ ≠ 2⁻ⁿ.
--   P3 completeness1 (O1):
--      for a fixed (state, f), nextQuery(rand) = xorBitstring T (rand_bits_of_rand2 n (1/((n:ENNReal)+1)) rand)
--      with T not depending on rand. Seed for arbitrary target x: S = xorBitstring T x. Chain:
--        xorBitstring T (rand_bits_of_rand2 n (1/((n:ENNReal)+1)) (rand_of_bitstring n (xorBitstring T x)))
--          = xorBitstring T (xorBitstring T x)      -- rand_inverse_general' n _ (one_div_succ_lt_one n) _
--          = x                                      -- xor_bitstring_xxy
--      The bias is a constant < 1, so no reachability invariant is needed (holds for EVERY state).
--   P4 non-absorbing:
--      for every state and f, with T as above: rand1 = rand_of_bitstring n (xorBitstring T x) and
--      rand2 = rand_of_bitstring n (xorBitstring T (invBitstring x)) give next queries x and
--      invBitstring x, which differ (ne_invBitstring).
--   P5 adaptive:
--      (i) `fx' ≥ 0` switches to the found/freeze branch; (ii) the observed fx' enters gacc via
--      prevF − fx' and hence lam' = clamp(lam − η·gacc'), which changes the level-set chain and thus
--      the next targets; (iii) prevF := fx' is carried to the next difference.
--   P6 search-not-decoding:
--      lam: the current iterate of a projected descent driven by fitness differences between the run's
--        OWN consecutive queries — a running, clamped, η-weighted sum of observed differences, i.e. a
--        statistic of the trajectory; it is a point in the continuous relaxation, not a copy of the
--        instance.
--      gacc: the n fitness differences between consecutive level-set queries of the current walk (n
--        numbers, not a table of f — f has 2ⁿ values and none is stored beyond the last one).
--      prevF: the last clean fitness value.
--      nextQuery is always a level set of lam (a threshold rounding of the current iterate — the
--      natural candidate solution of the relaxation, and exactly the set whose f-values average to
--      L_f(lam)) perturbed by a random mask: it is SAMPLED around the iterate. No step solves for or
--      enumerates the optimum of a reconstructed instance; the potential falls because lam moves
--      toward a minimiser (so its level sets get better), not because more of f becomes known.
--   DRIFT STORY:
--      what the potential should MEASURE: how far the relaxation iterate lam is from (the indicator
--        vector of) a fixed minimiser y* (chosen classically from ∃ x, f x = 0), i.e. the squared
--        Euclidean distance ‖lam − 1_{y*}‖², plus a small walk-progress term c·(2(n+1−k) − [query = tgt])
--        (so that every clean level-set step also counts), plus a small constant in the found phase;
--        normalised by (n+1) into [0,1]; set to 0 exactly when the current query is optimal. It falls
--        because the level sets of lam improve as lam approaches 1_{y*} (L_f(lam) is the average f over
--        the level sets), not because more of f is known.
--      which STATE COMPONENT the potential should read: lam [LEARNED] (plus k, tgt/query cleanliness and
--        found as bookkeeping).
--      update statement: at the end of each walk, lam_i ← clamp_[0,1](lam_i − η·g_i) with
--        g_i = f(S_j) − f(S_{j−1}) for the coordinate i at rank j−1 of lam, η = 1/(n·B²).
--      drift story: along the level-set chain of lam, g is a subgradient of the Lovász extension L_f at
--        lam (greedy/Edmonds for submodular f), and L_f(1_{y*}) = f(y*) = 0. If no level set in the walk
--        is optimal then every level set has f ≥ 1 (integrality) and L_f(lam), a convex combination of
--        those values, is ≥ 1; the subgradient inequality gives ⟨g, lam − 1_{y*}⟩ ≥ L_f(lam) ≥ 1, and
--        |g_i| ≤ B gives ‖g‖² ≤ nB², so ‖lam − η g − 1_{y*}‖² ≤ Φ − 2η + η²nB² = Φ − 1/(nB²); clamping
--        to [0,1]ⁿ only decreases the distance to the 0/1 vector 1_{y*}. If some level set IS optimal it
--        is queried (cleanly with probability ≥ 1/e per attempt) and the run is done. Each level-set
--        attempt is clean with probability (n/(n+1))ⁿ ≥ 1/e, a clean state progresses DETERMINISTICALLY,
--        and choosing c = η/(2n+4) makes the end-of-walk Φ drop outweigh the progress-term reset, so the
--        potential never increases from a non-optimal reachable state (Worsen = ∅) and drops by ≥ c with
--        probability ≥ 1/e at every one. Φ ≤ n, so ≈ n²B² walks of ≈ e(n+1) queries: runtime
--        O(n³B²) = poly(n), versus 2ⁿ for algorithm0.
--      what could make it FAIL (for the successor, honestly):
--        (1) ε is TINY: the per-step guaranteed drop is c/(n+1) ≈ 1/(2n³B²) because η = 1/(nB²) is a
--            worst-case step size from the crude bound ‖g‖² ≤ nB²; at states far from 1_{y*} where
--            L_f(lam) ≫ 1 the true progress is much larger, but the certificate only sees the worst
--            case L_f(lam) = 1. A better ‖g‖ bound for submodular differences (e.g. ‖g‖₁ ≤ 3B) or an
--            adaptive step would raise ε·p by a factor ≈ n.
--        (2) the Φ-drop happens only at the END of a walk; mid-walk the potential moves only through the
--            artificial progress term, and ≈ (1 − 1/e) of attempts are wasted as noisy retries.
--        (3) the key lemma (the level-set difference vector is a Lovász subgradient, with the invariant
--            that gacc/prevF hold the true differences of the current walk under ReachableWith) is the
--            proof bottleneck of Stages 10f–10i; ties in lam are broken by index in lswRank and must be
--            handled.
--        (4) the found phase relies on the class-specific fact max F = 0 (fx' ≥ 0 ⇔ optimal).
-- -/
-- 
-- -- (no Lean declaration; design_rationale is consumed by the gate only)
-- 
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg1State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  -- lswRank: rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- lswLevel: the k coordinates of largest lam
  let lswLevel : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if lswRank lam i < k then true else false)
  -- lswMask: sparse noise mask, bias 1/(n+1)
  let lswMask : Bitstring n := rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand
  (xorBitstring (lswLevel (fun _ => (1/2 : ℝ)) 0) lswMask, false, (fun _ => (1/2 : ℝ)), 0,
   (fun _ => (0 : ℝ)), 0, lswLevel (fun _ => (1/2 : ℝ)) 0, false)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
  -- lswRank: rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- lswLevel: the k coordinates of largest lam
  let lswLevel : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if lswRank lam i < k then true else false)
  let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let lswEta : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  -- sparse noise mask, bias 1/(n+1)
  let mask : Bitstring n := rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand
  if isInitialised then
    if found then
      (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, true)
    else if fx' ≥ 0 then
      (xorBitstring x' mask, true, lam, k, gacc, prevF, x', true)
    else if x' = tgt then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k < (n:ℝ) then
        let S := lswLevel lam (k + 1)
        (xorBitstring S mask, true, lam, k + 1, gacc', fx', S, false)
      else
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
        let S := lswLevel lam' 0
        (xorBitstring S mask, true, lam', 0, (fun _ => (0 : ℝ)), 0, S, false)
    else
      (xorBitstring tgt mask, true, lam, k, gacc, prevF, tgt, false)
  else
    let S := lswLevel lam 0
    (xorBitstring S mask, true, lam, 0, (fun _ => (0 : ℝ)), 0, S, false)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    first
      | exact (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
      | exact (measurable_from_top (f := fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
  have hofFn : ∀ {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Fin n → Bool},
      (∀ i, Measurable (fun a => g a i)) → Measurable (fun a => bitstring_ofFn (g a)) := by
    intro g hg
    first
      | exact (measurable_of_countable (fun h : Fin n → Bool => bitstring_ofFn h)).comp (measurable_pi_lambda _ hg)
      | exact (measurable_from_top (f := fun h : Fin n → Bool => bitstring_ofFn h)).comp (measurable_pi_lambda _ hg)
  have hlt1 : ∀ {F G : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable G → Measurable (fun a => if F a < G a + 1 then true else false) := by
    intro F G hF hG
    exact Measurable.ite (measurableSet_lt hF (hG.add_const 1)) measurable_const measurable_const
  have hlt : ∀ {F G : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable G → Measurable (fun a => if F a < G a then true else false) := by
    intro F G hF hG
    exact Measurable.ite (measurableSet_lt hF hG) measurable_const measurable_const
  have hclamp : ∀ {F : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
      Measurable F → Measurable (fun a => if F a > 1 then (1:ℝ) else if F a < 0 then 0 else F a) := by
    intro F hF
    exact Measurable.ite (measurableSet_lt measurable_const hF) measurable_const
      (Measurable.ite (measurableSet_lt hF measurable_const) measurable_const hF)
  have hL : ∀ j : Fin n, Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => a.2.1.2.2.1 j) := by
    intro j
    exact (measurable_pi_apply j).comp (by measurable_proj)
  have hrank : ∀ {L : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Fin n → ℝ},
      (∀ j, Measurable (fun a => L a j)) → ∀ i : Fin n,
      Measurable (fun a => ∑ j : Fin n, (if L a i < L a j then (1:ℝ)
        else if L a j = L a i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)) := by
    intro L hL' i
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact Measurable.ite (measurableSet_lt (hL' i) (hL' j)) measurable_const
      (Measurable.ite (measurableSet_eq_fun (hL' j) (hL' i))
        (Measurable.ite (MeasurableSet.const _) measurable_const measurable_const) measurable_const)
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  any_goals (refine hxor ?_ ?_)
  any_goals (exact (measurable_rand_bits_of_rand2 n _).comp measurable_fst)
  any_goals (refine hofFn (fun i => ?_))
  any_goals (refine hlt1 ?_ ?_)
  any_goals (refine hlt ?_ ?_)
  any_goals (exact hrank (L := fun a => a.2.1.2.2.1) hL _)
  any_goals (refine Finset.measurable_sum _ (fun j _ => ?_))
  any_goals (refine Measurable.ite (measurableSet_lt ?_ ?_) measurable_const (Measurable.ite (measurableSet_eq_fun ?_ ?_) (Measurable.ite (MeasurableSet.const _) measurable_const measurable_const) measurable_const))
  any_goals (refine hclamp ?_)
  any_goals (refine Measurable.sub ?_ (Measurable.const_mul ?_ _))
  any_goals (refine Measurable.ite (measurableSet_eq_fun (Measurable.add_const ?_ 1) ?_) ?_ ?_)
  any_goals (exact hrank (L := fun a => a.2.1.2.2.1) hL _)
  any_goals (refine Measurable.sub ?_ ?_ <;> measurable_proj)
  all_goals first
    | exact measurable_const
    | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
    | measurable_proj
    | (measurable_tuple <;> first
        | exact measurable_const
        | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
        | measurable_proj)

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  cases isInit
  · refine ⟨rand_of_bitstring n (xorBitstring (bitstring_ofFn (fun i => if (∑ j : Fin n,
        (if lam i < lam j then (1:ℝ) else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0)
          else 0)) < (0:ℝ) then true else false)) x), 0, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [rand_inverse_general' n _ hp]
    first
      | exact xor_bitstring_xxy
      | exact xor_bitstring_xxy _ _
  · cases found
    · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      dsimp only
      simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
      rw [rand_inverse_general' n _ hp]
      first
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _
    · refine ⟨rand_of_bitstring n (xorBitstring tgt x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      dsimp only
      simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
      rw [rand_inverse_general' n _ hp]
      first
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have key : ∀ T : Bitstring n,
      xorBitstring T (all_zeros_bitstring n) ≠ xorBitstring T (all_ones_bitstring n) := by
    intro T h
    have h2 := congrArg (xorBitstring T) h
    rw [xor_bitstring_xxy, xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  have h0 := rand_inverse_general' n _ hp (all_zeros_bitstring n)
  have h1 := rand_inverse_general' n _ hp (all_ones_bitstring n)
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  cases isInit
  · simp only [Bool.false_eq_true, if_false]
    rw [h0, h1]
    first | exact key _ | (dsimp only; exact key _)
  · cases found
    · simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
      by_cases hf : f ≥ 0
      · simp only [hf, if_true]
        rw [h0, h1]
        first | exact key _ | (dsimp only; exact key _)
      · simp only [hf, if_false]
        by_cases hq : q = tgt
        · subst hq
          simp only [eq_self_iff_true, if_true]
          by_cases hk : k < (n:ℝ)
          · simp only [hk, if_true]
            rw [h0, h1]
            first | exact key _ | (dsimp only; exact key _)
          · simp only [hk, if_false]
            rw [h0, h1]
            first | exact key _ | (dsimp only; exact key _)
        · simp only [hq, if_false]
          rw [h0, h1]
          first | exact key _ | (dsimp only; exact key _)
    · simp only [eq_self_iff_true, if_true]
      rw [h0, h1]
      first | exact key _ | (dsimp only; exact key _)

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
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hlt : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hp) ENNReal.one_ne_top).mpr hp
    simpa using h
  have hmask : rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand_const_one
      = all_zeros_bitstring n := by
    have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
    rw [← allzeros]
    unfold rand_bits_of_rand2
    congr 1
    funext i
    have hn : ¬ ((rand_const_one i : ℝ) ≤ ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal) := by
      unfold rand_const_one
      simp only [Set.Icc.coe_one]
      exact not_le.mpr hlt
    simp only [hn, if_false]
  obtain ⟨r1, f1, h1⟩ := algorithm1_completeness1 n n_gt_two (all_ones_bitstring n)
    (algorithm1_init n rand_const_one) (ReachableState.base _)
  have hr1 : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)) :=
    ReachableState.next r1 f1 (ReachableState.base _)
  have e1 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.1 = true := by
    simp [algorithm1_step, algorithm1_init]
  have e2 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.2 = false := by
    simp [algorithm1_step, algorithm1_init]
  unfold algorithm1_query at h1
  generalize hs : algorithm1_step n (r1, algorithm1_init n rand_const_one, f1) = s1 at h1 hr1 e1 e2
  obtain ⟨q1, b1, lam1, k1, g1, pf1, t1, fd1⟩ := s1
  dsimp only at h1 e1 e2
  subst h1 e1 e2
  apply not_rs_corollary1 n _ hr1
  unfold algorithm1_query algorithm1_step
  dsimp only
  simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
  rw [hmask]
  intro h
  have h2 := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h2

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hlt : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal (ne_top_of_lt hp) ENNReal.one_ne_top).mpr hp
    simpa using h
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  have hmask : rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) rand_const_one
      = all_zeros_bitstring n := by
    rw [← allzeros]
    unfold rand_bits_of_rand2
    congr 1
    funext i
    have hn : ¬ ((rand_const_one i : ℝ) ≤ ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal) := by
      unfold rand_const_one
      simp only [Set.Icc.coe_one]
      exact not_le.mpr hlt
    simp only [hn, if_false]
  obtain ⟨r1, f1, h1⟩ := algorithm1_completeness1 n n_gt_two (all_ones_bitstring n)
    (algorithm1_init n rand_const_one) (ReachableState.base _)
  have hr1 : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)) :=
    ReachableState.next r1 f1 (ReachableState.base _)
  have e1 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.1 = true := by
    simp [algorithm1_step, algorithm1_init]
  have e2 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.2 = false := by
    simp [algorithm1_step, algorithm1_init]
  have e3 : (algorithm1_step n (r1, algorithm1_init n rand_const_one, f1)).2.2.2.2.2.2.1
      = all_zeros_bitstring n := by
    rw [← allzeros]
    unfold algorithm1_step algorithm1_init
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    congr 1
    funext i
    rw [if_neg]
    exact not_lt.mpr (Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num))
  unfold algorithm1_query at h1
  generalize hs : algorithm1_step n (r1, algorithm1_init n rand_const_one, f1) = s1 at h1 hr1 e1 e2 e3
  obtain ⟨q1, b1, lam1, k1, g1, pf1, t1, fd1⟩ := s1
  dsimp only at h1 e1 e2 e3
  subst h1 e1 e2 e3
  have hne : all_ones_bitstring n ≠ all_zeros_bitstring n := all_ones_ne_all_zeros n
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  -- first step with f1 = 0: freeze on the current query
  have hA : algorithm1_step n (rand_const_one,
      (all_ones_bitstring n, true, lam1, k1, g1, pf1, all_zeros_bitstring n, false), 0)
      = (xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_ones_bitstring n, true) := by
    unfold algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [hmask]
  -- first step with f2 = -1: noisy retry of the target
  have hC : algorithm1_step n (rand_const_one,
      (all_ones_bitstring n, true, lam1, k1, g1, pf1, all_zeros_bitstring n, false), -1)
      = (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_zeros_bitstring n, false) := by
    unfold algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, hneg, hne]
    rw [hmask]
  have hB : algorithm1_query n (algorithm1_step n (rand_const_one,
      (xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_ones_bitstring n, true), 0))
      = xorBitstring (all_ones_bitstring n) (all_zeros_bitstring n) := by
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true]
    rw [hmask]
  have hD : algorithm1_query n (algorithm1_step n (rand_const_one,
      (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n), true, lam1, k1, g1, pf1,
         all_zeros_bitstring n, false), 0))
      = xorBitstring (xorBitstring (all_zeros_bitstring n) (all_zeros_bitstring n))
          (all_zeros_bitstring n) := by
    unfold algorithm1_query algorithm1_step
    dsimp only
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false, ge_iff_le, le_refl]
    rw [hmask]
  refine ⟨_, hr1, rand_const_one, rand_const_one, 0, -1, 0, ?_⟩
  rw [hA, hC, hB, hD]
  intro h
  have h2 := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  simp only [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h2
  simp at h2

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, (fun _ => (0:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false),
          (all_zeros_bitstring n, false, (fun _ => (0:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false),
          rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  exact Bool.noConfusion h2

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
  have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    first
      | exact (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
      | exact (measurable_from_top (f := fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (hf.prod_mk hg)
  unfold algorithm1_init
  dsimp only
  refine Measurable.prod_mk ?_ measurable_const
  exact hxor measurable_const (measurable_rand_bits_of_rand2 n _)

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
    ((algorithm1 n).step  = algorithm1_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- /- potential_proposals
-- 
-- Notation (all term-mode; s = (q, isInit, lam, k, gacc, prevF, tgt, found)):
--   F      := (problemClass n).F z                     (F ≤ 0, F = −f, integer valued)
--   B      := (rangeBound n : ℝ)                        (B ≥ 1)
--   η      := 1 / ((n:ℝ) * B^2)                         (the step size used by algorithm1_step; 0 < η ≤ 1)
--   c      := η / (2*(n:ℝ) + 4)                          (walk-progress unit; c·(2n+3) ≤ η ≤ 1)
--   ystar  := Classical.epsilon (fun x : Bitstring n => F x = 0)    (a fixed minimiser of f; exists
--             because some x has f x = 0; F ystar = 0 by Classical.epsilon_spec)
--   ybit i := if getBit ystar i then (1:ℝ) else 0
--   Φ(lam) := ∑ i, (lam i − ybit i)^2                    (squared distance of lam to 1_{ystar})
--   kc     := max 0 (min k (n:ℝ))                        (k clamped to [0,n]; = k on reachable states)
-- 
-- CANDIDATE 1 (level-set walk potential)
--   g z s = if F q ≥ 0 then 0 else core s / ((n:ℝ) + 1), where
--      core s = if found then c
--               else min (Φ lam) (n:ℝ)
--                    + (if isInit then c * (2*((n:ℝ) + 1 − kc) − (if q = tgt then 1 else 0))
--                       else c * (2*(n:ℝ) + 3))
--   state components read: q (query), isInit, lam [LEARNED], k, tgt, found.
--   R1 OPT-IFF: g z s ≤ 0 exactly when q is fitness-maximal, because
--      (→) if F q < 0 then core s ≥ c > 0 (min Φ n ≥ 0 and the walk term is ≥ c since kc ≤ n,
--          or core = c when found), so g > 0; hence g ≤ 0 forces F q ≥ 0, and with submod_F_ub
--          F q = 0, i.e. z.val q = 0, which is optimality by submod_optimality;
--      (←) if q is optimal then z.val q = 0 (submod_optimality) so F q = 0 ≥ 0 and g = 0.
--      Holds for every s of the type and every n (the clamps min/max make core well-behaved on
--      unreachable values; no 2 < n needed).
--   R2 BOUNDS: 0 ≤ core ≤ n + c(2n+3) ≤ n + 1 (min Φ n ≤ n; kc ∈ [0,n] so the walk term is in
--      [c, c(2n+2)] or equals c(2n+3); c(2n+3) ≤ η ≤ 1 by one_le_rangeBound), so g ∈ [0,1] after
--      dividing by n+1.
--   R3 MEASURABILITY STYLE: atomic ifs (F q ≥ 0 via measurable_from_top on the query projection;
--      Bool guards isInit/found; q = tgt equality of Bitstrings, ite_eq_countable), a Finset sum of
--      squares of (pi-read lam i − constant), min/max of reals, real arithmetic. Leaves: projections,
--      `a.2.1.2.2.1 i` pi reads, `F (a.1)` (from_top), constants.
--   R4 DRIFT COMPATIBILITY (the Stage-0 story made exact): at every reachable non-optimal state the
--      potential NEVER increases, and it drops by at least c/(n+1) whenever the fresh mask is zero
--      (probability (n/(n+1))ⁿ ≥ 1/e):
--        · clean level-set observation with k < n: k → k+1, walk term drops by ≥ c for EVERY draw;
--        · noisy retry: unchanged, or drops by c when the new mask is 0 (query = tgt);
--        · clean observation with k = n (walk complete): lam' = clamp(lam − η g) with g the fitness-
--          difference vector along the level-set chain of lam, a subgradient of the Lovász extension
--          L_f at lam. No level set of the walk was optimal (else found would be set), so all have
--          f ≥ 1 (integrality), L_f(lam) ≥ 1, ⟨g, lam − 1_{ystar}⟩ ≥ L_f(lam) − f(ystar) ≥ 1,
--          |g_i| ≤ B, and Φ(lam') ≤ Φ − 2η + η²nB² = Φ − η; the walk term rises by at most
--          c(2n+1), so core drops by ≥ η − c(2n+1) = 3c for EVERY draw;
--        · first step from the init state (isInit = false): walk term c(2n+3) → ≤ c(2n+2);
--        · found phase: core = c, and a zero mask re-queries the stored optimum (g → 0).
--      Order: ε1 = c/(n+1) = 1/(n B² (2n+4)(n+1)) = 1/poly(n) (B = n^c), pGood ≈ 1/e, Worsen = ∅;
--      so ε·p = 1/poly(n) versus 2⁻ⁿ.
--   R5 FINE-GRAINED: for problemWitness (onemax, optimum all-zeros) and the state
--      (all_ones_bitstring n, true, (fun _ => 1/2), 0, (fun _ => 0), 0, all_ones_bitstring n, true)
--      (found phase, query all-ones, F = −n < 0), g = c/(n+1) ∈ (0,1).
-- 
-- CRITIQUE OF CANDIDATE 1, then CANDIDATE 2.
--   Candidate 1 is correct but heavy: the k = n transition needs the Lovász subgradient inequality
--   (a telescoping/Abel-summation argument over the rank order plus submodularity on consecutive
--   level sets) and an invariant that gacc/prevF hold the true fitness differences of the current walk.
--   A structurally different attempt that avoids this reads only the fitness of the query:
-- CANDIDATE 2 (pure fitness gap)
--   g z s = −F q / B.
--   components read: q only.  R1 holds (g ≤ 0 ⇔ F q = 0 ⇔ optimal); R2 holds (F ∈ [−B,0]);
--   R3 trivial; R5 holds (onemax, one-bit point: g = 1/B).
--   R4 FAILS: the level-set queries are not monotone in fitness — consecutive level sets S_k, S_{k+1}
--   can have arbitrary f-values, and the walk deliberately visits bad sets to measure differences;
--   g jumps up with probability ≈ 1 at many reachable states, so Worsen has mass ≈ 1 > p/2. The
--   [LEARNED] component lam does not appear, so it cannot drive this g. Rejected.
-- 
-- CRITIQUE OF CANDIDATES 1–2, then CANDIDATE 3.
--   Candidate 2 ignores lam; candidate 1 couples Φ(lam) with the walk index. A lighter variant keeps
--   only the Φ(lam) term:
-- CANDIDATE 3 (distance only)
--   g z s = if F q ≥ 0 then 0 else (min (Φ lam) n + c) / (n+1).
--   R1, R2, R3, R5 hold as for candidate 1 (R5: same witness, g = (Φ+c)/(n+1) ∈ (0,1) for lam = 1/2).
--   R4 FAILS at the mid-walk states: lam is constant during a walk, so for the n clean observations
--   and all noisy retries between two lam-updates the potential does not move at all — no draw set of
--   positive mass decreases it at those reachable states, violating the per-step drift requirement.
--   (It would certify the walk-level drift only.) Rejected.
-- 
-- RANKED SHORTLIST
--   1. Candidate 1 — the only one passing R1–R5: lam drives Φ down by η per walk, and the walk term
--      turns that into a per-step drop of c/(n+1) with Worsen = ∅, pGood ≈ 1/e.
--   (Candidates 2 and 3 fail R4.)
-- -/
-- 
-- -- (no Lean declaration; potential_proposals is consumed by Stage 9b via the ledger)
-- 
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
  let s : Alg1State n := state
  let B : ℝ := (rangeBound n : ℝ)
  let η : ℝ := 1 / ((n:ℝ) * B ^ 2)
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let ystar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x : Bitstring n => (problemClass n).F z x = 0)
  let Φ : ℝ := ∑ i : Fin n, (s.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0)) ^ 2
  let kc : ℝ := max 0 (min s.2.2.2.1 (n:ℝ))
  if (problemClass n).F z s.1 ≥ 0 then 0
  else
    (if s.2.2.2.2.2.2.2 then c
     else min Φ (n:ℝ) +
       (if s.2.1 then c * (2 * ((n:ℝ) + 1 - kc) - (if s.1 = s.2.2.2.2.2.2.1 then 1 else 0))
        else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  show (0:ℝ) ≤ _
  unfold potential1_fun
  dsimp only
  split_ifs
  · exact le_refl 0
  · positivity
  all_goals
    apply div_nonneg _ (by positivity)
    apply add_nonneg (by positivity)
    apply mul_nonneg hc.le
    linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hη1 : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hcη : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3)
      ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by
    have hηpos : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by positivity
    have hfrac : (2 * (n:ℝ) + 3) / (2 * (n:ℝ) + 4) ≤ 1 := by
      rw [div_le_one (show (0:ℝ) < 2 * (n:ℝ) + 4 by positivity)]
      linarith
    calc 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3)
        = 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) * ((2 * (n:ℝ) + 3) / (2 * (n:ℝ) + 4)) := by ring
      _ ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hfrac hηpos.le
      _ = 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := mul_one _
  have hcb : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 3) ≤ 1 :=
    le_trans hcη hη1
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  have hkc0 : 0 ≤ max 0 (min k (n:ℝ)) := le_max_left _ _
  unfold potential1_fun
  dsimp only
  split_ifs
  · norm_num
  · rw [div_le_one (by positivity)]
    nlinarith
  all_goals
    rw [div_le_one (by positivity)]
    refine le_trans (add_le_add (min_le_right _ _) (?_ : _ ≤ (1:ℝ))) (by linarith)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hc.le) hcb

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  show potential1_fun n z (q, b, lam, k, g, pf, t, fd) ≤ 0 ↔
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z q
  rw [submod_optimality n z q]
  have hF : (problemClass n).F z q = -(z.val q) := by
    first
      | rfl
      | simp [problemClass]
      | (unfold problemClass; rfl)
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hkc : max 0 (min k (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
  constructor
  · intro h
    by_contra hne
    have h1 : 1 ≤ z.val q := submod_one_le_of_ne_zero n z q hne
    have hng : ¬ ((problemClass n).F z q ≥ 0) := by
      rw [hF]
      linarith
    have hpos : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := by
      unfold potential1_fun
      dsimp only
      rw [if_neg hng]
      split_ifs
      · positivity
      all_goals
        apply div_pos _ (by positivity)
        apply add_pos_of_nonneg_of_pos (by positivity)
        apply mul_pos hc
        linarith
    linarith
  · intro h0
    unfold potential1_fun
    dsimp only
    rw [if_pos]
    first
      | (rw [hF, h0]; norm_num)
      | (rw [h0]; norm_num)
      | simp [h0]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n, (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, (fun _ => (1/2:ℝ)), 0,
    (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, true), ?_⟩
  have hF := submod_witness_intermediate n
  have hng : ¬ ((problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) ≥ 0) := by
    rw [hF]
    norm_num
  have hnpos : (0:ℝ) < n := by exact_mod_cast n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hη : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := by positivity
  have hη1 : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
    nlinarith
  have hc : 0 < 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4) := by positivity
  have hcle : 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) / (2 * (n:ℝ) + 4)
      ≤ 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2) := div_le_self hη.le (by linarith)
  unfold potential1_fun
  dsimp only
  rw [if_neg hng, if_pos rfl]
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hq : ∀ h : Bitstring n → ℝ, Measurable (fun a : Alg1State n => h a.1) := by
    intro h
    first
      | exact (measurable_from_top (f := h)).comp measurable_fst
      | exact (measurable_of_countable h).comp measurable_fst
  dsimp [potential1_fun]
  measurable_tuple
  all_goals first
    | exact measurable_const
    | exact hq _
    | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
    | measurable_proj
    | (measurable_tuple <;> first
        | exact measurable_const
        | exact hq _
        | (refine (measurable_pi_apply _).comp ?_; measurable_proj)
        | measurable_proj)

-- ==================== Stage 17 ====================
noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n
theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := by
  rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- ```lean4
-- /- drift_design
-- 
-- Notation. s = (q, b, lam, k, gacc, prevF, t, fd) (query, isInit, lam [LEARNED], walk index, subgradient
-- accumulator, previous clean fitness, target, found). F := (problemClass n).F z (F ≤ 0, integer, F = −f).
-- B := (rangeBound n : ℝ), η := 1/(n·B²), c := η/(2n+4). p := 1/((n:ENNReal)+1) (the mask bias).
-- mask u := rand_bits_of_rand2 n p u. rank lam i := ∑ j, (if lam i < lam j then 1 else if lam j = lam i
-- then (if j < i then 1 else 0) else 0) (a natural number in [0, n−1]; distinct for distinct i).
-- level lam m := bitstring_ofFn (fun i => if rank lam i < m then true else false) (the m coordinates with
-- largest lam; level lam 0 = all-zeros, level lam n = all-ones). ystar := Classical.epsilon (F · = 0).
-- 
-- 1. RECALL.
--    g z s = if F q ≥ 0 then 0 else core s / (n+1), with
--      core s = if fd then c else min Φ n + (if b then c·(2(n+1−kc) − [q = t]) else c·(2n+3)),
--      Φ = ∑ i (lam i − [getBit ystar i])², kc = max 0 (min k n).
--    [LEARNED] component read: lam (through Φ); bookkeeping: k, t, q, b, fd.
--    Sampler: SCALAR rand_bits_of_rand2 n (1/((n:ENNReal)+1)) u, used as an XOR mask:
--    nextQuery = xorBitstring T (mask u) with T independent of u in every branch.
-- 
--    REACHABILITY INVARIANT INV(s) (proved once by induction on ReachableWith; the fitness fed to step
--    is the TRUE fitness F q):
--      (I0) ∀ i, 0 ≤ lam i ≤ 1  (init 1/2; lswClamp keeps [0,1]).  Hence Φ ≤ n, so min Φ n = Φ.
--      (I1) b = false → k = 0 ∧ fd = false  (only the init state has b = false).
--      (I2) b = true ∧ fd = false → ∃ m : ℕ, m ≤ n ∧ k = m ∧ t = level lam m
--             ∧ (∀ j < m, F (level lam j) ≤ −1)
--             ∧ (1 ≤ m → prevF = F (level lam (m−1)))
--             ∧ (∀ i, rank lam i + 2 ≤ m → gacc i = F (level lam (rank i)) − F (level lam (rank i + 1))).
--      (I3) fd = true → F t = 0 (t is optimal).
--    Preservation: init → m = 0; found branch keeps t; `fx' ≥ 0` branch stores t := q with F q = fx' ≥ 0,
--    so F q = 0 (submod_F_ub); clean k = m < n: the observation F q = F (level lam m) = fx' < 0 gives
--    F (level lam m) ≤ −1 (submod_F_le_neg_one_of_not_optimal / integrality), prevF := F(level m), and the
--    coordinate with rank m−1 gets gacc := F(level(m−1)) − F(level m); clean k = n: reset to m = 0 with
--    lam' = clamp ∈ [0,1]; noisy: only q changes.
-- 
-- 2. GOOD SET AND ε1.
--    Good1 n z s = {u | rand_bits_of_rand2 n (1/((n:ENNReal)+1)) u = all_zeros_bitstring n}
--    (state-independent: the zero mask, i.e. the next query is exactly the intended target T).
--    ε1 n = 1 / ((n:ℝ) * (rangeBound n : ℝ)^2 * (2*(n:ℝ) + 4) * ((n:ℝ) + 1))   ( = c/(n+1) ).
--    WHY (for every reachable s with g s > 0, i.e. F q ≤ −1, and u ∈ Good1): case analysis on the step.
--      · b = false (init state): next state has b = true, k = 0; core goes from Φ + c(2n+3) to at most
--        Φ + c(2n+2) (or g' = 0): drop ≥ c/(n+1) for EVERY u.
--      · fd = true: core = c; zero mask ⇒ next query = t, optimal by (I3) ⇒ g' = 0: drop = c/(n+1).
--      · b ∧ ¬fd, q ≠ t (noisy retry): lam, k, t unchanged; zero mask ⇒ next query = t ⇒ the indicator
--        [q' = t] switches on: core drops by exactly c.
--      · b ∧ ¬fd, q = t, k = m < n (clean observation): k → m+1: walk term 2(n+1−m)−1 → ≤ 2(n−m): drop ≥ c
--        for EVERY u.
--      · b ∧ ¬fd, q = t, k = n (walk complete — the WORST case of the argument): by (I2) and F q ≤ −1 all
--        level sets S_j = level lam j, j = 0..n, have f_j := −F(S_j) ≥ 1, and gacc' = g with
--        g_i = f(S_{r_i+1}) − f(S_{r_i}) (r_i = rank lam i). Lovász-extension facts (proved inline):
--          (L1) ∑ g_i lam_i ≥ 1 − f_0  [reindex by the rank bijection: ∑_k (f_{k+1} − f_k) μ_k with
--               μ_k = lam of the rank-k coordinate, non-increasing in k, in [0,1]; induction on m:
--               ∑_{k<m}(f_{k+1}−f_k)μ_k + f_0 ≥ 1 + μ_{m−1}(f_m − 1)];
--          (L2) ∑ g_i ystar_i ≤ f(ystar) − f_0 = −f_0  [each rank-k term ≤ f(Y∩S_{k+1}) − f(Y∩S_k) by
--               isSubmodular applied to S_k and Y∩S_{k+1}; telescopes to f(Y) − f(∅)];
--          (L3) |g_i| ≤ B (values of f lie in [0,B]).
--        Hence ∑ g_i (lam_i − ystar_i) ≥ 1 and, clamping being non-expansive toward a 0/1 point,
--        Φ(lam') ≤ Φ − 2η + η²·n·B² = Φ − η. The walk term restarts at ≤ c(2n+2) from c, so
--        core' ≤ Φ − η + c(2n+2) = core − (η − c(2n+1)) = core − 3c: drop ≥ 3c/(n+1) ≥ ε1 for EVERY u.
--    Every case drops by ≥ c/(n+1) = ε1 on Good1. (No case needs 2 < n.)
-- 
-- 3. pGood1 n = 1/3.
--    P[mask = all-zeros] = ∏_i (1 − 1/(n+1)) = (n/(n+1))ⁿ = 1/(1 + 1/n)ⁿ ≥ 1/e > 1/3, using
--    (1 + 1/n)ⁿ ≤ exp(1/n)ⁿ = e < 3 (Real.add_one_le_exp, Real.exp_one_lt_d9). Via
--    prob_rand_bits_of_unif3_toReal with x = all_zeros (every getBit false), p.toReal = 1/(n+1) ∈ [0,1].
--    Uniform over ALL states (the set does not depend on s).
-- 
-- 4. NEGATIVE SETS. Can g increase from a reachable non-optimal state? NO.
--    The case analysis of item 2 holds for EVERY draw u (not only zero masks): the init step, clean
--    observations and walk completion drop core for every u; noisy retries and the found phase leave core
--    unchanged unless the mask is zero (then it drops); and g' = 0 whenever the next query is optimal.
--    Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--    One-line fact for Stage 10g: "a draw that increases g would contradict the per-branch bound
--    g z (step (u, s, F q)) ≤ g z s (walk term non-increasing, and Φ(lam') ≤ Φ − η at walk completion by
--    the Lovász inequality)".
-- 
-- 5. JUMP SET AND pj1.
--    Jump1 n z s = {u | potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s))) = 0}
--    pj1 n = (1 / ((n:ℝ) + 1)) ^ (n:ℕ)   (0 < pj1 < 1 since n ≥ 1).
--    Every u ∈ Jump1 makes g exactly 0 by definition.
--    Mass: for every state s (reachable or not) and fitness f, let T := algorithm1_query n (algorithm1_step
--    n (rand_of_bitstring n (all_zeros_bitstring n), s, f)). Structural lemma (case analysis as in Stage 3):
--    ∀ u, algorithm1_query n (algorithm1_step n (u, s, f)) = xorBitstring T (mask u). Draws with
--    mask u = xorBitstring T ystar give next query ystar (xor_bitstring_xxy), which is optimal
--    (F ystar = 0), so g' = 0: {u | mask u = xorBitstring T ystar} ⊆ Jump1 s. Its probability is
--    ∏_i (if bit then 1/(n+1) else n/(n+1)) ≥ (1/(n+1))ⁿ (each factor ≥ 1/(n+1)). Uniform in s (F2 OK).
-- 
-- 6. SPEEDUP CERTIFICATE.
--    ε1·pGood1 = 1 / (3·n·B²·(2n+4)·(n+1)), B = n^c (c = rangeExp ≥ 1).
--    With δ = 1: need 2·2⁻ⁿ < 1/(3 n B² (2n+4)(n+1)), i.e. 6·n·n^{2c}·(2n+4)(n+1) < 2ⁿ.
--    Since (2n+4)(n+1) ≤ 12 n² for n ≥ 1, it suffices that 72·n^{2c+3} < 2ⁿ. This is "polynomial <
--    exponential for large n": it holds for all n > n0 with n0 depending only on the class constant c
--    (e.g. from Mathlib's `tendsto_pow_const_div_const_pow_of_one_lt` / eventually-atTop, or an explicit
--    induction: once 72·n^{d} < 2ⁿ with d = 2c+3 and n ≥ 2d·(something), the ratio ((n+1)/n)^d ≤ 2 keeps
--    it). Base case at n0 = 2^{2c+10}-scale; the certificate is asymptotic in n with c fixed. This is the
--    hardest arithmetic obligation (10c).
-- 
-- 7. LEAN PROVABILITY.
--    10e: Good1 idiom (ii) (sampler = constant all_zeros); Worsen1, BigWorsen1 idiom (i)
--         (MeasurableSet.const False / empty); Jump1: preimage of {0} under the measurable map
--         q ↦ potential1_fun n z ((algorithm1 n).step (q.2, q.1, F ((algorithm1 n).query q.1)))
--         (potential1_measurable ∘ ms_step ∘ (snd, fst, F∘query∘fst)), via measurableSet_eq_fun / singleton.
--    10f: needs INV (I0–I3) via reachableState? NO — INV uses the TRUE fitness, so it is proved by
--         induction on ReachableWith directly (not via reachableState_of_reachableWith); plus the rank
--         facts and the Lovász inequalities L1–L3 for the walk-completion case.
--    10g: Worsen/BigWorsen = ∅: same case analysis for arbitrary u (non-increase); jumps: by definition.
--    10h: Good1_mass: prob_rand_bits_of_unif3_toReal with p = 1/(n+1), hps from one_div_succ_toReal
--         (value 1/(n+1) ∈ [0,1]); then (n/(n+1))ⁿ ≥ 1/3. Worsen/BigWorsen mass: measure of ∅ = 0.
--    10i: prob_rand_bits_of_unif3_toReal at x = xorBitstring T ystar, product ≥ (1/(n+1))ⁿ factorwise,
--         monotonicity of measure through the inclusion; uniform in s (F2).
-- -/
-- 
-- -- (no Lean declaration; drift design is consumed by Stages 10b/10d via the ledger)
-- 
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ :=
  1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))

noncomputable def pGood1  (n : PNat) : ℝ := 1 / 3

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 1)) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  norm_num

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have h1 : 1 / ((n:ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h0 : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
  first
    | exact pow_lt_one h0 h1 (by exact_mod_cast n.ne_zero)
    | exact pow_lt_one₀ h0 h1 (by exact_mod_cast n.ne_zero)

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * rangeExp + 3) (by norm_num : (1:ℝ) < 2)
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      (m:ℝ) ^ (2 * rangeExp + 3) / (2:ℝ) ^ m < 1 / 72 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 72))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, by norm_num, ⟨N + 1, Nat.succ_pos N⟩, fun n hn => ?_⟩
  have hnN : N ≤ (n:ℕ) := by
    have : (N + 1 : ℕ) < (n:ℕ) := hn
    omega
  have key := hN n hnN
  have hx : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hn0 : (0:ℝ) ≤ n := by linarith
  have h2n : (0:ℝ) < (2:ℝ) ^ (n:ℕ) := by positivity
  have hkey' : 72 * (n:ℝ) ^ (2 * rangeExp + 3) < (2:ℝ) ^ (n:ℕ) := by
    have k2 := (div_lt_iff h2n).mp key
    linarith
  have hP : 0 ≤ (n:ℝ) ^ (2 * rangeExp) := by positivity
  have hpoly : 6 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      ≤ 72 * (n:ℝ) ^ (2 * rangeExp + 3) := by
    have e1 : ((n:ℝ) ^ rangeExp) ^ 2 = (n:ℝ) ^ (2 * rangeExp) := by
      rw [← pow_mul, mul_comm]
    have e2 : (n:ℝ) ^ (2 * rangeExp + 3) = (n:ℝ) ^ (2 * rangeExp) * (n:ℝ) ^ 3 := by
      rw [pow_add]
    rw [e1, e2]
    have h3 : 12 * (n:ℝ) ^ 2 + 36 * (n:ℝ) + 24 ≤ 72 * (n:ℝ) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hP hn0)
    nlinarith [h4]
  have hD : 0 < (n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1) := by positivity
  have h6 : 6 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1)) < (2:ℝ) ^ (n:ℕ) :=
    lt_of_le_of_lt hpoly hkey'
  have e : ε0 n * p0 n = (1 / 2 : ℝ) ^ (n:ℕ) := by
    first
      | (simp [ε0, p0]; done)
      | (unfold ε0 p0; norm_num; done)
      | (unfold ε0 p0; simp [one_div_pow]; done)
      | (unfold ε0 p0; simp [punif_n, ENNReal.toReal_pow, one_div]; done)
      | (unfold ε0 p0; norm_num [punif_n, ENNReal.toReal_pow, ENNReal.toReal_inv]; done)
      | (unfold ε0 p0; rfl)
  rw [e]
  unfold ε1 pGood1
  rw [rangeBound_cast]
  rw [show (1:ℝ) / ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1)) * (1 / 3)
      = 1 / (3 * ((n:ℝ) * ((n:ℝ) ^ rangeExp) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))) by
        first
          | (rw [one_div_mul_one_div, mul_comm])
          | (rw [div_mul_div_comm, one_mul, mul_comm])
          | (field_simp)
          | (field_simp; ring)]
  rw [show (1 + 1 : ℝ) * ((1 / 2 : ℝ) ^ (n:ℕ)) = 2 / (2:ℝ) ^ (n:ℕ) by rw [one_div_pow]; ring]
  rw [div_lt_div_iff h2n (by positivity)]
  linarith

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u = all_zeros_bitstring n }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u =
      xorBitstring
        (algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
          (problemClass n).F z (algorithm1_query n s))))
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0)) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  simp only [Good1, Set.mem_setOf_eq]
  exact ((measurable_rand_bits_of_rand2 n _).comp measurable_snd) (measurableSet_singleton _)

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
  simp only [Jump1, Set.mem_setOf_eq]
  have h1 : Measurable (fun s : (algorithm1 n).State =>
      (rand_of_bitstring n (all_zeros_bitstring n), s, (problemClass n).F z (algorithm1_query n s))) :=
    measurable_const.prod_mk (measurable_id.prod_mk (((problemClass n).measurable z).comp (algorithm1_query_meas n)))
  have h2 := (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp h1)
  have hT : Measurable (fun s : (algorithm1 n).State =>
      xorBitstring
        (algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s,
          (problemClass n).F z (algorithm1_query n s))))
        (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0))) := by
    first
      | exact (measurable_from_top (f := fun b : Bitstring n => xorBitstring b
          (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x : Bitstring n => (problemClass n).F z x = 0)))).comp h2
      | exact (measurable_of_countable (fun b : Bitstring n => xorBitstring b
          (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x : Bitstring n => (problemClass n).F z x = 0)))).comp h2
  exact measurableSet_eq_fun_of_countable ((measurable_rand_bits_of_rand2 n _).comp measurable_snd)
    (hT.comp measurable_fst)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  have hclampsq : ∀ a y : ℝ, (y = 0 ∨ y = 1) → (clamp a - y) ^ 2 ≤ (a - y) ^ 2 := by
    intro a y hy
    show ((if a > 1 then 1 else if a < 0 then 0 else a) - y) ^ 2 ≤ (a - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ a : ℝ, 0 ≤ clamp a ∧ clamp a ≤ 1 := by
    intro a
    show 0 ≤ (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ∧
      (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ≤ 1
    split_ifs <;> constructor <;> linarith
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by η
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ Φ lam - η := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by simp
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2 := by
      show ∑ i : Fin n, (clamp (lam i - η * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      apply Finset.sum_le_sum
      intro i _
      rw [hgac i, ← hGdef i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2
        = Φ lam - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) + η ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      show _ = (∑ i : Fin n, (lam i - ybit i) ^ 2) - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i))
        + η ^ 2 * ∑ i : Fin n, G i ^ 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h1 : 2 * η * 1 ≤ 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : η ^ 2 * (∑ i : Fin n, G i ^ 2) ≤ η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h3 : η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = η := by
      rw [pow_two, mul_assoc, hηB, mul_one]
    linarith [hΦU, hexp]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm1 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ) ∧ s.2.2.2.2.2.2.1 = level s.2.2.1 (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm1 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm1 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm1_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        · show (0:ℝ) = ((0:ℕ):ℝ)
          norm_num
        · show level lam 0 = level lam ((0:ℕ):ℝ)
          norm_num
      · cases fd
        · obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have ht' : t = level lam (m:ℝ) := ht
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk ht hlow hpf hg
          subst hk' ht'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hqt : q = level lam (m:ℝ)
            · rw [if_pos hqt]
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · show level lam ((m:ℝ) + 1) = level lam ((m + 1 : ℕ) : ℝ)
                  rw [Nat.cast_succ]
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · show 0 ≤ clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ∧
                    clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ≤ 1
                  exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  · show (0:ℝ) = ((0:ℕ):ℝ)
                    norm_num
                  · show level (lamU lam (m:ℝ) g pf (F q)) 0 = level (lamU lam (m:ℝ) g pf (F q)) ((0:ℕ):ℝ)
                    norm_num
            · rw [if_neg hqt]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT
  ------------------------------------------------------------------
  intro s hreach hpos u hu
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hmask : mask u = all_zeros_bitstring n := hu
  have hpos' : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  show potential1_fun n z (algorithm1_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential1_fun n z (q, b, lam, k, g, pf, t, fd) - ε1 n
  have hdiv : ∀ A B : ℝ, A ≤ B - c → A / ((n:ℝ) + 1) ≤ B / ((n:ℝ) + 1) - ε1 n := by
    intro A B h
    rw [hε, div_sub_div_same]
    gcongr
  have hdiv0 : ∀ B : ℝ, c ≤ B → (0:ℝ) ≤ B / ((n:ℝ) + 1) - ε1 n := by
    intro B h
    rw [hε, div_sub_div_same]
    apply div_nonneg (by linarith) (by positivity)
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) ^ 2
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hΦ0 : ∀ lam' : Fin n → ℝ, 0 ≤ min (Φ lam') (n:ℝ) := fun lam' => le_min (hΦpos lam') hn.le
  cases b
  · -- the init state
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
    rw [hs_init, hpot, hpot, hmask, hxz, if_neg hFq]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    have hk0 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
    rw [hk0]
    split_ifs <;> first
      | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc])
      | (apply hdiv; nlinarith [hΦ0 lam, hc])
  · cases fd
    · -- walk states
      obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have ht' : t = level lam (m:ℝ) := ht
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      clear hk ht hlow hpf hg
      subst hk' ht'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      rw [hs_walk, if_neg hFq]
      by_cases hqt : q = level lam (m:ℝ)
      · rw [if_pos hqt]
        by_cases hkn : (m:ℝ) < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hkc1 : max 0 (min (m:ℝ) (n:ℝ)) = m := by
            rw [min_eq_left hkn.le, max_eq_right (Nat.cast_nonneg m)]
          have hm1 : (m:ℝ) + 1 ≤ n := by
            have h1 : m < (n:ℕ) := by exact_mod_cast hkn
            have h2 : m + 1 ≤ (n:ℕ) := h1
            exact_mod_cast h2
          have hkc2 : max 0 (min ((m:ℝ) + 1) (n:ℝ)) = (m:ℝ) + 1 := by
            rw [min_eq_left hm1, max_eq_right (by positivity)]
          rw [hkc1, hkc2]
          split_ifs <;> first
            | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
            | (apply hdiv; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
        · -- walk complete: the Lovász step
          have hmn : m = (n:ℕ) := by
            have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
            rw [hrank_nat lam i]
            by_cases hr : rk lam i + 1 = (n:ℕ)
            · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
              rw [hpf' (by omega)]
              have e1 : (n:ℕ) - 1 = rk lam i := by omega
              rw [e1, hqt, hr]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
              exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j (n:ℕ) with h | h
            · exact hlow' j h
            · have hjn : j = (n:ℕ) := by omega
              rw [hjn, ← hqt]
              exact hFq1
          have hL := hlov lam g pf (F q) hI0' hlowall hgacc
          have hk00 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
          have hknn : max 0 (min ((n:ℕ):ℝ) ((n:ℕ):ℝ)) = ((n:ℕ):ℝ) := by
            rw [min_self, max_eq_right hn.le]
          rw [hk00, hknn, min_eq_left hΦn]
          have hcη' : c * (2 * (n:ℝ) + 1) ≤ η := by nlinarith [hcη, hc]
          have hminU := min_le_left (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))) ((n:ℕ):ℝ)
          split_ifs <;> first
            | exact hdiv0 _ (by nlinarith [hΦpos lam, hc])
            | (apply hdiv; nlinarith [hminU, hL, hcη', hc, hΦpos lam])
      · -- noisy retry
        rw [if_neg hqt, hpot, hpot, hmask, hxz, if_neg hFq, if_neg hqt]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        have hkcn : max 0 (min (m:ℝ) (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
        split_ifs <;> first
          | exact hdiv0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
          | (apply hdiv; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
    · -- found phase
      have hFt : F t = 0 := hI3' rfl
      have hFt' : F t ≥ 0 := le_of_eq hFt.symm
      rw [hs_found, hpot, hpot, hmask, hxz, if_neg hFq, if_pos hFt']
      simp only [eq_self_iff_true, if_true]
      rw [hε]
      linarith

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  have hclampsq : ∀ a y : ℝ, (y = 0 ∨ y = 1) → (clamp a - y) ^ 2 ≤ (a - y) ^ 2 := by
    intro a y hy
    show ((if a > 1 then 1 else if a < 0 then 0 else a) - y) ^ 2 ≤ (a - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ a : ℝ, 0 ≤ clamp a ∧ clamp a ≤ 1 := by
    intro a
    show 0 ≤ (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ∧
      (if a > 1 then (1:ℝ) else if a < 0 then 0 else a) ≤ 1
    split_ifs <;> constructor <;> linarith
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by η
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ Φ lam - η := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * (rangeBound n : ℝ) ^ 2 := by simp
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx) ≤ ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2 := by
      show ∑ i : Fin n, (clamp (lam i - η * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      apply Finset.sum_le_sum
      intro i _
      rw [hgac i, ← hGdef i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - η * G i - ybit i) ^ 2
        = Φ lam - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) + η ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      show _ = (∑ i : Fin n, (lam i - ybit i) ^ 2) - 2 * η * (∑ i : Fin n, G i * (lam i - ybit i))
        + η ^ 2 * ∑ i : Fin n, G i ^ 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h1 : 2 * η * 1 ≤ 2 * η * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : η ^ 2 * (∑ i : Fin n, G i ^ 2) ≤ η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h3 : η ^ 2 * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = η := by
      rw [pow_two, mul_assoc, hηB, mul_one]
    linarith [hΦU, hexp]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm1 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ) ∧ s.2.2.2.2.2.2.1 = level s.2.2.1 (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm1 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm1 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm1_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        · show (0:ℝ) = ((0:ℕ):ℝ)
          norm_num
        · show level lam 0 = level lam ((0:ℕ):ℝ)
          norm_num
      · cases fd
        · obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have ht' : t = level lam (m:ℝ) := ht
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk ht hlow hpf hg
          subst hk' ht'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hqt : q = level lam (m:ℝ)
            · rw [if_pos hqt]
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · show level lam ((m:ℝ) + 1) = level lam ((m + 1 : ℕ) : ℝ)
                  rw [Nat.cast_succ]
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · show 0 ≤ clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ∧
                    clamp (lam i - η * gac lam (m:ℝ) g pf (F q) i) ≤ 1
                  exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  · show (0:ℝ) = ((0:ℕ):ℝ)
                    norm_num
                  · show level (lamU lam (m:ℝ) g pf (F q)) 0 = level (lamU lam (m:ℝ) g pf (F q)) ((0:ℕ):ℝ)
                    norm_num
            · rw [if_neg hqt]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT: the potential never increases from a reachable non-optimal state
  ------------------------------------------------------------------
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential1_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  apply absurd hlt
  apply not_lt.mpr
  show potential1_fun n z (algorithm1_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential1_fun n z (q, b, lam, k, g, pf, t, fd)
  have hle : ∀ A B : ℝ, A ≤ B → A / ((n:ℝ) + 1) ≤ B / ((n:ℝ) + 1) := by
    intro A B h
    gcongr
  have hle0 : ∀ B : ℝ, 0 ≤ B → (0:ℝ) ≤ B / ((n:ℝ) + 1) := by
    intro B h
    exact div_nonneg h (by positivity)
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) ^ 2
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hΦ0 : ∀ lam' : Fin n → ℝ, 0 ≤ min (Φ lam') (n:ℝ) := fun lam' => le_min (hΦpos lam') hn.le
  cases b
  · -- the init state
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
    rw [hs_init, hpot, hpot, if_neg hFq]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    have hk0 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
    rw [hk0]
    split_ifs <;> first
      | exact hle0 _ (by nlinarith [hΦ0 lam, hc])
      | (apply hle; nlinarith [hΦ0 lam, hc])
  · cases fd
    · -- walk states
      obtain ⟨m, hm, hk, ht, hlow, hpf, hg⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have ht' : t = level lam (m:ℝ) := ht
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      clear hk ht hlow hpf hg
      subst hk' ht'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      rw [hs_walk, if_neg hFq]
      by_cases hqt : q = level lam (m:ℝ)
      · rw [if_pos hqt]
        by_cases hkn : (m:ℝ) < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hpot, hpot, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hkc1 : max 0 (min (m:ℝ) (n:ℝ)) = m := by
            rw [min_eq_left hkn.le, max_eq_right (Nat.cast_nonneg m)]
          have hm1 : (m:ℝ) + 1 ≤ n := by
            have h1 : m < (n:ℕ) := by exact_mod_cast hkn
            have h2 : m + 1 ≤ (n:ℕ) := h1
            exact_mod_cast h2
          have hkc2 : max 0 (min ((m:ℝ) + 1) (n:ℝ)) = (m:ℝ) + 1 := by
            rw [min_eq_left hm1, max_eq_right (by positivity)]
          rw [hkc1, hkc2]
          split_ifs <;> first
            | exact hle0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
            | (apply hle; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkn.le)])
        · -- walk complete: the Lovász step
          have hmn : m = (n:ℕ) := by
            have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hpot, hpot, if_neg hFq, if_pos hqt]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) ^ 2 ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
            rw [hrank_nat lam i]
            by_cases hr : rk lam i + 1 = (n:ℕ)
            · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
              rw [hpf' (by omega)]
              have e1 : (n:ℕ) - 1 = rk lam i := by omega
              rw [e1, hqt, hr]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
              exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j (n:ℕ) with h | h
            · exact hlow' j h
            · have hjn : j = (n:ℕ) := by omega
              rw [hjn, ← hqt]
              exact hFq1
          have hL := hlov lam g pf (F q) hI0' hlowall hgacc
          have hk00 : max 0 (min (0:ℝ) (n:ℝ)) = 0 := by rw [min_eq_left hn.le, max_self]
          have hknn : max 0 (min ((n:ℕ):ℝ) ((n:ℕ):ℝ)) = ((n:ℕ):ℝ) := by
            rw [min_self, max_eq_right hn.le]
          rw [hk00, hknn, min_eq_left hΦn]
          have hcη' : c * (2 * (n:ℝ) + 1) ≤ η := by nlinarith [hcη, hc]
          have hminU := min_le_left (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))) ((n:ℕ):ℝ)
          split_ifs <;> first
            | exact hle0 _ (by nlinarith [hΦpos lam, hc])
            | (apply hle; nlinarith [hminU, hL, hcη', hc, hΦpos lam])
      · -- noisy retry
        rw [if_neg hqt, hpot, hpot, if_neg hFq, if_neg hqt]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        have hkcn : max 0 (min (m:ℝ) (n:ℝ)) ≤ n := max_le hn.le (min_le_right _ _)
        split_ifs <;> first
          | exact hle0 _ (by nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
          | (apply hle; nlinarith [hΦ0 lam, hc, mul_nonneg hc.le (sub_nonneg.mpr hkcn)])
    · -- found phase
      rw [hs_found, hpot, hpot, if_neg hFq]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> first
        | exact hle0 _ hc.le
        | exact le_refl _

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  intro s hreach hpos u hlt
  have h := Worsen1_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
  exact absurd h (by simp [Worsen1])

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm1_step / potential1_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let mask : (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun u => rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let η : ℝ := 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
  let c : ℝ := η / (2 * (n:ℝ) + 4)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - η * gac lam k g pf fx i)
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) ^ 2
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm1_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (xorBitstring (level lam 0) (mask u), true, lam, 0, (fun _ => (0:ℝ)), 0, level lam 0, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (xorBitstring t (mask u), true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm1_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (xorBitstring q (mask u), true, lam, k, g, pf, q, true)
        else if q = t then
          (if k < (n:ℝ) then
            (xorBitstring (level lam (k + 1)) (mask u), true, lam, k + 1, gac lam k g pf fx, fx,
              level lam (k + 1), false)
          else
            (xorBitstring (level (lamU lam k g pf fx) 0) (mask u), true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, level (lamU lam k g pf fx) 0, false))
        else (xorBitstring t (mask u), true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential1_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0 else
        (if fd then c else min (Φ lam) (n:ℝ) +
          (if b then c * (2 * ((n:ℝ) + 1 - max 0 (min k (n:ℝ))) - (if q = t then 1 else 0))
           else c * (2 * (n:ℝ) + 3))) / ((n:ℝ) + 1) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hη : 0 < η := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)); positivity
  have hc : 0 < c := by
    show 0 < 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4); positivity
  have hne1 : (2 * (n:ℝ) + 4) ≠ 0 := by positivity
  have hne2 : (n:ℝ) * ((rangeBound n : ℝ) ^ 2) ≠ 0 := by positivity
  have hcη : c * (2 * (n:ℝ) + 4) = η := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) * (2 * (n:ℝ) + 4)
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2))
    field_simp
    ring
  have hηB : η * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1 := by
    show 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) * ((n:ℝ) * (rangeBound n : ℝ) ^ 2) = 1
    field_simp
  have hε : ε1 n = c / ((n:ℝ) + 1) := by
    show 1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1))
      = 1 / ((n:ℝ) * ((rangeBound n : ℝ) ^ 2)) / (2 * (n:ℝ) + 4) / ((n:ℝ) + 1)
    first
      | (rw [div_div, div_div, ← mul_assoc])
      | field_simp
      | (field_simp; ring)
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- structure: every next query is (target independent of the draw) XOR mask
  ------------------------------------------------------------------
  have hp : (1 : ENNReal) / ((n : ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one _
      | exact one_div_succ_lt_one (n:ℕ)
      | exact ENNReal.div_lt_of_lt_mul (by simp)
  have hm0 : mask (rand_of_bitstring n (all_zeros_bitstring n)) = all_zeros_bitstring n :=
    rand_inverse_general' n _ hp (all_zeros_bitstring n)
  have hstruct : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_query n (algorithm1_step n (u, s, f))
      = xorBitstring (algorithm1_query n (algorithm1_step n
          (rand_of_bitstring n (all_zeros_bitstring n), s, f))) (mask u) := by
    intro u s f
    obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
    cases b
    · rw [hs_init, hs_init]
      unfold algorithm1_query
      simp only [hm0, hxz]
    · cases fd
      · rw [hs_walk, hs_walk]
        split_ifs <;> (unfold algorithm1_query; simp only [hm0, hxz])
      · rw [hs_found, hs_found]
        unfold algorithm1_query
        simp only [hm0, hxz]
  intro s hreach u hu
  have hq : (algorithm1 n).query
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = ystar := by
    show algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))) = ystar
    rw [hstruct u s _]
    have hu' : mask u = xorBitstring (algorithm1_query n (algorithm1_step n
        (rand_of_bitstring n (all_zeros_bitstring n), s, F (algorithm1_query n s)))) ystar := hu
    rw [hu', xor_bitstring_xxy]
  have hystar' : (problemClass n).F z ystar = 0 := hystar
  have hle : (potential1 n).g z
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ 0 := by
    apply (potential1_fun_opt n z _).mpr
    intro y
    rw [hq, hystar']
    exact submod_F_ub n z y
  exact le_antisymm hle (potential1_nonneg n z _)

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s _ _
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn' : (n:ℝ) ≠ 0 := ne_of_gt hn
  have hset : {ω | rand (t+1) ω ∈ Good1 n z s}
      = {ω | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) (rand (t+1) ω)
          = all_zeros_bitstring n} := by exact rfl
  have hpr : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | exact one_div_succ_toReal (n:ℕ)
      | (rw [ENNReal.toReal_div]; simp)
  have hp : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [hpr]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
  rw [hset, prob_rand_bits_of_unif3_toReal n _ hp rand h_rand (t+1) (all_zeros_bitstring n)]
  simp only [getBit_all_zeros, Bool.false_eq_true, if_false]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpr]
  unfold pGood1
  have e1 : (1:ℝ) - 1 / ((n:ℝ) + 1) = 1 / (1 + 1 / (n:ℝ)) := by
    field_simp
  rw [e1, div_pow, one_pow]
  have hexp : (1 + 1 / (n:ℝ)) ^ (n:ℕ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (n:ℝ))
    calc (1 + 1 / (n:ℝ)) ^ (n:ℕ) ≤ (Real.exp (1 / (n:ℝ))) ^ (n:ℕ) :=
          pow_le_pow_left (by positivity) (by linarith) _
      _ = Real.exp (((n:ℕ):ℝ) * (1 / (n:ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1
          field_simp
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hpr : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | exact one_div_succ_toReal (n:ℕ)
      | (rw [ENNReal.toReal_div]; simp)
  have hp : ((1 : ENNReal) / ((n : ENNReal) + 1)).toReal ∈ Set.Icc (0:ℝ) 1 := by
    rw [hpr]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
  obtain ⟨X, hX⟩ : ∃ X : Bitstring n, Jump1 n z s
      = {u | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) u = X} := ⟨_, rfl⟩
  rw [hX]
  show pj1 n ≤ (μ {ω | rand_bits_of_rand2 n ((1 : ENNReal) / ((n : ENNReal) + 1)) (rand (t+1) ω) = X}).toReal
  rw [prob_rand_bits_of_unif3_toReal n _ hp rand h_rand (t+1) X, hpr]
  unfold pj1
  rw [show (1 / ((n:ℝ) + 1)) ^ (n:ℕ) = ∏ i : Fin n, (1 / ((n:ℝ) + 1)) by simp]
  have h12 : 1 / ((n:ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    split_ifs
    · exact le_refl _
    · linarith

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