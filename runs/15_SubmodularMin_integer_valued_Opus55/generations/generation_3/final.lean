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
  εPREV n = 1, pGoodPREV n = 2⁻ⁿ, which the harness ledger injects. Those are the drift constants of
  random search WITH A UNIQUE OPTIMUM (algorithm0's drift and jump sets are both
  `{rand | sampler rand = bitstringCompl z.val}`, and 2⁻ⁿ is the chance of hitting that one point).
  On a class with many optima random search is faster than that, so pGoodPREV understates it, which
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
  (missing AlgNEXTState instances, supplied at Stage 7; εPREV/pGoodPREV, injected by the harness).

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
  Stage 10c's `(1 + δ) * (εPREV * pGoodPREV) < εNEXT * pGoodNEXT` must still be provable. Novelty is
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
             (1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n

       DIRECTION MATTERS: the (1+δ) multiplies the PREVIOUS product. With it on the NEXT side
       the lemma is satisfied by an algorithm that is WORSE than its predecessor (take
       εNEXT·pGoodNEXT = 0.9·εPREV·pGoodPREV and δ > 1/9), and certifies nothing.
       For iteration 1, algorithmPREV is random search: εPREV n = 1, pGoodPREV n = 2⁻ⁿ, so the
       product is 2⁻ⁿ — numerically identical to v7's `εPREV n`, so the first iteration's
       certificate is the same inequality v7 asked for, restated.

  HARNESS CHANGES REQUIRED FOR v8 (outside this file):
    • Leanec4/CombinatorialRuntime.lean gained three lemmas (see GAP 1 below); rebuild its olean
      before the first v8 run.
    • the ledger/injection must now supply `pGoodPREV` alongside `εPREV` (both `PNat → ℝ`);
      for iteration 1 these are `ε0 n = 1` and `pGood0 n = p0 n = (punif_n n).toReal` (the
      `pGood0` alias is defined in the Lean preamble below); for t ≥ 2 they are the `εPREV` and
      `pGoodPREV` that generation t−1's own Stage 10b defined, carried by the Stage-10b handoff.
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

-- Generation-0 alias. Stage 10b of every generation names its good-draw probability
-- `pGoodNEXT`, and Stage 10c compares against `pGoodPREV`. At t = 1 the predecessor is random
-- search, whose constant the library calls `p0` (Leanec4.RandomSearch); this alias gives it the
-- uniform name. (Using `pPREV` instead broke at t = 2: `p1` resolves to the unrelated
-- `Mutation.p1 : ℕ+ → ℝ≥0∞`, so the Stage-10c statement did not typecheck.)
noncomputable abbrev pGood0 (n : ℕ+) : ℝ := p0 n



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
-- /- design_rationale — LEVEL-SET WALK, GRADIENT-NORMALISED STEP, PER-BIT REFERENCE SAMPLER ("LSW-V0")
-- 
-- WHY THIS IS NOT A REPEAT OF THE FAILED ATTEMPTS.
-- Attempt LSW-V (per-bit sampler) had the right leaf shapes but its step term was too LARGE. At a
-- round end it formed lswBias lam' 0, i.e. the RANK of the freshly updated lam'. Every lam' j there
-- carries the whole gradient-norm sum gsq, which itself carries the rank sums of lam, so after
-- zeta-expansion the term grows like n³ copies. measurable_tuple exhausted the 1.6M-heartbeat
-- budget before the leaf passes could run. This design uses the fact that LEVEL SET 0 IS ALWAYS ∅
-- (no rank is < 0). Every restart of a walk (init, round end, first step) therefore draws with the
-- CONSTANT bias q, and no rank of lam' is ever formed inside the step. Ranks of the stored lam
-- appear only in the mid-round branches, each O(n²) and never nested. The algorithm's law is
-- unchanged: lswBias lam' 0 = fun _ => ofReal q.
-- Before that: The failed attempt (LSW-N) got its query by
-- composing a reference with a mask, xorBitstring S (rand_bits_of_rand2 n q rand), where S is a
-- bitstring_ofFn of a real-valued rank threshold, and it compared bitstrings with `x' = tgt`. That
-- shape is outside the measurability toolkit: every Stage-1c proof either left the
-- xorBitstring/bitstring_ofFn leaves open or whnf-timed out. This design CHANGES THE QUERY SHAPE:
-- the reference point is never materialised as a Bitstring. Each bit is drawn directly by the
-- supported per-bit sampler rand_bits_of_rand2_vec n ps rand. Its bias is 1 − q when the reference
-- contains the bit and q when it does not (q = 1/(n+1)²). That is exactly the law of
-- "reference XOR Bernoulli(q) mask", but every leaf is now one of the documented idioms
-- (vec-joint sampler, getBit read, pi read). The acceptance test "the query equals the level set"
-- becomes a REAL-VALUED MISMATCH COUNT compared with 0, an atomic ℝ guard, instead of a bitstring
-- equality. Completeness (O1) becomes the one-liner rand_inverse_vec with seed x itself.
-- 
-- PRE-FORM (redesign of algorithm1)
--   1's step rule, in one sentence:
--      walk the n+1 level sets S_0 ⊂ … ⊂ S_n of a fractional point lam (each queried XOR a
--      Bernoulli(1/(n+1)) mask, re-querying until the mask is zero), record consecutive fitness
--      differences as a Lovász subgradient g, and at the end of the walk move lam by the FIXED
--      step lam ← clamp(lam − η·g), η = 1/(n·B²), B = rangeBound n.
--   WHERE 1 LOSES ε·p:
--      (a) the step size at the round-end state. The fixed η is tuned to the trivial bound
--          ‖g‖² ≤ n·B², so the guaranteed round drop of Φ = ‖lam − 1_{y*}‖² is only
--          2ηL − η²‖g‖² ≥ 1/(nB²), whatever g was actually measured. The worst reachable state is a
--          round end with L_f(lam) ≈ 1 and a long g. The n in 1/(nB²) is an artefact: for
--          submodular f whose level sets all have 1 ≤ f ≤ B, the greedy vector g is a vertex of
--          the base polytope of f − f(∅), so ‖g‖₁ ≤ 2(B−1), ‖g‖∞ ≤ B−1, and
--          ‖g‖² ≤ min(n,2)(B−1)².
--      (b) the acceptance probability at EVERY mid-round state: a measurement counts only when the
--          mask is empty, which has probability (1 − 1/(n+1))ⁿ ≥ 1/e, certified as pGood1 = 1/3.
--          The noise rate 1/(n+1) is much larger than O1/O5 need, since pj never enters the bound
--          4/(εp).
--   THE CHANGE:
--      (UPDATE RULE) gradient-normalised step η(g) = 1/‖g‖², ‖g‖² = ∑ i, gacc' i * gacc' i. At a
--         non-optimal round end L(lam) ≥ 1, so ‖lam' − y‖² ≤ ‖lam − y‖² − 2L/‖g‖² + 1/‖g‖²
--         ≤ ‖lam − y‖² − 1/‖g‖². That is ≥ 1/(nB²) with the trivial bound (never worse than 1) and
--         ≥ 1/(2B²) with the base-polytope bound. Lean's 1/0 = 0 makes the degenerate case a no-op.
--      (QUERY SHAPE) per-bit reference sampler with noise rate q = 1/(n+1)². The acceptance
--         probability is (1−q)ⁿ ≥ 1 − n/(n+1)² ≥ 3/4, so pGood2 = 3/4, and the jump mass is
--         pj2 = qⁿ > 0. The reference is carried implicitly: (lam, k) for a level set,
--         tgt for the found optimum.
--   WHAT IS KEPT / REDESIGNED:
--      KEPT: the 8-tuple layout (x', isInit, lam, k, gacc, prevF, tgt, found), the rank/level-set
--        chain, the found-lock, the retry-on-noisy-measurement rule, the potential idea.
--      REDESIGNED: the query shape (XOR composition → per-bit bias vector from the implicit
--        reference), the acceptance guard (bitstring equality → real mismatch count = 0), the
--        update rule (fixed η → 1/‖g‖²), and the role of tgt (only the found optimum; level sets are
--        never stored as bitstrings).
--      ALTERNATIVES SKETCHED AND REJECTED: (i) product rounding x ~ Bernoulli(lam): gives an
--        estimate of the multilinear extension, which is non-convex for submodular f, and no
--        pointwise subgradient, so 10f would fail. (ii) Caching f(∅), f(V) to shorten rounds by 2:
--        degenerate for n ≤ 2 and adds a first-round phase; left to a successor. (iii) Polyak step
--        η = L/‖g‖² with an Lacc component: the same worst case (L ≈ 1) for more proof tax.
--   EXPECTED EFFECT on ε·p: p 1/3 → 3/4 (a uniform factor of 9/4), and a round drop
--      ≥ max(1/(nB²), 1/(2B²)), so ε·p goes from about 1/(6n³B²) to about 3/(8n²B²), a factor
--      of about 9n/8 (≥ 9/4 even without the ℓ1 lemma).
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg2State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)
--      (x', isInitialised, lam, k, gacc, prevF, tgt, found)
--        x'    : the query just issued (nextQuery)
--        isInitialised : false only in the initial state
--        lam   : [LEARNED] fractional point in [0,1]ⁿ; its level sets are the reference points
--        k     : [LEARNED] index of the level set currently being measured (0..n)
--        gacc  : [LEARNED] fitness differences along the current chain (the round's subgradient)
--        prevF : fitness of the previous accepted level set (F = −f)
--        tgt   : [LEARNED] the found optimum (all_zeros until found)
--        found : [LEARNED] true once a query returned F ≥ 0
-- 
--   query expression:
--      noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1
-- 
--   init expression:
--      noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- level set 0 is ∅: every bit is drawn with the constant noise rate q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false)
-- 
--   step expression:
--      noncomputable def algorithm2_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- rank of coordinate i in lam (descending, ties broken by index)
--        let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
--          ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
--                        else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
--        -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
--        let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
--          if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
--        let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
--          if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- number of coordinates where x differs from level set k of lam
--        let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
--          ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
--                        else (if lswRank lam i < k then (1:ℝ) else 0))
--        let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
--        if isInitialised then
--          if found then
--            (rand_bits_of_rand2_vec n (refBias tgt) rand, true, lam, k, gacc, prevF, tgt, true)
--          else if fx' ≥ 0 then
--            (rand_bits_of_rand2_vec n (refBias x') rand, true, lam, k, gacc, prevF, x', true)
--          else if lswMis x' lam k = 0 then
--            let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
--            if k < (n:ℝ) then
--              (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx',
--               tgt, false)
--            else
--              -- gradient-normalised step: η = 1/‖g‖²  (1/0 = 0 ⇒ no move in the degenerate case)
--              let gsq : ℝ := ∑ i : Fin n, gacc' i * gacc' i
--              let lswEta : ℝ := 1 / gsq
--              let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
--              -- restart the walk at level set 0 = ∅ (constant bias q; no rank of lam' is formed)
--              (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
--               (fun _ => (0 : ℝ)), 0, tgt, false)
--          else
--            (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false)
--        else
--          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
--           (fun _ => (0 : ℝ)), 0, tgt, false)
--      Sign check: F = −f, so gacc' i = prevF − fx' = f(S_k) − f(S_{k−1}) = g_{π(k)}, and
--      lam − η·gacc' is a DESCENT step on the Lovász extension L_f.
-- 
--   P1 non-injective query — witnessing pair:
--      s₁ := (all_zeros_bitstring n, false, (fun _ => (1/2:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false)
--      s₂ := (all_zeros_bitstring n, true,  (fun _ => (1/2:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false)
--      s₁ ≠ s₂ (the Bool flag, C4); algorithm2_query n s₁ = algorithm2_query n s₂ = all_zeros_bitstring n.
-- 
--   P2 not-random-search:
--      nextQuery = rand_bits_of_rand2_vec n ps rand, where every entry of ps is ENNReal.ofReal q or
--      ENNReal.ofReal (1 − q), with q = 1/(n+1)² ≤ 1/4. So no entry is 1/2. At the initial state
--      ps = fun _ => ENNReal.ofReal q, i.e. rand_bits_of_rand2 n (ofReal q)
--      (rand_bits_of_rand2_vec_const). Then rand_bits_of_rand2_neq (ofReal q ≠ 1/2) gives a seed
--      on which it differs from rand_bits_of_rand2 n (1/2) rand.
-- 
--   P3 completeness1 (O1):
--      In every branch nextQuery = rand_bits_of_rand2_vec n ps rand, where
--      ps ∈ {refBias tgt, refBias x', lswBias lam (k+1), lswBias lam k, fun _ => ENNReal.ofReal q}
--      depends on (state, fx') only. Every entry is ENNReal.ofReal q or ENNReal.ofReal (1 − q).
--      Both are < 1 by ENNReal.ofReal_lt_one.mpr, because 0 < q < 1 (as 1 < (n+1)(n+1)). So
--      hps : ∀ i, ps i < 1 holds by unfolding and splitting the if (no reachability needed, CASE A).
--      Seed S := x, rand := rand_of_bitstring n x, and the chain is
--        rand_bits_of_rand2_vec n ps (rand_of_bitstring n x) = x      -- rand_inverse_vec n ps hps x
-- 
--   P4 non-absorbing:
--      For every state and f: rand₁ := rand_of_bitstring n (all_zeros_bitstring n) and
--      rand₂ := rand_of_bitstring n (all_ones_bitstring n). By rand_inverse_vec the next queries are
--      all_zeros_bitstring n and all_ones_bitstring n, which differ (all_ones_ne_all_zeros).
-- 
--   P5 adaptive:
--      `fx' ≥ 0` (optimum seen: found := true, tgt := x', and the sampler re-centres on x'),
--      `lswMis x' lam k = 0` (accept a clean measurement), and fx' enters gacc' = prevF − fx', hence
--      gsq, η = 1/gsq, and lam'. lam' fixes every level set of the next round, so it fixes the bias
--      vectors lswBias lam' (k+1) of all later draws.
-- 
--   P6 search-not-decoding:
--      lam  — a trajectory statistic: the iterate of projected, gradient-normalised descent driven
--             by fitness differences between the run's own consecutive queries. The next query is a
--             SAMPLE: each bit is drawn around lam's current level set with flip rate q.
--      k    — the position in the current chain.
--      gacc — n differences between consecutive queries of the current chain (one subgradient,
--             overwritten every round, never a table of the 2ⁿ values of f).
--      tgt / found — best-so-far lock on an optimum that was actually queried.
--      No step solves for or enumerates the optimum of a stored reconstruction. Every query is a
--      candidate solution (a noisy level set of the iterate).
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the squared distance of lam from the nearest minimiser
--         indicator 1_{y*} (normalised by n), plus a round-progress term paying ε per accepted
--         measurement. It is 0 exactly when the current query is optimal (the found-lock with a
--         clean draw). L_f(lam) is a convex combination of the level-set values, so the distance
--         falls as the queried level sets get better.
--      which STATE COMPONENT it reads: lam (distance), k (progress), found/tgt and the query
--         (optimality).
--      update statement: at a round end lam ← clamp(lam − g/‖g‖²), with g the measured
--         difference vector. Mid-round, k ← k+1 and one coordinate of gacc is filled per accepted
--         draw (mismatch count 0). A noisy draw changes only x'.
--      drift story: at a non-optimal round end every level set has f ≥ 1, so L_f(lam) ≥ 1, and the
--         step cuts ‖lam − 1_{y*}‖² by ≥ 1/‖g‖² ≥ 1/(2B²) (≥ 1/(nB²) trivially). This is
--         deterministic, not a lucky draw. Each of the n+1 measurements of a round is accepted
--         with probability ≥ 3/4. So ε·p is of order 1/(n²B²) instead of 1's 1/(n³B²), versus 2⁻ⁿ
--         for random search.
--      what could make it FAIL (READ THIS, SUCCESSOR):
--         (1) The B² dependence. The worst reachable state is a round end with L_f(lam) = 1 and
--             ‖g‖² ≈ 2(B−1)², with drop 1/(2B²). This is pseudo-polynomial, polynomial only because
--             B = n^c. Integrality is used only as "L ≥ 1".
--         (2) The round overhead: progress is paid only at the round end, spread over n+1 accepted
--             measurements, two of which (∅, V) repeat every round. The counter term in the
--             potential costs a factor of about 2n.
--         (3) The n/2 gain needs the base-polytope lemma ‖g‖₁ ≤ 2(B−1). Without it only the
--             uniform 9/4 gain from pGood2 = 3/4 is certified.
--         (4) The zero-gradient corner ‖g‖² = 0 (η = 0, lam frozen) must be shown unreachable at a
--             non-optimal round end, via L(lam) ≤ ⟨g, lam − 1_{y*}⟩ and L ≥ 1 ⇒ g ≠ 0.
--         (5) The first step after init re-issues level set 0 (the init branch ignores f); this costs
--             one query only.
-- -/
-- ```
-- @design_rationale_end

-- @from_generation_2: Alg2State,algorithm2_query,algorithm2_init,algorithm2_step
abbrev Alg2State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)

noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1

noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- level set 0 is ∅: every bit is drawn with the constant noise rate q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false)

noncomputable def algorithm2_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
  let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
  let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- number of coordinates where x differs from level set k of lam
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  if isInitialised then
    if found then
      (rand_bits_of_rand2_vec n (refBias tgt) rand, true, lam, k, gacc, prevF, tgt, true)
    else if fx' ≥ 0 then
      (rand_bits_of_rand2_vec n (refBias x') rand, true, lam, k, gacc, prevF, x', true)
    else if lswMis x' lam k = 0 then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k < (n:ℝ) then
        (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx',
         tgt, false)
      else
        -- gradient-normalised step: η = 1/‖g‖²  (1/0 = 0 ⇒ no move in the degenerate case)
        let gsq : ℝ := ∑ i : Fin n, gacc' i * gacc' i
        let lswEta : ℝ := 1 / gsq
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
        -- restart the walk at level set 0 = ∅ (constant bias q; no rank of lam' is formed)
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
         (fun _ => (0 : ℝ)), 0, tgt, false)
    else
      (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false)
  else
    (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
     (fun _ => (0 : ℝ)), 0, tgt, false)

-- @from_generation_2: ε2,pGood2,pj2
noncomputable def ε2  (n : PNat) : ℝ :=
  1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))

noncomputable def pGood2  (n : PNat) : ℝ := 3 / 4

noncomputable def pj2 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)
-- @design_rationale_start
-- ```lean4
-- /- design_rationale — LEVEL-SET WALK WITH A CALIBRATED TOP LEVEL SET ("LSW-C")
-- 
-- PRE-FORM (redesign of algorithm2)
--   2's step rule, in one sentence:
--      walk the n+1 level sets S_0 = ∅ ⊂ … ⊂ S_n = V of a fractional point lam, drawing each with a
--      per-bit sampler (rate 1−q on the set, q off it, q = 1/(n+1)²) and accepting a draw only when it
--      equals the level set. Record consecutive fitness differences as the greedy
--      (Lovász-subgradient) vector g, and at the walk's end move lam ← clamp(lam − g/‖g‖²).
--   WHERE 2 LOSES ε·p (from 2's own "what could make it FAIL" list):
--      (a) ROUND OVERHEAD at every mid-round state. ε2 = a·δ/(n+2) is spread over the n+1 accepted
--          measurements of a round, and one of them, S_n = V, is THE SAME set in every round (every
--          coordinate has rank < n). Its value f(V) never changes, so re-measuring it buys nothing.
--      (b) THE GRADIENT-NORM BOUND at the round-end state. 2's certificate uses ‖g‖² ≤ n·B², so
--          δ = 1/(nB²). For submodular f whose level sets all have values in [1,B], the greedy
--          vector is a vertex of the base polytope of f − f(∅). With P the positive coordinates,
--          g(P) ≤ f(P) − f(∅) and g(V) = f(V) − f(∅), so ‖g‖₁ = 2g(P) − g(V) ≤ 2f(P) − f(∅) − f(V)
--          ≤ 2(B−1). Hence ‖g‖² ≤ ‖g‖∞·‖g‖₁ ≤ 2B². The normalised step already realises the drop
--          1/‖g‖² ≥ 1/(2B²); 2's certificate did not use it.
--   THE CHANGE:
--      (STATE LAYOUT) one new component fV : ℝ, the cached fitness of V. The flag isInitialised now
--        means "calibrated".
--      (QUERY SCHEDULE) a calibration phase: the initial query is V with each bit flipped with
--        probability q (rate 1−q on every bit), repeated until V itself is drawn. Its fitness is
--        cached as fV, and the first round then starts at S_0 = ∅. Every round walks only
--        S_0, …, S_{n−1}: n accepted measurements instead of n+1.
--      (UPDATE RULE) when S_{n−1} is accepted the walk ends. The coordinate of rank n−1 gets
--        g = F(S_{n−1}) − fV from the cache, and lam ← clamp(lam − g/‖g‖²) fires immediately.
--        The clamp is written max 0 (min 1 r).
--      (ANALYSIS) the certificate uses the base-polytope bound ‖g‖² ≤ 2B².
--   WHAT IS KEPT / REDESIGNED:
--      KEPT: the per-bit reference sampler, the mismatch-count acceptance guard, the found-lock,
--        the normalised step, the restart at S_0 = ∅ with the constant rate q (no rank of the
--        updated lam' inside the step), and 2's first 8 components. Inherited: O1 (every rate is
--        ofReal q or ofReal (1−q); seed x via rand_inverse_vec), O2, O3, O4.
--      REDESIGNED: state (+fV), query schedule (calibration phase; V never re-measured), and the
--        round-end rule (at S_{n−1}, with the cached last coordinate).
--      ALTERNATIVES SKETCHED AND REJECTED:
--        (i) caching f(∅): the restart would have to draw S_1 of the NEW lam', which needs the rank
--            of lam' inside the step (the n³-sized term of generation 2).
--        (ii) a separate calibration flag plus two round-end branches (calibrated / not): with
--            stored ranks, this form of the design never got through measurable_tuple within the
--            heartbeat budget.
--        (iii) a Polyak step: the same worst case (L = 1).
--   EXPECTED EFFECT on ε·p: ε3 = a·δ3/(n+1) with a = 1/(3n) and δ3 = 1/(2B²), i.e.
--      ε3 = 1/(6·n·B²·(n+1)), versus ε2 = 1/(3·n²·B²·(n+2)). The ratio is n(n+2)/(2(n+1)), about
--      n/2 (15/8 at n = 3). pGood3 = 3/4 and pj3 = qⁿ as before.
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple + meaning of each component:
--      (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV)
--        x'    : the query just issued (nextQuery)
--        isInitialised : [LEARNED] false during calibration (drawing V); true once fV is cached
--        lam   : [LEARNED] fractional point in [0,1]ⁿ; its level sets are the reference points
--        k     : [LEARNED] index of the level set currently being measured (0..n−1)
--        gacc  : [LEARNED] fitness differences along the current chain (the round's subgradient)
--        prevF : fitness of the previous accepted level set (F = −f)
--        tgt   : [LEARNED] the found optimum (all_zeros until found)
--        found : [LEARNED] true once a query returned F ≥ 0
--        fV    : [LEARNED] cached fitness F(V) of the full set (valid once isInitialised)
-- 
--   query / init / step expressions (Lean, term mode):
--      -- state_layout: (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV)
--      --   isInitialised = false : calibration phase (drawing the full set V to cache f(V))
--      abbrev Alg3State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)
-- 
--      noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1
-- 
--      noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- calibration: the first query is the full set V, each bit flipped w.p. q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)
-- 
--      noncomputable def algorithm3_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- rank of coordinate i in lam (descending, ties broken by index)
--        let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
--          ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
--                        else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
--        -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
--        let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
--          if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
--        let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
--          if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- number of coordinates where x differs from level set k of lam
--        let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
--          ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
--                        else (if lswRank lam i < k then (1:ℝ) else 0))
--        -- number of coordinates where x differs from the full set V
--        let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
--        let lswClamp : ℝ → ℝ := fun r => max 0 (min 1 r)
--        if found then
--          (rand_bits_of_rand2_vec n (refBias tgt) rand, isInitialised, lam, k, gacc, prevF, tgt, true, fV)
--        else if fx' ≥ 0 then
--          (rand_bits_of_rand2_vec n (refBias x') rand, isInitialised, lam, k, gacc, prevF, x', true, fV)
--        else if isInitialised then
--          if lswMis x' lam k = 0 then
--            let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
--            if k + 1 < (n:ℝ) then
--              (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx', tgt,
--               false, fV)
--            else
--              -- round end at S_{n-1}: the last greedy coordinate comes from the cached f(V)
--              let gfin : Fin n → ℝ := fun i => if lswRank lam i = k then fx' - fV else gacc' i
--              let gsq : ℝ := ∑ i : Fin n, gfin i * gfin i
--              let lswEta : ℝ := 1 / gsq
--              let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gfin i)
--              (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
--               (fun _ => (0 : ℝ)), 0, tgt, false, fV)
--          else
--            (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false, fV)
--        else
--          if vMis x' = 0 then
--            -- calibration done: cache f(V) and start the first round at S_0 = ∅
--            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
--             (fun _ => (0 : ℝ)), 0, tgt, false, fx')
--          else
--            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false, lam, 0,
--             (fun _ => (0 : ℝ)), 0, tgt, false, fV)
-- 
--      Sign check: F = −f. prevF − fx' = f(S_k) − f(S_{k−1}) and fx' − fV = f(V) − f(S_{n−1}) are greedy
--      coordinates, and lam − g/‖g‖² is a descent step on the Lovász extension.
-- 
--   P1 non-injective query — witnessing pair: (all_zeros_bitstring n, false, fun _ => 1/2, 0,
--      fun _ => 0, 0, all_zeros_bitstring n, false, 0) and the same state with isInitialised = true
--      (distinct by the Bool flag, C4; same query).
--   P2 not-random-search: every rate entry is ofReal q or ofReal (1−q), and q ≤ 1/4 ≠ 1/2. From the
--      init state with f < 0 and a non-V query, the next draw has constant rate 1−q, i.e.
--      rand_bits_of_rand2 n (ofReal (1−q)) (rand_bits_of_rand2_vec_const), which differs from the
--      1/2 draw on some seed (rand_bits_of_rand2_neq).
--   P3 completeness1 (O1): in every branch nextQuery = rand_bits_of_rand2_vec n ps rand with ps
--      independent of rand and every entry < 1. Seed x: rand_inverse_vec n ps hps x.
--   P4 non-absorbing: the seeds rand_of_bitstring n all_zeros / all_ones give next queries
--      all_zeros / all_ones.
--   P5 adaptive: fx' ≥ 0 (found-lock), the accept test, the calibration test vMis x' = 0, and fx'
--      entering gacc', gfin (via fx' − fV), fV and lam'.
--   P6 search-not-decoding: lam is the iterate of a projected normalised subgradient descent on
--      the run's own query differences, and every query is a noisy level set of it (a SAMPLE). gacc
--      holds one subgradient. fV is ONE observed fitness value, of a point the run queried, used as
--      a comparison baseline. tgt/found is a best-so-far lock. Nothing solves for an optimum.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the squared distance of lam from a minimiser indicator
--         (normalised by n), plus ε·(measurements still owed: n+1 during calibration, n−k in a
--         round) + ε·[the current query is not the set it should be]. It is 0 exactly when the query
--         is optimal.
--      which STATE COMPONENT it reads: lam, k, isInitialised, found and the query.
--      update statement: as 2, except that rounds end at S_{n−1} with the cached last coordinate,
--         and the first round is preceded by calibration.
--      drift story: at a non-optimal round end every level set has f ≥ 1 (V through the cache), so
--         ⟨g, lam − χ⟩ ≥ 1, and the step cuts the distance by 1/‖g‖² ≥ 1/(2B²), by the base-polytope
--         bound. The owed-measurement term rises by n−1 and the staleness term by at most 1, so
--         ε3 = a/(2B²(n+1)) pays for it. So ε·p ≈ 1/(8nB²(n+1)) versus 2's 1/(4n²B²(n+2)).
--      what could make it FAIL (READ THIS, SUCCESSOR):
--         (1) The B² dependence is still there. The worst state is a round end with L_f(lam) = 1 and
--             ‖g‖² ≈ 2(B−1)². Pseudo-polynomial.
--         (2) The round overhead is n measurements per lam update. The progress term costs a factor
--             n+1 in ε. Early-stopping rounds are unexploited.
--         (3) S_0 = ∅ is still re-measured every round (see alternative (i)).
--         (4) The certificate depends on the base-polytope ℓ1 lemma.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg3State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool × ℝ)

noncomputable def algorithm3_query (n : PNat) (state : Alg3State n) : Bitstring n := state.1

noncomputable def algorithm3_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg3State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- calibration: the first query is the full set V, each bit flipped w.p. q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false, 0)

noncomputable def algorithm3_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ) : Alg3State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found, fV) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
  let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
  let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- number of coordinates where x differs from level set k of lam
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  -- number of coordinates where x differs from the full set V
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let lswClamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  if found then
    (rand_bits_of_rand2_vec n (refBias tgt) rand, isInitialised, lam, k, gacc, prevF, tgt, true, fV)
  else if fx' ≥ 0 then
    (rand_bits_of_rand2_vec n (refBias x') rand, isInitialised, lam, k, gacc, prevF, x', true, fV)
  else if isInitialised then
    if lswMis x' lam k = 0 then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k + 1 < (n:ℝ) then
        (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx', tgt,
         false, fV)
      else
        -- round end at S_{n-1}: the last greedy coordinate comes from the cached f(V)
        let gfin : Fin n → ℝ := fun i => if lswRank lam i = k then fx' - fV else gacc' i
        let gsq : ℝ := ∑ i : Fin n, gfin i * gfin i
        let lswEta : ℝ := 1 / gsq
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gfin i)
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
         (fun _ => (0 : ℝ)), 0, tgt, false, fV)
    else
      (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false, fV)
  else
    if vMis x' = 0 then
      -- calibration done: cache f(V) and start the first round at S_0 = ∅
      (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
       (fun _ => (0 : ℝ)), 0, tgt, false, fx')
    else
      (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 - lswQ)) rand, false, lam, 0,
       (fun _ => (0 : ℝ)), 0, tgt, false, fV)

-- ==================== Stage 2 ====================
lemma algorithm3_step_meas (n : PNat) : Measurable (algorithm3_step n) := by
  unfold algorithm3_step
  dsimp only
  measurable_tuple
  -- 1. the state-dependent per-bit sampler; index-split its bias lambda
  try any_goals (with_reducible refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
    measurable_tuple)
  -- 2. the normalised step size (1/gsq is displayed as gsq⁻¹)
  try any_goals (with_reducible refine Measurable.inv ?_; measurable_tuple)
  -- cheap leaf helpers, introduced only after every measurable_tuple call
  all_goals
    have hgb : ∀ {x : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg3State n × ℝ → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- 3. getBit reads of stored bitstrings (tgt, x')
  try any_goals (with_reducible refine hgb ?_ _)
  -- 4. lam / gacc reads at an index
  try any_goals (with_reducible refine hpi ?_ _)
  -- 5. identity leaves left by projection composition, and their instance metavariables
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  -- 6. plain projections
  all_goals measurable_proj

-- ==================== Stage 3 ====================
lemma algorithm3_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg3State n)
    (hreach : ReachableState (algorithm3_init n) (algorithm3_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm3_query n (algorithm3_step n (rand, state, f)) = x := by
  -- CASE A: every bias entry is ofReal q or ofReal (1 - q) with 0 < q < 1 (q = 1/(n+1)²)
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found, fV⟩ := state
  refine ⟨rand_of_bitstring n x, 0, ?_⟩
  unfold algorithm3_query algorithm3_step
  dsimp only
  -- f = 0 makes the `fx' ≥ 0` branch fire whenever not found: only the found flag matters
  cases found <;>
    (simp only [↓reduceIte, Bool.false_eq_true, ge_iff_le, le_refl, if_true, if_false]
     apply rand_inverse_vec
     intro i
     try dsimp only
     (try split_ifs) <;> exact ENNReal.ofReal_lt_one.mpr (by linarith))

-- ==================== Stage 4 ====================
lemma algorithm3_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg3State n,
    ReachableState (algorithm3_init n) (algorithm3_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm3_query n (algorithm3_step n (rand1, state, f)) ≠
    algorithm3_query n (algorithm3_step n (rand2, state, f)) := by
  intro state _hreach f
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found, fV⟩ := state
  -- inversion (as in Stage 2), for an arbitrary fitness f: seed y drives the next query to y.
  -- Push `.1` through the if-chain, invert every sampler call, collapse `if c then y else y`.
  have key : ∀ y : Bitstring n,
      algorithm3_query n (algorithm3_step n
        (rand_of_bitstring n y, (q0, isInit, lam, k, gacc, prevF, tgt, found, fV), f)) = y := by
    intro y
    unfold algorithm3_query algorithm3_step
    dsimp only
    simp only [apply_ite Prod.fst, rand_inverse_vec, hA, hB, hC, implies_true, ite_self]
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  rw [key, key]
  exact (all_ones_ne_all_zeros n).symm

-- ==================== Stage 5 ====================
/-- The constantly-1 random seed: rand_const_one i = 1 for every i.  Used as the witness rand
    in the shortcut lemma `not_rs_corollary1` below. -/
def rand_const_one (_: ℕ) := (1 : Set.Icc (0:ℝ) 1)

/-- Shortcut witness: rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n (every
    threshold 1 ≤ 0.5 fails, so every bit samples to 0).  Consequently, if the algorithm under
    rand_const_one and zero fitness produces any bitstring OTHER than all_zeros, the triple
    (rand_const_one, state, f = 0) is already a valid witness for
    algorithm3_not_random_search. -/
lemma not_rs_corollary1 (n : PNat)
  ( state : Alg3State n )
  ( hreach : ReachableState (algorithm3_init n) (algorithm3_step n) state )
  ( h : algorithm3_query n (algorithm3_step n ((rand_const_one, state, 0)))
      ≠ all_zeros_bitstring n ) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg3State n, ∃ f : ℝ,
  ReachableState (algorithm3_init n) (algorithm3_step n) state ∧
  algorithm3_query n (algorithm3_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  refine ⟨rand_const_one, state, 0, hreach, ?_⟩
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  rw [hz]
  exact h
lemma algorithm3_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg3State n, ∃ f : ℝ,
  ReachableState (algorithm3_init n) (algorithm3_step n) state ∧
  algorithm3_query n (algorithm3_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  -- from the init state (calibration, query ≠ V) with f < 0 the next draw has constant rate 1-q
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hne : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ≠ 1 / 2 := by
    intro h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by linarith),
      show ((1:ENNReal) / 2).toReal = 1 / 2 by rw [ENNReal.toReal_div]; norm_num] at h2
    linarith
  have hhalf : (1 / 2 : ENNReal) ≤ 1 := by
    first
      | (rw [one_div]; exact my_half_le_one)
      | norm_num
  obtain ⟨rand, hrand⟩ := rand_bits_of_rand2_neq n
    (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) (1 / 2) hne (le_of_lt hB) hhalf
  refine ⟨rand, algorithm3_init n (rand_of_bitstring n (all_zeros_bitstring n)), -1,
    ReachableState.base _, ?_⟩
  have hv : (∑ i : Fin n, (if getBit (all_zeros_bitstring n) i then (0:ℝ) else 1)) ≠ 0 := by
    simp only [getBit_all_zeros, Bool.false_eq_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (PNat.ne_zero n)
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  have hq : algorithm3_query n (algorithm3_step n
      (rand, algorithm3_init n (rand_of_bitstring n (all_zeros_bitstring n)), -1))
      = rand_bits_of_rand2 n (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rand := by
    unfold algorithm3_query algorithm3_step algorithm3_init
    dsimp only
    rw [rand_inverse_vec n _ (fun _ => hB) (all_zeros_bitstring n)]
    simp only [Bool.false_eq_true, if_false, hneg, hv, ↓reduceIte]
    exact rand_bits_of_rand2_vec_const n _ rand
  rw [hq]
  exact hrand

-- ==================== Stage 6 ====================
lemma algorithm3_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg3State n,
    ReachableState (algorithm3_init n) (algorithm3_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm3_query n (algorithm3_step n (rand', algorithm3_step n (rand, state, f1), f))
      ≠ algorithm3_query n (algorithm3_step n (rand', algorithm3_step n (rand, state, f2), f))
    := by
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  -- witnesses
  let rand0 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_ones_bitstring n)
  let rand1 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_zeros_bitstring n)
  let rhalf : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, by norm_num, by norm_num⟩
  have hv0 : (∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1)) = 0 := by
    simp [getBit_all_ones]
  refine ⟨algorithm3_init n rand0, ReachableState.base rand0, rand1, rhalf, 0, -1, 0, ?_⟩
  -- path f1 = 0: the init query V = all_ones is optimal-looking (F ≥ 0): found-lock on all_ones
  have e1 : algorithm3_query n (algorithm3_step n (rhalf, algorithm3_step n
      (rand1, algorithm3_init n rand0, 0), 0))
      = rand_bits_of_rand2_vec n (fun i =>
            if getBit (all_ones_bitstring n) i = true
            then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    unfold algorithm3_query algorithm3_step algorithm3_init
    dsimp only
    simp only [rand0, rand_inverse_vec, hA, hB, hC, implies_true, ge_iff_le, le_refl,
      Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  -- path f2 = -1: calibration succeeds (query = V), next query is ∅ = all_zeros, then locked
  have e2 : algorithm3_query n (algorithm3_step n (rhalf, algorithm3_step n
      (rand1, algorithm3_init n rand0, -1), 0))
      = rand_bits_of_rand2_vec n (fun i =>
            if getBit (all_zeros_bitstring n) i = true
            then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    unfold algorithm3_query algorithm3_step algorithm3_init
    dsimp only
    simp only [rand0, rand1, rand_inverse_vec, hA, hB, hC, implies_true, hneg, hv0, ge_iff_le,
      le_refl, Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  rw [e1, e2]
  -- the constant-1/2 seed samples bias 1-q as 1 and bias q as 0 (bit 0 differs)
  intro h
  have hbit := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  have hr1 : ENNReal.toReal (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal (by linarith)
  have hr2 : ENNReal.toReal (ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal hq0.le
  have hle1 : (1/2 : ℝ) ≤ 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by linarith
  have hle2 : ¬ ((1/2 : ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) := by linarith
  simp only [rand_bits_of_rand2_vec, getBit_ofFn, getBit_all_ones, getBit_all_zeros, rhalf,
    if_true, if_false, Bool.false_eq_true, ↓reduceIte, hr1, hr2, hle1, hle2] at hbit

-- ==================== Stage 7 ====================
lemma algorithm3_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg3State n,
  algorithm3_query n s1 = algorithm3_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, false, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false, 0),
          (all_zeros_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false, 0), rfl, ?_⟩
  exact ne_of_apply_ne (fun s : Alg3State n => s.2.1) (by simp)

-- ==================== Stage 8 ====================
def Alg3State_ms    (n : PNat) : MeasurableSpace (Alg3State n) := by infer_instance

def Alg3State_ts    (n : PNat) : TopologicalSpace (Alg3State n) := by infer_instance

def Alg3State_pms   (n : PNat) : PseudoMetrizableSpace (Alg3State n) := by infer_instance

def Alg3State_borel (n : PNat) : BorelSpace (Alg3State n) := by infer_instance

def Alg3State_sct   (n : PNat) : SecondCountableTopology (Alg3State n) := by infer_instance

-- ==================== Stage 9 ====================
lemma algorithm3_init_meas (n : PNat) : Measurable (algorithm3_init n) := by
  unfold algorithm3_init
  dsimp only
  measurable_tuple
  all_goals first
    | exact measurable_rand_bits_of_rand2_vec n _
    | exact measurable_const
    | measurable_proj

-- ==================== Stage 10 ====================
lemma algorithm3_query_meas (n : PNat) : Measurable (algorithm3_query n) := by
  unfold algorithm3_query
  exact measurable_fst

-- ==================== Stage 11 ====================
noncomputable abbrev algorithm3 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg3State n
  instMState   := Alg3State_ms n
  instTState   := Alg3State_ts n
  instPMState  := Alg3State_pms n
  instBState   := Alg3State_borel n
  instSCTState := Alg3State_sct n
  query        := algorithm3_query n
  ms_query     := algorithm3_query_meas n
  init         := algorithm3_init n
  ms_init      := algorithm3_init_meas n
  step         := algorithm3_step n
  ms_step      := algorithm3_step_meas n
theorem algorithm3_type (n : PNat) :
    ((algorithm3 n : BlackBoxAlgorithm (Bitstring n)) = algorithm3 n) ∧
    ((algorithm3 n).State = Alg3State n) ∧
    ((algorithm3 n).query = algorithm3_query n) ∧
    ((algorithm3 n).step  = algorithm3_step n) := ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- POTENTIAL PROPOSALS for algorithm3 (LSW-C)
-- 
-- Notation: F := (problemClass n).F z, B := rangeBound n, q := 1/((n+1)(n+1)),
-- y* := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => F x = 0), χ_i := [y*_i].
-- State s = (x', isInit, lam, k, gacc, prevF, tgt, found, fV). rank and lswMis are the step's own
-- helpers, and vMis x = ∑ i, [¬ getBit x i] (the mismatch against V).
-- 
-- CANDIDATE 1 — distance + owed measurements + stale query
--   g z s = if F(s.1) ≥ 0 then 0
--           else if found then ε
--           else ε + a·min n (max 0 D) + ε·(R + M),
--     D = ∑ i (lam i − χ_i)²,
--     R = if isInit then max 0 (min n (n − k)) else n + 1    (measurements still owed)
--     M = if isInit then [lswMis x' lam k ≠ 0] else [vMis x' ≠ 0]   (the query is not the set it should be)
--     a = 1/(3n),  ε = ε3 = 1/(6·n·B²·(n+1)).
--   reads: s.1, isInit, lam [LEARNED], k [LEARNED], found [LEARNED].
--   R1 OPT-IFF: the only 0-branch is F(s.1) ≥ 0. Every other branch is ≥ ε > 0, since all added terms
--      are ≥ 0. F ≤ 0 everywhere and a zero exists, so g ≤ 0 iff the query is optimal. This holds for
--      every state of the type and every n.
--   R2 BOUNDS: g ≥ 0 termwise. g ≤ ε + 1/3 + ε(n+1+1) = 1/3 + ε(n+3) ≤ 1/3 + (n+3)/(6n(n+1)) ≤ 1/3 + 1/3.
--      The clamps (min n, max 0 / min n) make this hold for arbitrary lam, k.
--   R3 MEASURABILITY: projections, Finset sums, atomic guards (ℝ ≥, =, <, Bool), min/max. The leaves
--      are F z s.1, getBit reads of s.1, lam reads, and projections.
--   R4 DRIFT (reachable s, g > 0, so F(query) < 0):
--      • found: draws reproducing tgt (optimal) give g = 0; others leave g = ε.
--      • calibration, M = 1: retry with R unchanged; a draw equal to V gives M⁺ = 0 (−ε).
--      • calibration, M = 0 (the query is V, fV := F(V)): R n+1 → n, and M⁺ ≤ 1. A draw equal to
--        S_0 = ∅ gives −ε, and no draw increases g.
--      • walk, M = 1: retry; a draw equal to S_k gives −ε.
--      • walk accept, k+1 < n: R falls by 1, M⁺ ≤ 1. A draw equal to S_{k+1} gives −ε.
--      • walk end, k = n−1: lam ← clamp(lam − g/‖g‖²). All of S_0..S_{n−1} were accepted with F < 0,
--        and F(V) = fV < 0, so every level-set value is in [1,B]. Lovász gives ⟨g, lam − χ⟩ ≥ 1. The
--        base polytope gives g(P) ≤ f(P) − f(∅) for the positive support P, and g(V) = f(V) − f(∅),
--        so ‖g‖₁ ≤ 2(B−1) and ‖g‖² ≤ (B−1)·‖g‖₁ ≤ 2B². The distance falls by ≥ 1/‖g‖² ≥ 1/(2B²).
--        R rises 1 → n and M by ≤ 1: net ≤ −a/(2B²) + ε·n = −ε(n+1) + ε·n = −ε, for EVERY draw.
--      So Worsen = BigWorsen = ∅, Good = draws reproducing the noise-free reference (mass
--      (1−q)ⁿ ≥ 3/4), and Jump = {next query = y*} with mass ≥ qⁿ.
--   R5 FINE-GRAINED: the state (flipBit 0…0 at 0, true, fun _ => 1/2, 0, fun _ => 0, 0, 0…0, true, 0)
--      for problemWitness n (F = −1) is in the found branch, with g = ε ∈ (0,1).
-- 
-- CRITIQUE → CANDIDATE 2 (no M term): the accept and calibration decisions read the CURRENT query. At
--   a state whose query is a rejected noisy draw, every draw retries, so a potential without M has no
--   improving draw (Good mass ≈ qⁿ). Fails R4.
-- 
-- CRITIQUE → CANDIDATE 3 (Lovász value instead of distance): a subgradient step is not a descent step
--   for L_f, so there is no pointwise drop at the walk end. Fails R4.
-- 
-- RANKED SHORTLIST: 1. CANDIDATE 1 (passes R1–R5; Worsen = BigWorsen = ∅; ε3 = 1/(6nB²(n+1)),
--   pGood3 = 3/4, pj3 = qⁿ).
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================
-- Expose instances so `Potential (problemClass n) (algorithm3 n)` and
-- `Measurable (potential3_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithm3_instMState (n : PNat) :
    MeasurableSpace (algorithm3 n).State := (algorithm3 n).instMState
private noncomputable instance algorithm3_instTState (n : PNat) :
    TopologicalSpace (algorithm3 n).State := (algorithm3 n).instTState
private noncomputable instance algorithm3_instBState (n : PNat) :
    BorelSpace (algorithm3 n).State := (algorithm3 n).instBState
private noncomputable instance algorithm3_instSCTState (n : PNat) :
    SecondCountableTopology (algorithm3 n).State := (algorithm3 n).instSCTState
noncomputable def potential3_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm3 n).State) : ℝ :=
  let ystar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => (problemClass n).F z x = 0)
  let B : ℝ := (rangeBound n : ℝ)
  let eps : ℝ := 1 / (6 * (n:ℝ) * (B * B) * ((n:ℝ) + 1))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let dist : ℝ := ∑ i : Fin n,
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0)) *
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0))
  let R : ℝ := if state.2.1 then max 0 (min (n:ℝ) ((n:ℝ) - state.2.2.2.1)) else (n:ℝ) + 1
  let M : ℝ := if state.2.1 then (if lswMis state.1 state.2.2.1 state.2.2.2.1 = 0 then 0 else 1)
    else (if vMis state.1 = 0 then 0 else 1)
  if (problemClass n).F z state.1 ≥ 0 then 0
  else if state.2.2.2.2.2.2.2.1 then eps
  else eps + a * min (n:ℝ) (max 0 dist) + eps * (R + M)
lemma potential3_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    potential3_fun n z s ≥ 0 := by
  intro z s
  unfold potential3_fun
  dsimp only
  split_ifs <;> positivity

lemma potential3_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    potential3_fun n z s ≤ 1 := by
  intro z s
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBB : (1:ℝ) ≤ (rangeBound n : ℝ) * (rangeBound n : ℝ) := one_le_mul_of_one_le_of_one_le hB hB
  have hDpos : (0:ℝ) < 6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) := by
    have : (0:ℝ) < (rangeBound n : ℝ) * (rangeBound n : ℝ) := by linarith
    positivity
  have hED : 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) *
      (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) = 1 :=
    one_div_mul_cancel (ne_of_gt hDpos)
  have hE0 : (0:ℝ) ≤ 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) := by
    positivity
  have hDbig : 3 * ((n:ℝ) + 3) ≤
      6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hBB (by positivity : (0:ℝ) ≤ 6 * (n:ℝ) * ((n:ℝ) + 1))
    nlinarith
  have hE3 : 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) *
      ((n:ℝ) + 3) ≤ 1 / 3 := by
    have h := mul_nonneg hE0 (sub_nonneg.mpr hDbig)
    nlinarith
  have ha0 : (0:ℝ) ≤ 1 / (3 * (n:ℝ)) := by positivity
  have han : 1 / (3 * (n:ℝ)) * (n:ℝ) ≤ 1 / 3 := by
    apply le_of_eq
    field_simp <;> ring
  have key : ∀ (E a d R m : ℝ), 0 ≤ E → E * ((n:ℝ) + 3) ≤ 1 / 3 → 0 ≤ a →
      a * (n:ℝ) ≤ 1 / 3 → R ≤ (n:ℝ) + 1 → m ≤ 1 →
      E + a * min (n:ℝ) (max 0 d) + E * (R + m) ≤ 1 := by
    intro E a d R m hE hE3' ha ha' hR hm
    have h1 : a * min (n:ℝ) (max 0 d) ≤ a * (n:ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h3 : E * (R + m) ≤ E * ((n:ℝ) + 2) := mul_le_mul_of_nonneg_left (by linarith) hE
    nlinarith
  have hE1 : 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) ≤ 1 := by
    nlinarith
  have hRb : ∀ t : ℝ, max 0 (min (n:ℝ) ((n:ℝ) - t)) ≤ (n:ℝ) + 1 :=
    fun t => max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))
  unfold potential3_fun
  dsimp only
  split_ifs
  all_goals first
    | exact hE1
    | exact key _ _ _ _ _ hE0 hE3 ha0 han (hRb _) (by norm_num)
    | exact key _ _ _ _ _ hE0 hE3 ha0 han (by linarith) (by norm_num)
    | norm_num

-- ==================== Stage 14 ====================
lemma potential3_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm3 n).State,
    (potential3_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm3 n).query s)) := by
  intro z s
  show potential3_fun n z s ≤ 0 ↔
    ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  -- optimality of the query ⇔ its objective value is ≥ 0 (the objective is ≤ 0 everywhere)
  have hopt : (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) ↔
      (problemClass n).F z s.1 ≥ 0 := by
    constructor
    · intro h
      rw [submod_optimality] at h
      have hdef : (problemClass n).F z s.1 = -(z.val s.1) := rfl
      rw [hdef, h]
      norm_num
    · intro h y
      exact le_trans (submod_F_ub n z y) h
  rw [hopt]
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hEps : (0:ℝ) < 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn) (mul_pos hBpos hBpos)) (by linarith)
  unfold potential3_fun
  dsimp only
  constructor
  · intro hg
    by_contra hneg
    rw [if_neg hneg] at hg
    split_ifs at hg
    all_goals first
      | exact absurd hg (not_le.mpr hEps)
      | exact absurd hg (not_le.mpr (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg hEps (by positivity)) (by positivity)))
  · intro h
    rw [if_pos h]

-- ==================== Stage 15 ====================
lemma potential3_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm3 n).State,
    0 < potential3_fun n z s ∧ potential3_fun n z s < 1 := by
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, (fun _ => (1/2 : ℝ)), 0,
      (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, true, 0), ?_⟩
  have hF := submod_witness_intermediate n
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  have hnB : (1:ℝ) ≤ ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hn1)
      (one_le_mul_of_one_le_of_one_le hB hB)
  have hDpos : (0:ℝ) < 6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hn0) (mul_pos hBpos hBpos)) (by linarith)
  have hBB : (1:ℝ) ≤ (rangeBound n : ℝ) * (rangeBound n : ℝ) := one_le_mul_of_one_le_of_one_le hB hB
  have hD1 : (1:ℝ) < 6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left hBB (by positivity : (0:ℝ) ≤ 6 * (n:ℝ) * ((n:ℝ) + 1))
    nlinarith
  -- the query is flipBit 0…0 at bit 0 (F = -1, not optimal); `found` gives g = ε
  have hF' : -((problemWitness n).val (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) = -1 := hF
  unfold potential3_fun
  dsimp only
  first
    | rw [if_neg (by rw [hF']; norm_num), if_pos rfl]
    | rw [if_neg (by rw [hF]; norm_num), if_pos rfl]
  exact ⟨div_pos one_pos hDpos, (div_lt_one hDpos).mpr hD1⟩

-- ==================== Stage 16 ====================
lemma potential3_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential3_fun n z) := by
  intro z
  unfold potential3_fun
  dsimp only
  measurable_tuple
  -- cheap leaf helpers, introduced only after measurable_tuple
  all_goals
    have hzv : Measurable (fun x : Bitstring n => z.val x) := by
      have h := ((problemClass n).measurable z).neg
      have e : (fun x : Bitstring n => z.val x) = fun x => -((problemClass n).F z x) := by
        funext x
        show z.val x = -(-(z.val x))
        ring
      rw [e]
      exact h
    have hF1 : Measurable (fun s : (algorithm3 n).State => (problemClass n).F z s.1) :=
      ((problemClass n).measurable z).comp measurable_fst
    have hF2 : Measurable (fun s : (algorithm3 n).State => z.val s.1) :=
      hzv.comp measurable_fst
    have hgb : ∀ {x : (algorithm3 n).State → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (algorithm3 n).State → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- objective reads of the query
  try any_goals (with_reducible exact hF1)
  try any_goals (with_reducible exact hF2)
  -- getBit reads of the query, lam reads at an index
  try any_goals (with_reducible refine hgb ?_ _)
  try any_goals (with_reducible refine hpi ?_ _)
  -- identity / instance / constant leftovers
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  try any_goals (with_reducible exact measurable_const)
  -- plain projections
  all_goals measurable_proj

-- ==================== Stage 17 ====================
noncomputable def potential3 (n : PNat) : Potential (problemClass n) (algorithm3 n) where
  g          := potential3_fun n
  measurable := potential3_measurable n
  nonneg     := potential3_nonneg n
  ub         := potential3_ub n
  opt        := potential3_fun_opt n
theorem potential3_type (n : PNat) (n_gt_two : 2 < n) :
    (potential3 n : Potential (problemClass n) (algorithm3 n)) = potential3 n := rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- ```lean4
-- DRIFT DESIGN for algorithm3 (LSW-C) with potential3_fun
-- 
-- Notation: q := 1/((n+1)(n+1)), B := rangeBound n, F := (problemClass n).F z, y* the potential's
-- fixed zero, fq s := F (algorithm3_query n s), u½ := (fun _ => ⟨1/2, _, _⟩) (the constant-1/2 seed).
-- 
-- 1. RECALL
--    g = 0 if F(s.1) ≥ 0; ε3 if found; otherwise ε3 + a·min n (max 0 D) + ε3·(R + M), with
--    R = (isInit ? max 0 (min n (n−k)) : n+1), M = (isInit ? [lswMis x' lam k ≠ 0] : [vMis x' ≠ 0]),
--    a = 1/(3n), ε3 = 1/(6·n·B²·(n+1)).
--    [LEARNED]: lam, k, found, isInit (calibration), fV.
--    Sampler: the per-bit rand_bits_of_rand2_vec n P u. Every entry of P is ofReal q or ofReal (1−q),
--    and P depends on (s, fq s) only.
-- 
-- 2. GOOD SET AND ε3
--    u enters only the first component, and u½ samples each bit to its reference value
--    (rate 1−q ≥ 1/2 ↦ true, rate q < 1/2 ↦ false).
--      Good3 n z s = { u | algorithm3_query n (algorithm3_step n (u, s, fq s))
--                           = algorithm3_query n (algorithm3_step n (u½, s, fq s)) }
--      ε3 n = 1 / (6 * n * (B*B) * (n+1))
--    A Good draw yields exactly the u½ successor s⁺. Cases at a reachable s with g s > 0 (fq s < 0):
--    (a) found: ref = tgt, optimal by the invariant, so g s⁺ = 0 = g s − ε3.
--    (b) calibration, M = 1: ref = V, so M⁺ = 0 and R is unchanged: −ε3.
--    (c) calibration, M = 0 (query = V; fV := F(V)): s⁺ is a walk state with k = 0, R = n,
--        and ref = ∅ = S_0, so M⁺ = 0. R: n+1 → n: −ε3.
--    (d) walk, M = 1 (retry): ref = S_k, so M⁺ = 0: −ε3.
--    (e) walk accept, k+1 < n: R: n−k → n−k−1, M⁺ = 0: −ε3.
--    (f) walk end, k = n−1 (THE WORST CASE): lam⁺ = clamp(lam − g/‖g‖²) (max/min form), k⁺ = 0,
--        and R: 1 → n. Invariants: lam ∈ [0,1]ⁿ; S_0..S_{n−1} were accepted with F < 0, and
--        fV = F(V) < 0, so every f(S_j) ∈ [1,B]; gfin is the greedy vector. Lovász gives
--        ⟨g, lam − χ⟩ ≥ 1. The base polytope (applied to the positive support P) gives
--        g(P) ≤ f(P) − f(∅), and g(V) = f(V) − f(∅), so ‖g‖₁ ≤ 2(B−1) and ‖g‖² ≤ (B−1)‖g‖₁ ≤ 2B².
--        So D⁺ ≤ D − 1/(2B²), and net ≤ −a/(2B²) + ε3(n−1) + ε3·M⁺ ≤ −ε3(n+1) + ε3·n = −ε3,
--        for EVERY u.
-- 
-- 3. pGood3 n = 3/4. P[Good] = (1−q)ⁿ (every factor is 1−q) ≥ 1 − n/(n+1)² ≥ 3/4.
-- 
-- 4. NEGATIVE SETS: g never increases at reachable non-optimal states (M⁺ ≤ 1 in every branch;
--    calibration → walk trades R: n+1 → n against M⁺ ≤ 1; the walk end drops by ≥ ε3).
--    Worsen3 = BigWorsen3 = ∅.
-- 
-- 5. JUMP: Jump3 n z s = { u | algorithm3_query n (algorithm3_step n (u, s, fq s)) = y* },
--    pj3 n = (1/((n+1)(n+1)))^n. Every factor of the probability is ≥ q.
-- 
-- 6. CERTIFICATE: ε3·pGood3 = 1/(8·n·B²·(n+1)), and ε2·pGood2 = 1/(4·n²·B²·(n+2)).
--    Ratio = n(n+2)/(2(n+1)). With δ = 1/2 and n0 = 2 (n ≥ 3):
--    (3/2)·ε2·pGood2 < ε3·pGood3 ⇔ 3·8n(n+1) < 2·4·n²(n+2) ⇔ 3(n+1) < n(n+2) ⇔ n² − n − 3 > 0,
--    which holds for n ≥ 3.
-- 
-- 7. LEAN: 10e as generation 2 (idiom (iii) for Good, (i) for the empty sets, a preimage of {y*} for
--    Jump). 10f needs the ReachableWith invariant (lam ∈ [0,1]ⁿ, the chain facts, fV = F(V) when
--    calibrated, found ⇒ F tgt = 0), the Lovász lemma, and the NEW ℓ1 lemma
--    ∑ g² ≤ 2B². The ℓ1 lemma follows from the generation-2 base-polytope argument applied to
--    A := the positive support of g, plus telescoping. 10h/10i: prob_rand_bits_vec_of_unif3_toReal.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε3  (n : PNat) : ℝ :=
  1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))

noncomputable def pGood3  (n : PNat) : ℝ := 3 / 4

noncomputable def pj3 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps3_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε3 n  := by
  unfold ε3
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  apply div_pos one_pos
  exact mul_pos (mul_pos (mul_pos (by norm_num) hn) (mul_pos hB hB)) (by linarith)

lemma pGood3_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood3 n  := by
  unfold pGood3
  norm_num

lemma pj3_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj3 n := by
  unfold pj3
  positivity

lemma pj3_lt_one (n : PNat) (n_gt_two : 2 < n) : pj3 n < 1 := by
  unfold pj3
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hq0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hn0 : (n:ℕ) ≠ 0 := PNat.ne_zero n
  first
    | exact pow_lt_one₀ hq0 hq1 hn0
    | exact pow_lt_one hq0 hq1 hn0

lemma drift3_beats_drift2 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε2 n * pGood2 n) < ε3 n * pGood3 n := by
  refine ⟨1/2, by norm_num, 2, ?_⟩
  intro n hn
  unfold ε2 pGood2 ε3 pGood3
  have hn3N : (3:ℕ) ≤ (n:ℕ) := by
    have : (2:ℕ) < (n:ℕ) := hn
    omega
  have hn3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3N
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hn' : (n:ℝ) ≠ 0 := ne_of_gt hn0
  have hB' : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hB
  have hn2 : (n:ℝ) + 2 ≠ 0 := by linarith
  have hn1 : (n:ℝ) + 1 ≠ 0 := by linarith
  have eL : (1 + 1/2) * (1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))
        * ((n:ℝ) + 2)) * (3 / 4))
      = 1 / (8 * (n:ℝ) * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) / 3) := by
    field_simp
    ring
  have eR : 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) * (3 / 4)
      = 1 / (8 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) := by
    field_simp
    ring
  rw [eL, eR]
  have hBB : (0:ℝ) < (rangeBound n : ℝ) * (rangeBound n : ℝ) := mul_pos hB hB
  have hY : (0:ℝ) < 8 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1) := by
    positivity
  apply one_div_lt_one_div_of_lt hY
  have hq : (0:ℝ) < (n:ℝ) * (n:ℝ) - (n:ℝ) - 3 := by nlinarith
  have hk := mul_pos (mul_pos hn0 hBB) hq
  nlinarith

-- ==================== Stage 21 ====================
noncomputable def Good3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm3_query n (algorithm3_step n (u, s, (problemClass n).F z (algorithm3_query n s)))
        = algorithm3_query n (algorithm3_step n
            ((fun _ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), s,
              (problemClass n).F z (algorithm3_query n s))) }

noncomputable def Worsen3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump3 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm3 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm3_query n (algorithm3_step n (u, s, (problemClass n).F z (algorithm3_query n s)))
        = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x => (problemClass n).F z x = 0) }

-- ==================== Stage 22 ====================
lemma ms_Good3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good3 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm3_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm3_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm3_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm3_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm3_query n q.1))) measurable_fst hFq)
  have hin2 : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
        (problemClass n).F z (algorithm3_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
          (problemClass n).F z (algorithm3_query n q.1)))
      measurable_const
      (Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm3_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm3_query_meas n).comp ((algorithm3_step_meas n).comp hin1)
  have h2 := (algorithm3_query_meas n).comp ((algorithm3_step_meas n).comp hin2)
  simp only [Good3, Set.mem_setOf_eq]
  exact measurableSet_eq_fun_of_countable h1 h2

lemma ms_Worsen3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen3 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen3]

lemma ms_BigWorsen3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen3 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen3]

lemma ms_Jump3 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump3 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm3_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm3_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm3_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm3_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm3 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm3_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm3_query_meas n).comp ((algorithm3_step_meas n).comp hin1)
  simp only [Jump3, Set.mem_setOf_eq]
  exact h1 (measurableSet_singleton _)

-- ==================== Stage 23 ====================
lemma Good3_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u ∈ Good3 n z s,
        (potential3 n).g z
            ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
          ≤ (potential3 n).g z s - ε3 n := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm3_step / potential3_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool) (fV : ℝ),
      potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * ((if b then max 0 (min (n:ℝ) ((n:ℝ) - k)) else (n:ℝ) + 1)
                 + (if b then (if mis q lam k = 0 then 0 else 1) else (if vMis q = 0 then 0 else 1))) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε3 : ε3 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn) (mul_pos hBpos hBpos)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / (3 * (n:ℝ)); positivity
  have hεa : a * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 1) := by
    show 1 / (3 * (n:ℝ)) * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) * ((n:ℝ) + 1)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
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
  -- rank facts (as in generation 1)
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
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg3State n) (f : ℝ),
      (algorithm3_step n (u, S, f)).2 = (algorithm3_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd, fV⟩ f
    cases fd
    · rw [hs_nf, hs_nf]
      split_ifs <;> rfl
    · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show (max 0 (min 1 x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases le_or_lt x 1 with h1 | h1 <;> rcases le_or_lt 0 x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2.le]
      rcases hy with rfl | rfl <;> nlinarith
    · rw [min_eq_left h1.le, max_eq_right zero_le_one]
      rcases hy with rfl | rfl <;> nlinarith
    · exfalso; linarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconstV : samp (fun _ => ENNReal.ofReal (1 - q0)) uh = all_ones_bitstring n := by
    apply bext
    intro i
    rw [hbits, getBit_all_ones]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal (1 - q0)).toReal) = true
    rw [htq1]
    simp only [decide_eq_true_eq]
    linarith
  have hvmis0 : vMis (all_ones_bitstring n) = 0 := by
    show ∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1) = 0
    simp [getBit_all_ones]
  have hvmiseq : ∀ x : Bitstring n, vMis x = 0 → x = all_ones_bitstring n := by
    intro x h
    have h2 : ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [getBit_all_ones]
    cases hb : getBit x i
    · simp [hb] at hi
    · rfl
  have hlevn : ∀ lam : Fin n → ℝ, level lam ((n:ℕ):ℝ) = all_ones_bitstring n := by
    intro lam
    apply bext
    intro i
    rw [hlevbit, getBit_all_ones]
    simp [hR1 lam i]
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP with the base-polytope ℓ1 bound: ‖g‖² ≤ 2B², drop ≥ 1/(2B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx fV : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ Φ lam - 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx fV hlam hlow hgac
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
    have hL2gen : ∀ Y : Bitstring n,
        (∑ i : Fin n, G i * (if getBit Y i then (1:ℝ) else 0))
          ≤ z.val Y - z.val (level lam ((0:ℕ):ℝ)) := by
      intro Y
      let yb : Fin n → ℝ := fun i => if getBit Y i then (1:ℝ) else 0
      show (∑ i : Fin n, G i * yb i) ≤ _
      have hsum : (∑ i : Fin n, G i * yb i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * yb i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then yb j else 0)
        rw [hsel lam yb i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0)
            ≤ z.val (andBitstring Y (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring Y (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam yb i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit Y i0 = true
        · have hyb : yb i0 = 1 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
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
        · have hyb : yb i0 = 0 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
      have htot := htel _ (fun k => z.val (andBitstring Y (level lam (k:ℝ)))) hy
      have hend_n : andBitstring Y (level lam ((n:ℕ):ℝ)) = Y := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring Y (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0] at htot
      linarith
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have h := hL2gen ystar
      have e : (∑ i : Fin n, G i * ybit i)
          = ∑ i : Fin n, G i * (if getBit ystar i then (1:ℝ) else 0) := rfl
      rw [e]
      rw [hY0] at h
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

    have hgG : ∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i = G i := fun i => by rw [hgac i, hGdef i]
    -- ℓ1 / base-polytope bound on ‖G‖²
    have hGb : ∀ i, -(rangeBound n : ℝ) ≤ G i ∧ G i ≤ (rangeBound n : ℝ) := by
      intro i
      rw [hGdef i]
      have h1 := hlow (rk lam i) (le_of_lt (hR1 lam i))
      have h2 := hlow (rk lam i + 1) (hR1 lam i)
      have h3 := submod_F_lb n z (level lam (rk lam i : ℝ))
      have h4 := submod_F_lb n z (level lam ((rk lam i + 1 : ℕ) : ℝ))
      constructor <;> linarith
    let Apos : Bitstring n := bitstring_ofFn (fun i => decide (0 < G i))
    have hApos : ∀ i, getBit Apos i = decide (0 < G i) := fun i => by
      show getBit (bitstring_ofFn (fun i => decide (0 < G i))) i = _
      rw [getBit_ofFn]
    have hA := hL2gen Apos
    have hsumG : (∑ i : Fin n, G i)
        = z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)) := by
      have e1 : (∑ i : Fin n, G i) = ∑ i : Fin n,
          (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))) (rk lam i) :=
        Finset.sum_congr rfl (fun i _ => hGdef i)
      rw [e1, hreidx lam (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))),
        Finset.sum_range_sub' (fun k : ℕ => F (level lam (k:ℝ)))]
      rw [hFval, hFval]
      ring
    have hpt : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) *
        (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) := by
      intro i
      rw [hApos i]
      have hb := hGb i
      by_cases hg : 0 < G i
      · rw [if_pos (by simp [hg])]
        nlinarith [hb.2, hg]
      · rw [if_neg (by simp [hg])]
        push_neg at hg
        nlinarith [hb.1, hg]
    have hzA : z.val Apos ≤ (rangeBound n : ℝ) := by
      have : -(rangeBound n : ℝ) ≤ F Apos := submod_F_lb n z Apos
      rw [hFval] at this
      linarith
    have hz0 : 1 ≤ z.val (level lam ((0:ℕ):ℝ)) := by
      have := hlow 0 (Nat.zero_le _)
      rw [hFval] at this
      linarith
    have hzn : 1 ≤ z.val (level lam ((n:ℕ):ℝ)) := by
      have := hlow (n:ℕ) le_rfl
      rw [hFval] at this
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      have h1 : ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      have h2 : ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i)
          = (rangeBound n : ℝ) * (2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
              - ∑ i : Fin n, G i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, hsumG] at h1
      have h3 : 2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
          - (z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)))
          ≤ 2 * (rangeBound n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hBpos.le
      nlinarith
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
          * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm3 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2.1 = false →
          ∃ m : ℕ, m + 1 ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ)))
            ∧ s.2.2.2.2.2.2.2.2 = F (all_ones_bitstring n)
            ∧ F (all_ones_bitstring n) ≤ -1)
      ∧ (s.2.2.2.2.2.2.2.1 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s0
      obtain ⟨ih0, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm3 n).step (rand, (q, b, lam, k, g, pf, t, fd, fV),
          F ((algorithm3 n).query (q, b, lam, k, g, pf, t, fd, fV)))
          = algorithm3_step n (rand, (q, b, lam, k, g, pf, t, fd, fV), F q) := rfl
      rw [e]
      cases fd
      · rw [hs_nf]
        by_cases hf : F q ≥ 0
        · rw [if_pos hf]
          refine ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ?_⟩
          show F q = 0
          exact le_antisymm (submod_F_ub n z q) hf
        · rw [if_neg hf]
          have hFq1 : F q ≤ -1 := hFnonopt q hf
          cases b
          · -- calibration
            simp only [Bool.false_eq_true, if_false]
            by_cases hv : vMis q = 0
            · rw [if_pos hv]
              have hqV : q = all_ones_bitstring n := hvmiseq q hv
              refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
              refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), ?_, ?_⟩
              · show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
              · show F q = F (all_ones_bitstring n)
                rw [hqV]
              · rw [← hqV]
                exact hFq1
            · rw [if_neg hv]
              exact ⟨fun i => ih0' i, fun h => (by cases h), fun h => (by cases h)⟩
          · -- walk
            rw [if_pos rfl]
            obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := ih2 rfl rfl
            have hk' : k = (m:ℝ) := hk
            have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
            have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
            have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
                g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
            have hfV' : fV = F (all_ones_bitstring n) := hfV
            clear hk hlow hpf hg hfV
            subst hk'
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m + 1 < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, hfV', hV1⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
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
                refine ⟨fun i => hclamp01 _, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                  fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), hfV', hV1⟩
                show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg', hfV', hV1⟩,
                fun h => (by cases h)⟩
      · rw [hs_found]
        exact ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT
  ------------------------------------------------------------------
  intro s hreach hpos u hu
  obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s
  obtain ⟨hI0, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  show potential3_fun n z (algorithm3_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q))
      ≤ potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV) - ε3 n
  -- a Good draw produces exactly the reference successor (the constant-1/2 seed's)
  have hu' : (algorithm3_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q)).1
      = (algorithm3_step n (uh, (q, b, lam, k, g, pf, t, fd, fV), F q)).1 := hu
  have hsucc : algorithm3_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q)
      = algorithm3_step n (uh, (q, b, lam, k, g, pf, t, fd, fV), F q) :=
    Prod.ext hu' (hsplit u uh _ _)
  rw [hsucc, hε3]
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hR0 : max 0 (min (n:ℝ) ((n:ℝ) - 0)) = (n:ℝ) := by
    rw [sub_zero, min_self, max_eq_right hn.le]
  cases fd
  · rw [hs_nf, if_neg hFq]
    cases b
    · -- calibration
      simp only [Bool.false_eq_true, if_false]
      by_cases hv : vMis q = 0
      · rw [if_pos hv, hconst lam, hpot, hpot, if_neg hFq, hmis0, if_pos hv]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        rw [hR0]
        split_ifs <;> nlinarith only [hX lam, hεpos, hn]
      · rw [if_neg hv, hconstV, hpot, hpot, if_neg hFq, hvmis0, if_neg hv]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        split_ifs <;> nlinarith only [hX lam, hεpos, hn]
    · -- walk
      rw [if_pos rfl]
      obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      have hfV' : fV = F (all_ones_bitstring n) := hfV
      clear hk hlow hpf hg hfV
      subst hk'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      have hmR : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hm
      have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      have hRm : max 0 (min (n:ℝ) ((n:ℝ) - (m:ℝ))) = (n:ℝ) - (m:ℝ) := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      by_cases hmis : mis q lam (m:ℝ) = 0
      · rw [if_pos hmis]
        have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
        by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hbiasref lam ((m:ℝ) + 1), hpot, hpot, if_neg hFq, hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hRm1 : max 0 (min (n:ℝ) ((n:ℝ) - ((m:ℝ) + 1))) = (n:ℝ) - ((m:ℝ) + 1) := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hRm, hRm1]
          split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
            mul_nonneg hεpos.le (sub_nonneg.mpr hmR)]
        · -- walk complete at S_{n-1}: the Lovász step with the cached f(V)
          have hmn : m = (n:ℕ) - 1 := by
            have h2 : ¬ m + 1 < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hconst (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV), hpot, hpot, if_neg hFq,
            hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hn1N : ((((n:ℕ) - 1 : ℕ)):ℝ) = (n:ℝ) - 1 := by
            rw [Nat.cast_sub hnN]
            push_cast
            ring
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgfin : ∀ i, gfn lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i = ((((n:ℕ) - 1 : ℕ)):ℝ) then F q - fV
              else (if rank lam i + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) then pf - F q else g i)) = _
            rw [hrank_nat lam i]
            by_cases hr0 : rk lam i = (n:ℕ) - 1
            · rw [if_pos (show (rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr0)]
              have e2 : rk lam i + 1 = (n:ℕ) := by omega
              rw [hfV', e2, hlevn lam, hqt, hr0]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr0)]
              by_cases hr : rk lam i + 1 = (n:ℕ) - 1
              · rw [if_pos (show (rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr)]
                rw [hpf' (by omega)]
                have e1 : (n:ℕ) - 1 - 1 = rk lam i := by omega
                rw [e1, hqt, hr]
              · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr)]
                exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j ((n:ℕ) - 1) with h | h
            · exact hlow' j h
            · rcases Nat.eq_or_lt_of_le hj with h2 | h2
              · rw [h2, hlevn lam]
                exact hV1
              · have hjn : j = (n:ℕ) - 1 := by omega
                rw [hjn, ← hqt]
                exact hFq1
          have hL := hlov lam g pf (F q) fV hI0' hlowall hgfin
          have hRn1 : max 0 (min (n:ℝ) ((n:ℝ) - ((((n:ℕ) - 1 : ℕ)):ℝ))) = 1 := by
            rw [hn1N, show (n:ℝ) - ((n:ℝ) - 1) = 1 by ring]
            rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
          rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
          have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)))
              ≤ Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV) := by
            rw [max_eq_right (hΦpos _)]
            exact min_le_right _ _
          have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
          have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
          split_ifs <;> nlinarith only [hΦpos lam, hεpos, hapos, hεa, hA1, hA2,
            hX (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)]
      · -- noisy retry
        rw [if_neg hmis, hbiasref lam (m:ℝ), hpot, hpot, if_neg hFq, hmis0, if_neg hmis]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        rw [hRm]
        split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
          mul_nonneg hεpos.le (sub_nonneg.mpr (by linarith : (m:ℝ) ≤ (n:ℝ)))]
  · -- found phase
    have hFt : F t = 0 := hI3' rfl
    have hFt' : F t ≥ 0 := le_of_eq hFt.symm
    rw [hs_found, hrefB t, hpot, hpot, if_pos hFt', if_neg hFq]
    simp only [eq_self_iff_true, if_true]
    linarith

-- ==================== Stage 24 ====================
lemma Worsen3_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u, (potential3 n).g z s
             < (potential3 n).g z
                 ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) →
        u ∈ Worsen3 n z s := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm3_step / potential3_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool) (fV : ℝ),
      potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * ((if b then max 0 (min (n:ℝ) ((n:ℝ) - k)) else (n:ℝ) + 1)
                 + (if b then (if mis q lam k = 0 then 0 else 1) else (if vMis q = 0 then 0 else 1))) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε3 : ε3 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn) (mul_pos hBpos hBpos)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / (3 * (n:ℝ)); positivity
  have hεa : a * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 1) := by
    show 1 / (3 * (n:ℝ)) * (1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1)) * ((n:ℝ) + 1)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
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
  -- rank facts (as in generation 1)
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
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg3State n) (f : ℝ),
      (algorithm3_step n (u, S, f)).2 = (algorithm3_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd, fV⟩ f
    cases fd
    · rw [hs_nf, hs_nf]
      split_ifs <;> rfl
    · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show (max 0 (min 1 x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases le_or_lt x 1 with h1 | h1 <;> rcases le_or_lt 0 x with h2 | h2
    · rw [min_eq_right h1, max_eq_right h2]
    · rw [min_eq_right h1, max_eq_left h2.le]
      rcases hy with rfl | rfl <;> nlinarith
    · rw [min_eq_left h1.le, max_eq_right zero_le_one]
      rcases hy with rfl | rfl <;> nlinarith
    · exfalso; linarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconstV : samp (fun _ => ENNReal.ofReal (1 - q0)) uh = all_ones_bitstring n := by
    apply bext
    intro i
    rw [hbits, getBit_all_ones]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal (1 - q0)).toReal) = true
    rw [htq1]
    simp only [decide_eq_true_eq]
    linarith
  have hvmis0 : vMis (all_ones_bitstring n) = 0 := by
    show ∑ i : Fin n, (if getBit (all_ones_bitstring n) i then (0:ℝ) else 1) = 0
    simp [getBit_all_ones]
  have hvmiseq : ∀ x : Bitstring n, vMis x = 0 → x = all_ones_bitstring n := by
    intro x h
    have h2 : ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [getBit_all_ones]
    cases hb : getBit x i
    · simp [hb] at hi
    · rfl
  have hlevn : ∀ lam : Fin n → ℝ, level lam ((n:ℕ):ℝ) = all_ones_bitstring n := by
    intro lam
    apply bext
    intro i
    rw [hlevbit, getBit_all_ones]
    simp [hR1 lam i]
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP with the base-polytope ℓ1 bound: ‖g‖² ≤ 2B², drop ≥ 1/(2B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx fV : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ Φ lam - 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx fV hlam hlow hgac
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
    have hL2gen : ∀ Y : Bitstring n,
        (∑ i : Fin n, G i * (if getBit Y i then (1:ℝ) else 0))
          ≤ z.val Y - z.val (level lam ((0:ℕ):ℝ)) := by
      intro Y
      let yb : Fin n → ℝ := fun i => if getBit Y i then (1:ℝ) else 0
      show (∑ i : Fin n, G i * yb i) ≤ _
      have hsum : (∑ i : Fin n, G i * yb i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * yb i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then yb j else 0)
        rw [hsel lam yb i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then yb j else 0)
            ≤ z.val (andBitstring Y (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring Y (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam yb i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit Y i0 = true
        · have hyb : yb i0 = 1 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
              (andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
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
        · have hyb : yb i0 = 0 := by
            show (if getBit Y i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring Y (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring Y (level lam (rk lam i0 : ℝ)) := by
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
      have htot := htel _ (fun k => z.val (andBitstring Y (level lam (k:ℝ)))) hy
      have hend_n : andBitstring Y (level lam ((n:ℕ):ℝ)) = Y := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring Y (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0] at htot
      linarith
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have h := hL2gen ystar
      have e : (∑ i : Fin n, G i * ybit i)
          = ∑ i : Fin n, G i * (if getBit ystar i then (1:ℝ) else 0) := rfl
      rw [e]
      rw [hY0] at h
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

    have hgG : ∀ i, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i = G i := fun i => by rw [hgac i, hGdef i]
    -- ℓ1 / base-polytope bound on ‖G‖²
    have hGb : ∀ i, -(rangeBound n : ℝ) ≤ G i ∧ G i ≤ (rangeBound n : ℝ) := by
      intro i
      rw [hGdef i]
      have h1 := hlow (rk lam i) (le_of_lt (hR1 lam i))
      have h2 := hlow (rk lam i + 1) (hR1 lam i)
      have h3 := submod_F_lb n z (level lam (rk lam i : ℝ))
      have h4 := submod_F_lb n z (level lam ((rk lam i + 1 : ℕ) : ℝ))
      constructor <;> linarith
    let Apos : Bitstring n := bitstring_ofFn (fun i => decide (0 < G i))
    have hApos : ∀ i, getBit Apos i = decide (0 < G i) := fun i => by
      show getBit (bitstring_ofFn (fun i => decide (0 < G i))) i = _
      rw [getBit_ofFn]
    have hA := hL2gen Apos
    have hsumG : (∑ i : Fin n, G i)
        = z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)) := by
      have e1 : (∑ i : Fin n, G i) = ∑ i : Fin n,
          (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))) (rk lam i) :=
        Finset.sum_congr rfl (fun i _ => hGdef i)
      rw [e1, hreidx lam (fun k : ℕ => F (level lam (k:ℝ)) - F (level lam ((k + 1 : ℕ):ℝ))),
        Finset.sum_range_sub' (fun k : ℕ => F (level lam (k:ℝ)))]
      rw [hFval, hFval]
      ring
    have hpt : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) *
        (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) := by
      intro i
      rw [hApos i]
      have hb := hGb i
      by_cases hg : 0 < G i
      · rw [if_pos (by simp [hg])]
        nlinarith [hb.2, hg]
      · rw [if_neg (by simp [hg])]
        push_neg at hg
        nlinarith [hb.1, hg]
    have hzA : z.val Apos ≤ (rangeBound n : ℝ) := by
      have : -(rangeBound n : ℝ) ≤ F Apos := submod_F_lb n z Apos
      rw [hFval] at this
      linarith
    have hz0 : 1 ≤ z.val (level lam ((0:ℕ):ℝ)) := by
      have := hlow 0 (Nat.zero_le _)
      rw [hFval] at this
      linarith
    have hzn : 1 ≤ z.val (level lam ((n:ℕ):ℝ)) := by
      have := hlow (n:ℕ) le_rfl
      rw [hFval] at this
      linarith
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ 2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      have h1 : ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      have h2 : ∑ i : Fin n, (rangeBound n : ℝ) *
          (2 * (G i * (if getBit Apos i then (1:ℝ) else 0)) - G i)
          = (rangeBound n : ℝ) * (2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
              - ∑ i : Fin n, G i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, hsumG] at h1
      have h3 : 2 * (∑ i : Fin n, G i * (if getBit Apos i then (1:ℝ) else 0))
          - (z.val (level lam ((n:ℕ):ℝ)) - z.val (level lam ((0:ℕ):ℝ)))
          ≤ 2 * (rangeBound n : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hBpos.le
      nlinarith
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
          * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV j)
        * gfn lam (((n:ℕ) - 1 : ℕ):ℝ) gg pf fx fV i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / (2 * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm3 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2.1 = false →
          ∃ m : ℕ, m + 1 ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ)))
            ∧ s.2.2.2.2.2.2.2.2 = F (all_ones_bitstring n)
            ∧ F (all_ones_bitstring n) ≤ -1)
      ∧ (s.2.2.2.2.2.2.2.1 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s0
      obtain ⟨ih0, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm3 n).step (rand, (q, b, lam, k, g, pf, t, fd, fV),
          F ((algorithm3 n).query (q, b, lam, k, g, pf, t, fd, fV)))
          = algorithm3_step n (rand, (q, b, lam, k, g, pf, t, fd, fV), F q) := rfl
      rw [e]
      cases fd
      · rw [hs_nf]
        by_cases hf : F q ≥ 0
        · rw [if_pos hf]
          refine ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ?_⟩
          show F q = 0
          exact le_antisymm (submod_F_ub n z q) hf
        · rw [if_neg hf]
          have hFq1 : F q ≤ -1 := hFnonopt q hf
          cases b
          · -- calibration
            simp only [Bool.false_eq_true, if_false]
            by_cases hv : vMis q = 0
            · rw [if_pos hv]
              have hqV : q = all_ones_bitstring n := hvmiseq q hv
              refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
              refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), ?_, ?_⟩
              · show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
              · show F q = F (all_ones_bitstring n)
                rw [hqV]
              · rw [← hqV]
                exact hFq1
            · rw [if_neg hv]
              exact ⟨fun i => ih0' i, fun h => (by cases h), fun h => (by cases h)⟩
          · -- walk
            rw [if_pos rfl]
            obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := ih2 rfl rfl
            have hk' : k = (m:ℝ) := hk
            have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
            have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
            have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
                g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
            have hfV' : fV = F (all_ones_bitstring n) := hfV
            clear hk hlow hpf hg hfV
            subst hk'
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m + 1 < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_, hfV', hV1⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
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
                refine ⟨fun i => hclamp01 _, fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨0, hnN, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                  fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega), hfV', hV1⟩
                show (0:ℝ) = ((0:ℕ):ℝ)
                norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg', hfV', hV1⟩,
                fun h => (by cases h)⟩
      · rw [hs_found]
        exact ⟨fun i => ih0' i, fun _ h => (by cases h), fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT: no draw increases the potential
  ------------------------------------------------------------------
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := s
  obtain ⟨hI0, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hpos' : 0 < potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hR0 : max 0 (min (n:ℝ) ((n:ℝ) - 0)) = (n:ℝ) := by
    rw [sub_zero, min_self, max_eq_right hn.le]
  have key : potential3_fun n z (algorithm3_step n (u, (q, b, lam, k, g, pf, t, fd, fV), F q))
      ≤ potential3_fun n z (q, b, lam, k, g, pf, t, fd, fV) := by
    cases fd
    · rw [hs_nf, if_neg hFq]
      cases b
      · -- calibration
        simp only [Bool.false_eq_true, if_false]
        by_cases hv : vMis q = 0
        · rw [if_pos hv, hpot, hpot, if_neg hFq, if_pos hv]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          rw [hR0]
          split_ifs <;> nlinarith only [hX lam, hεpos, hn]
        · rw [if_neg hv, hpot, hpot, if_neg hFq, if_neg hv]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          split_ifs <;> nlinarith only [hX lam, hεpos, hn]
      · -- walk
        rw [if_pos rfl]
        obtain ⟨m, hm, hk, hlow, hpf, hg, hfV, hV1⟩ := hI2 rfl rfl
        have hk' : k = (m:ℝ) := hk
        have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
        have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
        have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
            g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
        have hfV' : fV = F (all_ones_bitstring n) := hfV
        clear hk hlow hpf hg hfV
        subst hk'
        have hFq1 : F q ≤ -1 := hFnonopt q hFq
        have hmR : (m:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hm
        have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        have hRm : max 0 (min (n:ℝ) ((n:ℝ) - (m:ℝ))) = (n:ℝ) - (m:ℝ) := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        by_cases hmis : mis q lam (m:ℝ) = 0
        · rw [if_pos hmis]
          have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
          by_cases hkn : (m:ℝ) + 1 < (n:ℝ)
          · rw [if_pos hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hRm1 : max 0 (min (n:ℝ) ((n:ℝ) - ((m:ℝ) + 1))) = (n:ℝ) - ((m:ℝ) + 1) := by
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hRm, hRm1]
            split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
              mul_nonneg hεpos.le (sub_nonneg.mpr hmR)]
          · have hmn : m = (n:ℕ) - 1 := by
              have h2 : ¬ m + 1 < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
              omega
            subst hmn
            rw [if_neg hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hn1N : ((((n:ℕ) - 1 : ℕ)):ℝ) = (n:ℝ) - 1 := by
              rw [Nat.cast_sub hnN]
              push_cast
              ring
            have hΦn : Φ lam ≤ n := by
              show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
              calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                    apply Finset.sum_le_sum
                    intro i _
                    have h01 := hI0' i
                    rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
                _ = n := by simp
            have hgfin : ∀ i, gfn lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV i
                = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
              intro i
              show (if rank lam i = ((((n:ℕ) - 1 : ℕ)):ℝ) then F q - fV
                else (if rank lam i + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) then pf - F q else g i)) = _
              rw [hrank_nat lam i]
              by_cases hr0 : rk lam i = (n:ℕ) - 1
              · rw [if_pos (show (rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr0)]
                have e2 : rk lam i + 1 = (n:ℕ) := by omega
                rw [hfV', e2, hlevn lam, hqt, hr0]
              · rw [if_neg (show ¬ ((rk lam i : ℝ) = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr0)]
                by_cases hr : rk lam i + 1 = (n:ℕ) - 1
                · rw [if_pos (show (rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ) by exact_mod_cast hr)]
                  rw [hpf' (by omega)]
                  have e1 : (n:ℕ) - 1 - 1 = rk lam i := by omega
                  rw [e1, hqt, hr]
                · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((((n:ℕ) - 1 : ℕ)):ℝ)) by exact_mod_cast hr)]
                  exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
            have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
              intro j hj
              rcases Nat.lt_or_ge j ((n:ℕ) - 1) with h | h
              · exact hlow' j h
              · rcases Nat.eq_or_lt_of_le hj with h2 | h2
                · rw [h2, hlevn lam]
                  exact hV1
                · have hjn : j = (n:ℕ) - 1 := by omega
                  rw [hjn, ← hqt]
                  exact hFq1
            have hL := hlov lam g pf (F q) fV hI0' hlowall hgfin
            have hRn1 : max 0 (min (n:ℝ) ((n:ℝ) - ((((n:ℕ) - 1 : ℕ)):ℝ))) = 1 := by
              rw [hn1N, show (n:ℝ) - ((n:ℝ) - 1) = 1 by ring]
              rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
            rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
            have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)))
                ≤ Φ (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV) := by
              rw [max_eq_right (hΦpos _)]
              exact min_le_right _ _
            have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
            have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
            split_ifs <;> nlinarith only [hΦpos lam, hεpos, hapos, hεa, hA1, hA2,
              hX (lamU lam ((((n:ℕ) - 1 : ℕ)):ℝ) g pf (F q) fV)]
        · rw [if_neg hmis, hpot, hpot, if_neg hFq, if_neg hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          rw [hRm]
          split_ifs <;> nlinarith only [hX lam, hεpos, hmR, hm0,
            mul_nonneg hεpos.le (sub_nonneg.mpr (by linarith : (m:ℝ) ≤ (n:ℝ)))]
    · rw [hs_found, hpot, hpot, if_neg hFq]
      simp only [eq_self_iff_true, if_true]
      split_ifs <;> linarith only [hεpos]
  exact absurd hlt (not_lt.mpr key)

lemma BigWorsen3_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      ∀ u, (potential3 n).g z s + ε3 n
             < (potential3 n).g z
                 ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) →
        u ∈ BigWorsen3 n z s := by
  intro s hreach hpos u hlt
  have h := Worsen3_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps3_pos n n_gt_two)) hlt)
  exact absurd h (by simp [Worsen3])

lemma Jump3_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      ∀ u ∈ Jump3 n z s,
        (potential3 n).g z
            ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) = 0 := by
  have hFval : ∀ x, (problemClass n).F z x = -(z.val x) := fun x => rfl
  have hex : ∃ x, (problemClass n).F z x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : (problemClass n).F z (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x : Bitstring n => (problemClass n).F z x = 0)) = 0 := Classical.epsilon_spec hex
  intro s hreach u hu
  have hq : (algorithm3 n).query
      ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s)))
      = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0) := hu
  have hle : (potential3 n).g z
      ((algorithm3 n).step (u, s, (problemClass n).F z ((algorithm3 n).query s))) ≤ 0 := by
    apply (potential3_fun_opt n z _).mpr
    intro y
    rw [hq, hystar]
    exact submod_F_ub n z y
  exact le_antisymm hle (potential3_nonneg n z _)

-- ==================== Stage 25 ====================
lemma Good3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      pGood3 n ≤ (μ {ω | rand (t+1) ω ∈ Good3 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg3State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm3_query n (algorithm3_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := S
    cases fd
    · by_cases h1 : f ≥ 0
      · exact ⟨refB q, hPref q, fun u => by rw [hs_nf, if_pos h1]; rfl⟩
      · cases b
        · by_cases h2 : vMis q = 0
          · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_pos h2]; rfl⟩
          · exact ⟨fun _ => ENNReal.ofReal (1 - q0), fun i => Or.inr rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_neg h2]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k + 1 < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k,
              fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_neg h2]; rfl⟩
    · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _ _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm3_query n s))
  have hset : {ω | rand (t+1) ω ∈ Good3 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = rand_bits_of_rand2_vec n P uh} := by
    ext ω
    show algorithm3_query n (algorithm3_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm3_query n s)))
      = algorithm3_query n (algorithm3_step n (uh, s, (problemClass n).F z (algorithm3_query n s)))
      ↔ _
    rw [hq, hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) _]
  have hfac : ∀ i : Fin n, (if getBit (rand_bits_of_rand2_vec n P uh) i then (P i).toReal
      else 1 - (P i).toReal) = 1 - q0 := by
    intro i
    have hb := hbits P i
    have hb' : getBit (rand_bits_of_rand2_vec n P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := hb
    rw [hb']
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]
      have : ¬ (1/2:ℝ) ≤ q0 := by linarith
      rw [if_neg (by simp only [decide_eq_true_eq]; exact this)]
    · rw [htq1]
      have : (1/2:ℝ) ≤ 1 - q0 := by linarith
      rw [if_pos (by simp only [decide_eq_true_eq]; exact this)]
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold pGood3
  have hbern : 1 + ((n:ℕ):ℝ) * (-q0) ≤ (1 + -q0) ^ (n:ℕ) :=
    one_add_mul_le_pow (by linarith) _
  have hnq : ((n:ℕ):ℝ) * q0 ≤ 1 / 4 := by
    have h := mul_nonneg hq0pos.le (sq_nonneg ((n:ℝ) - 1))
    have hc : ((n:ℕ):ℝ) = (n:ℝ) := rfl
    rw [hc]
    nlinarith [hq0mul]
  have e : (1:ℝ) - q0 = 1 + -q0 := by ring
  rw [e]
  nlinarith [hbern, hnq]

lemma Worsen3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen3 n z s}).toReal ≤ pGood3 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen3 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact div_nonneg (le_of_lt (pGood3_pos n n_gt_two)) zero_le_two

lemma BigWorsen3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      0 < (potential3 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen3 n z s}).toReal ≤ ε3 n * (pGood3 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen3 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact mul_nonneg (le_of_lt (eps3_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood3_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump3_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm3 n) s →
      pj3 n ≤ (μ {ω | rand (t+1) ω ∈ Jump3 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let vMis : Bitstring n → ℝ := fun x => ∑ i : Fin n, (if getBit x i then (0:ℝ) else 1)
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let gfn : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => if rank lam i = k then fx - fV else gac lam k g pf fx i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx fV i => clamp (lam i - (1 / ∑ j : Fin n, gfn lam k g pf fx fV j * gfn lam k g pf fx fV j)
      * gfn lam k g pf fx fV i)
  let ε : ℝ := 1 / (6 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 1))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, true, fV), fx)
      = (samp (refB t) u, b, lam, k, g, pf, t, true, fV) := by
    intros; rfl
  have hs_nf : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fV : ℝ) (fx : ℝ),
      algorithm3_step n (u, (q, b, lam, k, g, pf, t, false, fV), fx)
      = if fx ≥ 0 then (samp (refB q) u, b, lam, k, g, pf, q, true, fV)
        else if b = true then
          (if mis q lam k = 0 then
            (if k + 1 < (n:ℝ) then
              (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false, fV)
            else
              (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx fV, 0,
                (fun _ => (0:ℝ)), 0, t, false, fV))
          else (samp (bias lam k) u, true, lam, k, g, pf, t, false, fV))
        else
          (if vMis q = 0 then
            (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fx)
          else
            (samp (fun _ => ENNReal.ofReal (1 - q0)) u, false, lam, 0, (fun _ => (0:ℝ)), 0, t, false, fV)) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg3State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm3_query n (algorithm3_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd, fV⟩ := S
    cases fd
    · by_cases h1 : f ≥ 0
      · exact ⟨refB q, hPref q, fun u => by rw [hs_nf, if_pos h1]; rfl⟩
      · cases b
        · by_cases h2 : vMis q = 0
          · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_pos h2]; rfl⟩
          · exact ⟨fun _ => ENNReal.ofReal (1 - q0), fun i => Or.inr rfl,
              fun u => by rw [hs_nf, if_neg h1]; simp only [Bool.false_eq_true, if_false]; rw [if_neg h2]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k + 1 < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k,
              fun u => by rw [hs_nf, if_neg h1, if_pos rfl, if_neg h2]; rfl⟩
    · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm3_query n s))
  have hset : {ω | rand (t+1) ω ∈ Jump3 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = ystar} := by
    ext ω
    show algorithm3_query n (algorithm3_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm3_query n s))) = ystar ↔ _
    rw [hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) ystar]
  unfold pj3
  rw [show (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)
      = ∏ i : Fin n, (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) by simp]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    have hq0' : q0 = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := rfl
    rw [← hq0']
    rcases hP i with h | h <;> rw [h] <;> split_ifs
    · rw [htq0]
    · rw [htq0]; linarith
    · rw [htq1]; linarith
    · rw [htq1]; linarith

-- ==================== Stage 27 ====================
theorem algorithm3_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm3 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε3 n) * (pGood3 n)) := by
  apply runtime_bbalg_of_combinatorial_natural
      fm prob_meas rand
      h_rand.1
      h_rand.2.1
      (problemClass n) z (algorithm3 n) (potential3 n)
      (ε3 n) (pGood3 n)
      (eps3_pos n n_gt_two) (pGood3_pos n n_gt_two)
      (Good3 n z) (Worsen3 n z) (BigWorsen3 n z) (Jump3 n z)
      (ms_Good3 n z) (ms_Worsen3 n z) (ms_BigWorsen3 n z) (ms_Jump3 n z)
  apply Good3_improves n n_gt_two
  apply Worsen3_worsens n n_gt_two
  apply BigWorsen3_bigworsens n n_gt_two
  apply Jump3_jumps n n_gt_two
  apply pj3_pos n n_gt_two
  apply pj3_lt_one n n_gt_two
  apply Good3_mass n n_gt_two z rand h_rand
  apply Worsen3_mass n n_gt_two z rand h_rand
  apply BigWorsen3_mass n n_gt_two z rand h_rand
  apply Jump3_mass n n_gt_two z rand h_rand
