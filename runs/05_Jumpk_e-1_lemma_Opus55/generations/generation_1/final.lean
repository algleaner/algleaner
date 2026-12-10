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
import Leanec4.OnePlusOne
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
-- /- design_rationale
-- 
-- ALTERNATIVES CONSIDERED (two structurally different ideas):
--   (A) Per-bit learned bias vector ps : Fin n → ℝ (PBIL/UMDA-like): draw x ~ rand_bits_of_rand2_vec n ps,
--       move ps toward the bits of the best-so-far. Changes the QUERY SHAPE (product distribution with a
--       learned mean). Rejected: the drift constants are worst case over ALL reachable ps inside the
--       clamp, and a reachable ps can point AWAY from the best point, so the worst-case p is no better than
--       the clamp floor to the power n — no provable gain, plus a heavy Stage-10 bookkeeping burden.
--   (B) CHOSEN. Reference point + XOR composition (query = best XOR mask) where the mask is drawn with a
--       [LEARNED] STAGNATION-DRIVEN RATE r: r is reset to a floor on every strict improvement and grows
--       multiplicatively (×(1+1/n)) on every non-improving step, clamped to a ceiling ≈ 2/n. This changes
--       TWO structural elements of 0: the query shape (perturbation of a reference point instead of an
--       independent uniform draw) and the state layout/update rule (new learned rate component updated from
--       the fitness comparison). It is neither the (1+1) EA (fixed rate) nor RLS (one-bit flips): the rate is
--       a state variable driven by the success/failure history, which on jump-type landscapes raises the
--       probability of the multi-bit jump the longer the search is stuck at a local optimum.
-- 
--   0's step rule, in one sentence: nextQuery is a fresh uniform draw rand_bits_of_rand2 n (1/2) rand,
--      independent of the state; the state only records the best (query, fitness) seen so far.
--   WHERE 0 LOSES ε·p: EVERYWHERE — the draw never reads the state, so at every non-optimal state
--      (including one Hamming-1 step from an improvement) the probability of an improving draw is
--      Θ(2⁻ⁿ); on this problem the worst states are the local optima of value_v (onemax(x⊕z) = n-k,
--      fitness n) from which only the global optimum is better, but for 0 even easy states cost 2⁻ⁿ.
--   THE CHANGE that raises ε·p at exactly that state: sample the next query as a SMALL perturbation of the
--      best-so-far (XOR with a mask of per-bit rate r ∈ [1/(n+2), 2/(n+4)]) so that an improving point at
--      Hamming distance d from best is hit with probability ≥ r^d (1-r)^(n-d) instead of 2⁻ⁿ; at the local
--      optimum d = k, giving Θ(n⁻ᵏ) instead of 2⁻ⁿ. The stagnation-driven rate additionally pushes r to the
--      ceiling ≈ 2/n while stuck, multiplying the jump probability by ≈ 2ᵏ/e² in the typical case.
--   WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--      kept: isInitialised flag with POSITIVE guard, bestSoFar / bestFitnessSoFar components, query = state.1,
--        init query = uniform draw (inherit O1-style inversion at init via rand_inverse').
--      redesigned: nextQuery = xorBitstring best mask (query shape); new component rate r (state layout);
--        selection is strict (fx' > fx) and drives the rate reset/growth (update rule).
--      O1 is re-argued (XOR composition, seed = best ⊕ x); O2 re-argued (all-zeros vs all-ones seeds);
--      O3 new (rate < 1/2 always); O4 new (best and rate are updated from f and read by the draw).
--   EXPECTED EFFECT on ε·p: 2⁻ⁿ → Θ(n⁻ᵏ)·Θ(1/(n+k)) at the worst reachable state (local optimum,
--      rate freshly reset to the floor). Honest caveat: this beats 2⁻ⁿ only once n is large compared with k
--      (see FAIL field).
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ × ℝ)
--      -- (nextQuery, isInitialised, bestSoFar [LEARNED], bestFitnessSoFar, rate [LEARNED])
--      nextQuery        : the point queried now (its fitness is fed to the next step as fx').
--      isInitialised    : false only in the init state.
--      bestSoFar        [LEARNED] : best query seen so far (replaced when fx' > fx) — the XOR reference point
--                                   the draw is centred on.
--      bestFitnessSoFar : fitness of bestSoFar (value fed back by the oracle).
--      rate             [LEARNED] : stagnation-driven mutation rate (real, stored clamped above); reset to
--                                   1/(n+2) on strict improvement, multiplied by (1+1/n) otherwise; the draw
--                                   uses its clamp to [1/(n+2), 2/(n+4)].
--   query expression:
--      def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
--   init expression:
--      def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--        (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, 1 / ((n:ℝ) + 2))
--   step expression for nextQuery (and the selection/update rule):
--      def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, x, fx, r) := state
--        let (best, bestFit, r') :=
--          if isInitialised then
--            (if fx' > fx then (x', fx', 1 / ((n:ℝ) + 2))
--             else (x, fx, min (2 / ((n:ℝ) + 4)) (r * (1 + 1 / (n:ℝ)))))
--          else
--            (x', fx', 1 / ((n:ℝ) + 2))
--        let mask := rand_bits_of_rand2_vec n
--          (fun _ => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) r'))) rand
--        (xorBitstring best mask, true, best, bestFit, r')
--      (Positive guard `if isInitialised`; all guards atomic (`fx' > fx`); bias clamped AT THE POINT OF USE,
--       so `bias < 1` needs no reachability argument: min(2/(n+4), …) ≤ 2/(n+4) < 1 — Stage 2 CASE A.)
--   P1 non-injective query — witnessing pair of states:
--      (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, 0) and
--      (all_zeros_bitstring n, true,  all_ones_bitstring n,  1, 0): distinct (Bool component differs, C4)
--      but algorithm1_query gives all_zeros_bitstring n for both.
--   P2 not-random-search: the mask bias is ENNReal.ofReal c with c ∈ [1/(n+2), 2/(n+4)] ⊂ (0, 1/2), never 1/2,
--      and nextQuery = xorBitstring best mask is a function of (best, mask), not a relabelling of a
--      1/2-draw: e.g. P(nextQuery = best) = (1-c)ⁿ > 2⁻ⁿ. Concretely, with rand := rand_of_bitstring n x
--      vs the 1/2 sampler they differ whenever best ≠ all_zeros (rand_inverse' gives x for 0's sampler,
--      xorBitstring best x for ours).
--   P3 completeness1 (O1): nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n ps' rand), where
--      best' and ps' = (fun _ => ENNReal.ofReal (min (2/(n+4)) (max (1/(n+2)) r'))) depend only on
--      (state, f), not on rand. Seed: S := xorBitstring best' x, rand := rand_of_bitstring n S. Chain:
--        nextQuery = xorBitstring best' (rand_bits_of_rand2_vec n ps' (rand_of_bitstring n S))
--                  = xorBitstring best' S                         -- rand_inverse_vec n ps' hps S
--                  = xorBitstring best' (xorBitstring best' x)
--                  = x                                            -- xor_bitstring_xxy
--      with hps : ∀ i, ps' i < 1 from ENNReal.ofReal_lt_one.mpr (min_le_left … |>.trans_lt (2/(n+4) < 1)).
--      Holds for EVERY state and every f (no reachability needed).
--   P4 non-absorbing: for every state and f, rand₀ := rand_of_bitstring n (all_zeros_bitstring n) and
--      rand₁ := rand_of_bitstring n (all_ones_bitstring n) give nextQuery = xorBitstring best'
--      all_zeros = best' and nextQuery = xorBitstring best' all_ones = bitstringCompl best', which differ
--      (they differ in every bit; getBit_xorBitstring + getBit_all_ones/zeros, or via P3 with x := best'
--      and x := invBitstring best', ne_invBitstring).
--   P5 adaptive: the comparison `fx' > fx` (observed fitness of the current query vs stored best
--      fitness) decides (i) whether bestSoFar/bestFitnessSoFar are replaced and (ii) whether rate is reset
--      to 1/(n+2) or grown to min(2/(n+4), r·(1+1/n)); both change the distribution of the next query.
--   P6 search-not-decoding:
--      bestSoFar [LEARNED]: a statistic of the run's OWN trajectory — the best query seen so far, used as
--        the centre of the next sample; it is never used to reconstruct z.
--      rate [LEARNED]: a statistic of the run's success history — how long since the last strict
--        improvement — used only as the per-bit flip probability of the next sample.
--      nextQuery is always a SAMPLE (best XOR random mask); there is no probe phase, no stored
--      reconstruction of the instance, and no solver/enumeration inside step.
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the fitness shortfall of the best point the algorithm currently
--         holds from the optimum: roughly (Fmax − max(F z (query s), F z (best s) if isInitialised)) normalised
--         into [0,1], set to exactly 0 iff the current query is optimal (so a state whose stored best is
--         optimal but whose query is not gets a small positive value, from which the draw mask = 0,
--         probability (1-c)ⁿ ≥ const, drops it to 0). The best-part must be gated on isInitialised: in the
--         init state the stored all-zeros best is NOT kept by the first step, so it must not count.
--      which STATE COMPONENT the potential should read: bestSoFar [LEARNED] (together with nextQuery,
--         through the true fitness F z, not through the stored bestFitnessSoFar).
--      update statement: bestSoFar ← nextQuery whenever the observed fx' > fx (strict improvement), else
--         unchanged; rate ← 1/(n+2) on improvement, else min(2/(n+4), rate·(1+1/n)).
--      drift story: strict elitism makes max(F(query), F(best)) non-decreasing along the run, so the
--         potential never increases from a reachable non-optimal state (Worsen = BigWorsen = ∅ expected).
--         At a non-optimal state with current best point y, any strictly better point at Hamming distance d
--         from the NEW best is hit by the next mask with probability ≥ c^d (1-c)^(n-d), c ≥ 1/(n+2). On
--         value_v: in the slope region (onemax(y⊕z) < n-k) and in the gap region a better point is at
--         distance 1 (flip a suitable bit), probability ≥ Θ(1/n)·e⁻² — polynomial, vs 2⁻ⁿ; at the local
--         optimum onemax(y⊕z) = n-k the only better point is the optimum at distance k, probability
--         ≥ (n+2)⁻ᵏ(1-2/(n+4))^(n-k) = Θ(n⁻ᵏ). Each improvement lowers the fitness shortfall by ≥ 1 (fitness
--         values are integers), i.e. by ≥ 1/(normaliser) ≈ 1/(n+k) in the normalised potential. Jump set:
--         the mask equal to (best ⊕ optimum) hits g = 0 in one step with probability ≥ (1/(n+2))ⁿ > 0 from
--         every reachable state (full support; pj only needs to be positive).
--         Order of magnitude: improvement probability Θ(n⁻ᵏ) at the worst state (and Θ(1/n) elsewhere)
--         instead of 2⁻ⁿ everywhere; ε·p ≈ n⁻ᵏ/(n+k) vs 2⁻ⁿ.
--      what could make it FAIL (for the successor, honestly):
--         (1) The worst reachable non-optimal state is the LOCAL OPTIMUM onemax(best⊕z) = n-k with the rate
--             just RESET to the floor 1/(n+2): the only improving point is the optimum, k specific bit flips
--             away, so p = Θ((1/(n+2))ᵏ·e⁻¹) — the stagnation-driven rate increase does NOT help the
--             worst-case constants at all (the framework takes the minimum over reachable rates, and the
--             reset rate is reachable at the local optimum). The rate gain (≈2ᵏ/e²) is typical-case only.
--         (2) SMALL n RELATIVE TO k: the bound Θ(n⁻ᵏ) beats 2⁻ⁿ only when n is large compared with k. When
--             n ≤ k the truncation (n - param_k : ℕ) = 0 makes the only local optimum best⊕z = all-zeros,
--             whose only improvement is the COMPLEMENT (distance n), hit with probability ≈ (n+2)⁻ⁿ < 2⁻ⁿ;
--             for n moderately above k the comparison n⁻ᵏ/(n+k) > 2⁻ⁿ may also fail. Stage 10c therefore
--             needs an explicit n ≥ N(k) hypothesis, or a successor design whose draw can also reach FAR
--             points (e.g. near the complement of best) with non-negligible probability.
--         (3) The mask rate is capped ≈ 2/n, so multi-bit jumps of size k cost Θ(n⁻ᵏ) regardless of history:
--             a heavier-tailed choice of the number of flipped bits is the natural next improvement.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0, 1 / ((n:ℝ) + 2))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, r) := state
  let best : Bitstring n :=
    if isInitialised then (if fx' > fx then x' else x) else x'
  let bestFit : ℝ :=
    if isInitialised then (if fx' > fx then fx' else fx) else fx'
  let r' : ℝ :=
    if isInitialised then
      (if fx' > fx then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (r * (1 + 1 / (n:ℝ))))
    else 1 / ((n:ℝ) + 2)
  let mask := rand_bits_of_rand2_vec n
    (fun _ => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) r'))) rand
  (xorBitstring best mask, true, best, bestFit, r')

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → β}
      {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hxor : Measurable (fun p : Bitstring n × Bitstring n => xorBitstring p.1 p.2) := by
    first
      | exact measurable_of_countable _
      | exact measurable_of_finite _
  have hxor2 : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
      Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
    intro f g hf hg
    exact hxor.comp (pm hf hg)
  have hq : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hb : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have hx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hfx : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hr : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.1.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd))))
  have hf' : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.2.2) :=
    measurable_snd.comp measurable_snd
  have hrand : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => p.1) :=
    measurable_fst
  have hS1 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ | p.2.1.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hS2 : MeasurableSet {p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ |
      p.2.2 > p.2.1.2.2.2.1} :=
    measurableSet_lt hfx hf'
  have hbest : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.1.1 else p.2.1.2.2.1)
      else p.2.1.1) :=
    Measurable.ite hS1 (Measurable.ite hS2 hq hx) hq
  have hfit : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then (if p.2.2 > p.2.1.2.2.2.1 then p.2.2 else p.2.1.2.2.2.1)
      else p.2.2) :=
    Measurable.ite hS1 (Measurable.ite hS2 hf' hfx) hf'
  have hmul : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ)))) :=
    measurable_const.min (hr.mul measurable_const)
  have hrate : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 = true then
        (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
         else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
      else 1 / ((n:ℝ) + 2)) :=
    Measurable.ite hS1 (Measurable.ite hS2 measurable_const hmul) measurable_const
  have hclamp : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2))
        (if p.2.1.2.1 = true then
          (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
           else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
        else 1 / ((n:ℝ) + 2))))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.min (measurable_const.max hrate))
  have hbias : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      (fun _ : Fin n => ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2))
        (if p.2.1.2.1 = true then
          (if p.2.2 > p.2.1.2.2.2.1 then 1 / ((n:ℝ) + 2)
           else min (2 / ((n:ℝ) + 4)) (p.2.1.2.2.2.2 * (1 + 1 / (n:ℝ))))
        else 1 / ((n:ℝ) + 2)))))) :=
    measurable_pi_lambda _ (fun _ => hclamp)
  have hmask := measurable_rand_bits_of_rand2_vec_joint n hbias hrand
  have hquery := hxor2 hbest hmask
  unfold algorithm1_step
  dsimp only
  exact pm hquery (pm measurable_const (pm hbest (pm hfit hrate)))

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, b, xb, fx, r⟩ := state
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  cases b
  · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      exact hlt _
  · refine ⟨rand_of_bitstring n (xorBitstring xb x), fx, ?_⟩
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · simp [xor_bitstring_xxy]
    · intro i
      exact hlt _

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, b, xb, fx, r⟩ := state
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  have key : ∀ B : Bitstring n,
      xorBitstring B (all_zeros_bitstring n) ≠ xorBitstring B (all_ones_bitstring n) := by
    intro B h
    have h2 := congrArg (fun y => xorBitstring B y) h
    simp only [xor_bitstring_xxy] at h2
    exact all_ones_ne_all_zeros n h2.symm
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i; exact hlt _)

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
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse' n (all_zeros_bitstring n)]
  unfold algorithm1_query algorithm1_step algorithm1_init
  dsimp only
  rw [rand_inverse_vec]
  · rw [rand_inverse' n (all_ones_bitstring n)]
    first
      | simp [xor_bitstring_all_zeros, all_ones_ne_all_zeros]
      | (simp [xor_bitstring_all_zeros]; exact all_ones_ne_all_zeros n)
  · intro i
    exact hlt _

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  have hlt : ∀ t : ℝ, ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) t) < 1 := by
    intro t
    apply ENNReal.ofReal_lt_one.mpr
    apply lt_of_le_of_lt (min_le_left _ _)
    rw [div_lt_one (by linarith)]
    linarith
  -- generic one-step facts
  have hinit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.1 = true := by
    intro rand s f; rfl
  have hbest : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro rand s f; rfl
  have hfit : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      (algorithm1_step n (rand, s, f)).2.2.2.1
        = (if s.2.1 = true then (if f > s.2.2.2.1 then f else s.2.2.2.1) else f) := by
    intro rand s f; rfl
  have hR0 : ∀ (s : Alg1State n) (f : ℝ),
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), s, f))
        = (if s.2.1 = true then (if f > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := by
    intro s f
    unfold algorithm1_query algorithm1_step
    dsimp only
    rw [rand_inverse_vec]
    · first
        | exact xor_bitstring_all_zeros _
        | simp [xor_bitstring_all_zeros]
    · intro i
      exact hlt _
  -- the witness state: one step after init
  have e1 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).1
        = all_zeros_bitstring n := by
    unfold algorithm1_step algorithm1_init
    dsimp only
    rw [rand_inverse_vec]
    · simp only [rand_inverse']
      simp [xor_bitstring_self]
    · intro i
      exact hlt _
  have e2 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.1 = true :=
    hinit _ _ _
  have e3 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.1
        = all_ones_bitstring n := by
    rw [hbest]
    unfold algorithm1_init
    simp only [rand_inverse']
    simp
  have e4 : (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)).2.2.2.1 = 0 := by
    rw [hfit]
    unfold algorithm1_init
    simp
  have hreach : ReachableState (algorithm1_init n) (algorithm1_step n)
      (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) :=
    ReachableState.next _ _ (ReachableState.base _)
  generalize hs : algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0) = s1
    at e1 e2 e3 e4 hreach
  refine ⟨s1, hreach, rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_zeros_bitstring n), 1, 0, -1, ?_⟩
  rw [hR0, hR0]
  simp only [hinit, hbest, hfit, e1, e2, e3, e4]
  norm_num
  first
    | exact (all_ones_ne_all_zeros n).symm
    | exact fun h => all_ones_ne_all_zeros n h.symm
    | simp [all_ones_ne_all_zeros]

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0, 0), rfl, ?_⟩
  intro h
  have h2 := congrArg (fun s : Alg1State n => s.2.1) h
  simp at h2

-- ==================== Stage 8 ====================
def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  have pm : ∀ {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ]
      {f : (ℕ → Set.Icc (0:ℝ) 1) → β} {g : (ℕ → Set.Icc (0:ℝ) 1) → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro β γ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  unfold algorithm1_init
  exact pm (measurable_rand_bits_of_rand2 n (1/2))
    (pm measurable_const (pm measurable_const (pm measurable_const measurable_const)))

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
    ((algorithm1 n).step  = algorithm1_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- /- potential_proposals
-- 
-- Notation. F := (problemClass n).F z (so F x = value_v n (xorBitstring x z.val), obj_F_eq).
-- M := (n:ℝ) + (param_k:ℝ)  — the optimal value: F (bitstringCompl z.val) = k + n.
-- State s = (q, isInit, best, fbest, r)  (s.1 = q = query, s.2.1 = isInit, s.2.2.1 = best [LEARNED],
-- s.2.2.2.1 = fbest, s.2.2.2.2 = rate [LEARNED]).
-- "Held value"  V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1.
-- Range facts (to be proved from the definition of value_v; TRUE BUT NOT GIVEN, easy):
--   (F-lo) 0 ≤ F x      (branch 1: k + onemax ≥ 0; branch 2: n - onemax ≥ 0 by onemax_ub)
--   (F-hi) F x ≤ M      (branch 1: k + onemax ≤ k + n by onemax_ub; branch 2: n - onemax ≤ n ≤ n + k)
--   (F-int) F takes values in ℕ-casts (k + onemax or n - onemax), so a strict increase is ≥ 1.
-- Hence 0 ≤ V z s ≤ M for EVERY state s of the type.
-- 
-- ──────────────── CANDIDATE 1 ────────────────
--   g z s = if s.1 = bitstringCompl z.val then 0 else (M + 1 - V z s) / (M + 1)
--   state components read: q = s.1, isInit = s.2.1, best = s.2.2.1 [LEARNED]
--      (through the TRUE fitness F, not the stored fbest, so no invariant is needed for R1/R2).
--   R1 OPT-IFF (zero-set claim: g z s ≤ 0 exactly when the query is fitness-maximal):
--      (→) if s.1 = bitstringCompl z.val the query is optimal by obj_optimality (←-direction of the
--          iff, x := s.1); otherwise g = (M+1-V)/(M+1) ≥ 1/(M+1) > 0 because V ≤ M (F-hi) and
--          M + 1 ≥ 1 > 0, contradicting g ≤ 0.
--      (←) if the query is optimal then s.1 = bitstringCompl z.val by obj_optimality (→), so the
--          `if` takes the 0 branch and g = 0.
--      No `2 < n` needed anywhere; valid for every s of the type and every n : ℕ+ (M+1 ≥ 1 because
--      n, k ≥ 0 as casts).
--   R2 BOUNDS: 0 branch trivial. Else numerator M + 1 - V ≥ 1 > 0 (F-hi) and M + 1 - V ≤ M + 1 since
--      V ≥ 0 (F-lo), denominator M + 1 > 0 ⇒ 0 ≤ g ≤ 1 (in fact 1/(M+1) ≤ g ≤ 1 off the optimum).
--   R3 MEASURABILITY STYLE: for fixed z, one atomic countable-equality guard `s.1 = c`
--      (Measurable.ite_eq_countable), one Bool guard `s.2.1 = true`, `max`, real arithmetic with
--      constants, and leaves `F z s.1`, `F z s.2.2.1` = (measurable F z) ∘ projection — F z is
--      measurable (FunctionClass.measurable, or measurable_from_top since Bitstring n carries ⊤).
--      Leaf shapes: `(P.measurable z).comp (by measurable_proj)`, constants, projections.
--   R4 DRIFT COMPATIBILITY: strict elitism on the [LEARNED] best gives the pointwise identity
--      V(step(u,s,F q)) = max(F q', V(s)) along ReachableWith (using the reachable invariant
--      `isInit = true → fbest = F best`: if F q > fbest the best becomes q, else best stays and
--      F q ≤ F best; if isInit = false the best becomes q, V(s) = F q). Hence from a reachable s with
--      g s > 0: g never increases (q' optimal gives 0; otherwise (M+1-V')/(M+1) ≤ (M+1-V)/(M+1)), so
--      Worsen = BigWorsen = ∅. g drops by ≥ ε1 := 1/(M+1) whenever the new query is strictly better
--      than V(s) (F-int) or is optimal. The query q' = best' ⊕ mask with per-bit rate
--      c ∈ [1/(n+2), 2/(n+4)] hits any fixed point at Hamming distance d from best' with probability
--      ≥ (1/(n+2))^d ((n+2)/(n+4))^(n-d). Improving points exist at distance 1 in the slope/gap
--      regions, distance k at the local optimum onemax(best'⊕z) = n-k, distance n at the truncated
--      local optimum best'⊕z = 0 when n < k, distance 0 when best' is already optimal but q is not.
--      So pGood1 ≥ (1/(n+2))^k · ((n+2)/(n+4))^n (uniform in the n<k case since then n ≤ k), i.e.
--      Θ(n⁻ᵏ)·e⁻² at the worst state, ε1 ≈ 1/(n+k): ε1·pGood1 ≈ n⁻ᵏ/(n+k) vs 2⁻ⁿ for algorithm0.
--      Jump set: {u | q'(u) = bitstringCompl z.val}, mass ≥ (1/(n+2))^n > 0 from every reachable
--      state (per-bit probabilities are both ≥ 1/(n+2)), and g = 0 there.
--   R5 FINE-GRAINED: on problemWitness n (z = 0), the state s = (all_zeros_bitstring n, false,
--      all_zeros_bitstring n, 0, 0) has q = all_zeros ≠ all_ones = bitstringCompl z.val, V = F 0 = k
--      (obj_witness_F_zeros), so g = (n + k + 1 - k)/(n + k + 1) = (n+1)/(n+k+1) ∈ (0,1) because
--      k ≥ 2 (two_le_param_k). Search point for 9d: all_zeros_bitstring n (fitness exactly k).
-- 
-- ──────────────── CANDIDATE 2 ────────────────
--   Critique of #1: it evaluates F at the stored best, which is fine, but the step itself compares
--   against the STORED fbest; the drift proof must therefore carry the invariant fbest = F best. A
--   variant reading only fbest avoids evaluating F twice but must be clamped for unreachable states.
--   Also #1's guard names the unique optimum (problem-specific), although obj_optimality makes it cheap.
--   g z s = if s.1 = bitstringCompl z.val then 0
--           else (M + 1 - W z s) / (M + 1),  W z s := if s.2.1 = true
--                then max (F s.1) (max 0 (min M s.2.2.2.1)) else F s.1
--   state components read: q, isInit, fbest (stored fitness of the [LEARNED] best).
--   R1: identical argument to #1 (W ≤ M by the clamp and F-hi).  R2: W ∈ [0, M] by the clamp and F-lo.
--   R3: adds a min/max clamp of a projection — measurable_tuple compatible.
--   R4: same drift as #1 on reachable states (where fbest = F best ∈ [0,M], so the clamp is inactive);
--      the invariant is still needed, now to show the clamp is inactive and that F q' > fbest is an
--      improvement — no simpler than #1. ε1, pGood1 as in #1.
--   R5: same witness state: W = F 0 = k, g = (n+1)/(n+k+1).
-- 
-- ──────────────── CANDIDATE 3 ────────────────
--   Critique of #1/#2: both ignore the rate [LEARNED] component, which the Stage-0 story says raises
--   the jump probability during stagnation. A potential that rewards a high rate at a stuck state
--   could in principle certify the typical-case gain.
--   g z s = if s.1 = bitstringCompl z.val then 0
--           else (M + 1 - V z s) / (M + 2) + (1 - clampRate(s.2.2.2.2)·(n+4)/2) / (M + 2)^2 · …
--   (a gap term plus a small bonus that shrinks as the rate approaches its ceiling).
--   R1/R2: provable (the bonus is ≥ 0 and small).  R3: fine.
--   R4: FAILS the worsens obligation cheaply: every strict improvement RESETS the rate to the floor,
--      which INCREASES the bonus term; the net drop must then beat the bonus increase, and any
--      non-improving step that is not at the ceiling DECREASES g only by the rate term, making ε1
--      depend on the multiplicative rate growth (≈ c/n per step) — the worst-case ε1·pGood1 is no
--      better than #1 and Worsen becomes non-empty. Rejected on drift/complexity grounds.
--   R5: same witness.
-- 
-- RANKED SHORTLIST (emit to ledger):
--   1. Candidate 1 — cleanest opt-iff (one guard + obj_optimality), no clamp, Worsen = BigWorsen = ∅,
--      ε1 = 1/(n+k+1), pGood1 ≥ (1/(n+2))^k ((n+2)/(n+4))^n, pj1 = (1/(n+2))^n.
--   2. Candidate 2 — same drift, reads stored fbest; needs an extra clamp, no gain.
--   (Candidate 3 fails R4: non-monotone under rate resets.)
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
  if state.1 = bitstringCompl z.val then 0
  else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if state.2.1 = true
           then max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
           else (problemClass n).F z state.1)) / ((n:ℝ) + (param_k:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm1 := max_le a1 b1
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_trans a0 (le_max_left _ _)
  unfold potential1_fun
  split_ifs
  · norm_num
  · apply div_nonneg <;> linarith
  · apply div_nonneg <;> linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_trans a0 (le_max_left _ _)
  unfold potential1_fun
  split_ifs
  · norm_num
  · rw [div_le_one (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧
      (problemClass n).F z x ≤ (n:ℝ) + (param_k:ℝ) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq, obj_optimality]
  constructor
  · intro h
    by_contra hne
    unfold potential1_fun at h
    rw [if_neg hne] at h
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true
        then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
        else (problemClass n).F z s.1) ≤ (n:ℝ) + (param_k:ℝ) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hpos : 0 < ((n:ℝ) + (param_k:ℝ) + 1 -
        (if s.2.1 = true
         then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
         else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1) := by
      apply div_pos <;> linarith
    linarith
  · intro h
    unfold potential1_fun
    rw [if_pos h]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n, (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, 0), ?_⟩
  have hk2 : (2:ℝ) ≤ (param_k:ℝ) := by exact_mod_cast two_le_param_k
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF0 := obj_witness_F_zeros n
  have hne : ¬ (all_zeros_bitstring n = bitstringCompl (problemWitness n).val) := by
    intro h
    have hopt := (obj_optimality n (problemWitness n) (all_zeros_bitstring n)).mpr h
    have h1 := hopt (all_ones_bitstring n)
    rw [hF0, obj_witness_F] at h1
    unfold value_v at h1
    rw [onemax_all_ones] at h1
    rw [if_pos (Or.inr rfl)] at h1
    linarith
  unfold potential1_fun
  dsimp only
  rw [if_neg hne, if_neg Bool.false_ne_true]
  first
    | rw [hF0]
    | (rw [obj_F_eq] at hF0; rw [hF0])
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hFm : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have h1 : Measurable (fun s : Alg1State n => s.1) := measurable_fst
  have hb : Measurable (fun s : Alg1State n => s.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun s : Alg1State n => s.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hS1 : MeasurableSet {s : Alg1State n | s.1 = bitstringCompl z.val} :=
    h1 (measurableSet_singleton _)
  have hS2 : MeasurableSet {s : Alg1State n | s.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hV : Measurable (fun s : Alg1State n =>
      if s.2.1 = true
      then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
      else (problemClass n).F z s.1) :=
    Measurable.ite hS2 ((hFm.comp h1).max (hFm.comp hx)) (hFm.comp h1)
  have hg : Measurable (fun s : Alg1State n =>
      if s.1 = bitstringCompl z.val then (0:ℝ)
      else ((n:ℝ) + (param_k:ℝ) + 1 -
          (if s.2.1 = true
           then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
           else (problemClass n).F z s.1)) / ((n:ℝ) + (param_k:ℝ) + 1)) :=
    Measurable.ite hS1 measurable_const ((measurable_const.sub hV).div_const _)
  exact hg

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
-- Notation (fixed z : (problemClass n).Instances; F := (problemClass n).F z; k := (param_k:ℝ);
-- M := (n:ℝ) + k; opt := bitstringCompl z.val).
--   V z s := if s.2.1 = true then max (F s.1) (F s.2.2.1) else F s.1        ("held value")
--   next s u := algorithm1_step n (u, s, F (algorithm1_query n s))           (the ReachableWith step)
--   q' s u := algorithm1_query n (next s u)  = xorBitstring (best' s) (mask s u)
--   best' s := if s.2.1 = true then (if F s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1
--   rate' s := if s.2.1 = true then (if F s.1 > s.2.2.2.1 then 1/(n+2)
--              else min (2/(n+4)) (s.2.2.2.2 * (1 + 1/n))) else 1/(n+2)
--   ps s := fun _ : Fin n => ENNReal.ofReal (min (2/(n+4)) (max (1/(n+2)) (rate' s)))
--   mask s u := rand_bits_of_rand2_vec n (ps s) u
--   c s := (ps s i).toReal = min (2/(n+4)) (max (1/(n+2)) (rate' s)) ∈ [1/(n+2), 2/(n+4)]  (all i).
-- 
-- 1. RECALL.
--    g z s = potential1_fun n z s
--          = if s.1 = opt then 0 else (M + 1 - V z s) / (M + 1).
--    [LEARNED] component read by g: bestSoFar s.2.2.1 (through F), together with the query s.1.
--    Sampler: per-bit rand_bits_of_rand2_vec n (ps s) with a CONSTANT-across-bits clamped rate,
--    composed as xorBitstring (best' s) (mask s u).
-- 
--    KEY REACHABLE INVARIANT (proved once by induction on ReachableWith, used in 10f/10g/10h/10i):
--      (INV) ReachableWith F (algorithm1 n) s → (s.2.1 = true → s.2.2.2.1 = F s.2.2.1).
--      base: init has s.2.1 = false. next: s' = next s u has s'.2.1 = true and
--      s'.2.2.2.1 = (if s.2.1 then (if F s.1 > fx then F s.1 else fx) else F s.1) while
--      s'.2.2.1 = best' s in the same branch pattern; the middle branch uses IH (fx = F best).
--    Consequence (HELD): for reachable s, F (best' s) = V z s.
--      (isInit ∧ F q > fbest: best' = q and F q > F best so V = F q; isInit ∧ ¬: best' = best,
--       F q ≤ F best, V = F best; ¬isInit: best' = q, V = F q.)
--    Range facts (F-lo) 0 ≤ F x, (F-hi) F x ≤ M (already proved inside 9b/9c; re-prove as `have`).
-- 
-- 2. GOOD SET AND ε1.
--    Good1 n z s = {u | V z s + 1 ≤ F (q' s u) ∨ q' s u = opt}
--      (written with next/algorithm1_query exactly as above, so it is literally a condition on
--       algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))).)
--    ε1 n = 1 / ((n:ℝ) + (param_k:ℝ) + 1)
--    WHY (pointwise, for every s with 0 < g z s — reachability NOT even needed here):
--      0 < g z s forces s.1 ≠ opt (else g = 0), so g z s = (M+1-V z s)/(M+1).
--      Let s' = next s u. If q' = opt then g z s' = 0 (if_pos) and g z s − ε1 = (M − V z s)/(M+1) ≥ 0
--      by (F-hi) on both entries of V. Otherwise g z s' = (M+1-V z s')/(M+1) and, since s'.2.1 = true,
--      V z s' = max (F q') (F s'.2.2.1) ≥ F q' ≥ V z s + 1, so
--      g z s' ≤ (M − V z s)/(M+1) = g z s − ε1.
--    Worst case: every non-optimal state needs a strict increase of the held value by a whole unit;
--    ε1 is uniform, there is no worse case.
-- 
-- 3. pGood1.
--    pGood1 n = (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
--    Computation, for every REACHABLE s with 0 < g z s (so s.1 ≠ opt):
--      Let b = best' s, y = xorBitstring b z.val, j = onemax y. By (HELD), F b = V z s.
--      We exhibit ONE target mask t with {ω | mask s (rand (t+1) ω) = t} ⊆ Good1 and weight(t) ≤ k:
--      CASE A (j < ((n - param_k : ℕ):ℝ), slope region). Since j < n, y ≠ all_ones
--        (onemax_eq_n_iff), so ∃ i, getBit y i = false (bitstring_ext_iff). Target point
--        b₁ := flipBit b i, mask t := xorBitstring b b₁ (getBit t m = decide (m = i), weight 1).
--        xor_flipBit gives xorBitstring b₁ z.val = flipBit y i, whose onemax is j + 1
--        (onemax counts true bits; the flipped bit goes false→true — a TRUE-BUT-NOT-GIVEN fact to prove
--        from the definition of onemax). Both j and j+1 are ≤ (n-k:ℕ), so both are in the first
--        value_v branch: F b₁ = k + j + 1 = F b + 1 = V z s + 1 → left disjunct.
--      CASE B (j ≥ ((n - param_k : ℕ):ℝ): local optimum, gap region, or already-optimal best —
--        including the truncated case n < k where (n-k:ℕ) = 0). Target point opt, mask
--        t := xorBitstring b opt; getBit t m = ! getBit y m, so weight(t) = n − j ≤ n − (n−k:ℕ) ≤ k.
--        q' = xorBitstring b t = opt (xor_bitstring_xxy) → right disjunct.
--      Probability (prob_rand_bits_vec_of_unif3_toReal with hps from the clamp):
--        μ{mask = t}.toReal = ∏ m, (if getBit t m then c else 1 − c)
--          ≥ (1/(n+2))^w · (1 − 2/(n+4))^(n−w)       (c ≥ 1/(n+2), 1−c ≥ 1 − 2/(n+4) = (n+2)/(n+4))
--          ≥ (1/(n+2))^k · (1 − 2/(n+4))^n            (w ≤ k, both bases in (0,1])
--          ≥ (1/(n+2))^k · exp(−2)                    (exp_neg_le_pow_one_sub_inv with r = (n+4)/2,
--                                                      m = n: exp(−2n/(n+2)) ≤ (1−2/(n+4))^n, and
--                                                      exp(−2) ≤ exp(−2n/(n+2)) by monotonicity)
--        then measure_mono (subset) transfers it to Good1 (finite measure, toReal monotone).
--      The minimum is attained at the LOCAL OPTIMUM j = n−k (w = k) — the only improvement is the
--      k-bit jump — and, when n < k, at best'⊕z = 0 (w = n ≤ k). Rate increase does not help the worst
--      case (the reset rate is reachable there); the bound uses only the clamp floor/ceiling.
-- 
-- 4. NEGATIVE SETS.
--    Can g increase from a reachable non-optimal s? NO.
--      Worsen1 n z s = ∅, BigWorsen1 n z s = ∅.
--    One-line fact for 10g: "a draw that increases g would contradict V z (next s u) ≥ V z s", which
--    holds because s'.2.1 = true and V z s' = max (F q') (F (best' s)) ≥ F (best' s) = V z s (HELD, needs
--    INV via reachableState? NO — INV is proved directly on ReachableWith), and g z s' is either 0 or
--    (M+1−V z s')/(M+1) ≤ (M+1−V z s)/(M+1) = g z s.
-- 
-- 5. JUMP SET AND pj1.
--    Jump1 n z s = {u | q' s u = opt}   (i.e. algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s))) = bitstringCompl z.val)
--    pj1 n = (1 / ((n:ℝ) + 2)) ^ (n:ℕ)        0 < pj1 < 1 since 0 < 1/(n+2) ≤ 1/3 and n ≥ 1.
--    Every u ∈ Jump1: g z (next s u) = 0 by the `if_pos` branch of potential1_fun (the new state's
--      query component IS q'). No reachability needed.
--    Mass ≥ pj1 at EVERY reachable s (no g>0 guard needed, F2 respected): Jump1 ⊇ {ω | mask = t} with
--      t := xorBitstring (best' s) opt, and every per-bit factor is ≥ 1/(n+2): true bits give c ≥ 1/(n+2),
--      false bits give 1−c ≥ (n+2)/(n+4) ≥ 1/(n+2). So ∏ ≥ (1/(n+2))^n. Uniform over ALL states in fact
--      (the clamp is at the point of use), so no invariant is needed.
-- 
-- 6. SPEEDUP CERTIFICATE (vs algorithm0: ε0 n = 1, pGood0 n = (1/2)^n).
--    ε1 n * pGood1 n = exp(−2) / (((n:ℝ) + k + 1) * ((n:ℝ) + 2)^param_k).
--    δ = 1. Need 2 · (1/2)^n < exp(−2) / ((n+k+1)(n+2)^k), i.e.
--        2·e²·(n+k+1)·(n+2)^k < 2^n.
--    Symbolic argument: for n ≥ k + 2, n+k+1 ≤ 2n and n+2 ≤ 2n, so LHS ≤ e²·2^(k+2)·n^(k+1). Since
--    n^(k+1) / 2^n → 0 (Mathlib `tendsto_pow_const_div_const_pow_of_one_lt (k+1) one_lt_two`), there is
--    N with e²·2^(k+2)·n^(k+1) < 2^n for all n ≥ N; take n0 := max N (k+2). This IS "polynomial beats
--    exponential": do it with the Filter.Tendsto / eventually_atTop route (no explicit induction),
--    giving n0 existentially (it depends on the opaque constant k). For orientation: k = 2 needs
--    2e²(n+3)(n+2)² < 2^n, true from n = 20 on (n=20: 2·7.39·23·484 ≈ 1.65e5 < 1.05e6; n=17 fails:
--    ≈ 1.1e5 > 1.3e5? 2·7.39·20·361 ≈ 1.07e5 < 1.31e5 holds; n=15: 2·7.39·18·289 ≈ 7.7e4 > 3.3e4
--    fails) — crossover ≈ 16–17 for k = 2, growing like (k+1)·log₂ n in general. ∀n is FALSE (small n).
--    HONESTY: the certificate needs n > n0(k); at small n (in particular n ≤ k) algorithm1 is worse than
--    random search in this worst-case framework.
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good1 and Jump1 — preimages under the measurable map q ↦ (algorithm1_query n
--      (algorithm1_step n (q.2, q.1, F (algorithm1_query n q.1)))) (algorithm1_step_meas ∘ measurable
--      prod of snd, fst, (F-measurable ∘ query_meas ∘ fst)); Jump1 is idiom (ii)-like (preimage of the
--      singleton {opt}); Good1 is `measurableSet_le` of two measurable real maps ∪ that singleton
--      preimage (MeasurableSet.union). Worsen1/BigWorsen1: idiom (i) `MeasurableSet.const False` /
--      MeasurableSet.empty.
--    10f (improves): NO invariant needed (argument in 2 is pointwise and uses only F-hi).
--    10g (worsens/bigworsens with ∅, jumps): worsens needs INV (induction on ReachableWith directly,
--      not via reachableState_of_reachableWith); jumps is pointwise.
--    10h (Good1 mass): prob_rand_bits_vec_of_unif3_toReal with hps i = ⟨ENNReal.toReal_nonneg,
--      toReal of ofReal(min (2/(n+4)) _) ≤ 2/(n+4) ≤ 1⟩; plus INV/HELD, the CASE A/B split, a
--      onemax-of-flipBit lemma and a weight count, then exp_neg_le_pow_one_sub_inv.
--    10i (Jump1 mass): same probability lemma; each factor ≥ 1/(n+2) via the clamp; Finset.prod_le_prod
--      against the constant 1/(n+2); no invariant (uniform over all states).
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + (param_k:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)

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
  have hA : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have h0 : (0:ℝ) ≤ 1 / (((n:ℕ):ℝ) + 2) := by positivity
  have h1 : 1 / (((n:ℕ):ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hne : (n:ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp n.pos
  first
    | exact pow_lt_one h0 h1 hne
    | exact pow_lt_one₀ h0 h1 hne
    | exact lt_of_le_of_lt (pow_le_of_le_one h0 h1.le hne) h1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * pGood0 n) < ε1 n * pGood1 n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (param_k + 1) (by norm_num : (1:ℝ) < 2)
  have hc : (0:ℝ) < 1 / (4 * Real.exp 2 * 2 ^ param_k) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hc)
  refine ⟨1, by norm_num, ⟨N + param_k + 2, by omega⟩, ?_⟩
  intro n hn
  have hm : N + param_k + 2 < (n:ℕ) := by
    first
      | exact hn
      | exact PNat.coe_lt_coe.mpr hn
      | exact_mod_cast hn
  have hkey : ε0 n * pGood0 n = (1/2:ℝ) ^ (n:ℕ) := by
    unfold ε0 pGood0
    try simp only [one_mul, mul_one]
    try unfold p0
    try unfold punif_n
    first
      | simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow, one_div]
      | (simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv]; ring)
      | (rw [ENNReal.toReal_pow]; norm_num)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_pow]; norm_num)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_pow]; simp [one_div_pow])
      | norm_num [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow]
      | (simp [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv, inv_pow, one_div,
          Fintype.card_vector])
      | rfl
  rw [hkey]
  unfold ε1 pGood1
  set A : ℝ := ((n:ℕ):ℝ) with hAdef
  set K : ℝ := ((param_k:ℕ):ℝ) with hKdef
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hAge : K + 3 ≤ A := by
    have : param_k + 3 ≤ (n:ℕ) := by omega
    have h' : ((param_k + 3 : ℕ) : ℝ) ≤ ((n:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hA0 : 0 < A := by linarith
  have hA2 : A + 2 ≤ 2 * A := by linarith
  have hAK : A + K + 1 ≤ 2 * A := by linarith
  -- polynomial beats exponential, from the limit
  have h1 := hN (n:ℕ) (by omega)
  have h2m : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  have h1' : A ^ (param_k + 1) < 1 / (4 * Real.exp 2 * 2 ^ param_k) * 2 ^ (n:ℕ) :=
    (div_lt_iff h2m).mp h1
  have hX : (0:ℝ) < 4 * Real.exp 2 * 2 ^ param_k := by positivity
  have h2 : A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) < 2 ^ (n:ℕ) := by
    calc A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k)
        < 1 / (4 * Real.exp 2 * 2 ^ param_k) * 2 ^ (n:ℕ) * (4 * Real.exp 2 * 2 ^ param_k) :=
          mul_lt_mul_of_pos_right h1' hX
      _ = 2 ^ (n:ℕ) := by field_simp
  have hle : (A + K + 1) * (A + 2) ^ param_k ≤ (2 * A) * ((2:ℝ) ^ param_k * A ^ param_k) := by
    rw [← mul_pow]
    exact mul_le_mul hAK (pow_le_pow_left (by linarith) hA2 param_k) (by positivity) (by positivity)
  have heq : 2 * Real.exp 2 * ((2 * A) * ((2:ℝ) ^ param_k * A ^ param_k))
      = A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) := by ring
  have hP : 0 < (A + K + 1) * (A + 2) ^ param_k := by positivity
  have main : 2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k) < 2 ^ (n:ℕ) := by
    have he : 0 < 2 * Real.exp 2 := by positivity
    calc 2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k)
        ≤ 2 * Real.exp 2 * ((2 * A) * ((2:ℝ) ^ param_k * A ^ param_k)) :=
          mul_le_mul_of_nonneg_left hle he.le
      _ = A ^ (param_k + 1) * (4 * Real.exp 2 * 2 ^ param_k) := heq
      _ < 2 ^ (n:ℕ) := h2
  have hE : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hL : (1 + 1) * (1/2:ℝ) ^ (n:ℕ) = 2 / 2 ^ (n:ℕ) := by
    rw [one_div_pow]; ring
  have hR : 1 / (A + K + 1) * ((1 / (A + 2)) ^ param_k * Real.exp (-2))
      = Real.exp (-2) / ((A + K + 1) * (A + 2) ^ param_k) := by
    rw [one_div_pow]
    field_simp
  rw [hL, hR, div_lt_div_iff h2m hP]
  have h3 : Real.exp (-2) * (2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k))
      = 2 * ((A + K + 1) * (A + 2) ^ param_k) := by
    calc Real.exp (-2) * (2 * Real.exp 2 * ((A + K + 1) * (A + 2) ^ param_k))
        = 2 * ((A + K + 1) * (A + 2) ^ param_k) * (Real.exp (-2) * Real.exp 2) := by ring
      _ = 2 * ((A + K + 1) * (A + 2) ^ param_k) := by rw [hE, mul_one]
  have h4 := mul_lt_mul_of_pos_left main (Real.exp_pos (-2))
  linarith

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ((if s.2.1 = true
          then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1)
          else (problemClass n).F z s.1) + 1
        ≤ (problemClass n).F z
            ((algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))))
      ∨ (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = bitstringCompl z.val }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = bitstringCompl z.val }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have pm : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      {f : α → β} {g : α → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro α β γ _ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hF : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm1_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) :=
    (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp hΦ)
  have h1 : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := measurable_fst.comp measurable_fst
  have hb : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hx : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hS : MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.1.2.1 = true} := hb (measurableSet_singleton true)
  have hV : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (if q.1.2.1 = true
       then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1)
       else (problemClass n).F z q.1.1) + 1) :=
    (Measurable.ite hS ((hF.comp h1).max (hF.comp hx)) (hF.comp h1)).add measurable_const
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} =
      {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (if q.1.2.1 = true
          then max ((problemClass n).F z q.1.1) ((problemClass n).F z q.1.2.2.1)
          else (problemClass n).F z q.1.1) + 1
        ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step
            (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))))} ∪
      {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | (algorithm1 n).query ((algorithm1 n).step
            (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) = bitstringCompl z.val} := by
    ext q
    rfl
  rw [hset]
  exact MeasurableSet.union (measurableSet_le hV (hF.comp hnext)) (hnext (measurableSet_singleton _))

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
  have pm : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      {f : α → β} {g : α → γ},
      Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
    intro α β γ _ _ _ f g hf hg
    first
      | exact hf.prod_mk hg
      | exact hf.prodMk hg
  have hF : Measurable ((problemClass n).F z) := by
    first
      | exact (problemClass n).measurable z
      | exact measurable_from_top
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1))) :=
    pm measurable_snd (pm measurable_fst (hF.comp ((algorithm1_query_meas n).comp measurable_fst)))
  have hnext : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) :=
    (algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp hΦ)
  exact hnext (measurableSet_singleton _)

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s _ hpos u hu
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  rw [hg] at hpos
  rw [hg, hg]
  have hu' : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) ∨ (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val := hu
  clear hu
  have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
  generalize hs' : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) = s' at hu' hinit ⊢
  have hsne : ¬ s.1 = bitstringCompl z.val := by
    intro h
    unfold potential1_fun at hpos
    rw [if_pos h] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
    split_ifs
    · exact max_le a1 b1
    · exact a1
  have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
    unfold potential1_fun
    rw [if_neg hsne]
  rw [hgs]
  unfold ε1
  by_cases hq : s'.1 = bitstringCompl z.val
  · have h0 : potential1_fun n z s' = 0 := by
      unfold potential1_fun
      rw [if_pos hq]
    rw [h0]
    have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        = (((n:ℝ) + (param_k:ℝ)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
    rw [he]
    exact div_nonneg (by linarith) hD.le
  · have hup : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z s'.1 := by
      rcases hu' with h | h
      · exact h
      · exact absurd h hq
    obtain ⟨c0, c1⟩ := hF s'.1
    obtain ⟨d0, d1⟩ := hF s'.2.2.1
    have hgs' : potential1_fun n z s' = (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hq, if_pos hinit]
    rw [hgs']
    have hm : (problemClass n).F z s'.1 ≤ (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) := le_max_left _ _
    have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - 1 / ((n:ℝ) + (param_k:ℝ) + 1)
        - (((n:ℝ) + (param_k:ℝ)) + 1 - (max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1))) / (((n:ℝ) + (param_k:ℝ)) + 1) = ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
    have hnn : 0 ≤ ((max ((problemClass n).F z s'.1) ((problemClass n).F z s'.2.2.1)) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) - 1) / (((n:ℝ) + (param_k:ℝ)) + 1) := div_nonneg (by linarith) hD.le
    linarith

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  -- reachable invariant: once initialised, the stored fitness is the true fitness of the stored best
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- monotonicity: from a reachable non-optimal state the potential never increases
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → 0 < potential1_fun n z s →
      ∀ u, potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ potential1_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential1_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hsne]
    have e2 : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc]
          exact max_le (le_refl _) (by rw [← hi]; exact le_of_lt hc)
        · rw [if_neg hc]
          exact max_le (by rw [← hi]; exact not_lt.mp hc) (le_refl _)
      · rw [if_neg hb, if_neg hb]
    have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
        unfold potential1_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential1_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  exact absurd hlt (not_lt.mpr (mono s hr hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ ((n:ℝ) + (param_k:ℝ)) := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    have h0 := onemax_lb (xorBitstring x z.val)
    have h1 := onemax_ub (xorBitstring x z.val)
    split_ifs <;> constructor <;> linarith
  have hD : (0:ℝ) < ((n:ℝ) + (param_k:ℝ)) + 1 := by linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  -- reachable invariant: once initialised, the stored fitness is the true fitness of the stored best
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- monotonicity: from a reachable non-optimal state the potential never increases
  have mono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → 0 < potential1_fun n z s →
      ∀ u, potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ potential1_fun n z s := by
    intro s hr hpos u
    have hsne : ¬ s.1 = bitstringCompl z.val := by
      intro h
      unfold potential1_fun at hpos
      rw [if_pos h] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨a0, a1⟩ := hF s.1
    obtain ⟨b0, b1⟩ := hF s.2.2.1
    have hV : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ ((n:ℝ) + (param_k:ℝ)) := by
      split_ifs
      · exact max_le a1 b1
      · exact a1
    have hgs : potential1_fun n z s = (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
      unfold potential1_fun
      rw [if_neg hsne]
    have e2 : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
    have held : (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) ≤ (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 := by
      rw [e2]
      by_cases hb : s.2.1 = true
      · have hi := inv s hr hb
        rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc]
          exact max_le (le_refl _) (by rw [← hi]; exact le_of_lt hc)
        · rw [if_neg hc]
          exact max_le (by rw [← hi]; exact not_lt.mp hc) (le_refl _)
      · rw [if_neg hb, if_neg hb]
    have hinit : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.1 = true := rfl
    rw [hgs]
    by_cases hq : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val
    · have h0 : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
        unfold potential1_fun
        rw [if_pos hq]
      rw [h0]
      exact div_nonneg (by linarith) hD.le
    · have hgs' : potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          = (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by
        unfold potential1_fun
        rw [if_neg hq, if_pos hinit]
      rw [hgs']
      have hm : (problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1 ≤ max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) := le_max_right _ _
      have he : (((n:ℝ) + (param_k:ℝ)) + 1 - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) - (((n:ℝ) + (param_k:ℝ)) + 1 - max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1)) / (((n:ℝ) + (param_k:ℝ)) + 1)
          = (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) := by ring
      have hnn : 0 ≤ (max ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1) ((problemClass n).F z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1) - (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1)) / (((n:ℝ) + (param_k:ℝ)) + 1) :=
        div_nonneg (by linarith) hD.le
      linarith
  intro s hr hpos u hlt
  rw [hg, hg] at hlt
  rw [hg] at hpos
  have heps : 0 < ε1 n := by
    unfold ε1
    positivity
  have hm := mono s hr hpos u
  exfalso
  linarith

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s _ u hu
  have hu' : ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1 = bitstringCompl z.val := hu
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  rw [hg]
  unfold potential1_fun
  rw [if_pos hu']

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s hr hpos
  have hk : (0:ℝ) ≤ (param_k:ℝ) := Nat.cast_nonneg _
  have hk2 : 2 ≤ param_k := two_le_param_k
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  -- onemax counts the true bits
  have O1 : ∀ x : Bitstring n,
      onemax x = ((Finset.univ.filter (fun m => getBit x m = true)).card : ℝ) := by
    intro x
    unfold onemax
    first
      | rw [Finset.natCast_card_filter]
      | (rw [Finset.card_filter]; push_cast)
    apply Finset.sum_congr rfl
    intro i _
    rcases Bool.eq_false_or_eq_true (getBit x i) with h | h <;> simp [h, bool_to_real]
  -- reachable invariant
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      have h0 : ((algorithm1 n).init rand).2.1 = false := rfl
      rw [h0] at h
      cases h
    | @next s rand _ ih =>
      intro _
      have e1 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then (problemClass n).F z s.1 else s.2.2.2.1)
             else (problemClass n).F z s.1) := rfl
      have e2 : ((algorithm1 n).step (rand, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
          = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := rfl
      rw [e1, e2]
      by_cases hb : s.2.1 = true
      · rw [if_pos hb, if_pos hb]
        by_cases hc : (problemClass n).F z s.1 > s.2.2.2.1
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc]
          exact ih hb
      · rw [if_neg hb, if_neg hb]
  -- the parent B and the clamped rate c used by this step (independent of the draw)
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (s.2.2.2.2 * (1 + 1 / (n:ℝ)))) else 1 / ((n:ℝ) + 2))) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    refine le_min ?_ (le_max_left _ _)
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 4) := by
    rw [hc]
    exact min_le_left _ _
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h24 : 2 / ((n:ℝ) + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    linarith
  -- held value equals the fitness of the parent
  have held : (problemClass n).F z B = (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) := by
    rw [hB]
    by_cases hb : s.2.1 = true
    · have hi := inv s hr hb
      rw [if_pos hb, if_pos hb]
      by_cases hcc : (problemClass n).F z s.1 > s.2.2.2.1
      · rw [if_pos hcc]
        exact (max_eq_left (by rw [← hi]; exact le_of_lt hcc)).symm
      · rw [if_neg hcc]
        exact (max_eq_right (by rw [← hi]; exact not_lt.mp hcc)).symm
    · rw [if_neg hb, if_neg hb]
  -- the measure is finite (total mass 1)
  have hbox : {ω | rand 0 ω ∈ randBox ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)}
      = Set.univ := by
    ext ω
    simp [randBox]
  have huniv : μ Set.univ = 1 := by
    have h1 := h_rand.2.2 0 ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)
    rw [hbox] at h1
    rw [h1]
    simp
  have hfin : ∀ S : Set Ω, μ S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  -- product lower bound for any mask of weight ≤ k
  have prodbound : ∀ T : Bitstring n,
      (Finset.univ.filter (fun m => getBit T m = true)).card ≤ param_k →
      pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro T hw
    have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
    have ha1 : 1 / ((n:ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hb0 : (0:ℝ) ≤ 1 - 2 / ((n:ℝ) + 4) := by linarith
    have hb1 : 1 - 2 / ((n:ℝ) + 4) ≤ 1 := by
      have : (0:ℝ) ≤ 2 / ((n:ℝ) + 4) := by positivity
      linarith
    have h1 : ∏ m : Fin n, (if getBit T m = true then 1 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 4))
        ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
      apply Finset.prod_le_prod
      · intro m _
        split_ifs
        · exact ha0
        · exact hb0
      · intro m _
        split_ifs
        · exact hca
        · linarith
    have h2 : ∏ m : Fin n, (if getBit T m = true then 1 / ((n:ℝ) + 2) else 1 - 2 / ((n:ℝ) + 4))
        = (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h3 : (1 / ((n:ℝ) + 2)) ^ param_k
        ≤ (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card :=
      pow_le_pow_of_le_one ha0 ha1 hw
    have hw' : (Finset.univ.filter (fun m => ¬ getBit T m = true)).card ≤ (n:ℕ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun m => ¬ getBit T m = true)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have h4 : (1 - 2 / ((n:ℝ) + 4)) ^ (n:ℕ)
        ≤ (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
      pow_le_pow_of_le_one hb0 hb1 hw'
    have hr1 : (1:ℝ) < ((n:ℝ) + 4) / 2 := by linarith
    have hx := exp_neg_le_pow_one_sub_inv (((n:ℝ) + 4) / 2) hr1 (n:ℕ)
    rw [one_div_div] at hx
    have hle2 : ((n:ℕ):ℝ) / (((n:ℝ) + 4) / 2 - 1) ≤ 2 := by
      rw [div_le_iff (by linarith)]
      linarith
    have h5 : Real.exp (-2) ≤ (1 - 2 / ((n:ℝ) + 4)) ^ (n:ℕ) :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hx
    unfold pGood1
    calc (1 / ((n:ℝ) + 2)) ^ param_k * Real.exp (-2)
        ≤ (1 / ((n:ℝ) + 2)) ^ (Finset.univ.filter (fun m => getBit T m = true)).card
          * (1 - 2 / ((n:ℝ) + 4)) ^ (Finset.univ.filter (fun m => ¬ getBit T m = true)).card :=
          mul_le_mul h3 (le_trans h5 h4) (Real.exp_pos _).le (pow_nonneg ha0 _)
      _ = _ := h2.symm
      _ ≤ _ := h1
  -- complement bits
  have hcb_bit : ∀ m, getBit (bitstringCompl z.val) m = !getBit z.val m := by
    intro m
    have h := congrArg (fun w => getBit w m) (xor_complement z.val)
    simp only [getBit_xorBitstring, all_ones_bitstring_i] at h
    revert h
    generalize getBit (bitstringCompl z.val) m = p
    generalize getBit z.val m = q
    cases p <;> cases q <;> simp
  -- the combinatorial core: an improving (or optimal) target of weight ≤ k
  have hex : ∃ T : Bitstring n,
      ((if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z (xorBitstring B T) ∨ xorBitstring B T = bitstringCompl z.val) ∧
      pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    have hsplit := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin n))) (fun m => getBit (xorBitstring B z.val) m = true)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    by_cases hj : onemax (xorBitstring B z.val) < (((n:ℕ) - param_k : ℕ) : ℝ)
    · -- CASE A: slope region, flip one wrong bit
      have hjc : (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
          < (n:ℕ) - param_k := by
        rw [O1] at hj
        exact_mod_cast hj
      obtain ⟨i, hi⟩ : ∃ i, getBit (xorBitstring B z.val) i = false := by
        by_contra hne
        push_neg at hne
        have hall : Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)
            = Finset.univ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases h : getBit (xorBitstring B z.val) m
          · exact absurd h (hne m)
          · rfl
        rw [hall, Finset.card_univ, Fintype.card_fin] at hjc
        omega
      refine ⟨xorBitstring B (flipBit B i), ?_, ?_⟩
      · left
        rw [xor_bitstring_xxy, held.symm, obj_F_eq, obj_F_eq, xor_flipBit]
        have hfl : Finset.univ.filter (fun m => getBit (flipBit (xorBitstring B z.val) i) m = true)
            = insert i (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hm : m = i
          · subst hm
            rw [getBit_flipBit_same, hi]
            simp
          · rw [getBit_flipBit_ne _ i m (Ne.symm hm)]
            simp [hm]
        have hnotin : i ∉ Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true) := by
          intro hmem
          rw [Finset.mem_filter, hi] at hmem
          exact Bool.false_ne_true hmem.2
        have hcard : (Finset.univ.filter
            (fun m => getBit (flipBit (xorBitstring B z.val) i) m = true)).card
            = (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card + 1 := by
          rw [hfl]
          first
            | exact Finset.card_insert_of_not_mem hnotin
            | exact Finset.card_insert_of_notMem hnotin
        unfold value_v
        rw [O1, O1, hcard]
        have hle1 : (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
            + 1 : ℕ) : ℝ) ≤ (((n:ℕ) - param_k : ℕ) : ℝ) := by
          exact_mod_cast hjc
        have hle0 : (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
            : ℕ) : ℝ) ≤ (((n:ℕ) - param_k : ℕ) : ℝ) := by
          have : (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card
              ≤ (n:ℕ) - param_k := le_of_lt hjc
          exact_mod_cast this
        rw [if_pos (Or.inl hle1), if_pos (Or.inl hle0)]
        push_cast
        linarith
      · apply prodbound
        have hfilt : Finset.univ.filter (fun m => getBit (xorBitstring B (flipBit B i)) m = true)
            = {i} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [getBit_xorBitstring]
          by_cases hm : m = i
          · subst hm
            rw [getBit_flipBit_same]
            simp
          · rw [getBit_flipBit_ne B i m (Ne.symm hm)]
            simp [hm]
        rw [hfilt, Finset.card_singleton]
        omega
    · -- CASE B: jump straight to the optimum (weight n - onemax ≤ k)
      refine ⟨xorBitstring B (bitstringCompl z.val), Or.inr (xor_bitstring_xxy _ _), ?_⟩
      apply prodbound
      have hfilt : Finset.univ.filter
          (fun m => getBit (xorBitstring B (bitstringCompl z.val)) m = true)
          = Finset.univ.filter (fun m => ¬ getBit (xorBitstring B z.val) m = true) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [getBit_xorBitstring, getBit_xorBitstring, hcb_bit]
        generalize getBit B m = p
        generalize getBit z.val m = q
        cases p <;> cases q <;> simp
      rw [hfilt]
      have hj' : (((n:ℕ) - param_k : ℕ) : ℝ)
          ≤ (((Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card : ℕ) : ℝ) := by
        rw [← O1]
        exact not_lt.mp hj
      have hj'' : (n:ℕ) - param_k
          ≤ (Finset.univ.filter (fun m => getBit (xorBitstring B z.val) m = true)).card := by
        exact_mod_cast hj'
      omega
  obtain ⟨T, hT1, hT2⟩ := hex
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Good1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (if s.2.1 = true then max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) else (problemClass n).F z s.1) + 1 ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s)))) ∨ (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val
    rw [hq, hω']
    exact hT1
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  calc pGood1 n ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hT2
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ pGood1 n := by
    unfold pGood1
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; linarith)
    | (simp only [measure_empty, ENNReal.toReal_zero]; linarith)
    | (simp; linarith)
    | simp

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := rfl
  rw [h]
  have hp : 0 ≤ ε1 n * (pGood1 n / 4) := by
    unfold ε1 pGood1
    positivity
  first
    | (simp only [measure_empty, ENNReal.zero_toReal]; exact hp)
    | (simp only [measure_empty, ENNReal.toReal_zero]; exact hp)
    | (simp; unfold ε1 pGood1; positivity)
    | simp

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  obtain ⟨B, hB⟩ : ∃ B : Bitstring n, B = (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1) else s.1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (2 / ((n:ℝ) + 4)) (max (1 / ((n:ℝ) + 2)) (if s.2.1 = true then (if (problemClass n).F z s.1 > s.2.2.2.1 then 1 / ((n:ℝ) + 2) else min (2 / ((n:ℝ) + 4)) (s.2.2.2.2 * (1 + 1 / (n:ℝ)))) else 1 / ((n:ℝ) + 2))) := ⟨_, rfl⟩
  have hq : ∀ u, (algorithm1 n).query ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      = xorBitstring B (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) u) := by
    intro u
    rw [hB, hc]
    rfl
  have hca : 1 / ((n:ℝ) + 2) ≤ c := by
    rw [hc]
    refine le_min ?_ (le_max_left _ _)
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith
  have hcb : c ≤ 2 / ((n:ℝ) + 4) := by
    rw [hc]
    exact min_le_left _ _
  have hc0 : 0 ≤ c := le_trans (by positivity) hca
  have h24 : 2 / ((n:ℝ) + 4) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hc_toReal : (ENNReal.ofReal c).toReal = c := ENNReal.toReal_ofReal hc0
  have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal c) i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    show (ENNReal.ofReal c).toReal ≤ 1
    rw [hc_toReal]
    linarith
  have hbox : {ω | rand 0 ω ∈ randBox ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)}
      = Set.univ := by
    ext ω
    simp [randBox]
  have huniv : μ Set.univ = 1 := by
    have h1 := h_rand.2.2 0 ∅ (fun _ => ⟨0, ⟨le_refl 0, zero_le_one⟩⟩) (fun _ => true)
    rw [hbox] at h1
    rw [h1]
    simp
  have hfin : ∀ S : Set Ω, μ S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  -- every per-bit factor is at least 1/(n+2)
  have ha0 : (0:ℝ) ≤ 1 / ((n:ℝ) + 2) := by positivity
  have hsmall1 : 1 / ((n:ℝ) + 2) ≤ 1 / 3 := by
    rw [div_le_div_iff (by positivity) (by norm_num)]
    linarith
  have hsmall2 : 2 / ((n:ℝ) + 4) ≤ 2 / 5 := by
    rw [div_le_div_iff (by positivity) (by norm_num)]
    linarith
  have hfac : ∀ T : Bitstring n,
      (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
    intro T
    have h1 : ∏ _m : Fin n, (1 / ((n:ℝ) + 2))
        ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := by
      apply Finset.prod_le_prod
      · intro m _
        exact ha0
      · intro m _
        split_ifs
        · exact hca
        · linarith
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  set T : Bitstring n := xorBitstring B (bitstringCompl z.val) with hT
  have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}
      ⊆ {ω | rand (t+1) ω ∈ Jump1 n z s} := by
    intro ω hω
    have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T := hω
    show (algorithm1 n).query ((algorithm1 n).step (rand (t+1) ω, s, (problemClass n).F z ((algorithm1 n).query s))) = bitstringCompl z.val
    rw [hq, hω', hT, xor_bitstring_xxy]
  have hprob := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal c) hps rand h_rand (t+1) T
  simp only [hc_toReal] at hprob
  unfold pj1
  calc (1 / ((n:ℝ) + 2)) ^ (n:ℕ) ≤ ∏ m : Fin n, (if getBit T m = true then c else 1 - c) := hfac T
    _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal c) (rand (t+1) ω) = T}).toReal :=
        hprob.symm
    _ ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal :=
        ENNReal.toReal_mono (hfin _) (measure_mono hsub)

-- ==================== Stage 27 ====================
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  exact runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1
    h_rand.2.1
    (problemClass n) z (algorithm1 n) (potential1 n)
    (ε1 n) (pGood1 n)
    (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
    (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
    (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
    (Good1_improves n n_gt_two z)
    (Worsen1_worsens n n_gt_two z)
    (BigWorsen1_bigworsens n n_gt_two z)
    (Jump1_jumps n n_gt_two z)
    (pj1 n) (pj1_pos n n_gt_two) (pj1_lt_one n n_gt_two)
    (Good1_mass n n_gt_two z rand h_rand)
    (Worsen1_mass n n_gt_two z rand h_rand)
    (BigWorsen1_mass n n_gt_two z rand h_rand)
    (Jump1_mass n n_gt_two z rand h_rand)
