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


-- You are formally verifying properties of algorithm1 on a class of maximisation problems over
-- bitstrings in Lean 4. The algorithm definitions are fixed for this iteration; your task is to prove
-- the property stated in each @task block. The baseline algorithm0, available API, and proof cookbook
-- follow.
-- 
-- THE PROBLEM CLASS IS A PARAMETER OF THIS PIPELINE. It is named `problemClass n` throughout, and
-- everything you may assume about it is stated in the PROBLEM CLASS and FITNESS RANGE blocks of the
-- API below, ending with a THE PROBLEM block that names the concrete problem for THIS run. For an
-- unknown instance z we maximise `(problemClass n).F z : Bitstring n → ℝ` over `x : Bitstring n`.
-- The SEARCH SPACE is always `Bitstring n`; the OBJECTIVE is not fixed, so do not assume a particular
-- formula for it, a unique optimum, or that the instance index z is itself a bitstring — read THE
-- PROBLEM for what is true this run, and prefer the problem-independent route wherever both exist.
-- 
-- Black-box interaction (identical to algorithm0): from rand0 the algorithm builds state0 and query
-- x0; the oracle returns f0 = f z x0; then state_1 = algorithm1_step (rand_t, state_{t-1},
-- f_{t-1}), x_t = algorithm1_query n state_t, etc. The algorithm sees only fitness values, never z.
-- 
-- Baseline algorithm0 (random search; exponential time):
--   abbrev Alg0State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ)
--   -- components: (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar)
--   def algorithm0_query (n : PNat) (state : Alg0State n) : Bitstring n := state.1
--   def algorithm0_init  (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg0State n :=
--     (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)
--   def algorithm0_step  (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg0State n × ℝ) : Alg0State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx) := state
--     let nextQuery := rand_bits_of_rand2 n (1/2) rand
--     let (current_best, current_best_fitness) :=
--       if isInitialised then
--         (if fx' ≥ fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     (nextQuery, true, current_best, current_best_fitness)
--   -- NOTE: the outer branch is `if isInitialised` (the POSITIVE guard, NOT `if ¬ isInitialised`).
--   -- ALWAYS use the positive guard in your own step. It avoids the stuck `Decidable.rec …
--   -- instDecidableNot` term entirely (see C1) and is the single biggest proof-tax saver.
--   -- When isInitialised=true the inner branch picks the better of (x',fx') and (x,fx);
--   -- when isInitialised=false (first call) the current query becomes the new best unconditionally.
-- 
-- ──────────────────────────────────────────────────────────────────────────────
-- AVAILABLE API (imported from Leanec4.OnePlusOne / Leanec4.Common / Leanec4.MeasurableTuple / Leanec4.RandomSearch)
-- ── Signatures below are MACHINE-CHECKED against the actual build; trust them verbatim. ──
-- ──────────────────────────────────────────────────────────────────────────────
-- def rand_bits_of_rand2 (n : ℕ+) (p : ENNReal) (rand) : Bitstring n :=
--   bitstring_ofFn (fun i => if rand i ≤ p.toReal then true else false)
-- lemma measurable_rand_bits_of_rand2 (n : ℕ+) (p : ENNReal) :
--   Measurable (rand_bits_of_rand2 n p)
-- 
-- -- State-dependent biased sampling (USE THIS for a fitness-tracking design — a fixed bias p stays
-- -- Θ(2⁻ⁿ) at the optimum and cannot prove Stage 10d; only a state-dependent bias that TRACKS fitness
-- -- can beat 2⁻ⁿ while still satisfying completeness1):
-- -- rand_bits_of_rand2 takes p : ENNReal as an explicit argument, so a per-step bias p(state) is
-- -- expressed simply as `rand_bits_of_rand2 n (biasOf state) rand`. completeness1 still holds for any
-- -- such p as long as biasOf state < 1 (use rand_inverse_general). For per-BIT biases, see
-- -- rand_bits_of_rand2_vec below.
-- -- NOTE: `biasOf`/`biasVecOf` are NOT real lemmas or definitions — they do not exist in the imported
-- -- API. They are placeholder names for whatever YOUR OWN state type uses to carry its bias.
-- -- Wherever `biasOf state` / `biasVecOf state` appears below, substitute your own field; do not try
-- -- to `exact` or `apply` them as if they were declared elsewhere. PREFER destructuring to counting
-- -- projections: `obtain ⟨q, isInit, best, fbest, ps⟩ := state` gives you `ps` by name, whereas
-- -- hand-written `state.2.2.1` chains are the single most common source of "function expected at …"
-- -- errors in the property stages. (The exception is a goal you must `induction hreach` on, where
-- -- `state` has to stay a bare variable — see Stage 2 CASE B.)
-- 
-- def Bitstring (n) := Vector Bool n
-- def getBit / setBit / flipBit / bitstring_ofFn / all_ones_bitstring / all_zeros_bitstring
-- lemma getBit_ofFn (n : PNat) (g : Fin n → Bool) (i) : getBit (bitstring_ofFn g) i = g i
--   -- NAMING: this is `getBit_ofFn`. `Vector.getElem_ofFn` does NOT exist. For a raw Vector use
--   -- `Vector.get_ofFn`; for a Bitstring use `getBit_ofFn`.
-- lemma all_ones_ne_all_zeros (n : ℕ+) : all_ones_bitstring n ≠ all_zeros_bitstring n
-- lemma bitstring_uneq (x y) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y
-- def xorBitstring (x y) : Bitstring n
-- lemma xor_bitstring_xyx : xorBitstring (xorBitstring x y) x = y
-- lemma xor_bitstring_xxy : xorBitstring x (xorBitstring x y) = y
-- lemma xor_bitstring_assoc / xor_bitstring_symm / xor_bitstring_self / xor_bitstring_all_zeros
-- 
-- -- BIT-LEVEL COMPUTATION (use these instead of `decide` on a symbolic n):
-- lemma getBit_flipBit_same (x) (i)        : getBit (flipBit x i) i = ¬ getBit x i
-- lemma getBit_flipBit_ne   (x) (i j) (h : i ≠ j) : getBit (flipBit x i) j = getBit x j
-- lemma getBit_xorBitstring (x y) (i)      : getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i)
-- lemma getBit_all_ones  (n : PNat) (i)    : getBit (all_ones_bitstring n) i = true
-- lemma getBit_all_zeros (n : PNat) (i)    : getBit (all_zeros_bitstring n) i = false
-- 
-- def bitstringCompl / invBitstring ; lemma ne_invBitstring : x ≠ invBitstring x
-- def rand_of_bitstring (n) (x) : (ℕ → Set.Icc (0:ℝ) 1)
-- def rand_unif2 μ G rand : Prop
-- -- ⚠ v8: rand_unif2 is the FILTRATION-CONDITIONAL stream spec, used by Stages 1c–9d only. The drift
-- --   stages (10d–10j) take the filtration-free `rand_unif3` instead — see the COMBINATORIAL RUNTIME
-- --   FRAMEWORK block below. Do not mix them: a Stage-10 goal never mentions G, hm or filt.
-- lemma rand_inverse        (n : PNat) (x : Bitstring n) : x = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x)
-- lemma rand_inverse'       (n : PNat) (x : Bitstring n) : rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x) = x
-- lemma rand_inverse_general  (n : PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) : x = rand_bits_of_rand2 n p (rand_of_bitstring n x)
-- lemma rand_inverse_general' (n : PNat) (p : ENNReal) (p_lt_one : p < 1) (x : Bitstring n) : rand_bits_of_rand2 n p (rand_of_bitstring n x) = x
-- lemma rand_bits_of_rand2_neq (neq : p ≠ q) (p_le_one) (q_le_one) :
--   ∃ rand, rand_bits_of_rand2 n p rand ≠ rand_bits_of_rand2 n q rand
-- 
-- -- Generalisation of the above to per-bit biases
-- def rand_bits_of_rand2_vec (n : ℕ+) (ps : Fin n → ENNReal) (rand : (ℕ → Set.Icc (0:ℝ) 1)) : Bitstring n. -- Sample i-th bit with probability (ps i)
-- lemma rand_bits_of_rand2_vec_const (n : ℕ+) (p : ENNReal) (rand) : rand_bits_of_rand2_vec n (fun _ => p) rand = rand_bits_of_rand2 n p rand
-- lemma rand_bits_of_rand2_vec_stronglyMeasurable (n : ℕ+) (ps : Fin n → ENNReal) : StronglyMeasurable (rand_bits_of_rand2_vec n ps)
-- lemma measurable_rand_bits_of_rand2_vec (n : ℕ+) (ps : Fin n → ENNReal) : Measurable (rand_bits_of_rand2_vec n ps)
-- -- Joint version: bias vector comes from the state (state-dependent sampling):
-- lemma measurable_rand_bits_of_rand2_vec_joint (n : ℕ+) {α} [MeasurableSpace α]
--     {f : α → Fin n → ENNReal} {g : α → ℕ → Set.Icc (0:ℝ) 1} (hf : Measurable f) (hg : Measurable g) :
--     Measurable (fun a => rand_bits_of_rand2_vec n (f a) (g a))
-- -- Clamped-then-ofReal: for each index of a Fin n → ENNReal bias-update component:
-- lemma measurable_ENNReal_ofReal_clamp {α} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) (lo hi : ℝ) :
--     Measurable (fun a => if f a > hi then ENNReal.ofReal hi else if f a < lo then ENNReal.ofReal lo else ENNReal.ofReal (f a))
-- -- Pi-type decomposition (already available): Fin n → β output is measurable iff each index is:
-- lemma measurable_pi_iff_forall_measurable {α ι} {m : MeasurableSpace α} {β : ι → Type*} [Fintype ι]
--     [∀ i, MeasurableSpace (β i)] (f : α → ∀ i, β i) : Measurable f ↔ ∀ i, Measurable (fun a => f a i)
-- lemma rand_inverse_vec (n : ℕ+) (ps : Fin n → ENNReal) (hps : ∀ i, ps i < 1) (x : Bitstring n) : rand_bits_of_rand2_vec n ps (rand_of_bitstring n x) = x
-- -- (`rand_bits_vec_state_dependent_prob` existed here in v8. It is a CONDITIONAL EXPECTATION
-- --  under rand_unif2 — exactly the machinery the combinatorial framework removed — and no stage
-- --  uses it. Listing it made the API block the last place `condexp` and `rand_unif2` appeared in
-- --  model-facing text, inviting the reasoning v8 was built to avoid. For the probability of a
-- --  state-dependent draw, use prob_rand_bits_of_unif3_toReal / prob_rand_bits_vec_of_unif3_toReal
-- --  in the COMBINATORIAL RUNTIME FRAMEWORK block below.)
-- 
-- -- For PROPERTY STAGES quantifying over `∀ state` that need an invariant only true for states the
-- -- algorithm can actually reach (e.g. a per-step bias staying < 1 — see GUARANTEEING completeness1
-- -- below): quantify over reachable states only, using ReachableState (defined generically from
-- -- whatever init/step functions YOUR design has, with no assumption about the state's shape):
-- inductive ReachableState {S : Type*}
--     (init : (ℕ → Set.Icc (0:ℝ) 1) → S) (step : (ℕ → Set.Icc (0:ℝ) 1) × S × ℝ → S) : S → Prop
--   | base (rand : ℕ → Set.Icc (0:ℝ) 1) : ReachableState init step (init rand)
--   | next {state : S} (rand : ℕ → Set.Icc (0:ℝ) 1) (f : ℝ) :
--       ReachableState init step state → ReachableState init step (step (rand, state, f))
-- -- Usage: `ReachableState (algorithm1_init n) (algorithm1_step n) state`. Discharge by
-- -- `induction hreach` — the `base` case is one concrete value (from init); the `next` case need
-- -- only show your invariant survives one application of `step` (typically one line from a clamp
-- -- in your update formula). No reasoning about unconstrained/adversarial states is ever needed.
-- 
-- -- THE PROBLEM CLASS.  Stages 9b–9f and 10d–10j all state their obligations over
-- -- `z : (problemClass n).Instances`, so the exact shape of that type matters.  The declaration
-- -- below is the real one (Leanec4.Common), not a paraphrase:
-- structure FunctionClass (X : Type) [MeasurableSpace X] where
--   indexType  : Type
--   Instances  : Set indexType             -- a SET of indices, NOT a type
--   nonempty   : Instances.Nonempty
--   F          : ↑Instances → X → ℝ
--   measurable : ∀ i : ↑Instances, Measurable (F i)
-- 
-- -- ⚠ `problemClass n` IS A PARAMETER OF THIS PIPELINE, not a fixed function. Everything you may
-- --   assume about it is (a) the `FunctionClass` shape above and (b) THE PROBLEM block at the end of
-- --   this section, which names the concrete problem for THIS run and lists the lemmas available
-- --   about it. Do not assume the objective is any particular function, that the optimum is unique,
-- --   or that `indexType` is the search space — for some classes an instance is a permutation, a
-- --   weight vector or a clause list rather than a bitstring. The SEARCH SPACE is always
-- --   `Bitstring n`.
-- -- ⚠ OPTIMALITY NEEDS NO EXTRA MACHINERY, and this is why the obligations below are already
-- --   problem-independent. "The query is optimal" is `is_optimal (A.query s) (P.F z)` (Leanec4.
-- --   Common), which is BY DEFINITION `∀ y, P.F z y ≤ P.F z (A.query s)` — the exact right-hand side
-- --   the `Potential.opt` field and the Stage-9c stub are written with, and the same condition
-- --   `runtime_bbalg_fun` uses to define the hitting time. So no stage ever has to name WHERE the
-- --   optimum is in order to STATE its obligation. Naming it is only ever a proof convenience, and
-- --   what is available for that this run is in THE PROBLEM.
-- -- ⚠ THE TRAP THAT COSTS WHOLE STAGES: `z : (problemClass n).Instances` is an element of a coerced
-- --   SET — a SUBTYPE. It is NOT itself a value of `indexType`. Write `z.val` (which PRINTS as `↑z`)
-- --   wherever the underlying index is expected. Every goal mentioning z will display `↑z`; that
-- --   coercion is correct, expected, and must NOT be "fixed" or eliminated. Do not try to discover
-- --   what `.Instances` unfolds to — nothing beyond THE PROBLEM block is needed to use it.
-- --   NOTE `↑z` only elaborates where the expected type is ALREADY known. In a position where it is
-- --   not — typically an argument whose length index is still a metavariable, e.g. the argument of
-- --   `bitstringCompl` — the coercion fails to resolve and the error surfaces as a whnf TIMEOUT
-- --   rather than a type error. Write `z.val` there and the timeout disappears.
-- -- ⚠ TO BUILD AN INSTANCE (Stage 9d must exhibit a concrete witness), use `problemWitness n`,
-- --   which THE PROBLEM block defines as one concrete element of `(problemClass n).Instances`,
-- --   chosen to keep the arithmetic small. Do NOT reach for `Classical.arbitrary` or `Nonempty`:
-- --   there is no `Nonempty` INSTANCE for this subtype (nonemptiness is the `.nonempty` FIELD), so
-- --   `Nonempty ↑(problemClass n).Instances` fails to synthesize. If you genuinely need it as a
-- --   `Nonempty`, it is `(problemClass n).nonempty.to_subtype`.
-- 
-- -- WORKED EXAMPLE of the Stage-9b/9c opt-iff pattern — the baseline's own potential, in
-- -- Leanec4.RandomSearch, which you may read as a template:
-- --   potential0_fun n z state := if (algorithm0 n).query state = <the optimum of z> then 0 else 1
-- --   potential0_fun_opt       -- the Stage-9c obligation, in ~8 lines
-- -- Read it for the SHAPE of the opt-iff only: it is a 0/1 INDICATOR, so it would fail Stage 9d.
-- 
-- -- ╔═════════════════════════════════════════════════════════════════════════════════════════════╗
-- -- ║ THE PROBLEM — the only problem-specific block in this prompt. Everything above and every     ║
-- -- ║ stage below is stated against `problemClass` / `problemWitness` and is unchanged when the    ║
-- -- ║ pipeline is pointed at a different optimisation problem. These are the facts you may use     ║
-- -- ║ about the objective; there are no others.                                                    ║
-- -- ╚═════════════════════════════════════════════════════════════════════════════════════════════╝
-- -- @problem_facts_begin
-- -- THIS RUN'S PROBLEM IS MINIMUM VERTEX COVER ON GRAPHS OF BOUNDED BANDWIDTH, WITH A GRADED FITNESS.
-- -- The hidden instance z is a simple graph on the vertices `Fin n` all of whose edges `uv` satisfy
-- -- `|u - v| ≤ k` where k = `bandwidthBound`. A search point x : Bitstring n encodes a vertex set
-- -- (bit i set = vertex i chosen). We maximise, over x,
-- --   F z x := -((n + 1) * uncovered n bandwidthBound z x + onemax x)          (a real number)
-- -- where `uncovered n k z x : ℕ := (z.G.edgeFinset.filter (fun e => ¬ edgeCovered n x e)).card` is
-- -- the number of edges with NO chosen endpoint, `edgeCovered n x e := ∃ v ∈ e, getBit x v = true`,
-- -- and `onemax x` is the number of chosen vertices. So F minimises the pair
-- -- (uncovered edges, size) LEXICOGRAPHICALLY: one uncovered edge fewer beats any change in size
-- -- (since size ≤ n < n + 1), and among points with equally many uncovered edges the smaller wins.
-- -- `isCover n k z x := ∀ e ∈ z.G.edgeFinset, ∃ v ∈ e, getBit x v = true` (decidable) holds iff
-- -- `uncovered = 0`; on covers F is minus the size. The class (`bandwidthClass n k`) has
-- --   indexType := BandwidthInstance n k         -- fields G, decAdj, bandwidth_le
-- --   Instances := Set.univ                     -- EVERY such instance qualifies
-- --   -- (`nonempty` and `measurable` are discharged in the card; you never supply them.)
-- -- BOUND TO THE PIPELINE (in the Lean preamble, so these names are always in scope):
-- --   class BandwidthBound where k : ℕ
-- --   abbrev bandwidthBound [BandwidthBound] : ℕ := BandwidthBound.k
-- --   variable [BandwidthBound]
-- --   abbrev problemClass (n : PNat) := bandwidthClass n bandwidthBound
-- --   def problemWitness (n : PNat) : (problemClass n).Instances := trivialInstance n bandwidthBound
-- --
-- -- THE PARAMETER k = `bandwidthBound`:
-- --  · k is ARBITRARY. It is a typeclass variable of the preamble, so every declaration you write that
-- --    mentions `problemClass n`, `problemWitness n` or `bandwidthBound` silently takes a
-- --    `[BandwidthBound]` argument and must hold for EVERY k. Nothing is known about k's value (it may
-- --    be 0, in which case there are no edges, or larger than n).
-- --  · Your declared runtime bound is still a function of n alone, but it MAY mention
-- --    `bandwidthBound`, e.g. `2 ^ bandwidthBound * n ^ 2`. In the beats-random-search theorem k is
-- --    fixed before n₀ is chosen, so n₀ may depend on k (a fixed-parameter bound f(k)·poly(n)).
-- --  · THE PROMISE IS USABLE BY THE ALGORITHM: unlike a hidden tree decomposition, the window
-- --    structure "edges only between vertices at distance ≤ k" is the SAME for every instance, so the
-- --    algorithm knows in advance (i) which pairs can be edges — only the ≈ k·n pairs (a, b) with
-- --    a < b ≤ a + k — and (ii) a path decomposition with bags {i, …, i+k}, over which an exact
-- --    vertex-cover dynamic programme runs in 2^(k+1)·n time with tables of at most 2^k entries
-- --    (partial covers of a prefix that agree on the last k vertices are interchangeable).
-- --  · In a proof about an instance z, the promise is
-- --      lemma vc_bandwidth  (u v) (h : z.val.G.Adj u v) : (v:ℕ) ≤ u + bandwidthBound
-- --      lemma vc_bandwidth' (u v) (h : z.val.G.Adj u v) : (u:ℕ) ≤ v + bandwidthBound
-- --      lemma vc_no_edge_far (u v) (h : (u:ℕ) + bandwidthBound < v) : ¬ z.val.G.Adj u v
-- --    and its counting consequences are
-- --      lemma vc_degree_le (v) : z.val.G.degree v ≤ 2 * bandwidthBound
-- --      lemma vc_card_edges_le : z.val.G.edgeFinset.card ≤ bandwidthBound * n
-- --      lemma vc_uncovered_le (x) : uncovered n bandwidthBound z.val x ≤ bandwidthBound * n
-- --    so F takes at most (n + 1) * (bandwidthBound * n + 1) distinct values on any instance.
-- --  · THE ALGORITHM IS BLACK-BOX: it observes only fitness values `(problemClass n).F z x`. The
-- --    graph is part of the HIDDEN instance and is available in the ANALYSIS only, never to
-- --    `query`/`step`. Adjacency is `z.val.G.Adj u v` (symmetric, irreflexive: `.symm`, `.ne`).
-- --
-- -- FACTS AVAILABLE ABOUT THIS OBJECTIVE (all proved in the preamble, stated against `problemClass n`;
-- -- F abbreviates `(problemClass n).F` throughout this block):
-- --  · `(problemClass n).F z x` is DEFINITIONALLY `-((n + 1) * uncovered + onemax x)` (`bandwidthClass`
-- --    and `problemClass` are both `abbrev`s): `rfl` and `show` see through it, and
-- --      lemma vc_F_eq (n) (z) (x) : F z x = -(((n:ℝ) + 1) * (uncovered n bandwidthBound z.val x : ℝ) + onemax x)
-- --    is that equation as a rewrite rule. In term position write `z.val`, not `↑z` (see the coercion
-- --    warning above).
-- --  · UNCOVERED vs COVER:
-- --      lemma vc_uncovered_eq_zero_iff : uncovered n bandwidthBound z.val x = 0 ↔ isCover n bandwidthBound z.val x
-- --      lemma vc_uncovered_pos_of_not_cover (h : ¬ isCover …) : 1 ≤ uncovered n bandwidthBound z.val x
-- --      lemma vc_uncovered_le_edges : uncovered n bandwidthBound z.val x ≤ z.val.G.edgeFinset.card
-- --    and the two branches of F:
-- --      lemma vc_F_of_cover     (h :   isCover n bandwidthBound z.val x) : F z x = -(onemax x)
-- --      lemma vc_F_of_not_cover (h : ¬ isCover n bandwidthBound z.val x) : F z x ≤ -((n:ℝ) + 1) - onemax x
-- --  · COVER-NESS WITHOUT Sym2:
-- --      lemma vc_isCover_iff (n) (z) (x) : isCover n bandwidthBound z.val x ↔
-- --          ∀ u v : Fin n, z.val.G.Adj u v → getBit x u = true ∨ getBit x v = true
-- --  · RANGE:  lemma vc_F_ub : F z x ≤ 0
-- --            lemma vc_F_lb : -(((n:ℝ) + 1) * (bandwidthBound * n) + n) ≤ F z x
-- --    Covers lie in [-n, 0]:          lemma vc_F_cover_ge      (h : isCover …)   : -n ≤ F z x
-- --    Non-covers lie below -n - 1:    lemma vc_F_not_cover_le  (h : ¬ isCover …) : F z x ≤ -n - 1
-- --    and the two regions are separated by at least 1:
-- --      lemma vc_cover_gt_not_cover (hx : isCover … x) (hy : ¬ isCover … y) : F z y + 1 ≤ F z x
-- --      lemma vc_isCover_iff_F_ge : isCover n bandwidthBound z.val x ↔ -(n:ℝ) ≤ F z x
-- --    So the Boolean `decide (F z x < -n)` is exactly "x is NOT a cover", for every x.
-- --  · THE GRADIENT (this is what distinguishes this fitness from a flat cover/non-cover split):
-- --      lemma vc_F_lt_of_uncovered_lt (h : uncovered … x < uncovered … y) : F z y < F z x
-- --        — fewer uncovered edges wins outright, whatever the two sizes;
-- --      lemma vc_F_lt_of_uncovered_eq_of_onemax_lt (hu : uncovered … x = uncovered … y)
-- --          (hs : onemax x < onemax y) : F z y < F z x
-- --        — equal uncovered count: smaller wins;
-- --      lemma vc_uncovered_le_of_F_le (h : F z x ≤ F z y) : uncovered … y ≤ uncovered … x
-- --        — accepting a fitness-no-worse point never increases the uncovered count;
-- --      lemma vc_uncovered_anti (hxy : ∀ i, getBit x i = true → getBit y i = true) :
-- --          uncovered … y ≤ uncovered … x
-- --        — choosing more vertices never uncovers an edge.
-- --  · LOCAL PROGRESS (single bit flips; `flipBit x u` toggles bit u):
-- --      lemma vc_uncovered_flip_lt (u v) (huv : z.val.G.Adj u v) (hu : getBit x u = false)
-- --          (hv : getBit x v = false) : uncovered … (flipBit x u) < uncovered … x
-- --      lemma vc_F_flip_gt_of_uncovered_edge (u v) (huv) (hu) (hv) : F z x < F z (flipBit x u)
-- --        — on a NON-cover, choosing an endpoint of an uncovered edge strictly improves F, so a
-- --          non-cover always has an improving 1-bit flip (in fact two, u and v);
-- --      lemma vc_isCover_flip_of_redundant (hx : isCover … x) (v)
-- --          (hnb : ∀ u, z.val.G.Adj u v → getBit x u = true) : isCover … (flipBit x v)
-- --      lemma vc_F_flip_redundant (hx : isCover … x) (v) (hv : getBit x v = true) (hnb) :
-- --          F z (flipBit x v) = F z x + 1
-- --        — on a COVER, dropping a chosen vertex whose neighbours are all chosen keeps a cover and
-- --          gains exactly 1. (A cover with no such vertex is a MINIMAL cover, which need not be a
-- --          MINIMUM one: the fitness landscape among covers has local optima.)
-- --      lemma onemax_flipBit_of_false (x) (i) (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
-- --      lemma onemax_flipBit_of_true  (x) (i) (h : getBit x i = true)  : onemax (flipBit x i) = onemax x - 1
-- --  · EXTREMES: the all-ones string is a cover of every instance, and the worst cover —
-- --      lemma vc_allOnes_isCover : isCover n bandwidthBound z.val (all_ones_bitstring n)
-- --      lemma vc_F_allOnes       : F z (all_ones_bitstring n) = -n
-- --    the all-zeros string leaves every edge uncovered —
-- --      lemma vc_uncovered_allZeros : uncovered … (all_zeros_bitstring n) = z.val.G.edgeFinset.card
-- --      lemma vc_F_allZeros         : F z (all_zeros_bitstring n) = -(((n:ℝ) + 1) * z.val.G.edgeFinset.card)
-- --  · OPTIMALITY: x is fitness-maximal iff it is a MINIMUM vertex cover —
-- --      lemma vc_optimality (n) (z : (problemClass n).Instances) (x : Bitstring n) :
-- --        (∀ y, F z y ≤ F z x) ↔ isCover n bandwidthBound z.val x ∧
-- --                               ∀ y, isCover n bandwidthBound z.val y → onemax x ≤ onemax y
-- --    Its LEFT-hand side is exactly the `is_optimal` condition. The optimum is NOT unique in general
-- --    and there is no closed form for it; its VALUE is -(minimum cover size), hence
-- --      lemma vc_optimal_ge (hopt : ∀ y, F z y ≤ F z x) : -n ≤ F z x
-- --    Phrase correctness as "the query is fitness-maximal"; do not name a particular optimum.
-- --  · THE WITNESS `problemWitness n` is the EDGELESS graph (bandwidth 0 ≤ k). On it every bitstring
-- --    is a cover, F is -(onemax), and the optimum IS unique:
-- --      lemma vc_witness_isCover    (x) : isCover n bandwidthBound (problemWitness n).val x
-- --      lemma vc_witness_F          (x) : F (problemWitness n) x = -(onemax x)
-- --      lemma vc_witness_optimality (x) : (∀ y, F (problemWitness n) y ≤ F (problemWitness n) x)
-- --                                          ↔ x = all_zeros_bitstring n
-- --  · A POINT OF INTERMEDIATE FITNESS on the witness: one chosen vertex has value -1, strictly
-- --    between the optimum 0 and the all-ones value -n once n ≥ 2 —
-- --      lemma vc_witness_F_flip_zero :
-- --        F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1
-- --  · HELPERS: `onemax_eq_zero_iff (x) : onemax x = 0 ↔ x = all_zeros_bitstring n`,
-- --    `onemax_le_sub_one_of_getBit_false (x) (v) (hv : getBit x v = false) : onemax x ≤ n - 1`,
-- --    `vc_exists_false_of_not_cover (h : ¬ isCover …) : ∃ v, getBit x v = false`,
-- --    `bitstring_ext_iff (x y) : (∀ i, getBit x i = getBit y i) ↔ x = y`,
-- --    plus the library's `onemax_lb`, `onemax_ub`, `onemax_all_ones`, `onemax_all_zeros`.
-- -- @problem_facts_end
-- class MeasurableNth ... ; def m_nth (k) : Measurable proj
-- 
-- -- MEASURABILITY TOOLKIT (Leanec4.MeasurableTuple, imported via RandomSearch; design-neutral):
-- --   measurable_proj  : tactic — closes `Measurable (fun p => p.2.1.2.2.1)` at ANY depth/layout.
-- --   measurable_tuple : tactic — ONE-SHOT for tuple-structured step/init/potential functions.
-- --     Repeatedly peels literal pairs, `if`s (all guard shapes below), projections, real arithmetic
-- --     (+ - * / neg max min), Finset sums/products (∑ i, … / ∏ i, …), the ENNReal bridges
-- --     (.toReal / ENNReal.ofReal), Bool ops (! && ||), `Sum.elim`, and it splits `Fin n → _`
-- --     components index-wise — BUT ONLY on the goal it runs on directly. A `Fin n → _`
-- --     [LEARNED] bias-update lambda that appears LATER, inside a leaf goal produced by a `refine`
-- --     (e.g. the `hf` argument below), is NOT split automatically — re-invoke `measurable_tuple`
-- --     on that subgoal (see idiom 2 below).
-- --     It STOPS at "real" leaves (sampler calls, pi-component reads at an index, getBit reads).
-- --     Close each remaining leaf with `refine` + `?_` holes + measurable_proj — NEVER with
-- --     `exact … (by measurable_proj)`: the by-blocks can elaborate before unification pins their
-- --     types, mis-assign the metavariables, and whnf-storm. The four leaf idioms:
-- --       exact (measurable_rand_bits_of_rand2 n p).comp measurable_fst          -- fixed-bias sampler
-- --       (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> measurable_tuple <;> measurable_proj)
-- --                          -- state-dependent-bias sampler (the extra `measurable_tuple` index-splits
-- --                          -- the `Fin n → ENNReal` bias-update lambda fed to `hf`; omitting it leaves
-- --                          -- that whole lambda as one unsolved goal)
-- --       (refine (measurable_pi_apply _).comp ?_; measurable_proj)    -- pi-component read at an index
-- --       (refine (measurable_getBit _).comp ?_ <;> measurable_proj)
-- --                          -- getBit of a plain state field (COMMON — e.g. `getBit x_best i` where
-- --                          -- x_best is a stored bitstring). If instead your bias update reads getBit
-- --                          -- of a bitstring resampled earlier in the SAME step (RARER), use
-- --                          -- (refine ((measurable_getBit _).comp
-- --                          --   (measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)) <;> measurable_proj)
-- --                          -- instead — the two idioms are not interchangeable.
-- --   ⚠ SYNTAX: measurable_proj and measurable_tuple are TACTICS, not terms. Write them BARE
-- --     wherever a tactic is expected — on their own line, after `<;>`, or as the direct argument
-- --     to `any_goals (…)` / `all_goals (…)`. `by measurable_proj` is a TERM (a proof object); it
-- --     is only legal where Lean expects a term, e.g. filling an explicit hypothesis argument like
-- --     `foo (hf := by measurable_proj)`. Writing `any_goals (by measurable_proj)` or
-- --     `all_goals (by measurable_proj)` is a PARSE ERROR (`unexpected token 'by'; expected '{' or
-- --     tactic`) — `any_goals`/`all_goals` take a tactic argument, and `(by measurable_proj)` is a
-- --     term, not a tactic. Concretely:
-- --       any_goals (refine foo ?_ ?_ <;> measurable_proj)   -- RIGHT (bare tactic after <;>)
-- --       any_goals (by measurable_proj)                     -- WRONG (parse error, do not write)
-- --       all_goals measurable_proj                          -- RIGHT (bare tactic)
-- --       all_goals (by measurable_proj)                     -- WRONG (parse error, do not write)
-- --   Guard lemmas behind measurable_tuple (also usable directly with `apply` if you need one leaf):
-- --     Measurable.ite_bool / .ite_bool_false            (guard `b = true` / `b = false`, b : Bool)
-- --     Measurable.ite_le / .ite_lt / .ite_ge / .ite_gt  (guard compares two ℝ terms)
-- --     Measurable.ite_eq_real / .ite_ne_real            (guard `f = g` / `f ≠ g` on ℝ)
-- --     Measurable.ite_eq_countable / .ite_ne_countable  (guard equates Bool/ℕ/Fin k/Bitstring n terms)
-- --   COVERAGE CONTRACT (same style rules as Stage 0/1): guards must be ATOMIC — one comparison per
-- --     `if`; conjunctions become nested ifs; no `dite`; no `if ¬ …` (C0/C1); branch on Bool with
-- --     `if`, never `match`; encode variants as Bool-tag × payload, not Sum/Option. A learned
-- --     `Fin n → ENNReal` bias-update component is intentionally LEFT AS A LEAF: close it with
-- --     `apply (measurable_pi_iff_forall_measurable _).mpr; intro i` and the clamp lemmas
-- --     (measurable_ENNReal_ofReal_clamp, Measurable.add/.mul, ENNReal.measurable_ofReal).
-- 
-- -- ENNReal arithmetic (n : PNat throughout):
-- -- These four need NO extra hypothesis:
-- lemma one_div_succ_lt_one  (n) : (1:ENNReal) / (n+1) < 1
-- lemma one_div_succ_toReal  (n) : ((1:ENNReal) / (n+1)).toReal = 1 / ((n:ℝ)+1)
-- lemma one_div_succ_lt_half (n) (h : 2 < n) : ((1:ENNReal) / (n+1)).toReal < 1/2
-- lemma one_div_succ_ne_half (n) (h : 2 < n) : (1:ENNReal) / (n+1) ≠ 1/2
-- -- These four all require (h : 2 < n) — they give 1/n, NOT 1/(n+1):
-- lemma one_div_lt_one  (n) (h : 2 < n) : (1:ENNReal) / n < 1
-- lemma one_div_toReal  (n)             : ((1:ENNReal) / n).toReal = 1 / (n:ℝ)
-- lemma one_div_lt_half (n) (h : 2 < n) : ((1:ENNReal) / n).toReal < 1/2
-- lemma one_div_ne_half (n) (h : 2 < n) : (1:ENNReal) / n ≠ 1/2
-- lemma enn_real_ratio_lt_one (h : a < b) : ((a:ENNReal)/b) < 1
-- lemma enn_real_ratio_not_top (h : a < b) : ((a:ENNReal)/b) ≠ ⊤
-- -- For a CLAMPED real bias of the form `ENNReal.ofReal r` (e.g. r ∈ [0.15, 0.85] from an SGD clamp),
-- -- prove `< 1` with the Mathlib lemma `ENNReal.ofReal_lt_one : ENNReal.ofReal r < 1 ↔ r < 1`:
-- --   `exact ENNReal.ofReal_lt_one.mpr (by norm_num)`   -- e.g. for the 0.85 clamp bound
-- -- WARNING: the lemma is `ENNReal.ofReal_lt_one` (no `_iff` suffix). `ENNReal.ofReal_lt_one_iff`,
-- -- `ENNReal.ofReal_lt_coe`, etc. do NOT exist — do not `exact`/`rw` them.
-- -- NOTE: one_div_lt_one gives (1:ENNReal)/(n:ENNReal) < 1 for n:PNat with 2<n. It does NOT
-- -- give a closed-form `1/3 < 1`. For a literal bias like 1/3, prove `(1/3:ENNReal) < 1` directly:
-- --   `by rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)`
-- -- and `((1/3:ENNReal)).toReal = (1/3:ℝ)` by `by rw [ENNReal.toReal_div]; simp`.
-- 
-- ──────────────────────────────────────────────────────────────────────────────
-- PROOF-ENGINEERING COOKBOOK (mechanical; design-neutral — these remove tax, not search freedom)
-- ──────────────────────────────────────────────────────────────────────────────
-- C0 (PREFERRED, makes C1 unnecessary). Write your selection logic with the POSITIVE guard
--     `if isInitialised then … else …`, matching algorithm0. Do this and the stuck-`Decidable.rec`
--     problem below never occurs. Only read C1 if you have a NEGATED guard you cannot remove.
-- C1 (only if you used `if ¬ b`). `if ¬ b then t else e` elaborates to a STUCK
--     `Decidable.rec … instDecidableNot` that `rfl`, `decide`, plain `norm_num`, and a fresh
--     `cases (instDecidableNot …)` all fail to pierce. FIX: rewrite with `if_not_bool` FIRST, turning
--     it into `if b = true then e else t` whose branches are concrete; then `simp`/`split` works.
--     BETTER: just rewrite the definition to the positive guard (C0) and delete the problem.
--     lemma if_not_bool {α} (b : Bool) (t e : α) : (if ¬ b = true then t else e) = (if b = true then e else t)
-- C2. NEVER use `decide` / `native_decide` on any goal mentioning a symbolic `n : PNat` (getBit,
--     flipBit, xorBitstring, ofFn, Vector.get over length ↑n). It fails with "expected type must not
--     contain free or meta variables". Use the getBit_* lemmas + `simp` instead.
--     NAMING: the correct lemma is `getBit_ofFn` (NOT `Vector.getElem_ofFn` — that name does not
--     exist). For raw Vector use `Vector.get_ofFn`; for Bitstring use `getBit_ofFn`.
-- C3. `rand_inverse_general` takes ALL FOUR explicit arguments: `rand_inverse_general n p p_lt_one x`.
--     It reads `x = rand_bits_of_rand2 n p (rand_of_bitstring n x)`.
--     The prime variant `rand_inverse_general' n p p_lt_one x` gives the same equality flipped.
--     To rewrite a `rand_bits_of_rand2 n p (rand_of_bitstring n x)` subterm to `x`, apply
--     `rand_inverse_general' n p p_lt_one x` (or rewrite with `(rand_inverse_general n p p_lt_one x).symm`).
--     For per-bit biases use `rand_inverse_vec n ps (fun i => …) x`.
-- C4. To show two tuples differ, lift a component inequality:
--     `exact ne_of_apply_ne (fun s => s.2.2.2) (by …)` (or the appropriate projection). For a Bool
--     flag use `congrArg (fun s => s.2.1) h` then `Bool.noConfusion`; for a real component use
--     `congrArg (fun s => s.2.2.2) h` then `norm_num`. Do not expect `simp` alone to crack tuple
--     disequality.
-- C5. `Fin n` membership obligations: `have h : 2 < (n:ℕ) := n_gt_two` then `omega` (PNat `<` casts
--     to ℕ `<`); for plain positivity use `n.pos`.
-- C6. A no-op `simp only []` after `unfold` often forces the let-bindings to unfold enough for the
--     subsequent tactic to see the `if`/projection.
-- C7 (query-level reductions). `query` reads `state.1` (= nextQuery), which is INDEPENDENT of the
--     selection `if`. So to reduce `query (step …)`, establish a `have hq : query (step …) =
--     rand_bits_of_rand2 n p rand := by unfold …; simp only []`, then `rw [hq]` and finish with C3.
--     The two-step `have hq` + `rw` is more robust than a direct `exact (rand_inverse_general …).symm`,
--     which can fail to match the post-`simp` goal.
-- C8 (measurability — DO NOT use bare `measurability`/`aesop` on the whole step). `aesop` has a FIXED
--     internal heartbeat budget that `set_option maxHeartbeats` does NOT raise; on a nested-`if`
--     product it times out regardless. Use the `measurable_tuple` one-shot tactic (see the
--     MEASURABILITY TOOLKIT in the API above and the Stage-1c template): it peels the whole
--     tuple/if/projection structure and leaves only sampler/read leaves, closed in typed
--     `any_goals (refine … ?_ … <;> measurable_proj)` passes — see Stage 1c for the verified
--     idioms and the two leaf-writing rules. `measurability` is fine only on small
--     leaf subgoals (single projections, constants, `measurableSet_le`).
-- 
-- PER-RETRY PROTOCOL: when a stage fails, you will be shown only (i) the failing declaration, (ii) the
-- exact Lean error with position, (iii) your prior attempts WITH a one-line cause tag, (iv) the
-- relevant API slice, and (v) the VERIFIED-FACTS LEDGER carried from earlier stages of THIS iteration
-- (confirmed signatures and reusable `have` lemmas — e.g. `hlt : (biasOf …) < 1`). Diagnose the error
-- explicitly before re-emitting. Do not repeat a tagged-failed approach, and do not re-derive a fact
-- already in the ledger.
-- 
-- ──────────────────────────────────────────────────────────────────────────────
-- COMBINATORIAL RUNTIME FRAMEWORK  (Leanec4.CombinatorialRuntime — Stages 10d–10j)
-- ── Signatures MACHINE-CHECKED against the actual build; trust them verbatim. ──
-- ──────────────────────────────────────────────────────────────────────────────
-- The runtime bound is NOT proved by reasoning about conditional expectations. It is proved by
-- supplying, to ONE theorem, a list of statements each of which is either (a) POINTWISE — about a
-- single application of `algorithm1_step` to a single draw — or (b) an UNCONDITIONAL probability
-- of one explicitly-described set of draws. There is no `condexp`, no `hitting`, no `Set.indicator`,
-- no `≤ᵐ[μ]`, and no filtration anywhere in what you must prove.
-- 
-- -- THE RANDOM STREAM (filtration-free; replaces rand_unif2 everywhere in Stages 10d–10j):
-- def rand_unif3 (μ : Measure Ω) (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=
--   (∀ t, StronglyMeasurable (rand t))                                   -- h_rand.1
--   ∧ (iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)          -- h_rand.2.1
--   ∧ (∀ (t : ℕ) (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool),   -- h_rand.2.2
--        μ {ω | rand t ω ∈ randBox I p b}
--          = ENNReal.ofReal (∏ i ∈ I, if b i then (p i : ℝ) else 1 - (p i : ℝ)))
-- def randBox (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
--   ⋂ i ∈ I, if b i then {u | u i ≤ p i} else {u | p i < u i}
-- lemma measurableSet_randBox (I) (p) (b) : MeasurableSet (randBox I p b)
-- 
-- -- REACHABILITY. The pointwise obligations hand you `ReachableWith`, NOT `ReachableState`:
-- inductive ReachableWith {X} [MeasurableSpace X] (f : X → ℝ) (A : BlackBoxAlgorithm X) : A.State → Prop
--   | base (rand) : ReachableWith f A (A.init rand)
--   | next {s} (rand) : ReachableWith f A s → ReachableWith f A (A.step (rand, s, f (A.query s)))
-- -- ReachableWith pins the fitness fed to `step` to the TRUE fitness; ReachableState allows any.
-- -- So ReachableWith ⊆ ReachableState, and the bridge below lets you reuse EVERY Stage-2..6
-- -- invariant (bias_lt_one, etc.) inside Stages 10f–10i. USE IT — do not re-prove invariants:
-- lemma reachableState_of_reachableWith {X} [MeasurableSpace X]
--     (f : X → ℝ) (A : BlackBoxAlgorithm X) {s : A.State}
--     (h : ReachableWith f A s) : ReachableState A.init A.step s
-- -- Typical use inside a 10f/10g proof, where `hreach : ReachableWith ((problemClass n).F z) (algorithm1 n) s`:
-- --   have hrs : ReachableState (algorithm1 n).init (algorithm1 n).step s :=
-- --     reachableState_of_reachableWith _ _ hreach
-- --   -- (algorithm1 n).init and .step are `algorithm1_init n` / `algorithm1_step n` by rfl,
-- --   -- so a Stage-2 lemma stated with the latter applies directly, possibly after `dsimp [algorithm1]`.
-- 
-- -- DRAW PROBABILITIES available under rand_unif3. SCALAR sampler first, per-bit sampler below;
-- -- both families are supported, so pick the pair matching your Stage-1 step function:
-- lemma prob_rand_bits_of_unif3 (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
--     (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
--     μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}
--       = ENNReal.ofReal (∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal)
-- lemma prob_rand_bits_of_unif3_toReal (n : ℕ+) (p : ℝ≥0∞) (hp : p.toReal ∈ Set.Icc (0:ℝ) 1)
--     (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
--     (μ {ω | rand_bits_of_rand2 n p (rand t ω) = x}).toReal
--       = ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal
-- lemma prob_rand_bits_half_of_unif3 (n : ℕ+) (rand) (h : rand_unif3 μ rand) (t) (x : Bitstring n) :
--     μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x} = punif_n n
-- lemma prob_rand_bits_half_of_unif3_toReal (n : ℕ+) (rand) (h : rand_unif3 μ rand) (t) (x : Bitstring n) :
--     (μ {ω | rand_bits_of_rand2 n (1/2) (rand t ω) = x}).toReal = (1/2:ℝ)^(n:ℕ)
-- -- PER-BIT (state-dependent / learned) rate vector — the same three shapes. USE THESE when your
-- -- step samples with `rand_bits_of_rand2_vec n (biasVecOf s) rand`:
-- lemma prob_rand_bits_vec_of_unif3 (n : ℕ+) (ps : Fin n → ℝ≥0∞)
--     (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
--     (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
--     μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}
--       = ENNReal.ofReal (∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal)
-- lemma prob_rand_bits_vec_of_unif3_toReal (n : ℕ+) (ps : Fin n → ℝ≥0∞)
--     (hps : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1)
--     (rand) (h : rand_unif3 μ rand) (t : ℕ) (x : Bitstring n) :
--     (μ {ω | rand_bits_of_rand2_vec n ps (rand t ω) = x}).toReal
--       = ∏ i : Fin n, if getBit x i then (ps i).toReal else 1 - (ps i).toReal
-- lemma prod_rate_vec_nonneg (n : ℕ+) (cs : Fin n → ℝ) (hcs : ∀ i, cs i ∈ Set.Icc (0:ℝ) 1)
--     (x : Bitstring n) : (0:ℝ) ≤ ∏ i : Fin n, (if getBit x i then cs i else 1 - cs i)
-- -- The `hps` side condition is per-index `(ps i).toReal ∈ Set.Icc 0 1`. Both halves come from your
-- -- Stage-2 clamp: the upper from the `bias_lt_one` ledger entry via `le_of_lt`, the lower from
-- -- `ENNReal.toReal_nonneg` (free). Supply it as `fun i => ⟨ENNReal.toReal_nonneg, …⟩`.
-- 
-- -- THE ASSEMBLY THEOREM (Stage 10j calls this; you never unfold it):
-- theorem runtime_bbalg_of_combinatorial_natural
--   {X} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
--   (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
--   (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
--   (hf : ∀ t, StronglyMeasurable (rand t))                    -- h_rand.1
--   (hindep : iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)   -- h_rand.2.1
--   (P : FunctionClass X) (i : P.Instances)
--   (bbalg : BlackBoxAlgorithm X) (potential : Potential P bbalg)
--   (ε p : ℝ) (eps_pos : 0 < ε) (p_pos : 0 < p)
--   (Good Worsen BigWorsen Jump : bbalg.State → Set (ℕ → Set.Icc (0:ℝ) 1))
--   (hGood      : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good q.1})
--   (hWorsen    : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen q.1})
--   (hBigWorsen : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen q.1})
--   (hJump      : MeasurableSet {q : bbalg.State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump q.1})
--   (improves : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u ∈ Good s,
--       potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) ≤ potential.g i s - ε)
--   (worsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
--       potential.g i s < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) → u ∈ Worsen s)
--   (bigworsens : ∀ s, ReachableWith (P.F i) bbalg s → 0 < potential.g i s → ∀ u,
--       potential.g i s + ε < potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) → u ∈ BigWorsen s)
--   (jumps : ∀ s, ReachableWith (P.F i) bbalg s → ∀ u ∈ Jump s,
--       potential.g i (bbalg.step (u, s, P.F i (bbalg.query s))) = 0)
--   (pj : ℝ) (pj_pos : 0 < pj) (pj_lt_one : pj < 1)
--   (p_mass : ∀ t, ∀ s, 0 < potential.g i s → p ≤ (μ {ω | rand (t+1) ω ∈ Good s}).toReal)
--   (q_mass : ∀ t, ∀ s, 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ Worsen s}).toReal ≤ p/2)
--   (r_mass : ∀ t, ∀ s, 0 < potential.g i s → (μ {ω | rand (t+1) ω ∈ BigWorsen s}).toReal ≤ ε*(p/4))
--   (jump_mass : ∀ t, ∀ s, pj ≤ (μ {ω | rand (t+1) ω ∈ Jump s}).toReal)
--   : ∫ ω, ((runtime_bbalg_fun (P.F i) rand bbalg ω : ENNReal).toReal) ∂μ ≤ 4 / (ε*p)
-- 
-- -- FOUR FACTS ABOUT THAT SIGNATURE THAT DECIDE YOUR DESIGN (do not guess these):
-- --  F1. ONE ε and ONE p serve ALL non-optimal states. `p_mass` demands `p ≤ μ(Good s)` for EVERY
-- --      s with g s > 0, so p is the MINIMUM over states, not a typical value. Likewise ε is the
-- --      WORST-CASE one-step drop. Designing for the average case fails here.
-- --  F2. `jump_mass` has NO `0 < g s` guard — unlike p_mass/q_mass/r_mass. It must hold at EVERY
-- --      state, optimal ones included. Choose `Jump s` so its PROBABILITY does not depend on s
-- --      (e.g. "the draw that produces one fixed bitstring"); a Jump set whose mass varies with s
-- --      makes this obligation false at the states where the mass is smallest.
-- --  F3. `worsens`/`bigworsens` are CONTRAPOSITIVES: you must show that ANY draw which increases
-- --      the potential lies in `Worsen s`. There are two ways to satisfy them, and BOTH are normal:
-- --        • `Worsen s = ∅` — available exactly when the potential can never increase from a
-- --          reachable non-optimal state. A selection rule that keeps the better of (new, stored)
-- --          gives this, and the proof is one `absurd` line.
-- --        • a NON-EMPTY `Worsen s` — a combinatorially described set containing every
-- --          potential-increasing draw, discharged at the mass stage by `μ(Worsen s) ≤ p/2`.
-- --      The second is the general case and is what a design that resamples freely, or that updates
-- --      a learned model in a way that can regress, will need. The real content of the `≤ p/2` bound
-- --      is that IMPROVING draws must be at least twice as likely as worsening ones — a property of
-- --      the step rule, checked at Stage 10a. Note the asymmetry that makes this easier than it
-- --      looks: `Worsen` may be any SUPERSET of the increasing draws, so a coarse, easily-described
-- --      set with a computable mass is preferable to the exact one.
-- --  F4. `Potential.ub` forces g ∈ [0,1]. A normalised potential drops by about 1/n per improving
-- --      step, so ε1 ≈ 1/n — NOT 1. The bound is 4/(ε·p); with ε ≈ 1/n and p ≈ 1/n it is ≈ 4n².
-- 
-- -- MEASURABILITY OF A DRAW SET (Stage 10e). The obligation is measurability of a SUBSET of
-- -- `State × draws`, not of a function, so `measurable_tuple` does not apply. Exactly three idioms
-- -- cover every set shape this pipeline produces:
-- --   (i) EMPTY set (a negative set Stage 10a determined to be empty):
-- --         exact MeasurableSet.const False
-- --   (ii) STATE-INDEPENDENT set cut out by `sampler draw = <constant bitstring>`:
-- --         exact ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
-- --           (measurableSet_singleton c)
-- --       (`Measurable f` IS `∀ s, MeasurableSet s → MeasurableSet (f ⁻¹' s)`, and `f ⁻¹' {c}` is
-- --        definitionally `{q | f q = c}` — so you APPLY the measurability fact to the singleton.
-- --        `MeasurableSet {c}` is free: Bitstring n carries the ⊤ σ-algebra.)
-- --   (iii) STATE-DEPENDENT set cut out by `sampler draw = <function of the state>`:
-- --         exact measurableSet_eq_fun_of_countable <measurable in the draw> <measurable in the state>
-- --       e.g. `measurableSet_eq_fun_of_countable ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
-- --             ((measurable_from_top (f := fun s => targetOf s)).comp measurable_fst)`.
-- --       `measurable_from_top` discharges any function OUT OF a Bitstring/finite type.
-- -- Idiom (ii) is strictly cheaper than (iii); prefer a state-independent set wherever the design
-- -- allows it (and F2 says the Jump set must be one anyway).


abbrev Alg1State (n : PNat) : Type := Bitstring n × Bool × Bitstring n × ℝ × ℝ × ℝ

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0,
   1 / ((n:ℝ) + 4), 1 / ((n:ℝ) + 4))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, a, fa, rD, rU) := state
  -- clamp window: lo = rlo n = 1/(2(n+4)), hi = rhi n = 2/(n+4)  (clampRate n r = min hi (max lo r))
  let lo : ℝ := 1 / (2 * ((n:ℝ) + 4))
  let hi : ℝ := 2 / ((n:ℝ) + 4)
  let (a', fa', rD', rU') :=
    if isInitialised then
      (if fx' ≥ fa then
        (if onemax x' < onemax a then
          (x', fx', min hi (max lo (2 * rD)), min hi (max lo (rU / 2)))
        else
          (x', fx', min hi (max lo (rD / 2)), min hi (max lo (2 * rU))))
      else (a, fa, rD, rU))
    else (x', fx', rD, rU)
  let ps : Fin n → ENNReal := fun i =>
    if getBit a' i then ENNReal.ofReal (min hi (max lo rD'))
    else ENNReal.ofReal (min hi (max lo rU'))
  let nextQuery := xorBitstring a' (rand_bits_of_rand2_vec n ps rand)
  (nextQuery, true, a', fa', rD', rU')






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  -- leaf A: nextQuery = xorBitstring a' (sampler) — peel the XOR (a function out of the countable
  -- ⊤-space Bitstring n × Bitstring n) and continue on the two arguments
  try any_goals (refine (measurable_of_countable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp (Measurable.prod_mk ?_ ?_) <;> (try measurable_tuple))
  -- leaf B: the state-dependent per-bit sampler
  try any_goals (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  -- leaf C: getBit reads of the selected anchor (an if-expression of state fields)
  try any_goals (refine (measurable_getBit _).comp ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  -- leaf D: clamped rates inside ENNReal.ofReal
  try any_goals (refine measurable_ofReal_clamp _ _ ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  -- leaf E: the onemax guard was unfolded by measurable_tuple into per-bit `bool_to_real (getBit x i)`
  -- reads of plain state fields: Bool → ℝ out of a countable ⊤-space, composed with a getBit leaf
  try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> measurable_proj)
  -- leaf F: any remaining onemax read as a whole
  try any_goals (refine (measurable_of_countable onemax).comp ?_ <;> (try measurable_tuple) <;> (try measurable_proj))
  all_goals (try measurable_proj)
  all_goals (try measurable_tuple)
  all_goals (try exact measurable_const)





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, a, fa, rD, rU⟩ := state
  -- Feeding back f := fa makes the acceptance test `fa ≥ fa` succeed, so the selected anchor a' is
  -- the current query q in EVERY branch (accepted, or not yet initialised). The seed is the mask
  -- carrying q to x. The bias is clamped at the point of use (CASE A), so hreach is not needed.
  have hn : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hhi : (2:ℝ) / (((n:ℕ):ℝ) + 4) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (2 / (((n:ℕ):ℝ) + 4)) (max (1 / (2 * (((n:ℕ):ℝ) + 4))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) hhi)
  refine ⟨rand_of_bitstring n (xorBitstring q x), fa, ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  cases isInit <;>
    (first
      | rw [if_neg (show ¬ (false = true) by decide)]
      | rw [if_pos (show true = true from rfl)]
      | skip) <;>
    (try dsimp only) <;> (try split_ifs) <;> (try dsimp only) <;>
    first
      | exact absurd (le_refl fa) ‹¬ fa ≥ fa›
      | (rw [rand_inverse_vec] <;>
          first
            | (intro i; (try dsimp only); split_ifs <;> exact hclamp _)
            | exact xor_bitstring_xxy _ _
            | simp [xor_bitstring_xxy])





lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  obtain ⟨q, isInit, a, fa, rD, rU⟩ := state
  -- CASE A bound: the bias is clamped at the point of use, so every ps i < 1 whatever the branch.
  have hn : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hhi : (2:ℝ) / (((n:ℕ):ℝ) + 4) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (2 / (((n:ℕ):ℝ) + 4)) (max (1 / (2 * (((n:ℕ):ℝ) + 4))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) hhi)
  -- whatever the selected anchor b is, the all-zeros mask returns b and the all-ones mask its
  -- complement, which differ at bit 0
  have key : ∀ b : Bitstring n,
      xorBitstring b (all_zeros_bitstring n) ≠ xorBitstring b (all_ones_bitstring n) := by
    intro b
    apply bitstring_uneq
    refine ⟨⟨0, n.pos⟩, ?_⟩
    rw [getBit_xorBitstring, getBit_xorBitstring, getBit_all_zeros, getBit_all_ones]
    cases getBit b ⟨0, n.pos⟩ <;> decide
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
          rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  unfold algorithm1_query algorithm1_step
  dsimp only
  rw [rand_inverse_vec, rand_inverse_vec] <;>
    first
      | exact key _
      | (intro i; (try dsimp only); split_ifs <;> exact hclamp _)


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
  have hn : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hhi : (2:ℝ) / (((n:ℕ):ℝ) + 4) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (2 / (((n:ℕ):ℝ) + 4)) (max (1 / (2 * (((n:ℕ):ℝ) + 4))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) hhi)
  -- Witness: the init state whose first query is all-ones (reachable by `base`), one step with
  -- f = 0 (first call: the anchor becomes that query), and the seed whose mask is all-zeros.
  -- The next query is then anchor ⊕ 0 = all-ones, while uniform sampling from the same seed
  -- yields all-zeros.
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
          algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
          ReachableState.base _, ?_⟩
  have hq : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0))
      = all_ones_bitstring n := by
    unfold algorithm1_query algorithm1_step algorithm1_init
    dsimp only
    rw [rand_inverse']
    (first
      | rw [if_neg (show ¬ (false = true) by decide)]
      | skip)
    (try dsimp only)
    rw [rand_inverse_vec] <;>
      first
        | exact xor_bitstring_all_zeros _
        | (intro i; (try dsimp only); split_ifs <;> exact hclamp _)
        | simp [xor_bitstring_all_zeros]
        | (apply (bitstring_ext_iff _ _).mp; intro i;
           rw [getBit_xorBitstring, getBit_all_zeros]; simp)
  rw [hq, rand_inverse']
  exact all_ones_ne_all_zeros n





lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) ≤ ((n:ℕ):ℝ) := Nat.cast_nonneg _
  have hhi : (2:ℝ) / (((n:ℕ):ℝ) + 4) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hclamp : ∀ r : ℝ,
      ENNReal.ofReal (min (2 / (((n:ℕ):ℝ) + 4)) (max (1 / (2 * (((n:ℕ):ℝ) + 4))) r)) < 1 :=
    fun r => ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (min_le_left _ _) hhi)
  have hxz : ∀ b : Bitstring n, xorBitstring b (all_zeros_bitstring n) = b := by
    intro b
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit b i <;> rfl
  have hxx : ∀ b : Bitstring n, xorBitstring b b = all_zeros_bitstring n := by
    intro b
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit b i <;> rfl
  -- One-step facts for a seed rand_of_bitstring n m, split by the initialisation flag.
  -- Flag false (first call): the query is adopted as anchor unconditionally.
  have Ff : ∀ (s : Alg1State n) (f : ℝ) (m : Bitstring n), s.2.1 = false →
      (algorithm1_step n (rand_of_bitstring n m, s, f)).1 = xorBitstring s.1 m ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.1 = true ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.2.1 = s.1 ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.2.2.1 = f := by
    intro s f m hs
    obtain ⟨q, b, a, fa, rD, rU⟩ := s
    cases b
    · unfold algorithm1_step
      dsimp only
      rw [rand_inverse_vec] <;>
        first
          | exact ⟨rfl, rfl, rfl, rfl⟩
          | (split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
          | (intro i; (try dsimp only); split_ifs <;> exact hclamp _)
    · first
        | exact Bool.noConfusion hs
        | simp at hs
  -- Flag true: positive-guard selection.
  have Ft : ∀ (s : Alg1State n) (f : ℝ) (m : Bitstring n), s.2.1 = true →
      (algorithm1_step n (rand_of_bitstring n m, s, f)).1 =
        xorBitstring (if f ≥ s.2.2.2.1 then s.1 else s.2.2.1) m ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.1 = true ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.2.1 =
        (if f ≥ s.2.2.2.1 then s.1 else s.2.2.1) ∧
      (algorithm1_step n (rand_of_bitstring n m, s, f)).2.2.2.1 =
        (if f ≥ s.2.2.2.1 then f else s.2.2.2.1) := by
    intro s f m hs
    obtain ⟨q, b, a, fa, rD, rU⟩ := s
    cases b
    · first
        | exact Bool.noConfusion hs
        | simp at hs
    · unfold algorithm1_step
      dsimp only
      rw [rand_inverse_vec] <;>
        first
          | (split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)
          | exact ⟨rfl, rfl, rfl, rfl⟩
          | (intro i; (try dsimp only); split_ifs <;> exact hclamp _)
  -- the init state whose first query is all-ones
  have e1 : (algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n))).1
      = all_ones_bitstring n := by
    show rand_bits_of_rand2 n (1/2) (rand_of_bitstring n (all_ones_bitstring n)) = _
    exact rand_inverse' n _
  have eb : (algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n))).2.1 = false := rfl
  -- S1 := step (rI, init rI, 0): query 0…0, flag true, anchor 1…1, fAnchor 0
  obtain ⟨h1q, h1b, h1a, h1f⟩ :=
    Ff (algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n))) 0 (all_ones_bitstring n) eb
  rw [e1, hxx] at h1q
  rw [e1] at h1a
  refine ⟨algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
            algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0),
          ReachableState.next _ _ (ReachableState.base _),
          rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
          0, -1, 0, ?_⟩
  -- S2a := step (rZ, S1, 0): accepted, anchor 0…0.   S2b := step (rZ, S1, -1): rejected, anchor 1…1.
  obtain ⟨h2q, h2b, h2a, h2f⟩ :=
    Ft (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) 0 (all_zeros_bitstring n) h1b
  rw [h1f, if_pos (show (0:ℝ) ≥ 0 from le_refl 0), h1q, hxx] at h2q
  rw [h1f, if_pos (show (0:ℝ) ≥ 0 from le_refl 0)] at h2f
  obtain ⟨h2q', h2b', h2a', h2f'⟩ :=
    Ft (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
        algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0)) (-1) (all_zeros_bitstring n) h1b
  rw [h1f, if_neg (show ¬ ((-1:ℝ) ≥ 0) by norm_num), h1a, hxz] at h2q'
  rw [h1f, if_neg (show ¬ ((-1:ℝ) ≥ 0) by norm_num)] at h2f'
  -- third step from each with the all-zeros mask and f = 0 (accepted in both): the query is the anchor
  obtain ⟨h3q, -, -, -⟩ :=
    Ft (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n),
        algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
          algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0), 0)) 0 (all_zeros_bitstring n) h2b
  rw [h2f, if_pos (show (0:ℝ) ≥ 0 from le_refl 0), h2q, hxz] at h3q
  obtain ⟨h3q', -, -, -⟩ :=
    Ft (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n),
        algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
          algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0), -1)) 0 (all_zeros_bitstring n) h2b'
  rw [h2f', if_pos (show (0:ℝ) ≥ 0 from le_refl 0), h2q', hxz] at h3q'
  unfold algorithm1_query
  rw [h3q, h3q']
  exact (all_ones_ne_all_zeros n).symm





lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_zeros_bitstring n, (0:ℝ),
             1 / (((n:ℕ):ℝ) + 4), 1 / (((n:ℕ):ℝ) + 4)),
          (all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ),
             1 / (((n:ℕ):ℝ) + 4), 1 / (((n:ℕ):ℝ) + 4)), rfl, ?_⟩
  intro h
  have h' := congrArg (fun s : Alg1State n => s.2.1) h
  exact Bool.noConfusion h'




def Alg1State_ms    (n : PNat) : MeasurableSpace (Alg1State n) := Prod.instMeasurableSpace

def Alg1State_ts    (n : PNat) : TopologicalSpace (Alg1State n) := instTopologicalSpaceProd

def Alg1State_pms   (n : PNat) : PseudoMetrizableSpace (Alg1State n) := pseudoMetrizableSpace_prod

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := Prod.borelSpace

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := instSecondCountableTopologyProd






lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  unfold algorithm1_init
  first
    | (measurable_tuple
       all_goals (first
         | exact measurable_rand_bits_of_rand2 n (1/2)
         | exact measurable_const
         | measurable_proj))
    | (refine Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2)) ?_
       exact measurable_const)
    | measurability





lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  unfold algorithm1_query
  exact measurable_fst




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
  @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query state))
    (Classical.propDecidable _)
    0
    (if (problemClass n).F z (if state.2.1 then (if (problemClass n).F z state.1 ≥ (problemClass n).F z state.2.2.1 then state.1 else state.2.2.1) else state.1) ≥ -(n:ℝ) then
      1/2 + (-((problemClass n).F z (if state.2.1 then (if (problemClass n).F z state.1 ≥ (problemClass n).F z state.2.2.1 then state.1 else state.2.2.1) else state.1))) / (4 * (n:ℝ))
    else
      3/4 + ((uncovered n bandwidthBound z.val (if state.2.1 then (if (problemClass n).F z state.1 ≥ (problemClass n).F z state.2.2.1 then state.1 else state.2.2.1) else state.1) : ℕ) : ℝ)
              / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)))


lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have key0 : ∀ (a c : ℝ), 0 < c → a ≤ 0 → 1/2 + (-a) / (4 * c) ≥ 0 := by
    intro a c hc ha
    have : 0 ≤ (-a) / (4 * c) := div_nonneg (by linarith) (by positivity)
    linarith
  have key0' : ∀ (u m : ℝ), 0 ≤ u → 0 ≤ m → 3/4 + u / (4 * (m + 1)) ≥ 0 := by
    intro u m hu hm
    have : 0 ≤ u / (4 * (m + 1)) := div_nonneg hu (by positivity)
    linarith
  have hk : (0:ℝ) ≤ ((bandwidthBound:ℕ):ℝ) := Nat.cast_nonneg _
  unfold potential1_fun
  split_ifs <;>
    first
      | (norm_num; done)
      | exact key0 _ _ (by exact_mod_cast n.pos) (by apply vc_F_ub)
      | exact key0' _ _ (Nat.cast_nonneg _) (by positivity)

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have key1 : ∀ (a c : ℝ), 0 < c → -a ≤ c → (-a) / (4 * c) ≤ 1/4 := by
    intro a c hc ha
    have h4 : (0:ℝ) < 4 * c := by positivity
    first
      | (rw [div_le_iff h4]; linarith)
      | (rw [div_le_iff₀ h4]; linarith)
  have key2 : ∀ (u m : ℝ), 0 ≤ u → u ≤ m → u / (4 * (m + 1)) ≤ 1/4 := by
    intro u m hu hum
    have h4 : (0:ℝ) < 4 * (m + 1) := by linarith
    first
      | (rw [div_le_iff h4]; linarith)
      | (rw [div_le_iff₀ h4]; linarith)
  have huN : ∀ x : Bitstring n, ((uncovered n bandwidthBound z.val x : ℕ) : ℝ)
      ≤ ((bandwidthBound:ℕ):ℝ) * ((n:ℕ):ℝ) := by
    intro x
    have h : uncovered n bandwidthBound z.val x ≤ bandwidthBound * n := by apply vc_uncovered_le
    exact_mod_cast h
  unfold potential1_fun
  split_ifs <;>
    first
      | (norm_num; done)
      | (refine le_trans (add_le_add_left (key1 _ _ ?_ ?_) _) (by norm_num)
         · exact_mod_cast n.pos
         · linarith)
      | (refine le_trans (add_le_add_left (key2 _ _ ?_ ?_) _) (by norm_num)
         · exact Nat.cast_nonneg _
         · exact huN _)





lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hn : (0:ℝ) < ((n:ℕ):ℝ) := by exact_mod_cast n.pos
  have hk : (0:ℝ) ≤ ((bandwidthBound:ℕ):ℝ) := Nat.cast_nonneg _
  unfold potential1_fun
  constructor
  · -- (→) both band branches are ≥ 1/2 > 0, so g ≤ 0 forces the indicator branch = optimality
    intro h
    split_ifs at h with hopt
    all_goals
      first
        | exact hopt
        | exact absurd h (not_le.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
            (le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr (by apply vc_F_ub)) (by positivity)))))
        | exact absurd h (not_le.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4)
            (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity)))))
  · -- (←) the guard holds, so g = 0
    intro hopt
    rw [if_pos hopt]





lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  -- Witness: the edgeless instance; state with query all-ones (not optimal; fitness −n), flag true,
  -- anchor = one chosen vertex (fitness −1). Since −n < −1 the effective anchor is the stored one, a
  -- cover, so g = 1/2 + 1/(4n) ∈ (1/2, 3/4).
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast n.pos
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by
    have h2 : (2:ℕ) ≤ (n:ℕ) := hn
    exact_mod_cast h2
  have h4n : (0:ℝ) < 4 * (n:ℝ) := by positivity
  refine ⟨problemWitness n, (all_ones_bitstring n, true, flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, (-1:ℝ), 1 / ((n:ℝ) + 4), 1 / ((n:ℝ) + 4)), ?_⟩
  have hnotopt : ¬ (∀ y : Bitstring n, (problemClass n).F (problemWitness n) y ≤
      (problemClass n).F (problemWitness n) ((algorithm1 n).query (all_ones_bitstring n, true, flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, (-1:ℝ), 1 / ((n:ℝ) + 4), 1 / ((n:ℝ) + 4)))) := by
    intro hopt
    have h : all_ones_bitstring n = all_zeros_bitstring n := by
      first
        | exact (vc_witness_optimality n (all_ones_bitstring n)).mp hopt
        | exact (vc_witness_optimality n _).mp hopt
        | exact (vc_witness_optimality _ _).mp hopt
        | exact (vc_witness_optimality _).mp hopt
    exact all_ones_ne_all_zeros n h
  have hF : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = -1 := by
    first
      | exact vc_witness_F_flip_zero
      | exact vc_witness_F_flip_zero n
      | apply vc_witness_F_flip_zero
  have hFones : (problemClass n).F (problemWitness n) (all_ones_bitstring n) = -(n:ℝ) := by
    first
      | exact vc_F_allOnes
      | exact vc_F_allOnes n _
      | exact vc_F_allOnes _ _
      | apply vc_F_allOnes
      | (rw [vc_witness_F, onemax_all_ones])
      | (rw [vc_witness_F n, onemax_all_ones])
      | simp [vc_witness_F, onemax_all_ones]
  have hlt : ¬ ((-(n:ℝ)) ≥ -1) := by
    intro h; linarith
  have hcov : (-1:ℝ) ≥ -(n:ℝ) := by linarith
  have hg : potential1_fun n (problemWitness n) (all_ones_bitstring n, true, flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, (-1:ℝ), 1 / ((n:ℝ) + 4), 1 / ((n:ℝ) + 4)) = 1/2 + (-(-1:ℝ)) / (4 * (n:ℝ)) := by
    unfold potential1_fun
    rw [if_neg hnotopt]
    show (if (problemClass n).F (problemWitness n) (if true = true then (if (problemClass n).F (problemWitness n) (all_ones_bitstring n) ≥ (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) then all_ones_bitstring n else flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) else all_ones_bitstring n) ≥ -(n:ℝ) then
            1/2 + (-((problemClass n).F (problemWitness n) (if true = true then (if (problemClass n).F (problemWitness n) (all_ones_bitstring n) ≥ (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) then all_ones_bitstring n else flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) else all_ones_bitstring n))) / (4 * (n:ℝ))
          else
            3/4 + ((uncovered n bandwidthBound (problemWitness n).val (if true = true then (if (problemClass n).F (problemWitness n) (all_ones_bitstring n) ≥ (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) then all_ones_bitstring n else flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) else all_ones_bitstring n) : ℕ) : ℝ)
                    / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1))) = _
    rw [if_pos (show true = true from rfl), hFones, hF, if_neg hlt, hF, if_pos hcov]
  rw [hg]
  have hx0 : 0 ≤ (-(-1:ℝ)) / (4 * (n:ℝ)) := div_nonneg (by norm_num) h4n.le
  have hx1 : (-(-1:ℝ)) / (4 * (n:ℝ)) ≤ 1/4 := by
    first
      | (rw [div_le_iff h4n]; linarith)
      | exact (div_le_iff h4n).mpr (by linarith)
      | (rw [div_le_iff₀ h4n]; linarith)
  constructor
  · linarith
  · linarith





lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  unfold potential1_fun
  have hset : MeasurableSet {s : (algorithm1 n).State |
      ∀ y, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)} := by
    have hEq : {s : (algorithm1 n).State |
        ∀ y, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)}
        = (fun s : (algorithm1 n).State => s.1) ⁻¹'
            {x : Bitstring n | ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x} := rfl
    rw [hEq]
    first
      | exact measurable_fst MeasurableSpace.measurableSet_top
      | exact measurable_fst (measurableSet_discrete _)
      | exact measurable_fst (MeasurableSet.of_discrete)
      | exact measurable_fst trivial
      | (apply measurable_fst; exact MeasurableSpace.measurableSet_top)
  -- the effective anchor as a function of the state is measurable: two atomic-guard `if`s over
  -- projections, whose guards are a Bool test and a comparison of two measurable real functions
  have hq : Measurable (fun a : (algorithm1 n).State => a.1) := by measurable_proj
  have hanc : Measurable (fun a : (algorithm1 n).State => a.2.2.1) := by measurable_proj
  have hb : Measurable (fun a : (algorithm1 n).State => a.2.1) := by measurable_proj
  have hF1 : Measurable (fun a : (algorithm1 n).State => (problemClass n).F z a.1) :=
    (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp hq
  have hF2 : Measurable (fun a : (algorithm1 n).State => (problemClass n).F z a.2.2.1) :=
    (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp hanc
  have hsetB : MeasurableSet {a : (algorithm1 n).State | a.2.1 = true} :=
    hb (measurableSet_singleton true)
  have hsetGe : MeasurableSet {a : (algorithm1 n).State |
      (problemClass n).F z a.1 ≥ (problemClass n).F z a.2.2.1} :=
    measurableSet_le hF2 hF1
  have heff : Measurable (fun a : (algorithm1 n).State =>
      if a.2.1 = true then
        (if (problemClass n).F z a.1 ≥ (problemClass n).F z a.2.2.1 then a.1 else a.2.2.1)
      else a.1) :=
    Measurable.ite hsetB (Measurable.ite hsetGe hq hanc) hq
  refine Measurable.ite hset measurable_const ?_
  measurable_tuple
  try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => uncovered n bandwidthBound z.val x)).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => ((uncovered n bandwidthBound z.val x : ℕ) : ℝ))).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_getBit _).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals exact heff
  try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => uncovered n bandwidthBound z.val x)).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => ((uncovered n bandwidthBound z.val x : ℕ) : ℝ))).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals (refine (measurable_getBit _).comp ?_ <;> first | measurable_proj | exact heff)
  try any_goals exact heff
  all_goals (try measurable_proj)
  all_goals (try exact measurable_const)




noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n


theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := rfl







noncomputable def ε1  (n : PNat) : ℝ := 1 / (4 * (((bandwidthBound:ℝ) + 1) * (n:ℝ) + 1))

noncomputable def pGood1  (n : PNat) : ℝ := 1 / (16 * ((n:ℝ) + 4))

noncomputable def pj1 (n : PNat) : ℝ := (1 / (2 * ((n:ℝ) + 4))) ^ (n:ℕ)






lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h0 : (0:ℝ) ≤ 1 / (2 * ((n:ℝ) + 4)) := by positivity
  have h1 : 1 / (2 * ((n:ℝ) + 4)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hne : (n:ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp n.pos
  first
    | exact pow_lt_one h0 h1 hne
    | exact pow_lt_one₀ h0 h1 hne
    | exact (pow_lt_one_iff_of_nonneg h0 hne).mpr h1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- polynomial beats exponential: m^3 ≤ 2^m for m ≥ 10
  have cube_le : ∀ m : ℕ, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 10 with h | h
      · have hm9 : m = 9 := by omega
        subst hm9; norm_num
      · have h1 := ih h
        have hsq : 10 * m ≤ m ^ 2 := by nlinarith
        have hcu : 10 * m ^ 2 ≤ m ^ 3 := by nlinarith
        have h2 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by nlinarith
        calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := h2
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (m + 1) := by ring
  refine ⟨1, by norm_num, ⟨640 * (bandwidthBound + 2), by positivity⟩, ?_⟩
  intro n hn
  have hN : 640 * (bandwidthBound + 2) < (n:ℕ) := by
    first
      | exact hn
      | exact PNat.coe_lt_coe.mpr hn
      | simpa using hn
  -- the ℕ inequality 128((k+1)n+1)(n+4) < 2^n
  have hpoly : 128 * ((bandwidthBound + 1) * (n:ℕ) + 1) * ((n:ℕ) + 4) < 2 ^ (n:ℕ) := by
    have hn1 : 1 ≤ (n:ℕ) := n.pos
    have h3 : 128 * ((bandwidthBound + 1) * (n:ℕ) + 1) * ((n:ℕ) + 4)
        ≤ 640 * (bandwidthBound + 2) * (n:ℕ) ^ 2 := by nlinarith
    have h4 : 640 * (bandwidthBound + 2) * (n:ℕ) ^ 2 < (n:ℕ) ^ 3 := by nlinarith
    have h5 : (n:ℕ) ^ 3 ≤ 2 ^ (n:ℕ) := cube_le n (by omega)
    omega
  have hR : (128:ℝ) * (((bandwidthBound:ℝ) + 1) * (n:ℝ) + 1) * ((n:ℝ) + 4) < 2 ^ (n:ℕ) := by
    exact_mod_cast hpoly
  have hp0 : p0 n = (1/2:ℝ) ^ (n:ℕ) := by
    unfold p0 punif_n
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hk : (0:ℝ) ≤ (bandwidthBound:ℝ) := Nat.cast_nonneg _
  unfold ε0 ε1 pGood1
  rw [hp0, one_mul, one_div_pow, mul_one_div, _root_.div_mul_div_comm, one_mul]
  rw [div_lt_div_iff (by positivity) (by positivity)]
  have hD : ((1:ℝ) + 1) * (4 * (((bandwidthBound:ℝ) + 1) * (n:ℝ) + 1) * (16 * ((n:ℝ) + 4)))
      = 128 * (((bandwidthBound:ℝ) + 1) * (n:ℝ) + 1) * ((n:ℝ) + 4) := by ring
  first
    | (rw [hD, one_mul]; exact hR)
    | nlinarith [hR, hD]




noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  -- the step's own selection and rate update, with the TRUE fitness of the current query fed in
  let a' : Bitstring n :=
    if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then s.1 else s.2.2.1) else s.1
  let rD' : ℝ :=
    if s.2.1 then
      (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then
        (if onemax s.1 < onemax s.2.2.1 then
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * s.2.2.2.2.1))
        else
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (s.2.2.2.2.1 / 2)))
      else s.2.2.2.2.1)
    else s.2.2.2.2.1
  let rU' : ℝ :=
    if s.2.1 then
      (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then
        (if onemax s.1 < onemax s.2.2.1 then
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (s.2.2.2.2.2 / 2))
        else
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * s.2.2.2.2.2)))
      else s.2.2.2.2.2)
    else s.2.2.2.2.2
  let ps : Fin n → ENNReal := fun i =>
    if getBit a' i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rD'))
    else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rU'))
  { u | ∃ v : Fin n,
      ((¬ isCover n bandwidthBound z.val a' ∧ getBit a' v = false ∧
          ∃ w : Fin n, z.val.G.Adj v w ∧ getBit a' w = false) ∨
       (isCover n bandwidthBound z.val a' ∧ getBit a' v = true ∧
          ∀ w : Fin n, z.val.G.Adj w v → getBit a' w = true)) ∧
      rand_bits_of_rand2_vec n ps u = flipBit (all_zeros_bitstring n) v }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  -- the step's own selection and rate update, with the TRUE fitness of the current query fed in
  let a' : Bitstring n :=
    if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then s.1 else s.2.2.1) else s.1
  let rD' : ℝ :=
    if s.2.1 then
      (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then
        (if onemax s.1 < onemax s.2.2.1 then
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * s.2.2.2.2.1))
        else
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (s.2.2.2.2.1 / 2)))
      else s.2.2.2.2.1)
    else s.2.2.2.2.1
  let rU' : ℝ :=
    if s.2.1 then
      (if (problemClass n).F z s.1 ≥ s.2.2.2.1 then
        (if onemax s.1 < onemax s.2.2.1 then
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (s.2.2.2.2.2 / 2))
        else
          min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * s.2.2.2.2.2)))
      else s.2.2.2.2.2)
    else s.2.2.2.2.2
  let ps : Fin n → ENNReal := fun i =>
    if getBit a' i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rD'))
    else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rU'))
  haveI hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun a b h => (bitstring_ext_iff a b).mp (fun i => congrFun h i))
  haveI hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  let xstar : Bitstring n := Classical.choose (Finite.exists_max ((problemClass n).F z))
  { u | rand_bits_of_rand2_vec n ps u = xorBitstring a' xstar }






lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  -- the anchor the step is about to store, as a function of q = (s, u): two atomic-guard ifs
  have hq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := by measurable_proj
  have hanc : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) := by measurable_proj
  have hb : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) := by measurable_proj
  have hfa : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.2.1) := by measurable_proj
  have hF1 : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (problemClass n).F z q.1.1) :=
    (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp hq
  have hA : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (if q.1.2.1 = true then
        (if (problemClass n).F z q.1.1 ≥ q.1.2.2.2.1 then q.1.1 else q.1.2.2.1)
      else q.1.1)) :=
    Measurable.ite (hb (measurableSet_singleton true))
      (Measurable.ite (measurableSet_le hfa hF1) hq hanc) hq
  simp only [Good1, Set.mem_setOf_eq]
  rw [Set.setOf_exists]
  refine MeasurableSet.iUnion (fun v => ?_)
  rw [Set.setOf_and]
  refine MeasurableSet.inter ?_ ?_
  · -- the structural condition on the anchor: preimage of a set of bitstrings (all measurable)
    exact hA ((Set.to_countable {x : Bitstring n |
        (¬ isCover n bandwidthBound z.val x ∧ getBit x v = false ∧
            ∃ w : Fin n, z.val.G.Adj v w ∧ getBit x w = false) ∨
        (isCover n bandwidthBound z.val x ∧ getBit x v = true ∧
            ∀ w : Fin n, z.val.G.Adj w v → getBit x w = true)}).measurableSet)
  · -- the sampler with the state-dependent bias hits the constant target e_v
    refine (measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd) (measurableSet_singleton _)
    measurable_tuple
    try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_getBit _).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => onemax x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => ((uncovered n bandwidthBound z.val x : ℕ) : ℝ))).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => uncovered n bandwidthBound z.val x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact hA)
    try any_goals exact hA
    all_goals (try measurable_proj)
    all_goals (try exact measurable_const)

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
  -- the anchor the step is about to store, as a function of q = (s, u): two atomic-guard ifs
  have hq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.1) := by measurable_proj
  have hanc : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.1) := by measurable_proj
  have hb : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.1) := by measurable_proj
  have hfa : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => q.1.2.2.2.1) := by measurable_proj
  have hF1 : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) => (problemClass n).F z q.1.1) :=
    (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp hq
  have hA : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (if q.1.2.1 = true then
        (if (problemClass n).F z q.1.1 ≥ q.1.2.2.2.1 then q.1.1 else q.1.2.2.1)
      else q.1.1)) :=
    Measurable.ite (hb (measurableSet_singleton true))
      (Measurable.ite (measurableSet_le hfa hF1) hq hanc) hq
  simp only [Jump1, Set.mem_setOf_eq]
  -- sampler output = a state-dependent target (anchor ⊕ x*): idiom (iii)
  refine measurableSet_eq_fun_of_countable (measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd) ?_
  · -- the state-dependent bias vector
    measurable_tuple
    try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_getBit _).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => (problemClass n).F z x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => onemax x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => ((uncovered n bandwidthBound z.val x : ℕ) : ℝ))).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun x : Bitstring n => uncovered n bandwidthBound z.val x)).comp ?_ <;> first | measurable_proj | exact hA)
    try any_goals (refine (measurable_of_countable (fun b : Bool => bool_to_real b)).comp ((measurable_getBit _).comp ?_) <;> first | measurable_proj | exact hA)
    try any_goals exact hA
    all_goals (try measurable_proj)
    all_goals (try exact measurable_const)
  · -- q ↦ xorBitstring (anchor' q.1) x*: a function out of a countable ⊤-space of the measurable anchor
    exact (measurable_of_countable (fun p : Bitstring n × Bitstring n => xorBitstring p.1 p.2)).comp
      (hA.prod_mk measurable_const)





lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s hreach hpos u hu
  -- ── numeric facts about ε1 ──────────────────────────────────────────────────────────────
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hk : (0:ℝ) ≤ (bandwidthBound:ℝ) := Nat.cast_nonneg _
  have hε1 : ε1 n ≤ 1 / (4 * (n:ℝ)) := by
    unfold ε1
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hε2 : ε1 n ≤ 1 / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by
    unfold ε1
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have key1 : ∀ (a c : ℝ), 0 < c → -a ≤ c → (-a) / (4 * c) ≤ 1/4 := by
    intro a c hc ha
    have h4 : (0:ℝ) < 4 * c := by positivity
    first
      | (rw [div_le_iff h4]; linarith)
      | (rw [div_le_iff₀ h4]; linarith)
  -- ── the band function (the non-indicator part of potential1_fun) ───────────────────────
  obtain ⟨band, hband⟩ : ∃ band : Bitstring n → ℝ, ∀ x, band x = (if (problemClass n).F z x ≥ -(n:ℝ) then 1/2 + (-((problemClass n).F z x)) / (4 * (n:ℝ)) else 3/4 + ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1))) :=
    ⟨_, fun x => rfl⟩
  have hband_nn : ∀ x, 0 ≤ band x := by
    intro x
    rw [hband]
    have hF : (problemClass n).F z x ≤ 0 := vc_F_ub n z x
    split_ifs
    · have : 0 ≤ (-((problemClass n).F z x)) / (4 * (n:ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    · have : 0 ≤ ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := div_nonneg (Nat.cast_nonneg _) (by positivity)
      linarith
  -- ── KEY: a structurally improving single flip raises F and lowers band by ≥ ε1 ─────────
  have hkey : ∀ (A : Bitstring n) (v : Fin n),
      ((¬ isCover n bandwidthBound z.val A ∧ getBit A v = false ∧
          ∃ w : Fin n, z.val.G.Adj v w ∧ getBit A w = false) ∨
       (isCover n bandwidthBound z.val A ∧ getBit A v = true ∧
          ∀ w : Fin n, z.val.G.Adj w v → getBit A w = true)) →
      (problemClass n).F z A < (problemClass n).F z (flipBit A v) ∧ band (flipBit A v) ≤ band A - ε1 n := by
    intro A v himp
    rcases himp with ⟨hnc, hv0, w, hadj, hw0⟩ | ⟨hc, hv1, hnb⟩
    · -- non-cover: the flip covers a previously uncovered edge
      have hu_lt : uncovered n bandwidthBound z.val (flipBit A v) < uncovered n bandwidthBound z.val A :=
        vc_uncovered_flip_lt n z A v w hadj hv0 hw0
      have hFlt : (problemClass n).F z A < (problemClass n).F z (flipBit A v) :=
        vc_F_lt_of_uncovered_lt n z (flipBit A v) A hu_lt
      refine ⟨hFlt, ?_⟩
      have hAnc : ¬ ((problemClass n).F z A ≥ -(n:ℝ)) := fun h => hnc ((vc_isCover_iff_F_ge n z A).mpr h)
      have hu_pos : 1 ≤ uncovered n bandwidthBound z.val A := vc_uncovered_pos_of_not_cover n z A hnc
      have hu_posR : (1:ℝ) ≤ ((uncovered n bandwidthBound z.val A : ℕ) : ℝ) := by exact_mod_cast hu_pos
      have hu_ltR : ((uncovered n bandwidthBound z.val (flipBit A v) : ℕ) : ℝ) + 1 ≤ ((uncovered n bandwidthBound z.val A : ℕ) : ℝ) := by exact_mod_cast hu_lt
      have hden : (0:ℝ) < (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by positivity
      have hsub : (((uncovered n bandwidthBound z.val A : ℕ) : ℝ) - 1) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) = ((uncovered n bandwidthBound z.val A : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) - 1 / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by rw [sub_div]
      rw [hband, hband, if_neg hAnc]
      split_ifs with hfc
      · -- the flip produced a cover: its band is ≤ 3/4, while band A ≥ 3/4 + 1/D
        have hFf : (problemClass n).F z (flipBit A v) ≤ 0 := vc_F_ub n z _
        have hneg : -((problemClass n).F z (flipBit A v)) ≤ (n:ℝ) := neg_le_of_neg_le hfc
        have h1 : (-((problemClass n).F z (flipBit A v))) / (4 * (n:ℝ)) ≤ 1/4 := key1 _ _ hn hneg
        have h2 : (1:ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) ≤ ((uncovered n bandwidthBound z.val A : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by
          first
            | exact div_le_div_of_nonneg_right hu_posR hden.le
            | exact (div_le_div_right hden).mpr hu_posR
        linarith
      · -- still a non-cover: uncovered dropped by at least one
        have h2 : ((uncovered n bandwidthBound z.val (flipBit A v) : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) ≤ (((uncovered n bandwidthBound z.val A : ℕ) : ℝ) - 1) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by
          first
            | exact div_le_div_of_nonneg_right (by linarith) hden.le
            | exact (div_le_div_right hden).mpr (by linarith)
        linarith
    · -- cover: dropping a redundant vertex keeps a cover and gains exactly 1
      have hFeq : (problemClass n).F z (flipBit A v) = (problemClass n).F z A + 1 := vc_F_flip_redundant n z A hc v hv1 hnb
      have hcf : isCover n bandwidthBound z.val (flipBit A v) := vc_isCover_flip_of_redundant n z A hc v hnb
      refine ⟨by linarith, ?_⟩
      have hA1 : (problemClass n).F z A ≥ -(n:ℝ) := (vc_isCover_iff_F_ge n z A).mp hc
      have hA2 : (problemClass n).F z (flipBit A v) ≥ -(n:ℝ) := (vc_isCover_iff_F_ge n z _).mp hcf
      rw [hband, hband, if_pos hA2, if_pos hA1, hFeq]
      have hsub2 : (-((problemClass n).F z A + 1)) / (4 * (n:ℝ)) = (-((problemClass n).F z A)) / (4 * (n:ℝ)) - 1 / (4 * (n:ℝ)) := by
        ring
      linarith
  -- ── invariant: on initialised reachable states the stored fitness is the anchor's fitness ─
  have hinv : ∀ t : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1 := by
    intro t ht
    induction ht with
    | base rand =>
      intro h
      first
        | exact Bool.noConfusion h
        | exact absurd h (by simp [algorithm1, algorithm1_init])
    | @next t rand hprev ih =>
      intro _
      obtain ⟨q, b, a, fa, rD, rU⟩ := t
      cases b
      · rfl
      · dsimp only [algorithm1] at ih ⊢
        unfold algorithm1_step algorithm1_query
        dsimp only
        split_ifs <;> first | rfl | exact ih rfl
  -- ── xor with a unit mask is a single flip ──────────────────────────────────────────────
  have hxe : ∀ (A : Bitstring n) (v : Fin n),
      xorBitstring A (flipBit (all_zeros_bitstring n) v) = flipBit A v := by
    intro A v
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_xorBitstring]
    by_cases hi : i = v
    · subst hi
      rw [getBit_flipBit_same, getBit_flipBit_same, getBit_all_zeros]
      cases getBit A i <;> rfl
    · rw [getBit_flipBit_ne _ _ _ (fun h => hi h.symm), getBit_flipBit_ne _ _ _ (fun h => hi h.symm),
        getBit_all_zeros]
      cases getBit A i <;> rfl
  -- ── the state, its non-optimality, and the generic finishing step ──────────────────────
  obtain ⟨q, b, a, fa, rD, rU⟩ := s
  have hinvT := hinv (q, b, a, fa, rD, rU) hreach
  have hnotopt : ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query (q, b, a, fa, rD, rU))) := by
    intro hopt
    have h0 := (potential1_fun_opt n z (q, b, a, fa, rD, rU)).mpr hopt
    have h1 : (potential1 n).g z (q, b, a, fa, rD, rU) = potential1_fun n z (q, b, a, fa, rD, rU) := rfl
    linarith
  -- finish: from the step's components and hkey's bounds to the drop
  have finish : ∀ (T S' : (algorithm1 n).State) (A : Bitstring n) (v : Fin n),
      (problemClass n).F z A < (problemClass n).F z (flipBit A v) →
      band (flipBit A v) ≤ band A - ε1 n →
      S'.1 = flipBit A v → S'.2.1 = true → S'.2.2.1 = A →
      (potential1 n).g z T = band A →
      (potential1 n).g z S' ≤ (potential1 n).g z T - ε1 n := by
    intro T S' A v hFlt hdrop h1 h2 h3 hgT
    have hgS' : (potential1 n).g z S' ≤ band (flipBit A v) := by
      show potential1_fun n z S' ≤ band (flipBit A v)
      unfold potential1_fun
      by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query S')
      · rw [if_pos hopt]; exact hband_nn _
      · rw [if_neg hopt, hband, h2, h1, h3, if_pos (show true = true from rfl),
          if_pos (show (problemClass n).F z (flipBit A v) ≥ (problemClass n).F z A from hFlt.le)]
    linarith
  cases b
  · -- ── isInit = false: the step adopts q as anchor ──────────────────────────────────────
    simp only [Good1, Set.mem_setOf_eq, if_neg (show ¬ (false = true) by decide)] at hu
    obtain ⟨v, himp, hmask⟩ := hu
    obtain ⟨hFlt, hdrop⟩ := hkey q v himp
    have hS1 : ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU)))).1 = flipBit q v :=
      (congrArg (xorBitstring q) hmask).trans (hxe q v)
    have hgT : (potential1 n).g z (q, false, a, fa, rD, rU) = band q := by
      show potential1_fun n z (q, false, a, fa, rD, rU) = band q
      unfold potential1_fun
      rw [if_neg hnotopt, hband]
      rfl
    exact finish (q, false, a, fa, rD, rU) _ q v hFlt hdrop hS1 rfl rfl hgT
  · -- ── isInit = true: stored fitness = true fitness of the anchor (invariant) ─────────────
    have hfa : fa = (problemClass n).F z a := hinvT rfl
    subst hfa
    simp only [Good1, Set.mem_setOf_eq, if_pos (show true = true from rfl), ite_true, if_pos trivial] at hu
    obtain ⟨v, himp, hmask⟩ := hu
    have hgT : (potential1 n).g z (q, true, a, (problemClass n).F z a, rD, rU) = band (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a) := by
      show potential1_fun n z (q, true, a, (problemClass n).F z a, rD, rU) = band (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a)
      unfold potential1_fun
      rw [if_neg hnotopt, hband]
      rfl
    by_cases hacc : (problemClass n).F z q ≥ (problemClass n).F z a
    · by_cases hom : onemax q < onemax a
      · -- accepted, net shrink
        have hS1 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 = flipBit q v := by
          have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 =
              xorBitstring (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 (rand_bits_of_rand2_vec n (fun i => if getBit (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).2.2.1)) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).2.2.2))) u) := rfl
          simp only [if_pos hacc, if_pos hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0 hmask
          rw [h0, hmask, hxe]
        have hS3 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = q := by
          have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 := rfl
          simp only [if_pos hacc, if_pos hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0
          exact h0
        simp only [if_pos hacc, if_pos hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at himp hgT
        obtain ⟨hFlt, hdrop⟩ := hkey q v himp
        exact finish (q, true, a, (problemClass n).F z a, rD, rU) _ q v hFlt hdrop hS1 rfl hS3 hgT
      · -- accepted, net grow / equal
        have hS1 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 = flipBit q v := by
          have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 =
              xorBitstring (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 (rand_bits_of_rand2_vec n (fun i => if getBit (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).2.2.1)) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).2.2.2))) u) := rfl
          simp only [if_pos hacc, if_neg hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0 hmask
          rw [h0, hmask, hxe]
        have hS3 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = q := by
          have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = (if (problemClass n).F z q ≥ (problemClass n).F z a then
                (if onemax q < onemax a then
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
                else
                  (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
              else (a, (problemClass n).F z a, rD, rU)).1 := rfl
          simp only [if_pos hacc, if_neg hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0
          exact h0
        simp only [if_pos hacc, if_neg hom, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at himp hgT
        obtain ⟨hFlt, hdrop⟩ := hkey q v himp
        exact finish (q, true, a, (problemClass n).F z a, rD, rU) _ q v hFlt hdrop hS1 rfl hS3 hgT
    · -- rejected: the anchor stays a
      have hS1 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 = flipBit a v := by
        have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).1 =
            xorBitstring (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).1 (rand_bits_of_rand2_vec n (fun i => if getBit (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).1 i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).2.2.1)) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).2.2.2))) u) := rfl
        simp only [if_neg hacc, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0 hmask
        rw [h0, hmask, hxe]
      have hS3 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = a := by
        have h0 : ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))).2.2.1 = (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).1 := rfl
        simp only [if_neg hacc, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at h0
        exact h0
      simp only [if_neg hacc, ite_true, if_pos trivial, if_pos (show true = true from rfl)] at himp hgT
      obtain ⟨hFlt, hdrop⟩ := hkey a v himp
      exact finish (q, true, a, (problemClass n).F z a, rD, rU) _ a v hFlt hdrop hS1 rfl hS3 hgT










/- @task
Three more pointwise obligations. Like Stage 10f, none of them mentions a measure.

  Worsen1_worsens    : any draw that INCREASES the potential lies in Worsen1 n z s
  BigWorsen1_bigworsens : any draw that increases it by MORE THAN ε1 n lies in BigWorsen1 n z s
  Jump1_jumps        : every draw in Jump1 n z s sends the potential to EXACTLY 0

READ THE FIRST TWO AS CONTRAPOSITIVES. You are not describing what the sets contain; you are
proving that nothing OUTSIDE them can increase the potential. Which proof you write depends on
which case Stage 10a step 4 recorded.

CASE A — Stage 10a determined the potential cannot increase, so the sets are `∅`. The statement is
then "no draw increases the potential from a reachable non-optimal state", and the proof is:

  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr <the non-increase fact, applied to s and u>)

Prove that fact ONCE as a `have` — for a keep-the-better-of selection rule it comes from the `if`
in `algorithm1_step` by `split_ifs` plus the potential's monotonicity in the stored component —
and reuse it for both lemmas. `BigWorsen1_bigworsens` then follows from the SAME fact plus
`eps1_pos`, since `g s + ε < g s'` implies `g s < g s'`:

  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr <the same fact>)

CASE B — the sets are genuine. You must show that any draw increasing the potential LIES IN the
set you defined at Stage 10d. This is usually the easier direction of the two, because you get to
argue contrapositively from the set's own description:

  intro s hreach hpos u hlt
  by_contra hu
  dsimp [Worsen1] at hu            -- hu : the sampler output is NOT of the described shape
  -- derive from hu that g z (step (u, s, …)) ≤ g z s, contradicting hlt
  exact absurd hlt (not_lt.mpr <the bound that holds off the Worsen set>)

The looser your Stage-10d set, the easier this is — a set that already contains every draw you
cannot easily reason about turns this into a short case split. Note that
`BigWorsen1_bigworsens` may still be CASE A (with `BigWorsen1 = ∅`) even when
`Worsen1_worsens` is CASE B: it only has to catch draws that overshoot by a whole ε1.

Jump1_jumps is the mirror image of Stage 10f and usually EASIER, because the conclusion is an
equation rather than an inequality: reduce `query (step (u, s, …))` with cookbook C7, rewrite with
the membership hypothesis (which by construction says the sampler output IS an optimal point of z,
named via THE PROBLEM's optimality fact), then `dsimp [potential1,
potential1_fun]` and finish from `potential1_fun_opt` (Stage 9c), whose whole content is that
the potential's zero set is exactly the optimal-query states. For a g with an `if` guard on the
query this is `if_pos rfl`; for a gap-shaped g it is arithmetic that the gap is 0 there.

NOTE the missing hypothesis in Jump1_jumps: there is NO `0 < g z s`. The statement must hold
from every reachable state, including one that is already optimal. If your Jump1 set is the
"sampler outputs a fixed optimal point of z" set, this is automatic — the next query is optimal
regardless
of where you started. If it is not, this is the first place that will break, and Stage 10i is the
second.

IF A CASE-A PROOF WILL NOT CLOSE — you find a concrete draw that increases the potential — then
Stage 10a step 4 answered its question wrongly, and the fix is at Stage 10d: replace `∅` with a
genuine set and pay for it at Stage 10h with the `≤ pGood1 n / 2` mass bound. Report that
specifically, WITH the offending draw. Do not weaken the statement here, and do not conclude that
the design is unworkable: a non-empty Worsen set is an ordinary outcome, not a failure.
-/

lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  intro s hreach hpos u hlt
  -- CASE A: the potential never increases; derive the contradiction
  exfalso
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hk : (0:ℝ) ≤ (bandwidthBound:ℝ) := Nat.cast_nonneg _
  have key1 : ∀ (a c : ℝ), 0 < c → -a ≤ c → (-a) / (4 * c) ≤ 1/4 := by
    intro a c hc ha
    have h4 : (0:ℝ) < 4 * c := by positivity
    first
      | (rw [div_le_iff h4]; linarith)
      | (rw [div_le_iff₀ h4]; linarith)
  obtain ⟨band, hband⟩ : ∃ band : Bitstring n → ℝ, ∀ x, band x = (if (problemClass n).F z x ≥ -(n:ℝ) then 1/2 + (-((problemClass n).F z x)) / (4 * (n:ℝ)) else 3/4 + ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1))) :=
    ⟨_, fun x => rfl⟩
  have hband_nn : ∀ x, 0 ≤ band x := by
    intro x
    rw [hband]
    have hF : (problemClass n).F z x ≤ 0 := vc_F_ub n z x
    split_ifs
    · have : 0 ≤ (-((problemClass n).F z x)) / (4 * (n:ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
    · have : 0 ≤ ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := div_nonneg (Nat.cast_nonneg _) (by positivity)
      linarith
  -- band is monotone: better fitness, no larger band value
  have hmono : ∀ x y : Bitstring n, (problemClass n).F z x ≤ (problemClass n).F z y → band y ≤ band x := by
    intro x y hxy
    rw [hband, hband]
    have hden : (0:ℝ) < (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := by positivity
    by_cases hx : (problemClass n).F z x ≥ -(n:ℝ)
    · have hy : (problemClass n).F z y ≥ -(n:ℝ) := le_trans hx hxy
      rw [if_pos hx, if_pos hy]
      have h := div_le_div_of_nonneg_right (neg_le_neg hxy) (by positivity : (0:ℝ) ≤ 4 * (n:ℝ))
      linarith
    · rw [if_neg hx]
      by_cases hy : (problemClass n).F z y ≥ -(n:ℝ)
      · rw [if_pos hy]
        have hneg : -((problemClass n).F z y) ≤ (n:ℝ) := neg_le_of_neg_le hy
        have h1 := key1 _ _ hn hneg
        have h2 : 0 ≤ ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) / (4 * ((bandwidthBound:ℝ) * (n:ℝ) + 1)) := div_nonneg (Nat.cast_nonneg _) hden.le
        linarith
      · rw [if_neg hy]
        have hu : uncovered n bandwidthBound z.val y ≤ uncovered n bandwidthBound z.val x :=
          vc_uncovered_le_of_F_le n z x y hxy
        have huR : ((uncovered n bandwidthBound z.val y : ℕ) : ℝ) ≤ ((uncovered n bandwidthBound z.val x : ℕ) : ℝ) := by exact_mod_cast hu
        have h := div_le_div_of_nonneg_right huR hden.le
        linarith
  -- invariant: on initialised reachable states the stored fitness is the anchor's fitness
  have hinv : ∀ t : (algorithm1 n).State, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      t.2.1 = true → t.2.2.2.1 = (problemClass n).F z t.2.2.1 := by
    intro t ht
    induction ht with
    | base rand =>
      intro h
      first
        | exact Bool.noConfusion h
        | exact absurd h (by simp [algorithm1, algorithm1_init])
    | @next t rand hprev ih =>
      intro _
      obtain ⟨q, b, a, fa, rD, rU⟩ := t
      cases b
      · rfl
      · dsimp only [algorithm1] at ih ⊢
        unfold algorithm1_step algorithm1_query
        dsimp only
        split_ifs <;> first | rfl | exact ih rfl
  obtain ⟨q, b, a, fa, rD, rU⟩ := s
  have hinvT := hinv (q, b, a, fa, rD, rU) hreach
  have hnotopt : ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query (q, b, a, fa, rD, rU))) := by
    intro hopt
    have h0 := (potential1_fun_opt n z (q, b, a, fa, rD, rU)).mpr hopt
    have h1 : (potential1 n).g z (q, b, a, fa, rD, rU) = potential1_fun n z (q, b, a, fa, rD, rU) := rfl
    linarith
  cases b
  · -- not initialised: the step stores q
    have hgT : (potential1 n).g z (q, false, a, fa, rD, rU) = band q := by
      show potential1_fun n z (q, false, a, fa, rD, rU) = band q
      unfold potential1_fun
      rw [if_neg hnotopt, hband]
      rfl
    have h2 : (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.1 = true := rfl
    have h3 : (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.2.1 = q := rfl
    -- the new state's effective anchor is at least as fit as A, so its band is no larger
    have hgS' : (potential1 n).g z ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU)))) ≤
        band (if (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.1 = true then
                (if (problemClass n).F z (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1 ≥ (problemClass n).F z (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.2.1 then (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1
                 else (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.2.1)
              else (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1) := by
      show potential1_fun n z ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU)))) ≤ _
      unfold potential1_fun
      by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU)))))
      · rw [if_pos hopt]; exact hband_nn _
      · rw [if_neg hopt, hband]
    have hFB : (problemClass n).F z q ≤ (problemClass n).F z (if (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.1 = true then
                (if (problemClass n).F z (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1 ≥ (problemClass n).F z (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.2.1 then (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1
                 else (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).2.2.1)
              else (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1) := by
      rw [h2, h3, if_pos (show true = true from rfl)]
      split_ifs <;> first | exact le_refl _ | assumption | (exact le_of_lt (lt_of_not_ge ‹_›))
    have hmB := hmono _ _ hFB
    linarith
  · -- initialised: stored fitness = true fitness of the anchor
    have hfa : fa = (problemClass n).F z a := hinvT rfl
    subst hfa
    have hgT : (potential1 n).g z (q, true, a, (problemClass n).F z a, rD, rU) = band (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a) := by
      show potential1_fun n z (q, true, a, (problemClass n).F z a, rD, rU) = band (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a)
      unfold potential1_fun
      rw [if_neg hnotopt, hband]
      rfl
    have h2 : (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.1 = true := rfl
    have h3 : (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.2.1 = (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a) := by
      show (if (problemClass n).F z q ≥ (problemClass n).F z a then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, (problemClass n).F z a, rD, rU)).1 = _
      split_ifs <;> rfl
    -- the new state's effective anchor is at least as fit as A, so its band is no larger
    have hgS' : (potential1 n).g z ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))) ≤
        band (if (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.1 = true then
                (if (problemClass n).F z (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1 ≥ (problemClass n).F z (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.2.1 then (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1
                 else (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.2.1)
              else (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1) := by
      show potential1_fun n z ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))) ≤ _
      unfold potential1_fun
      by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU)))))
      · rw [if_pos hopt]; exact hband_nn _
      · rw [if_neg hopt, hband]
    have hFB : (problemClass n).F z (if (problemClass n).F z q ≥ (problemClass n).F z a then q else a) ≤ (problemClass n).F z (if (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.1 = true then
                (if (problemClass n).F z (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1 ≥ (problemClass n).F z (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.2.1 then (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1
                 else (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).2.2.1)
              else (((algorithm1 n).step (u, (q, true, a, (problemClass n).F z a, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, (problemClass n).F z a, rD, rU))))).1) := by
      rw [h2, h3, if_pos (show true = true from rfl)]
      split_ifs <;> first | exact le_refl _ | assumption | (exact le_of_lt (lt_of_not_ge ‹_›))
    have hmB := hmono _ _ hFB
    linarith

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  intro s hreach hpos u hlt
  have hε : 0 < ε1 n := eps1_pos n n_gt_two
  have h := Worsen1_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ hε) hlt)
  -- both negative sets are ∅
  first
    | exact h
    | (simp only [Worsen1, Set.mem_empty_iff_false] at h; exact h.elim)

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s hreach u hu
  haveI hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun a b h => (bitstring_ext_iff a b).mp (fun i => congrFun h i))
  haveI hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hspec := Classical.choose_spec (Finite.exists_max ((problemClass n).F z))
  obtain ⟨q, b, a, fa, rD, rU⟩ := s
  cases b
  · simp only [Jump1, Set.mem_setOf_eq, Bool.false_eq_true, if_neg (show ¬ (false = true) by decide), if_neg not_false, ite_false, if_false] at hu
    -- the new query is q ⊕ (q ⊕ x*) = x*
    have h0 : (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1 = xorBitstring q (rand_bits_of_rand2_vec n (fun i => if getBit q i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rD)) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) rU))) u) := rfl
    rw [hu, xor_bitstring_xxy] at h0
    have hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))) := by
      intro y
      show (problemClass n).F z y ≤ (problemClass n).F z (((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU))))).1
      rw [h0]
      exact hspec y
    show potential1_fun n z ((algorithm1 n).step (u, (q, false, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, false, a, fa, rD, rU)))) = 0
    unfold potential1_fun
    rw [if_pos hopt]
  · simp only [Jump1, Set.mem_setOf_eq, if_pos (show true = true from rfl), ite_true, if_pos trivial] at hu
    try rw [← vc_F_eq n z q] at hu
    have h0 : (((algorithm1 n).step (u, (q, true, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, fa, rD, rU))))).1 =
        xorBitstring (if (problemClass n).F z q ≥ fa then q else a) (rand_bits_of_rand2_vec n (fun i => if getBit (if (problemClass n).F z q ≥ fa then q else a) i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ fa then (if onemax q < onemax a then min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)) else min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2))) else rD))) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ fa then (if onemax q < onemax a then min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)) else min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))) else rU)))) u) := by
      show xorBitstring (if (problemClass n).F z q ≥ fa then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, fa, rD, rU)).1 (rand_bits_of_rand2_vec n (fun i => if getBit (if (problemClass n).F z q ≥ fa then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, fa, rD, rU)).1 i then ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ fa then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, fa, rD, rU)).2.2.1)) else ENNReal.ofReal (min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (if (problemClass n).F z q ≥ fa then
              (if onemax q < onemax a then
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rD)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rU / 2)))
              else
                (q, (problemClass n).F z q, min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (rD / 2)), min (2 / ((n:ℝ) + 4)) (max (1 / (2 * ((n:ℝ) + 4))) (2 * rU))))
            else (a, fa, rD, rU)).2.2.2))) u) = _
      split_ifs <;> rfl
    rw [hu, xor_bitstring_xxy] at h0
    have hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query ((algorithm1 n).step (u, (q, true, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, fa, rD, rU))))) := by
      intro y
      show (problemClass n).F z y ≤ (problemClass n).F z (((algorithm1 n).step (u, (q, true, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, fa, rD, rU))))).1
      rw [h0]
      exact hspec y
    show potential1_fun n z ((algorithm1 n).step (u, (q, true, a, fa, rD, rU), (problemClass n).F z ((algorithm1 n).query (q, true, a, fa, rD, rU)))) = 0
    unfold potential1_fun
    rw [if_pos hopt]








