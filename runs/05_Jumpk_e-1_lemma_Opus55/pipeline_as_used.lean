-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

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

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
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
abbrev problemClass (n : PNat) := onemax_class n

def problemWitness (n : PNat) : (problemClass n).Instances :=
  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩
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

/- @stage
name: DesignLock
problem_name: DesignLock
expected_artifact: design_rationale
gate: accept_only_if_internally_consistent_and_drift_story_qualitative
extract: none
-/

/- @task

Propose algorithmNEXT FREELY (any state/query/init/step). Then fill the design-lock form below as a
single block comment. The pipeline checks the INTERNAL CONSISTENCY of YOUR OWN design — it does NOT
check conformance to any reference algorithm, so you are free to pick any family.

DESIGN SPACE — WHAT THE PIPELINE ACTUALLY REQUIRES.
No algorithm family is preferred, and none is excluded a priori. Do not reach for a named algorithm;
reach for a step rule that clears the obligations below. They are all properties of ONE application
of your step. Write your QUERY MAP down first —
    Q : (rand, state, f) ↦ algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
— write down D(state, f), the distribution of Q over a uniform seed, and check each item against it.
Anything satisfying all of them is acceptable however unfamiliar; anything failing one is rejected at
the stage named, so check NOW rather than after six stages of proof.

  (O1) ONTO IN rand  [Stage 2, Completeness1]. For every reachable state, and some f, the map
       rand ↦ Q(rand, state, f) must be SURJECTIVE onto Bitstring n: every target x must have a
       seed, and you must be able to EXHIBIT it (that is what P3 asks for). Equivalently: D has
       FULL SUPPORT — every bit must be able to come out either way from any reachable state.
       A step that perturbs a bounded number of coordinates, or that draws only within a subset of
       coordinates the state has selected, is not onto and fails here.
  (O2) NON-DEGENERATE  [Stage 3, NonAbsorbing]. Two seeds must give two different queries at EVERY
       reachable state — no state at which the step ignores rand.
  (O3) NOT UNIFORM  [Stage 4]. D must differ from the unbiased draw at some reachable state.
  (O4) FITNESS-DRIVEN  [Stage 5 and gate (d) below]. D must depend on a state component that the
       step UPDATES from the observed fitness f. WHERE that dependence lives is entirely yours to
       choose: in the parameters of the draw, in a point the draw perturbs, in a weighting the draw
       is skewed by, in any other structure the state can carry.
  (O5) THE DRIFT CONDITION  [Stages 9b, 10f–10i] — THE ONE THAT DECIDES WHETHER THE DESIGN IS WORTH
       ANYTHING. There must exist a potential g ≥ 0, vanishing exactly at the optimum, and constants
       ε, p, pj > 0 such that at EVERY reachable non-optimal state:
         · a set of draws of probability ≥ p decreases g by at least ε;
         · draws that increase g have probability ≤ p/2, and draws that increase it by more than ε
           have probability ≤ ε·p/4;
         · from EVERY reachable state, a set of draws of probability ≥ pj reaches g = 0 in ONE step.
       The runtime this yields is 4/(ε·p), so ε·p IS THE DESIGN OBJECTIVE — every other item on this
       list is a feasibility constraint. Random search has ε·p = 2⁻ⁿ. Your job is to choose a state
       layout and update rule that makes ε·p large at the WORST reachable non-optimal state, not at
       a typical one. No numbers are asked for here (they arrive at Stage 10a); you are asked to say
       WHICH component, updated HOW, makes ε·p large, and where that argument is weakest.

  ⚠ (O1) AND (O5)'s JUMP CLAUSE ARE RESTRICTIVE, AND DELIBERATELY SO: together they require that one
  step can land anywhere, the optimum included, from any reachable state. This framework's runtime
  theorem gets integrability of the hitting time from a positive one-step hitting probability, so a
  design that RESOLVES the search space incrementally — narrowing to a subset of coordinates and
  never drawing outside it — is rejected even when its true runtime is excellent. If your best idea
  has that shape, do not discard the idea: keep the bookkeeping in the state and let it WEIGHT a
  full-support draw instead of RESTRICTING it (e.g. coordinates the history has resolved get a bias
  near 1 or near 0, unresolved ones stay near 1/2). The information structure survives, the support
  stays full, and the jump probability stays positive.

WHAT THE PIPELINE IS CERTIFYING — A BLACK-BOX SEARCH HEURISTIC, NOT AN INSTANCE DECODER.
The fitness oracle is the ONLY access to the instance, and the runtime being certified is a count of
ORACLE QUERIES; nothing that happens inside `step` is measured. That leaves one family of designs
that can clear O1–O5, look fast at Stage 10, and still be worthless for this project. Do NOT propose
it, and expect the selector to rank it last if you do: LEARN-THEN-BRUTE-FORCE (decode-then-solve).
Such a design spends a phase issuing PROBE queries — chosen not because they are plausibly good
solutions but because their RETURNED FITNESS VALUES identify the hidden instance (for onemax: query
bitstrings that differ in one coordinate and read the target off bit by bit; for a weighted class:
probe single elements to recover the weight table; for a constraint class: recover the clause or
edge set) — stores the reconstruction in the state, then runs a SEPARATE OFFLINE COMPUTATION over
it — an exact solver, a brute-force enumeration of the search space, anything that finds the
optimum of the stored instance — and finally queries that optimum. The query count is small only
because the work moved into the step function, where the certificate cannot see it; the result
says nothing about search and is not what this pipeline exists to certify. The problem class is a
parameter of this run, so judge this by the SHAPE of the design, not by whether the instance
happens to be cheap to solve once known.

Recognise the shape by its three markers, whatever family it is dressed up as:
  · a state component that stores (a partial reconstruction of) THE INSTANCE ITSELF — the hidden
    target or its individual bits, a weight table, a clause or edge set — as opposed to statistics
    of the run's OWN trajectory (a best-so-far and its fitness, a per-bit bias, a reference point,
    past queries and their values used for COMPARISON);
  · a step that obtains nextQuery by SOLVING for the optimum of that stored reconstruction —
    exactly or by enumeration — rather than by SAMPLING around or toward the trajectory's good
    points;
  · queries chosen because their fitness value is INFORMATIVE rather than because they are plausibly
    BETTER than what has been seen — a probe phase followed by a solve phase.

The boundary is about what the [LEARNED] component IS and how nextQuery is DERIVED from it, not about
how much the algorithm learns. Every fitness-driven design learns about the instance — a bias vector
that drifts toward the optimum is, in the limit, a copy of an optimal point — and that is fine, as
long as the learned component WEIGHTS a full-support draw toward improvement (O4/O5) and the next
query is a SAMPLE from it, not the output of a solver run on it. Test your own design this way: in
the drift story, the potential must fall because the queries get BETTER, not because the instance
gets more KNOWN. If the potential you would naturally write is "how much of the instance is still
unknown", or the step contains anything you would describe as "compute the optimum of what we have
learned", the design is a decoder — redesign it so the knowledge biases the draw instead.

RELATIONSHIP TO algorithmPREV — DESIGN BY REDESIGN, NOT FROM SCRATCH.
Your design is the NEXT generation in a chain. algorithmPREV is the current best design, and the
pipeline's entire purpose is to certify that yours beats it — Stage 10c asks for
`(1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n`, a comparison of PRODUCTS, with δ > 0 earned,
not assumed. So this is not a blank page: START FROM algorithmPREV, DIAGNOSE WHERE ITS ε·p IS LOST,
AND FIX IT by coming up with a new design.

Make a novel algorithm different from established algorithms such as (1+1) EA and RLS: the fix should change a STRUCTURAL element — a new state component, a
different query shape, or a different update rule at the weak state — not just retune an existing
constant or clamp bound. Before you settle on a design, SKETCH AT LEAST ONE ALTERNATIVE that changes
a DIFFERENT structural element than your first instinct (e.g. if your first idea keeps PREV's exact
state layout and only changes the update rule, sketch a second idea that instead changes the query
shape or adds a component; if PREV samples via a per-bit bias vector, sketch one built on a
reference-point + XOR composition, or vice versa). Pick whichever of the two you can argue clears
O1–O5 — you are not required to use the more novel one if it is genuinely weaker, but you must have
compared it against something other than a retuned copy of PREV. It must still clear O1–O4, and at
Stage 10a/10c the new ε·p must provably exceed the old one. Novelty that leaves ε·p unchanged, or
that cannot be shown to exceed it, is worthless — the certificate compares products, not how
different the design looks. Put your ambition in the drift story AND, where it earns its keep, in
the state layout.

Fill these FIRST — before the design-lock form below, because the answers determine it:
  PREV's step rule, in one sentence:                                          ____
  WHERE PREV LOSES ε·p — the reachable state or phase at which PREV's probability of an improving
     draw is worst, and why. THIS IS THE MOST IMPORTANT FIELD ON THIS FORM; everything else
     follows from it:                                                         ____
  THE CHANGE that raises ε·p at exactly that state:                   ____
  WHAT YOU KEEP FROM PREV, AND WHAT YOU REDESIGN — state components, query shape, update rule —
     and for each piece kept unchanged, which of O1–O4 you inherit rather than re-argue: ____
  EXPECTED EFFECT on ε·p, as an order of magnitude only (e.g. "2⁻ⁿ → 1/n at the worst state").
     No closed form; Stage 10a fixes the constants:                           ____

FIRST GENERATION. algorithmPREV is random search: an unbiased 1/2 draw at every step, ε·p = 2⁻ⁿ.
Its weakness is structural and total — the draw never reads the state, so the probability of an
improving draw is 2⁻ⁿ at EVERY state, including states one bit from the optimum. The minimal fix is
therefore whatever makes the draw depend on a state component the step updates from f. That is O4,
and it is why O4 is a gate condition rather than a preference.

LATER GENERATIONS. algorithmPREV already clears O1–O5 and carries a certified ε·p, so its weakness
is no longer structural but quantitative: locate the reachable state where its drift argument is
weakest. The fix need not be a small patch — you may add a state component, change the query shape,
or replace the update rule outright — as long as the result still clears O1–O5 and the new ε·p
provably exceeds the old one at Stage 10c. Default to changing MORE THAN ONE of {state layout, query
shape, update rule} unless you have a SPECIFIC reason the weak state you found needs only one —
"it worked before" or "the rest is already correct" is not that reason. A rewrite that re-derives
the SAME ε·p, or that cannot be shown to exceed it, achieves nothing: the certificate compares
products, not how much code changed.

⚠ WRITE THIS FORM FOR YOUR SUCCESSOR. The completed design-lock block below is what the NEXT
generation receives as its description of algorithmPREV — it is the only thing that crosses the
generation boundary. In particular, the "what could make it FAIL" field of the DRIFT STORY is the
field your successor will read as "WHERE PREV LOSES ε·p". State the weakness of your OWN design
honestly and specifically there; a vague or self-congratulatory answer wastes the next generation.

  STATE tuple + meaning of each component:                              ____
     (Mark [LEARNED] every component that the step UPDATES from the observed fitness f AND that
      D depends on — the components carrying O4. At least one is required.)
  query expression (a function of the state):                           ____
  init  expression:                                                     ____
  step  expression for nextQuery (and the selection/update rule):       ____
     (Use the POSITIVE guard `if isInitialised then …` — see C0.)
  P1 non-injective query — a concrete witnessing pair of states:        ____
  P2 not-random-search — why nextQuery ≠ rand_bits_of_rand2 n (1/2) rand: ____
  P3 completeness1 (O1) — nextQuery as a function of rand; the seed bitstring S such that
     rand := rand_of_bitstring n S drives nextQuery to an ARBITRARY target x; and the one-line
     equational chain. S is the inverse image of x under your query map: S = x when the draw IS
     the query, S = (the mask carrying your reference point to x) when the draw is composed with
     an operator, and in general whatever your own inversion yields:      ____
  P4 non-absorbing — for EVERY state and fitness f, two rands giving distinct next queries: ____
  P5 adaptive — which fitness comparison changes the next state:        ____
  P6 search-not-decoding — one sentence per [LEARNED] component saying what STATISTIC OF THE RUN
     it holds (not which part of the instance it encodes), and confirmation that the step derives
     nextQuery by SAMPLING from or around it, never by solving for or enumerating the optimum of a
     reconstructed instance (see WHAT THE PIPELINE IS CERTIFYING above):    ____
  DRIFT STORY (QUALITATIVE — see HARD ACCEPTANCE (d)):
     NOTE ON SCOPE: no numbers here. The potential is designed at Stage 9a/9b and εNEXT / pGoodNEXT /
     pjNEXT at Stage 10a, once the algorithm and the potential exist; a closed form quoted now would
     fix constants against objects that do not.
     what the potential should MEASURE (in words — any quantity that is ≥ 0, vanishes exactly
        at the optimum, and that your [LEARNED] component can drive DOWN; e.g. "distance of
        the current query from the optimum", "how concentrated the draw's mass is on the
        optimum", "the expected shortfall of the next draw's fitness from the optimum". It
        must fall because queries get BETTER, not because the instance gets more KNOWN —
        see P6. This enters Stage 9a as a design constraint, not as a formula):   ____
     which STATE COMPONENT the potential should read (must be a [LEARNED] one):  ____
     update statement — how that [LEARNED] component changes with f each step:    ____
     drift story — why that update makes the next query more likely to improve the
        potential than a uniform draw would, and roughly how much faster (an order
        of magnitude such as "1/n per step instead of 2⁻ⁿ" is enough — no closed
        form, no proof):                                                          ____
     what could make it FAIL — the state or phase of the run where this argument is
        weakest (the drift constants are worst-case over ALL reachable non-optimal
        states, so Stage 10a will have to quantify exactly this case):            ____

HARD ACCEPTANCE (mechanical — the gate enforces all of (a)–(e)):
  (a) O1 holds and P3 exhibits the seed: the chain must reduce nextQuery to an ARBITRARY x;
  (b) nextQuery is not rand_bits_of_rand2 n (1/2) rand or a relabelling;
  (c) every field is non-empty and each witness typechecks as a Lean term;
  (d) O4 holds and the DRIFT STORY block is complete. Check O4 STRUCTURALLY: trace nextQuery back
      through the step to the state and confirm at least one [LEARNED] component lies on that
      path. No constant is compared here.
      If D is the SAME at every reachable state — a draw with no state input at all, or a step that
      never reads f — the gate emits a BLOCKING WARNING: "fixed-distribution design — the per-step
      improvement probability is Θ(2⁻ⁿ) at states near the optimum regardless of the potential
      chosen later, so Stages 10f/10h are unlikely to be provable." The selector MAY still retain
      such a candidate for diversity, but it is flagged high-risk.
  (e) P6 is filled and CONSISTENT with the state tuple and the step expression. If a state component
      stores the instance itself (the target or its bits, a weight table, a clause or edge set), or
      the step obtains nextQuery by solving for or enumerating the optimum of such a reconstruction,
      or a phase of the run issues probe queries for their information rather than as candidate
      solutions, the gate emits a WARNING: "learn-then-brute-force design — the certificate counts
      oracle queries only and this design hides the optimisation inside `step`; it is not a search
      heuristic." The selector ranks such a candidate LAST (@select_prompt criterion 0), however
      clean the rest of the form is.

WHY (d) EXISTS: the Stage-10 series is the most expensive part of the pipeline to reach and discard,
and O4 is the one part of O5 that is decidable now, before the potential (9b) and the constants
(10a) exist. Gating on it is what stops a fixed-distribution design from consuming a whole run.

IMPLEMENTATION STYLE REQUIREMENT:
  algorithmNEXT_step (and query/init) MUST be defined in TERM MODE — using `let`, `if … then … else`,
  `fun`, explicit `match`, or direct constructors. Do NOT use tactics (`by simp_all`, `by aesop`,
  `by decide`, `by exact`, etc.) to define these functions. A tactic-defined step function:
    - has no concrete structure that later stages can unfold or case-split on;
    - makes measurability (Stage 1c) essentially unprovable;
    - makes completeness1 (Stage 2) and the drift proofs (Stages 10f–10i) rely on opaque automation.
  Write the step function exactly as you would in any functional language: a chain of `let` bindings
  and `if`/`match` expressions, returning the new state as a concrete tuple.

GUARANTEEING completeness1 (O1) WITHOUT killing the drift (O5):
  The API gives you two invertible primitives — `rand_bits_of_rand2 n p rand` (scalar bias) and
  `rand_bits_of_rand2_vec n P rand` (per-bit bias) — each inverted by `rand_of_bitstring` provided
  its bias stays < 1 (`rand_inverse_general'` / `rand_inverse_vec`). Two ways the adaptation can
  enter; combine them or invent another:
    · the DRAW ITSELF is adaptive — the bias is a state component the step updates from f. The
      seed for target x is then x directly.
    · the draw is COMPOSED with a state-dependent bijection — e.g. `xorBitstring ref (draw rand)`
      for a reference point `ref` the step updates from f. The composition preserves full support,
      so the seed for x is the mask carrying `ref` to x (`xor_bitstring_xxy` inverts it), and the
      bias may then be a constant such as 1/n.

  CRITICAL — a bias bound like "< 1" generally does NOT hold for an arbitrary, unconstrained
  `state : AlgNEXTState n` (e.g. one with bias i = 1, manually constructed — never produced by your
  algorithm). That is fine: Stage 2 quantifies over REACHABLE states only
  (`ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state`, see the API above), so the
  bound only needs to be an INVARIANT preserved by your update rule.
  Two ways to make that bound cheap, in order of preference:
    · Best — make the bias the step SAMPLES WITH a freshly CLAMPED value, e.g.
      `min (99/100 : ENNReal) (max (1/100) (9 * current_p / 10 + target_p / 10))`. The bound is then
      immediate from the clamp at the point of use, with no reachability argument at all
      (Stage 2 CASE A).
    · Otherwise — if the sampler reads a bias carried in from the previous state, the bound becomes
      an invariant proved once by `induction hreach` (Stage 2 CASE B). Still clamp: the clamp makes
      the induction's `next` case a one-line `norm_num` fact about the clamp itself, independent of
      what the previous belief was, instead of forcing you to track the bound through every prior
      step.
  A constant bias needs neither — `1/n < 1` is `one_div_lt_one`.
-/

-- (no Lean declaration; design_rationale is consumed by the gate only)

/- @end_stage -/


-- =========================================================================
-- STAGE 1 – Construct algorithmNEXT components  (frozen WITHIN this iteration)
-- =========================================================================

/- @stage
name: ConstructAlgorithmComponents
problem_name: ConstructAlgorithmState
expected_defs: AlgNEXTState, algorithmNEXT_query, algorithmNEXT_init, algorithmNEXT_step
handoff: yes   -- generation t+1 needs algorithmPREV_* and AlgPREVState
names_to_replace: AlgNEXTState, algorithmNEXT_query, algorithmNEXT_init, algorithmNEXT_step
freeze_within_iteration: true
emit_to_ledger: state_layout   -- record the component order + which index query reads, for Stages 7b–7c
-/

/- @task
Implement EXACTLY the design accepted in Stage 0: the four declarations below. After this stage the
definitions are frozen for the remainder of THIS iteration; if a later proof looks impossible, that
is evidence the Stage-0 design was flawed — return to Stage 0 and revise the design, rather than
patching a definition mid-iteration (which silently breaks already-passed stages). Across iterations
the algorithm is of course expected to change.

⚠⚠ THE ONE OBLIGATION THAT KILLS ITERATIONS — THE [LEARNED] COMPONENT MUST ACTUALLY BE UPDATED.
`algorithmNEXT_step` MUST compute a NEW value for the [LEARNED] component out of the observed
fitness, and the query MUST be sampled from that component. Concretely, if your state carries a
bias vector `biases`, the step must bind something like
    let newBiases : Fin n → ENNReal := <expression mentioning the observed fitness fx'>
and return `newBiases` — NOT `biases`.

  REJECTED (this exact code stalled run golden-yogurt-711 for 13 hours and ~100 attempts):
      let (biases, (x', isInitialised, x, fx)) := state
      let nextQuery := rand_bits_of_rand2_vec n biases rand
      (biases, (nextQuery, true, currentBest, currentBestFitness))
       ^^^^^^ the incoming bias handed straight back: it is 1/2 at init and 1/2 forever after.
  That algorithm samples every query uniformly at random. It IS algorithm0 with extra state, so its
  runtime is 2ⁿ and the Stage-10c speedup certificate is FALSE — but nothing detects that until
  Stage 10f, twenty stages later, by which point the whole iteration is wasted. Tracking a
  `bestSoFar`/`bestFitness` pair does NOT rescue it: if `query` never reads those components, they
  cannot influence what the algorithm does.

  Stages 4 and 5 now check this formally, over REACHABLE states: Stage 4 requires a reachable state
  whose sampling differs from uniform, and Stage 5 requires the fitness seen at one step to change
  the query made at the next. Both are refutable — not merely hard — for a pass-through bias, so a
  design like the one above cannot get past Stage 5. Build the update in here and both stages are
  straightforward.

Cookbook: keep the selection logic as a plain POSITIVE-guard `if isInitialised then … else …` (C0).
Record your exact state-component order in the ledger field `state_layout`; the property stages
(Completeness1's bias projection, Stage 7b's query index) depend on knowing which projection reads
which component. (Stage 1c's measurability proof no longer needs manually computed projection
depths — `measurable_proj` finds them — but the ledger keeps your leaf projections honest.)

CRITICAL — define algorithmNEXT_step (and query/init) in TERM MODE only. Use `let` bindings and
`if … then … else` expressions, exactly as in algorithm0_step. Do NOT use `by aesop`, `by simp_all`,
`by decide`, or any other tactic to construct the function body. A tactic-defined step has no
structure that Stages 2–10 can reason about; it will cause every subsequent stage to fail.

NUMERIC LITERALS — use fractions, not decimals. Types such as ENNReal (ℝ≥0∞) and NNReal (ℝ≥0)
have no `OfScientific` instance, so decimal literals like `0.5` or `0.1` cause a
"failed to synthesize OfScientific" error. Write every numeric constant as a ratio instead:
  `(1 : ENNReal) / 2`   not  `0.5`
  `(1 : ENNReal) / 10`  not  `0.1`
  `9 * p / 10`          not  `0.9 * p`
The shorthand `(1/2 : ENNReal)` also works and matches the style used in the library (e.g.
`rand_bits_of_rand2 n (1/2) rand`). The same rule applies to any value clamped with `min`/`max`.
-/

abbrev AlgNEXTState (n : PNat) : Type := by sorry

noncomputable def algorithmNEXT_query (n : PNat) (state : AlgNEXTState n) : Bitstring n := by sorry

def algorithmNEXT_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : AlgNEXTState n := by sorry

noncomputable def algorithmNEXT_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × AlgNEXTState n × ℝ) : AlgNEXTState n := by sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 1c – Step measurability (MOVED from Stage 7c so an unmeasurable step
-- design fails fast, right after it is locked in, before Stages 2-7b spend
-- compute on it). Only depends on algorithmNEXT_step (Stage 1); does NOT need
-- AlgNEXTState_ms (Stage 7, still later) — see the "v6 CHANGE FROM v5" note
-- in the pipeline overview comment at the top of this file.
-- =========================================================================

/- @stage
name: StepMeasurability
problem_name: StepMeasurability
expected_thms: algorithmNEXT_step_meas
names_to_replace: algorithmNEXT_step_meas
depends_on_defs: algorithmNEXT_step
uses_ledger: state_layout
select: false
-/

/- @task
Prove that `algorithmNEXT_step` is measurable:

  algorithmNEXT_step_meas : Measurable (algorithmNEXT_step n)

C8: DO NOT call bare `measurability`/`aesop` on the whole step — aesop's internal heartbeat budget
is fixed and it times out on the nested-if product regardless of maxHeartbeats. Use the ONE-SHOT
`measurable_tuple` tactic (MEASURABILITY TOOLKIT in the API above): it peels the entire
tuple/if/projection structure of a style-conforming step and leaves ONLY the sampler /
bias-update leaves. Projection depths are found automatically by `measurable_proj` — nothing needs
recomputing from your `state_layout` ledger entry.

TEMPLATE — this exact proof compiles for algorithm0 (it IS the library proof of
algorithm0_step_meas in Leanec4.RandomSearch):

lemma algorithm0_step_meas (n : PNat) : Measurable (algorithm0_step n) := by
  unfold algorithm0_step
  dsimp only
  measurable_tuple
  all_goals exact (measurable_rand_bits_of_rand2 n (1/2)).comp measurable_fst

ADAPT for YOUR step — the first three lines are IDENTICAL for any state layout; only the leaf
line(s) change:
  1. `unfold algorithmNEXT_step; dsimp only` — structure eta reduces destructuring `let`s on
     products to projections automatically.
  2. `measurable_tuple` — closes every component built from pairs, ifs (atomic guards),
     projections, ℝ arithmetic, and Bool operations.
  3. Close the remaining leaves in TYPED PASSES — one `any_goals` per leaf shape, most specific
     first, ending with `all_goals`. `measurable_tuple` splits `Fin n → _` components index-wise
     automatically, BUT ONLY on the goal it is invoked on directly — a `Fin n → ENNReal`
     [LEARNED] bias-update lambda that only APPEARS after a later `refine` (e.g. as the `hf`
     argument of the sampler leaf below) needs `measurable_tuple` invoked AGAIN on that subgoal;
     it does not get index-split for free. VERIFIED template (algorithm1, 5-tuple state with a
     `Fin n → ENNReal` [LEARNED] component and per-bit sampling — this is the EXACT shape of the
     `algorithm1_step` worked example above: the bias update reads `getBit x_best i` where
     `x_best` is a plain state field, NOT a freshly-sampled bitstring):

       -- 1. the state-dependent-bias sampler (Bitstring-valued). The `hf` branch proves the
       --    bias-update LAMBDA measurable, not a bare projection, so re-run measurable_tuple on
       --    it (to index-split the Fin n → ENNReal component) before falling back to
       --    measurable_proj for the plain-projection remnants:
       any_goals (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
         measurable_tuple <;> measurable_proj)
       -- 2. getBit reads inside the bias update (Bool-valued). THE COMMON CASE is getBit of a
       --    plain state field (e.g. `getBit x_best i` — x_best is a stored bitstring, not
       --    resampled this step):
       any_goals (refine (measurable_getBit _).comp ?_ <;> measurable_proj)
       -- 2b. RARER: if your bias update itself reads getBit of a bitstring resampled earlier in
       --    the SAME step (not a stored state field), the leaf is instead:
       --      any_goals (refine ((measurable_getBit _).comp
       --        (measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)) <;> measurable_proj)
       --    Only add this pass if pass 2 above leaves a goal of the form
       --    `Measurable fun a => getBit (rand_bits_of_rand2_vec n _ _) i` — do NOT use it for
       --    `getBit <state field> i`, the two are not interchangeable (they produce type
       --    mismatches against each other's leftover goals, not timeouts).
       -- 3. bias-vector reads at index i (ENNReal-valued)
       all_goals (refine (measurable_pi_apply _).comp ?_; measurable_proj)

     For a fixed-bias sampler the single pass is
       all_goals exact (measurable_rand_bits_of_rand2 n p).comp measurable_fst
     (a scalar STATE-READ bias `rand_bits_of_rand2 n (state-projection) rand` is also a joint
      dependence: either keep the bias as a `Fin n → ENNReal` field and sample with
      rand_bits_of_rand2_vec, or rewrite with rand_bits_of_rand2_vec_const first).

     ⚠ THREE LEAF-WRITING RULES:
     (i) [whnf TIMEOUT if violated] the leaf lemma MUST match YOUR sampler — e.g. algorithm0's
         SCALAR measurable_rand_bits_of_rand2 exact-ed against a VECTOR rand_bits_of_rand2_vec
         goal makes the unifier unfold both samplers instead of failing;
     (ii) [whnf TIMEOUT if violated] always `refine … ?_ … <;> measurable_proj`, never
         `exact … (by measurable_proj)` — the by-blocks can elaborate before unification pins
         their types, mis-assign, and storm.
     (iii) [PARSE ERROR if violated, e.g. "unexpected token 'by'; expected '{' or tactic"]
         `measurable_proj` is a TACTIC, not a term — write it BARE after `<;>` and as the direct
         argument to `any_goals (…)` / `all_goals (…)`. `by measurable_proj` is a term and is
         NEVER valid there:
           any_goals (refine foo ?_ ?_ <;> measurable_proj)   -- RIGHT
           any_goals (by measurable_proj)                     -- WRONG — parse error
           all_goals (refine bar ?_; measurable_proj)         -- RIGHT
           all_goals (by measurable_proj)                     -- WRONG — parse error

WHEN measurable_tuple STALLS (leaves a goal that is NOT a sampler/bias-update leaf), your step
violates one of the Stage-0/1 STYLE RULES below — that is evidence the Stage-1 implementation is
wrong, not the proof; fix the definition rather than fighting the goal:
  • guards must be ATOMIC: one comparison per `if` (Bool test, ℝ comparison, or equality of two
    countable-type terms); conjunctions become nested ifs; no `dite`; POSITIVE Bool guards only
    (C0 — `if ¬ b` elaborates to a stuck Decidable.rec that no ite-lemma matches);
  • branch on Bool with `if`, never `match`; variants are Bool-tag × payload, not Sum/Option
    (a stuck Bool/Sum matcher does not unify with any ite / Sum.elim lemma);
  • destructuring `let` on PRODUCTS is fine — `dsimp only` reduces it via structure eta.

LEAF TOOLBOX (for step 3 — the goals measurable_tuple leaves open; COMPOSE these, do not
hand-roll the plumbing):

  measurable_rand_bits_of_rand2_vec_joint (n : ℕ+) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun a => rand_bits_of_rand2_vec n (f a) (g a))
    -- the nextQuery when the bias `f` comes from the state; both hf and hg are `by measurable_proj`.

  measurable_ofReal_clamp (lo hi : ℝ) (hf : Measurable f) :
      Measurable (fun a => ENNReal.ofReal (min hi (max lo (f a))))       -- min/max clamp form
  measurable_ENNReal_ofReal_clamp (hf : Measurable f) (lo hi : ℝ) :
      Measurable (fun a => if f a > hi then ENNReal.ofReal hi
                            else if f a < lo then ENNReal.ofReal lo else ENNReal.ofReal (f a))  -- if/else form

  measurable_getBit (i : Fin n) : Measurable (fun x : Bitstring n => getBit x i)   -- bit-branch conditions

  Plus, from Mathlib: measurable_pi_iff_forall_measurable (a `Fin n → _` component is measurable iff
  each index is), measurable_pi_apply i, ENNReal.measurable_toReal, ENNReal.measurable_ofReal,
  Measurable.add / .mul / .min / .max, measurable_const. Projections at any depth: `by measurable_proj`
  (subsumes the m_nth k / measurable_fst / measurable_snd plumbing).

G1 (the top remaining leaf-writing error). A `Measurable f` hypothesis is a PROOF, not a function.
    It unfolds to `∀ s, MeasurableSet s → MeasurableSet (f ⁻¹' s)`, so applying it to a state `p` is
    a TYPE ERROR ("function expected"). Where a VALUE is needed, write the explicit projection
    (`p.2.1.2.2.2.2`); where a PROOF of measurability is needed, write `by measurable_proj` (or the
    toolbox lemma). Never mix the two.

(The old G2 pair-valued-`if` gotcha is now handled inside measurable_tuple: it strips the `.1`/`.2`
off the selection `if` and dispatches the `if` with the right guard lemma automatically.)

A correct proof is SHORT: the 3 fixed lines + one line per sampler/bias-update leaf. If you are
writing tens of `have get_… : Measurable …` accessor lines, stop — `measurable_tuple` +
`measurable_proj` already do that plumbing.
-/

lemma algorithmNEXT_step_meas (n : PNat) : Measurable (algorithmNEXT_step n) := by sorry

private def _step_meas_tc (n : PNat) : Measurable (algorithmNEXT_step n) := algorithmNEXT_step_meas n

/- @end_stage -/


-- NOTE: the property stages below are ordered by DECREASING DIFFICULTY so that the most
-- discriminating tests fail-fast and the harness stops wasting retries on a doomed design.
-- The previous QueryCompleteness stage (∀x ∃state, query=x) has been removed: it is strictly
-- subsumed by Completeness1 (∀x ∀state ∃rand ∃f, query(step)=x) since AlgNEXTState is non-empty
-- (init exists).
-- The bias_lt_one ledger entry is now EMITTED by Stage 2 (Completeness1, the new first user) and
-- consumed by Stages 3 (NonAbsorbing) and 4 (NotRandomSearch).

-- =========================================================================
-- STAGE 2 – Completeness1 (HARDEST; full one-step reachability from any REACHABLE state)
-- =========================================================================

/- @stage
name: Completeness1
problem_name: Completeness1
expected_thms: algorithmNEXT_completeness1
names_to_replace: algorithmNEXT_completeness1
depends_on_defs: algorithmNEXT_query, algorithmNEXT_step, algorithmNEXT_init
emit_to_ledger: bias_lt_one   -- the `< 1` bound on whatever bias YOUR sampler uses, plus HOW you
                              -- got it: CASE A (straight from the clamp / a constant rate, no
                              -- reachability) or CASE B (induction on ReachableState; base from
                              -- init, next case one line from the clamp). Stage 3 repeats the
                              -- pattern rather than reusing a proof term — each stage's `state`
                              -- is a different bound variable. Record WHICH case applied: it is
                              -- the same case there.
select: false
-/

/- @task
Prove COMPLETENESS1 — the single most important step-level property for the runtime guarantee:

  algorithmNEXT_completeness1 : ∀ x : Bitstring n, ∀ state : AlgNEXTState n,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state →
    ∃ rand, ∃ f : ℝ,
    algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f)) = x

In words: starting from any REACHABLE state (one the algorithm could actually be in — see
ReachableState in the API above), the next query can be ANY bitstring x by choosing an appropriate
random seed `rand` (and an appropriate fitness value `f`).

ROBUST proof recipe. COMPLETENESS1 IS AN INVERSION PROBLEM: the obligation is that
`rand ↦ algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))` is SURJECTIVE onto
Bitstring n. Invert YOUR query map; do not assume a query shape.

  0. NAME YOUR FIELDS — do not count projections. Unless step 4 puts you in CASE B, start with
     `obtain ⟨…⟩ := state`, using the field pattern of YOUR OWN AlgNEXTState definition (e.g.
     `obtain ⟨q, isInit, best, fbest, ps⟩ := state`). Everything below is then a NAMED LOCAL.
     Writing `state.2.2.1` and guessing the depth is the most common way this stage fails: a
     wrong depth gives "function expected at state.2.2.1".
  1. IDENTIFY THE QUERY MAP `NQ(rand)` — the nextQuery field of your Stage-1 step, read off your
     own definition. It is built from a sampler (`rand_bits_of_rand2 n p rand` or
     `rand_bits_of_rand2_vec n P rand`), possibly wrapped in bitstring operators.
  2. CHOOSE THE SEED S so that `rand_of_bitstring n S` drives NQ to x, then
     `refine ⟨rand_of_bitstring n S, 0, ?_⟩` (any fitness value works; 0 is fine):

       NQ = rand_bits_of_rand2_vec n P rand                   →  S = x
       NQ = rand_bits_of_rand2 n p rand                       →  S = x
       NQ = xorBitstring parent (rand_bits_of_rand2… rand)    →  S = xorBitstring parent x
       NQ = xorBitstring (rand_bits_of_rand2… rand) parent    →  S = xorBitstring parent x
       NQ = H parent (sampler rand), H parent · a bijection   →  S = (H parent ·)⁻¹ x

     `parent` is whichever field you destructured in step 0 — a best-so-far, a population member,
     a crossover child. The name does not matter, only that `state` fixes it. Rows 1–2 are the
     EDA/sampling shape; rows 3–4 are the mutation shape ((1+1)-EA, GA with bitwise mutation).
     NOT SURJECTIVE: if NQ is a 1-bit flip (RLS), a k-bit flip for fixed k, pure crossover with
     no full-support mutation, or ignores rand in some reachable state, then completeness1 is
     FALSE for your design. Say so in ONE sentence and use the escape hatch below — the outer
     loop will redesign. Do not spend reasoning trying to rescue it.
  3. REDUCE AND INVERT (C6/C7).
       unfold algorithmNEXT_query algorithmNEXT_step
       simp only []
     (If a top-level `if` blocks the sampler call, `split_ifs` first and prefix the rest with
     `all_goals`.) Then let UNIFICATION recover the bias — do NOT spell it out:
       first
         | apply rand_inverse_vec                                   -- leaves ⊢ ∀ i, P i < 1
         | apply rand_inverse_general'                              -- leaves ⊢ p < 1
         | (rw [rand_inverse_vec];      simp [xor_bitstring_xyx, xor_bitstring_xxy,
                                              xor_bitstring_assoc, xor_bitstring_symm])
         | (rw [rand_inverse_general']; simp [xor_bitstring_xyx, xor_bitstring_xxy,
                                              xor_bitstring_assoc, xor_bitstring_symm])
     The last two branches are the wrapped (mutation) case: `rw` rewrites the sampler call to S
     and leaves the `< 1` bound as a SIDE GOAL for step 4, then `simp` closes the bitstring
     algebra. (C3's "all arguments explicit" rule is for `exact`/`rw` with the arguments written
     out; under `apply`, or `rw` with no arguments, unification fills them — that is exactly what
     keeps this recipe independent of your state layout.)
  4. PROVE THE `< 1` GOAL. READ IT FIRST — it decides which case you are in.

     CASE A (usual): the goal does NOT mention a state field. Your bias is a constant (e.g. a 1/n
     mutation rate) or a freshly clamped value computed by this step, so the bound follows from
     the clamp alone and reachability is IRRELEVANT — `hreach` goes unused, and that is CORRECT,
     not a gap. Do NOT run `induction hreach` here. Finish with:
       intro i        -- per-bit only; omit for a scalar bias
       first
         | exact lt_of_le_of_lt (min_le_left  _ _) (by norm_num [enn_real_ratio_lt_one])
         | exact lt_of_le_of_lt (min_le_right _ _) (by norm_num [enn_real_ratio_lt_one])
         | exact ENNReal.ofReal_lt_one.mpr (by norm_num)
         | exact enn_real_ratio_lt_one (by norm_num)
         | exact one_div_lt_one _ n_gt_two
         | exact one_div_succ_lt_one _
         | simp [enn_real_ratio_lt_one]
     The min_le_left/min_le_right pair covers BOTH argument orders of a `min` clamp — do not work
     out which one you wrote, let `first` decide. (NOTE: the ofReal lemma is
     `ENNReal.ofReal_lt_one`; `ENNReal.ofReal_lt_one_iff` does NOT exist.)

     CASE B: the goal DOES mention a state field — your sampler uses a LEARNED bias carried in the
     state, so you need the invariant. Restart the proof WITHOUT step 0's `obtain`, keeping
     `state` a bare local variable, and run `induction hreach`: base case `simp
     [algorithmNEXT_init]` (the init bias is a literal < 1), `next` case `simp
     [algorithmNEXT_step]` followed by the CASE A ladder, independent of the induction hypothesis.
     Destructure only afterwards, inside a case, if convenient.
     ⚠ `induction hreach` fails with "index in target's type is not a variable" if `state` was
     destructured, `cases`d or `subst`ed beforehand. That is the ONLY reason step 0's `obtain` is
     ever withheld.

  If neither ladder closes the goal, your bias is not bounded by a literal < 1 (e.g. the outermost
  clamp operation is `max`, which bounds below, not above). One sentence, then the escape hatch.

IF YOU SUSPECT THE STATEMENT IS FALSE EVEN FOR REACHABLE STATES: do not investigate this at length.
State the suspected issue in ONE sentence, then emit your best-effort proof and stop. There is no
in-flight mechanism to revisit Stage 0 from here — the design is frozen for this iteration — so
further deliberation only burns tokens without changing the outcome. The outer search loop will try
a different Stage-0 design on its own; your job in THIS call is to produce the best proof you can in
well under 150 words of reasoning, not to resolve the design question.
  WHAT "BEST EFFORT" MEANS HERE. Prove everything you can and leave `sorry` on ONLY the one
  sub-goal you believe is unprovable. Do NOT collapse the whole proof to `:= by sorry`: a bare
  `sorry` type-checks, so it reports no error, which means it carries no information about where
  the design fails — for you, for the next correction round, or for the search loop deciding what
  to redesign. A proof that gets through steps 1-3 and stalls at the bound is strictly more useful
  than one that gives up at step 0, and the selector now ranks it higher: a candidate leaning on
  `sorry` is ranked BELOW every candidate with genuine Lean errors, however many it has.
-/

lemma algorithmNEXT_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : AlgNEXTState n)
    (hreach : ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f)) = x := by sorry

private def _completeness1_tc (n : PNat) (h : 2 < n) (x : Bitstring n)
    (state : AlgNEXTState n) (hr : ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state) :
    ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
    algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f)) = x :=
  algorithmNEXT_completeness1 n h x state hr

/- @end_stage -/


-- =========================================================================
-- STAGE 3 – NonAbsorbing (FROM EVERY REACHABLE state and fitness, two rands produce distinct queries)
-- =========================================================================

/- @stage
name: NonAbsorbing
problem_name: NonAbsorbing
expected_thms: algorithmNEXT_non_absorbing
names_to_replace: algorithmNEXT_non_absorbing
depends_on_defs: algorithmNEXT_query, algorithmNEXT_step, algorithmNEXT_init
uses_ledger: bias_lt_one   -- the bound and the CASE (A or B) recorded at Stage 2. Your `state` here
                           -- is a different bound variable, so redo the proof rather than reusing
                           -- the term; it is the same one-liner (CASE A) or the same short
                           -- `induction hreach` (CASE B) each time.
select: false
-/

/- @task
Prove that the algorithm is NON-ABSORBING: for EVERY REACHABLE state and EVERY fitness f, two
different random seeds rand1, rand2 produce different next queries.

  algorithmNEXT_non_absorbing : ∀ state, ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2,
    algorithmNEXT_query n (algorithmNEXT_step n (rand1, state, f)) ≠
    algorithmNEXT_query n (algorithmNEXT_step n (rand2, state, f))

Why ∀-state (restricted to REACHABLE, and not the weaker ∃-state "randomised"): this rules out the
absorbing-trap anti-pattern where the step locks into a Dirac after some fitness signal — e.g.
`if f' > 0 then (state.1, true) else (sample, true)` is constant in rand whenever f' > 0,
so the property fails at every such state. Designs with a rand-dependent next-query branch in
EVERY reachable state (unconditional resampling, UMDA-style sampling with margins clamped away
from {0,1}, RLS-style 1-bit flip, (1+1)-EA mutation) all pass. Restricting to REACHABLE states (not
ALL states of the type) matters whenever your next-query distribution depends on a bound like
"bias < 1" that — same as in Stage 2 — only holds as an invariant, not for an arbitrary value of
the type.

Proof strategy — the same INVERSION skeleton as Stage 2, run twice on two different targets.
  • `intro state hreach f`, then Stage 2 step 0: `obtain ⟨…⟩ := state` with YOUR field pattern, so
    every field is a named local. Do not write projections like `state.2.2.1`. (Withhold the
    `obtain` only if Stage 2 put you in CASE B and you need `induction hreach` here too.)
  • Pick two DISTINCT targets y1 = all_zeros_bitstring n, y2 = all_ones_bitstring n, and take the
    seeds Stage 2 step 2 gives for them: rand1 = rand_of_bitstring n S(y1),
    rand2 = rand_of_bitstring n S(y2). For a sampler-is-the-query design S(y) = y; for a
    mutation design S(y) = xorBitstring parent y. The seeds differ because the targets do.
  • Reduce and invert each query exactly as in Stage 2 step 3 (`unfold`; `simp only []`; then the
    `first | apply rand_inverse_vec | apply rand_inverse_general' | rw […]; simp [xor_…]` ladder),
    so each side becomes its target y1 / y2. The `< 1` side goals are the same ones as Stage 2 —
    discharge them with the same CASE A / CASE B route, and reuse the bias_lt_one ledger entry.
  • Conclude all_zeros ≠ all_ones via `(all_ones_ne_all_zeros n).symm`.
NOTE: query reads .1 = nextQuery independent of the selection if (C7), so the if never obstructs.
NOTE: the ∀-state quantifier means the witness rand pair must work for EVERY reachable state. If
the step's selection ignores rand in some reachable state (e.g. an absorbing branch), the proof
will fail there — that is the intended filter. Revise Stage 0 if you cannot discharge this.

algorithm0 template (one shape for every state and f — no ReachableState needed here, since
algorithm0's bias is the fixed constant 1/2, which is < 1 for every value of the type, not just
reachable ones; add the hypothesis only if YOUR design's bound is state-dependent like Stage 0's
GUARANTEEING-completeness1 guidance):
  lemma algorithm0_non_absorbing (n : PNat) :
    ∀ state : Alg0State n, ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
      algorithm0_query n (algorithm0_step n (rand1, state, f)) ≠
      algorithm0_query n (algorithm0_step n (rand2, state, f)) := by
    intro state f
    let x := all_ones_bitstring n
    let rand1 := rand_of_bitstring n x
    let rand2 := rand_of_bitstring n (invBitstring x)
    refine ⟨rand1, rand2, ?_⟩
    calc
      algorithm0_query n (algorithm0_step n (rand1, state, f))
      _ = rand_bits_of_rand2 n (1/2) rand1 := by exact rfl
      _ = x := by apply Eq.symm; apply rand_inverse
      _ ≠ invBitstring x := by apply ne_invBitstring
      _ = rand_bits_of_rand2 n (1/2) rand2 := by apply rand_inverse
      _ = algorithm0_query n (algorithm0_step n (rand2, state, f)) := by exact rfl
-/

lemma algorithmNEXT_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : AlgNEXTState n,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithmNEXT_query n (algorithmNEXT_step n (rand1, state, f)) ≠
    algorithmNEXT_query n (algorithmNEXT_step n (rand2, state, f)) := by sorry

private def _non_absorbing_tc (n : PNat) (h : 2 < n) :
    ∀ state : AlgNEXTState n,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state → ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithmNEXT_query n (algorithmNEXT_step n (rand1, state, f)) ≠
    algorithmNEXT_query n (algorithmNEXT_step n (rand2, state, f)) :=
  algorithmNEXT_non_absorbing n h

/- @end_stage -/


-- =========================================================================
-- STAGE 4 – Not random search (the produced query differs from uniform sampling)
-- =========================================================================

/- @stage
name: NotRandomSearch
problem_name: NotRandomSearch
expected_thms: algorithmNEXT_not_random_search
names_to_replace: algorithmNEXT_not_random_search
depends_on_defs: algorithmNEXT_query, algorithmNEXT_step
uses_ledger: bias_lt_one
select: false
-/

/-- The constantly-1 random seed: rand_const_one i = 1 for every i.  Used as the witness rand
    in the shortcut lemma `not_rs_corollary1` below. -/
def rand_const_one (_: ℕ) := (1 : Set.Icc (0:ℝ) 1)

/-- Shortcut witness: rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n (every
    threshold 1 ≤ 0.5 fails, so every bit samples to 0).  Consequently, if the algorithm under
    rand_const_one and zero fitness produces any bitstring OTHER than all_zeros, the triple
    (rand_const_one, state, f = 0) is already a valid witness for
    algorithmNEXT_not_random_search. -/
lemma not_rs_corollary1 (n : PNat)
  ( state : AlgNEXTState n )
  ( hreach : ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state )
  ( h : algorithmNEXT_query n (algorithmNEXT_step n ((rand_const_one, state, 0)))
      ≠ all_zeros_bitstring n ) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : AlgNEXTState n, ∃ f : ℝ,
  ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
  algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  refine ⟨rand_const_one, state, 0, hreach, ?_⟩
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  rw [hz]
  exact h

/- @task
Prove that algorithmNEXT does NOT perform uniform random search: exhibit a REACHABLE state, a rand,
and a fitness f such that the next query — as a WHOLE BITSTRING — differs from the bitstring that
uniform sampling would produce from the SAME rand:

  algorithmNEXT_not_random_search : ∃ rand, ∃ state, ∃ f : ℝ,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
    algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
    ≠ rand_bits_of_rand2 n (1/2) rand

⚠ THE REACHABILITY HYPOTHESIS IS THE ENTIRE POINT OF THIS STAGE — do not look for a way around it.
Without it the lemma is VACUOUS: `state` ranges over the whole state TYPE, so a witness may carry a
bias vector the algorithm can never actually hold, and the gate then certifies nothing. That is not
hypothetical — run golden-yogurt-711 passed the old, unrestricted version of this lemma with the
witness `(fun _ => 1, …)`, i.e. a bias of 1, for an algorithm whose bias is 1/2 in every reachable
state and is never updated at all. It was uniform random search, and this gate waved it through;
the falsity only surfaced ~20 stages later at 10f, where it is unfixable without redesigning.

CONSEQUENCE FOR YOUR DESIGN, not just your proof: your witness state must be one the algorithm can
REACH from `algorithmNEXT_init` by applying `algorithmNEXT_step`. If every reachable state samples
with bias exactly 1/2, this lemma is FALSE and no proof exists — `rand_bits_of_rand2_vec n (fun _ =>
1/2) rand` is *definitionally* `rand_bits_of_rand2 n (1/2) rand` (`rand_bits_of_rand2_vec_const`,
proved by `rfl`). Say so in ONE sentence and stop: it is a DESIGN failure, and the outer loop must
return to Stage 0/1 for a design whose step actually updates the [LEARNED] component from the
observed fitness.

Discharging reachability is cheap — it is the point, not a tax:
  • the init state:            `ReachableState.base rand₀`
  • one step further on:       `ReachableState.next rand f (ReachableState.base rand₀)`
A design that has learned anything by its first update needs only the second form.

KEY OBSERVATION: `rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n`, where
`rand_const_one : ℕ → Set.Icc (0:ℝ) 1` (provided in this stage's context) is the constantly-1
random seed.  Under rand_const_one every threshold `(1 : Set.Icc (0:ℝ) 1).val = 1 >
(1/2).toReal = 0.5` is NOT met, so every sampled bit is 0.  The helper lemma `not_rs_corollary1`
(proved in this stage's context above) exploits this: if your algorithm with (rand = rand_const_one, f = 0) outputs
something OTHER than all_zeros_bitstring n, that triple is already your witness.

  SHORTCUT — apply not_rs_corollary1:
    exact not_rs_corollary1 n state_witness hreach h
  where state_witness is a REACHABLE AlgNEXTState n, hreach is its
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state_witness proof
    (`ReachableState.base rand₀`, or `.next` applied to it), and h is the proof that
    algorithmNEXT_query n (algorithmNEXT_step n (rand_const_one, state_witness, 0))
    ≠ all_zeros_bitstring n.
  Unfold the step with (unfold algorithmNEXT_query algorithmNEXT_step; simp only []) and then
  close h by norm_num / decide on the resulting concrete inequality (unfold rand_const_one first
  if the concrete value of the seed is needed: rand_const_one i = 1 for every i).
  This path works when the algorithm's output under rand_const_one is deterministic and ≠ all_zeros
  (e.g. an algorithm that outputs a stored bitstring rather than sampling, or one where some bit's
  probability is ≥ 1 in the witness state so rand_const_one samples that bit as 1).

  GENERAL RECIPE — use when the shortcut does not apply (e.g. your design always samples to
  all_zeros under rand_const_one, which happens when every per-bit probability is strictly less
  than 1):
  1. Pick a REACHABLE witness state whose bias p is provably ≠ 1/2 — i.e. a state AFTER at least
     one [LEARNED]-component update, since a sensible design starts at 1/2 — and obtain the rand
     from the API lemma (signature machine-checked; all arguments explicit):
       obtain ⟨rand, hrand⟩ := rand_bits_of_rand2_neq n p (1/2) hp_ne_half hp_le_one hhalf_le_one
     • hp_ne_half : for a bias 1/n or 1/(n+1) use one_div_ne_half / one_div_succ_ne_half (both
       need n_gt_two). For a clamped literal bias, compare .toReal values via the ENNReal notes
       in the API section.
     • hp_le_one : from the Stage-2 ledger entry `bias_lt_one` (le_of_lt), or your clamp bound.
     • hhalf_le_one : (1/2 : ENNReal) ≤ 1 by `rw [one_div]; exact my_half_le_one`.
  2. Reduce the query of the step at that state to the sampler (the C7 idiom):
       have hq : algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
               = rand_bits_of_rand2 n p rand := by
         unfold algorithmNEXT_query algorithmNEXT_step; simp only []
     then finish with `exact ⟨rand, state, f, hreach, by rw [hq]; exact hrand⟩`.
     For a PER-BIT design (nextQuery = rand_bits_of_rand2_vec n (biasVecOf state) rand): pick a
     REACHABLE state whose bias vector is constant at some p ≠ 1/2 — typically one update after
     init, e.g. `algorithmNEXT_step (rand₀, algorithmNEXT_init rand₀, f_improving)` when your
     update moves every bit together — and rewrite with rand_bits_of_rand2_vec_const to reach the
     scalar form before applying hrand.
     ⚠ The INIT state is NOT a valid witness here: it starts at bias 1/2, and
     rand_bits_of_rand2_vec_const then makes the two sides definitionally EQUAL, so the goal is
     false at that state. You need a state the [LEARNED] update has already moved.

Key cookbook rule — C2 still applies: NEVER use `decide`/`native_decide` on a goal mentioning a
symbolic `n`. No getBit-level reasoning is needed in this stage at all — if you find yourself
pushing `getBit` through the sampler, you have skipped step 1.
-/

lemma algorithmNEXT_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : AlgNEXTState n, ∃ f : ℝ,
  ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
  algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by sorry

private def _not_rs_tc (n : PNat) (h : 2 < n) :
    ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : AlgNEXTState n, ∃ f : ℝ,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
    algorithmNEXT_query n (algorithmNEXT_step n (rand, state, f))
    ≠ rand_bits_of_rand2 n (1/2) rand :=
  algorithmNEXT_not_random_search n h

/- @end_stage -/


-- =========================================================================
-- STAGE 5 – Adaptiveness (the observed fitness changes the next QUERY, over reachable states)
-- =========================================================================

/- @stage
name: Adaptiveness
problem_name: Adaptiveness
expected_thms: algorithmNEXT_adaptiveness
names_to_replace: algorithmNEXT_adaptiveness
depends_on_defs: algorithmNEXT_step, algorithmNEXT_query, algorithmNEXT_init
select: false
-/

/- @task
Prove that the observed fitness actually STEERS THE SEARCH: exhibit a REACHABLE state, two rands and
two fitness values f1 ≠ f2 such that the fitness seen at one step changes the QUERY the algorithm
makes at the NEXT step.

  algorithmNEXT_adaptiveness :
    ∃ state, ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
    ∃ rand rand', ∃ f1 f2 f : ℝ,
      algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f1), f))
      ≠ algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f2), f))

WHY IT IS STATED THIS WAY — two changes from the naive version, each closing a hole that let a
uniform-random-search design through in run golden-yogurt-711:

  (a) It compares QUERIES, not states. `step … f1 ≠ step … f2` is satisfied by ANY state component
      that records the fitness — a `bestSoFar`/`bestFitness` pair, say. If `query` never reads that
      component, the algorithm's behaviour is completely unaffected by it and the "adaptiveness"
      is decorative. The design that stalled the v8 run passed the old lemma exactly this way.

  (b) It takes TWO steps. One step is not enough and its one-step analogue is FALSE for a correct
      design: `query` must return a STORED bitstring (its type is `State → X`, with no rand to
      sample from), so the query produced by a step is drawn from the bias the state ALREADY held
      on entry — the fitness supplied to that same step cannot have influenced it yet. The fitness
      updates the [LEARNED] component, and that component shapes the query one step later. Two
      steps is the earliest point at which the influence is observable, which is exactly what this
      lemma asks you to exhibit.

Proof strategy:
  • Take `state` to be the init state (`ReachableState.base rand₀`) unless your update needs a
    warm-up, in which case use `.next` once more.
  • Choose f1, f2 on opposite sides of your update's fitness comparison so the [LEARNED] component
    ends up different after the first step.
  • Choose `rand'` so that the two resulting bias values sample that bit DIFFERENTLY — i.e. pick a
    threshold strictly between them (if the biases are p1 < p2, any r with p1 < r ≤ p2 works).
  • Project to a single bit and finish numerically:
      intro h; have := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
      simp [algorithmNEXT_query, algorithmNEXT_step, algorithmNEXT_init,
            rand_bits_of_rand2_vec, getBit_of_bitstring_ofFn] at this
    then discharge the surviving `r ≤ (p).toReal ↔ r ≤ (q).toReal` with the ENNReal .toReal
    rewrites from the API block and `norm_num`.

IF NO SUCH WITNESS EXISTS your algorithm ignores the fitness when choosing what to query — it is
random search with bookkeeping, whatever the state layout suggests. Say so in ONE sentence and
stop. That is a DESIGN failure: the outer loop must return to Stage 0/1, not retry here.
-/

lemma algorithmNEXT_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : AlgNEXTState n,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f1), f))
      ≠ algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f2), f))
    := by sorry

private def _adaptiveness_tc (n : PNat) (h : 2 < n) :
    ∃ state : AlgNEXTState n,
    ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f1), f))
      ≠ algorithmNEXT_query n (algorithmNEXT_step n (rand', algorithmNEXT_step n (rand, state, f2), f)) :=
  algorithmNEXT_adaptiveness n h

/- @end_stage -/


-- =========================================================================
-- STAGE 6 – Query non-injectivity (cheapest property; last gate)
-- =========================================================================

/- @stage
name: QueryNonInjectivity
problem_name: QueryNonInjectivity
expected_thms: algorithmNEXT_query_non_injective
names_to_replace: algorithmNEXT_query_non_injective
depends_on_defs: AlgNEXTState, algorithmNEXT_query
select: false
-/

/- @task
Prove that `algorithmNEXT_query` is NOT injective: exhibit two states s1 ≠ s2 with the same query.
Typically obtained by varying a component of the state that `query` does not read (e.g. the stored
fitness, best-so-far bitstring, or the [LEARNED] bias component).

Cookbook C4: to show s1 ≠ s2, use `ne_of_apply_ne (fun s => s.2.1) (by simp)` for a Bool flag (or
`congrArg (fun s => s.2.1) h` then `Bool.noConfusion`). Do not rely on bare `simp` for tuple
disequality.

algorithm0 reference:
  lemma algorithm0_query_non_injective (n) :
    ∃ s1 s2, algorithm0_query n s1 = algorithm0_query n s2 ∧ s1 ≠ s2 := by
    refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
            (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩; simp
-/

lemma algorithmNEXT_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : AlgNEXTState n,
  algorithmNEXT_query n s1 = algorithmNEXT_query n s2 ∧ s1 ≠ s2 := by sorry

private def _qni_tc (n : PNat) (h : 2 < n) :
    ∃ s1 s2 : AlgNEXTState n,
    algorithmNEXT_query n s1 = algorithmNEXT_query n s2 ∧ s1 ≠ s2 :=
  algorithmNEXT_query_non_injective n h

/- @end_stage -/


-- =========================================================================
-- STAGE 7 – State-space instances (structural; one packaging layer)
-- =========================================================================

/- @stage
name: AlgorithmInfrastructure
problem_name: ConstructAlgorithm
expected_defs: AlgNEXTState_ms, AlgNEXTState_ts, AlgNEXTState_pms, AlgNEXTState_borel, AlgNEXTState_sct
names_to_replace: AlgNEXTState_ms, AlgNEXTState_ts, AlgNEXTState_pms, AlgNEXTState_borel,
                  AlgNEXTState_sct
depends_on_defs: AlgNEXTState
select: false
-/

/- @task
Prove the five space instances for AlgNEXTState. If AlgNEXTState is a finite product of
(Bitstring n) / Bool / ℝ (plus any [LEARNED] component over a standard-Borel type), the INSTANCES
transfer verbatim from the algorithm0 template:
  ms := Prod.instMeasurableSpace ; ts := instTopologicalSpaceProd ;
  pms := pseudoMetrizableSpace_prod ; borel := Prod.borelSpace ; sct := instSecondCountableTopologyProd
(If a [LEARNED] component lives in a type without these instances, you must supply them for that
factor first — Bitstring n, Bool, ℝ, and finite products thereof all have them.)

PER-BIT [LEARNED] VECTOR COMPONENT. Nothing forces the [LEARNED] slot to be a Pi type — it is often
a Bitstring or a scalar — but when a design carries a per-bit quantity it is one, typically
`Fin n → ENNReal` or `Fin n → ℝ`. These are standard-Borel and need no work from you: the whole
state is still a PRODUCT at the top level, so the five templates above apply UNCHANGED, and the Pi
factor is discharged automatically by `MeasurableSpace.pi` / `Pi.topologicalSpace` /
`pseudoMetrizableSpace_pi` / `Pi.borelSpace` / `instSecondCountableTopologyForallOfCountable`
(`Fin n` is a `Countable` index — that is what those instances need). All five were MEASURED to
resolve for `(Fin n → ENNReal) × (Bitstring n × Bool × Bitstring n × ℝ)`.

`by infer_instance` also works for all five (the preamble raises `synthInstance.maxSize`; at the
default it fails on exactly this Pi-plus-tuple shape with a misleading "failed to synthesize"
error, even though every factor is present). Prefer the explicit template terms above — they are
one elaboration step instead of a search, and they cannot be broken by a future budget change.

The three measurability lemmas are each proved in their own subsequent stage (7a–7c).
-/

def AlgNEXTState_ms    (n : PNat) : MeasurableSpace (AlgNEXTState n) := by sorry
def AlgNEXTState_ts    (n : PNat) : TopologicalSpace (AlgNEXTState n) := by sorry
def AlgNEXTState_pms   (n : PNat) : PseudoMetrizableSpace (AlgNEXTState n) := by sorry
def AlgNEXTState_borel (n : PNat) : BorelSpace (AlgNEXTState n) := by sorry
def AlgNEXTState_sct   (n : PNat) : SecondCountableTopology (AlgNEXTState n) := by sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 7a – Init measurability
-- =========================================================================

/- @stage
name: InitMeasurability
problem_name: InitMeasurability
expected_thms: algorithmNEXT_init_meas
names_to_replace: algorithmNEXT_init_meas
depends_on_defs: AlgNEXTState_ms, algorithmNEXT_init
select: false
-/

/- @task
Prove that `algorithmNEXT_init` is measurable:

  algorithmNEXT_init_meas : Measurable (algorithmNEXT_init n)

The init is a product of a measurable sampler (rand_bits_of_rand2), a constant Bool, a constant
Bitstring, and a constant ℝ. `unfold algorithmNEXT_init; measurability` usually closes this goal
directly since all components are measurable constants or a single call to
`measurable_rand_bits_of_rand2`. This is the simplest of the three measurability goals.
-/

lemma algorithmNEXT_init_meas (n : PNat) : Measurable (algorithmNEXT_init n) := by sorry

private def _init_meas_tc (n : PNat) : Measurable (algorithmNEXT_init n) := algorithmNEXT_init_meas n

/- @end_stage -/


-- =========================================================================
-- STAGE 7b – Query measurability
-- =========================================================================

/- @stage
name: QueryMeasurability
problem_name: QueryMeasurability
expected_thms: algorithmNEXT_query_meas
names_to_replace: algorithmNEXT_query_meas
depends_on_defs: AlgNEXTState_ms, algorithmNEXT_query
uses_ledger: state_layout
select: false
-/

/- @task
Prove that `algorithmNEXT_query` is measurable:

  algorithmNEXT_query_meas (n : PNat) : Measurable (algorithmNEXT_query n)

`query` reads component k of the state — use `MeasurableNth.measurable (n := k)` with k from the
`state_layout` ledger entry (NOT hard-coded to 0 — recompute for YOUR layout). Typically:
  `unfold algorithmNEXT_query; exact measurable_fst`   (if query = state.1, i.e. k = 0)
or equivalently `exact m_nth 0` for the first component. This goal is a single projection and does
not involve `if`-branches or the sampling primitive.
-/

lemma algorithmNEXT_query_meas (n : PNat) : Measurable (algorithmNEXT_query n) := by sorry

private def _query_meas_tc (n : PNat) : Measurable (algorithmNEXT_query n) := algorithmNEXT_query_meas n

/- @end_stage -/


-- =========================================================================
-- STAGE 7c – Step measurability — MOVED to Stage 1c, immediately after Stage 1
-- (ConstructAlgorithmComponents). See the "v6 CHANGE FROM v5" note in the
-- pipeline overview comment at the top of this file for the rationale.
-- =========================================================================


-- =========================================================================
-- STAGE 8 – Package as a BlackBoxAlgorithm
-- =========================================================================

/- @stage
name: ConstructAlgorithmStructure
problem_name: ConstructAlgorithm
expected_defs: algorithmNEXT
expected_thms: algorithmNEXT_type
names_to_replace: algorithmNEXT, algorithmNEXT_type
depends_on_defs: AlgNEXTState, algorithmNEXT_query, algorithmNEXT_init, algorithmNEXT_step,
                 AlgNEXTState_ms, AlgNEXTState_ts, AlgNEXTState_pms, AlgNEXTState_borel,
                 AlgNEXTState_sct, algorithmNEXT_query_meas, algorithmNEXT_init_meas,
                 algorithmNEXT_step_meas
select: false
-/

/- @task
Assemble the BlackBoxAlgorithm from the Stage-1 definitions and Stage-7 infrastructure, exactly as
algorithm0 is assembled. `step` takes a SINGLE tuple argument (Rand × State × ℝ) → State.
algorithmNEXT_type is four `rfl`s. Only `algorithmNEXT` and `algorithmNEXT_type` are extracted.

THE FIVE INSTANCE FIELDS TAKE THE STAGE-7 DEFINITIONS BY NAME — do NOT write `by infer_instance`:

  instMState   := AlgNEXTState_ms n
  instTState   := AlgNEXTState_ts n
  instPMState  := AlgNEXTState_pms n
  instBState   := AlgNEXTState_borel n
  instSCTState := AlgNEXTState_sct n

This mirrors algorithm0 (`instBState := Alg0State_borel n`, RandomSearch.lean) and is why Stage 7
exists at all: those five defs are already proved and in scope. `by infer_instance` re-runs the
whole search from scratch at every field, and on a state carrying a [LEARNED] Pi component it
reports `failed to synthesize BorelSpace (AlgNEXTState n)` — the instance-search size budget, not a
missing instance (the preamble now raises `synthInstance.maxSize`, so `infer_instance` should
succeed too, but naming the Stage-7 defs is immune to the budget and cannot regress).

The other fields likewise take the already-proved Stage-1/7a–7c lemmas by name:
`ms_query := algorithmNEXT_query_meas n`, `ms_init := algorithmNEXT_init_meas n`,
`ms_step := algorithmNEXT_step_meas n`, `init := algorithmNEXT_init n`. Do not re-prove any of
them here, and do not call `measurability`/`aesop` in this stage.
-/

noncomputable abbrev algorithmNEXT (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := AlgNEXTState n
  instMState   := sorry
  instTState   := sorry
  instPMState  := sorry
  instBState   := sorry
  instSCTState := sorry
  query        := algorithmNEXT_query n
  ms_query     := sorry
  init         := sorry
  ms_init      := sorry
  step         := algorithmNEXT_step n
  ms_step      := sorry

theorem algorithmNEXT_type (n : PNat) :
    ((algorithmNEXT n : BlackBoxAlgorithm (Bitstring n)) = algorithmNEXT n) ∧
    ((algorithmNEXT n).State = AlgNEXTState n) ∧
    ((algorithmNEXT n).query = algorithmNEXT_query n) ∧
    ((algorithmNEXT n).step  = algorithmNEXT_step n) := by sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 9a – Potential design (informal): sequential candidates + shortlist
-- =========================================================================

/- @stage
name: PotentialDesign
problem_name: PotentialDesign
expected_artifact: potential_proposals
gate: accept_only_if_checklist_complete_and_drift_story_preserved
extract: none
depends_on_defs: algorithmNEXT
emit_to_ledger: potential_shortlist   -- ranked candidate formulas + checklist rows, for Stage 9b
-/

/- @task
algorithmNEXT is now frozen and packaged (Stage 8). Before any Lean is written for the potential,
propose candidate potential functions g and screen them against the formal requirements that
Stages 9b–9f and 10a–10j will have to discharge (9b proves the two bounds alongside the
definition; 9c the opt-iff; 9d fine-grainedness). Prose and formulas only — NO Lean code.

Produce exactly THREE candidates SEQUENTIALLY. There is no incumbent formula to beat: Stage 0
committed only to a QUALITATIVE drift story (what the potential should MEASURE and which [LEARNED]
component drives it), not to a closed form, so candidate #1 is your own best formalisation of that
story rather than a quoted expression. For each subsequent candidate, FIRST write a one-paragraph
critique of the previous candidate(s) against the checklist below, THEN propose a formula that
either repairs an identified weakness or differs structurally (reads a different mix of state
components, uses a different normalisation, …).

WHAT "drift story preserved" MEANS FOR THE GATE: every candidate must be a potential that the
Stage-0 [LEARNED] component can actually drive DOWN. A g that the learned component cannot move is
a different design, not a different potential, and is rejected. Nothing else about Stage 0 is
binding here — in particular, no numeric drift constant exists yet to be compatible with.

For EACH candidate fill in this form:

  g z s = ____                                    (exact closed-form formula, values in [0,1])
  state components read (mark [LEARNED] ones):    ____
  R1 OPT-IFF (the Stage-9c obligation — the one that kills most designs):
     (→) if g z s ≤ 0 then query(s) is optimal for f z, because ____   (one line)
     (←) if query(s) is optimal then g z s ≤ 0, because ____           (one line)
     ⚠ Both directions must hold for EVERY s of the state TYPE (arbitrary, possibly unreachable
     values!) and EVERY n : ℕ+ (including n = 1, 2 — the Stage-9c opt lemma gets NO `2 < n`
     hypothesis, because the Potential structure's `opt` field has none). A g reading ONLY
     [LEARNED] bias components
     fails (→): its zero set does not constrain the query component. The fix is a term that
     vanishes exactly when the query is fitness-maximal for z — HOW it does so is your design
     decision, and it is the decision that sets the drift you can prove at Stage 10f. A gap that
     shrinks in equal steps, one that shrinks geometrically, one weighted by which coordinates are
     still wrong, and one that folds in the [LEARNED] component are all legal and give DIFFERENT
     εNEXT; choose on drift, not on how easy the opt-iff looks.
     State the row as a ZERO-SET claim — "g z s ≤ 0 exactly when the query is fitness-maximal,
     because ____" — since that is what Stage 9c has to prove, and THE PROBLEM block lists the
     facts about this run's objective that will let you prove it.
  R2 BOUNDS: why 0 ≤ g z s ≤ 1 by construction (normalisation by the objective's range, clamps),
     citing the range facts in THE PROBLEM: ____
  R3 MEASURABILITY STYLE: the formula is term-mode arithmetic of state projections, Finset sums,
     atomic-guard `if`s, and .toReal/ENNReal.ofReal bridges only (measurable_tuple-compatible);
     list the expected leaf shapes: ____
  R4 DRIFT COMPATIBILITY: why the [LEARNED] component named in the Stage-0 drift story drives
     E[g_t − g_{t+1} | not yet optimal] DOWN by a non-trivial amount each step, and roughly what
     order that amount is (e.g. "≈ 1/n per step, not 2⁻ⁿ" — an order of magnitude, NOT a closed
     form you are held to): ____
     ⚠ NO CONSTANT IS FROZEN YET. εNEXT and pGoodNEXT are chosen at Stage 10a, AFTER this stage,
       precisely so that the potential can be designed on its merits. A candidate g is therefore
       judged on whether the [LEARNED] component can drive it down at all — never on whether it
       reproduces a number quoted earlier. Only a g that the [LEARNED] component cannot move is
       invalid here: that breaks the Stage-0 drift story rather than re-parameterising it.
  R5 FINE-GRAINED (the Stage-9d obligation): g takes intermediate values in (0,1) on non-optimal
     states (a 0/1 potential cannot certify a better-than-exponential bound): ____
     Name ONE concrete search point at which g is strictly inside (0,1); 9d will need it.

Close with a RANKED SHORTLIST (best first) of the candidates that pass all of R1–R5, with a
one-line justification per rank, and emit it to the ledger. If NO candidate passes R1–R5, say so
explicitly — the outer loop treats that as evidence against the Stage-0 design.
-/

-- (no Lean declaration; potential_proposals is consumed by Stage 9b via the ledger)

/- @end_stage -/


-- =========================================================================
-- STAGE 9b – Define the potential function and prove the two bounds
-- (frozen WITHIN this iteration). The bounds ship WITH the definition
-- because they are the properties a correctly clamped/normalised g has BY
-- CONSTRUCTION: pairing them costs the stage almost nothing and stops a
-- candidate that cannot even land in [0,1] from reaching 9c/9d.
-- =========================================================================

/- @stage
name: DefinePotential
problem_name: DefinePotential
expected_defs: potentialNEXT_fun
expected_thms: potentialNEXT_nonneg, potentialNEXT_ub
names_to_replace: potentialNEXT_fun, potentialNEXT_nonneg, potentialNEXT_ub
depends_on_defs: algorithmNEXT
uses_ledger: potential_shortlist
emit_to_ledger: potential_g   -- exact formula + which state components it reads (Stages 9c–9e, 10a)
freeze_within_iteration: true
-/

-- Expose instances so `Potential (problemClass n) (algorithmNEXT n)` and
-- `Measurable (potentialNEXT_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithmNEXT_instMState (n : PNat) :
    MeasurableSpace (algorithmNEXT n).State := (algorithmNEXT n).instMState
private noncomputable instance algorithmNEXT_instTState (n : PNat) :
    TopologicalSpace (algorithmNEXT n).State := (algorithmNEXT n).instTState
private noncomputable instance algorithmNEXT_instBState (n : PNat) :
    BorelSpace (algorithmNEXT n).State := (algorithmNEXT n).instBState
private noncomputable instance algorithmNEXT_instSCTState (n : PNat) :
    SecondCountableTopology (algorithmNEXT n).State := (algorithmNEXT n).instSCTState

/- @task
Implement the TOP-RANKED candidate from the Stage-9a shortlist as a Lean definition AND, in the
SAME response, prove the two bounds. All three artifacts are extracted together — a definition
whose bounds you cannot prove does not pass this stage:

  potentialNEXT_fun    : the definition (term mode)
  potentialNEXT_nonneg : ∀ z, ∀ s, potentialNEXT_fun n z s ≥ 0
  potentialNEXT_ub     : ∀ z, ∀ s, potentialNEXT_fun n z s ≤ 1

The two statements match the `nonneg` and `ub` fields of the Potential structure EXACTLY (Stage 9f
assembles them verbatim): no `2 < n` hypothesis, and `s` ranges over ALL states of the type — not
just reachable ones. If a bound needs either restriction, your g lacks a clamp: fix the
DEFINITION, never the statement.

WHAT THE OPT-IFF FORCES (this killed two accepted candidates — read before choosing g). Stage 9c
will have to prove

  potentialNEXT_fun_opt : ∀ z, ∀ s, potentialNEXT_fun n z s ≤ 0 ↔
                            ∀ y, (problemClass n).F z y ≤ (problemClass n).F z ((algorithmNEXT n).query s)

and whether that is provable is decided HERE, by the formula you write. Its right-hand side says
exactly that the QUERY is fitness-maximal for instance z. And query s reads the QUERY component
s.1 — NOT bestSoFar (s.2.2.1), NOT bestFitness, NOT the biases. So the zero set of g must be
EXACTLY the states whose QUERY component is fitness-maximal: g needs a query-fitness term that is 0
precisely there. Any [LEARNED]-component term must be non-negative AND vanish on that zero set, or
the → direction is false. STATE THE ZERO-SET ARGUMENT IN PROSE alongside your definition — two
sentences naming which factor of g vanishes where, and why nothing else can drive g to 0. A
definition submitted without it is incomplete, because 9c cannot repair a wrong zero set.

THE SHAPE OF g IS YOURS TO CHOOSE — it was chosen at Stage 9a and it is the choice that determines
εNEXT at Stage 10f, so implement the shortlist's top candidate rather than substituting something
easier to prove. There is no prescribed form and no library potential to conform to; the single
requirement on your definition is that the zero-set equivalence above be TRUE and stated. If your g
adds a term to a normalised fitness gap, CLAMP THE SUM (e.g. `min 1 (…)`) rather than hoping it
lands in [0,1], and check the clamp cannot destroy the zero set.

Write the fitness as `(problemClass n).F z (…)` where you can, rather than inlining this run's
objective formula — the two are definitionally equal (see THE PROBLEM), and the former keeps the
definition readable and portable. Use the facts in THE PROBLEM freely to PROVE things about it.

FINE-GRAINEDNESS is gated separately at Stage 9d: g must take some value strictly inside (0,1).
A two-valued g — e.g. the indicator `if optimal then 0 else 1` — satisfies the bounds and the
opt-iff trivially and fails 9d, so do NOT emit one. Any g that reads the objective through a
strictly monotone transform of the fitness gap is graded wherever the objective is.

STYLE CONTRACT for g (same as Stage 1; violations make Stages 9c–9e unprovable, not just ugly):
  • TERM MODE only — arithmetic of state projections, Finset sums/products, atomic-guard `if`s
    (one comparison per `if`, positive guards, C0), and the ENNReal bridges (.toReal /
    ENNReal.ofReal). No tactic-mode bodies (`by …`), no `match` on Bool, no `dite`.
  • The state argument has type `(algorithmNEXT n).State`, which unfolds to AlgNEXTState n
    (algorithmNEXT is an abbrev) — refer to components by explicit projections (`state.1`,
    `state.2.2.1`, …) per the `state_layout` ledger entry.
  • g must land in [0,1] BY CONSTRUCTION (normalise by the instance's fitness range, clamp), so
    the two bounds below are norm_num-shaped.

Proof recipe for the bounds: pure real arithmetic over the g formula — no probability, no
measurability. THE PROBLEM block lists this objective's range lemmas — use them for the bounds on
the fitness term; `have hn : (0:ℝ) < n := by exact_mod_cast n.pos` supplies the side condition that
`div_nonneg`, `div_le_one`, `div_lt_one` all need. Then `sub_nonneg`, `linarith`; clamps via
`le_max_left/right`, `min_le_left/right`, `norm_num`; ENNReal reads via `ENNReal.toReal_nonneg` +
the clamp's upper bound; `split_ifs <;> norm_num` for atomic `if` guards.

IF A BOUND LOOKS FALSE for your g: pick a different g from the shortlist and start over WITHIN
this response — do not emit a definition you cannot bound. After this stage potentialNEXT_fun is
FROZEN for the remainder of this iteration (like the Stage-1 algorithm components); the outer loop
revisits Stage 9a rather than patching the definition mid-iteration. Record the exact formula, the
component reads and the zero-set argument in the ledger field `potential_g`.
-/

noncomputable def potentialNEXT_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithmNEXT n).State) : ℝ := sorry

lemma potentialNEXT_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    potentialNEXT_fun n z s ≥ 0 := by sorry

lemma potentialNEXT_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    potentialNEXT_fun n z s ≤ 1 := by sorry

-- PINNED GUARDS (not in names_to_replace, so they compile against whatever the sample
-- provides). The signature guard exists because define-only gating once let candidates like
-- `potential1_fun (f : ℝ → ℝ) : ℝ → ℝ` through; the statement guards pin the two bound
-- statements to the exact Potential field types Stage 9f assembles verbatim.
private noncomputable def _potentialNEXT_fun_tc (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithmNEXT n).State) : ℝ := potentialNEXT_fun n z state

private def _pot_nonneg_tc (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    potentialNEXT_fun n z s ≥ 0 := potentialNEXT_nonneg n

private def _pot_ub_tc (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    potentialNEXT_fun n z s ≤ 1 := potentialNEXT_ub n

/- @end_stage -/


-- =========================================================================
-- STAGE 9c – Opt condition (FIRST property stage: the design-killer, fail-fast
-- as Stage 1c is for the step — an opt-unprovable g is discarded before the
-- fine-grainedness and measurability stages spend compute on it)
-- =========================================================================

/- @stage
name: PotentialOpt
problem_name: PotentialOpt
expected_thms: potentialNEXT_fun_opt
names_to_replace: potentialNEXT_fun_opt
depends_on_defs: potentialNEXT_fun, algorithmNEXT
uses_ledger: potential_g
select: false
-/

/- @task
Prove the opt condition — g vanishes EXACTLY on the states whose current query is optimal:

  potentialNEXT_fun_opt : ∀ z, ∀ s,
    potentialNEXT_fun n z s ≤ 0 ↔
    ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z ((algorithmNEXT n).query s)

NOTE the statement matches the `Potential.opt` field EXACTLY (Stage 9f assembles it verbatim):
there is NO `2 < n` hypothesis, and `s` ranges over ALL states of the type — not just reachable
ones. If your g needs either restriction, the Stage-9b definition is flawed.

Proof recipe:
  1. `intro z s`. Reduce `(algorithmNEXT n).query s` to `algorithmNEXT_query n s` — definitional
     for the abbrev-packaged record (`rfl`-rewrite), or rewrite with `(algorithmNEXT_type n).2.2.1`.
  2. Turn the right-hand side into something you can compute with, using the OPTIMALITY fact listed
     in THE PROBLEM. That fact is stated so its left-hand side IS this obligation's right-hand side
     (`∀ y, F z y ≤ F z (query s)`), so a single `rw` with it, applied at
     `algorithmNEXT_query n s`, replaces the quantifier by whatever characterisation of optimality
     that problem has.
     ⚠ This is the one step in the stage that depends on which problem is being optimised. Some
     classes characterise their optima by a single named point; others have many optima and only a
     fitness-maximality condition. Use whatever THE PROBLEM gives, and do not let the rest of your
     proof assume more than it states — in particular, do not assume the optimum is unique unless
     THE PROBLEM says so.
  3. (→) From `g z s ≤ 0` and the structure of your g: the query-fitness term is forced to its
     extreme value (the range facts in THE PROBLEM give the ≤ direction; per bit, use the getBit_*
     lemmas — C2, never `decide` on symbolic n). Any [LEARNED]-component terms in g are
     non-negative by construction so they cannot push g to 0 on their own — if they can, the (→)
     direction is FALSE for some state of the type and the design is flawed (see the escape hatch
     below).
  4. (←) Substitute the optimal query and compute g = 0 with `simp` + the xor_bitstring_* lemmas
     and `norm_num` (field_simp for a /n normalisation; `(n:ℝ) ≠ 0` from n.pos via C5).

The zero-set argument recorded with the Stage-9b definition (ledger field `potential_g`) is the
prose version of this proof — follow it rather than re-deriving the zero set from scratch.

IF YOU SUSPECT EITHER DIRECTION IS FALSE: same protocol as Stage 2 — state the issue in ONE
sentence, emit your best-effort attempt (`sorry` on the false sub-goal), and stop. A false
direction here means the ZERO SET is wrong, which is a DESIGN failure, not a proof failure: the
outer loop returns to Stage 9a for a new candidate, and deliberation here cannot change the frozen
definition.
-/

lemma potentialNEXT_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    (potentialNEXT_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithmNEXT n).query s)) := by sorry

private def _pot_opt_tc (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithmNEXT n).State,
    (potentialNEXT_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithmNEXT n).query s)) :=
  potentialNEXT_fun_opt n

/- @end_stage -/


-- =========================================================================
-- STAGE 9d – Fine-grainedness (R5): the anti-indicator gate. Cheap, and
-- independent of 9c, but it rejects a class of g that 9b and 9c both accept
-- and that makes Stage 10f unprovable.
-- =========================================================================

/- @stage
name: PotentialFineGrained
problem_name: PotentialFineGrained
expected_thms: potentialNEXT_fine_grained
names_to_replace: potentialNEXT_fine_grained
depends_on_defs: potentialNEXT_fun, algorithmNEXT
uses_ledger: potential_g
select: false
-/

/- @task
Prove that the potential is genuinely graded — it takes at least one value strictly inside (0,1):

  potentialNEXT_fine_grained : ∀ n, 2 ≤ n →
    ∃ z, ∃ s, 0 < potentialNEXT_fun n z s ∧ potentialNEXT_fun n z s < 1

WHY THIS IS A STAGE. A two-valued potential — e.g. the indicator `if optimal then 0 else 1` —
satisfies the bounds (9b) and the opt-iff (9c) trivially, so nothing before this point rejects it.
But it has ZERO drift off the optimum: no positive εNEXT exists for it at Stage 10a and
GoodNEXT_improves (10f) is unprovable. This lemma is the only gate that catches it, and it catches
it here rather than eight stages later.

Unlike the Potential fields, this is a STANDALONE gate lemma — it is not assembled into the record
at Stage 9f — which is why it may carry `2 ≤ n`. That hypothesis is REQUIRED: at n = 1 a single
bit is either right or wrong, so EVERY potential is 0/1 there and no intermediate value exists.

Proof recipe: this is an existence statement, so EXHIBIT a witness — do not reason about g in
general.
  1. `intro n hn` (or `refine fun n hn => ?_`), then pick a concrete instance z. Use the witness
     THE PROBLEM block provides:
         refine ⟨problemWitness n, ?_⟩
     This is the intended way to produce a `z : (problemClass n).Instances`; see the PROBLEM CLASS
     block in the API above. Do NOT spend reasoning on what `.Instances` unfolds to, and do NOT try
     `Classical.arbitrary`/`Nonempty` — that subtype has no `Nonempty` instance and the attempt
     fails to synthesize.
  2. Pick a concrete state s whose QUERY component is STRICTLY SUBOPTIMAL BUT NOT WORST for that
     instance — its fitness must sit strictly inside the objective's range. THE PROBLEM block names
     such a point, and says how to evaluate the objective there; `hn : 2 ≤ n` is there because at
     n = 1 the search space has too few points for an intermediate value to exist. Fill the
     remaining state components with any well-typed values (the potential must not read them for
     its zero set — that is what 9c established).
  3. Compute g at that state: `refine ⟨_, _, ?_, ?_⟩` leaves two numeric goals. Evaluate the
     objective at your point with the bit-level lemmas (getBit_flipBit_same / getBit_flipBit_ne /
     getBit_xorBitstring / getBit_ofFn — C2, never `decide` on symbolic n), then `field_simp` /
     `norm_num` with `(0:ℝ) < n` from `n.pos` (C5) and `1 < (n:ℝ)` from `hn`.

IF NO SUCH STATE EXISTS for your g, it is two-valued: say so in ONE sentence and stop. That is a
DESIGN failure — the outer loop returns to Stage 9a for a graded candidate.
-/

lemma potentialNEXT_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithmNEXT n).State,
    0 < potentialNEXT_fun n z s ∧ potentialNEXT_fun n z s < 1 := by sorry

private def _pot_fine_grained_tc (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithmNEXT n).State,
    0 < potentialNEXT_fun n z s ∧ potentialNEXT_fun n z s < 1 :=
  potentialNEXT_fine_grained n hn

/- @end_stage -/


-- =========================================================================
-- STAGE 9e – Potential measurability
-- =========================================================================

/- @stage
name: PotentialMeasurability
problem_name: PotentialMeasurability
expected_thms: potentialNEXT_measurable
names_to_replace: potentialNEXT_measurable
depends_on_defs: potentialNEXT_fun
uses_ledger: potential_g
select: false
-/

/- @task
Prove that the potential is measurable in the state, for every instance:

  potentialNEXT_measurable : ∀ z, Measurable (potentialNEXT_fun n z)

Same toolkit as Stage 1c (C8) — usually TWO tactic lines after the intro:

  intro z
  dsimp [potentialNEXT_fun]
  measurable_tuple

(this exact shape IS the library proof of potential0's measurable field in Leanec4.RandomSearch).
measurable_tuple covers, beyond the Stage-1c shapes: Finset sums/products (∑ i, … / ∏ i, …) and
the ENNReal bridges (.toReal / ENNReal.ofReal), so a fine-grained g such as
  1 - (∑ i, ((biasOf s) i).toReal) / n        or        1 - bestFitOf s / n
is peeled automatically. Two leaf shapes can remain — close each with ONE line (refine +
measurable_proj, never `exact … (by measurable_proj)` — see the leaf-writing rules in Stage 1c):
  • a [LEARNED] pi-component read at an index (`(biasOf s) i`):
      all_goals (refine (measurable_pi_apply _).comp ?_; measurable_proj)
  • a getBit read of a stored bitstring (`getBit (bestOf s) i`, e.g. inside an `if` guard):
      all_goals (refine (measurable_getBit _).comp ?_; measurable_proj)
If a NON-leaf goal remains, your g violates the guard/style contract (see Stage 1c) — evidence
the Stage-9b definition is wrong (e.g. an `if ¬ …` guard or a `match`); the outer loop fixes the
definition, do not fight the goal.
-/

lemma potentialNEXT_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potentialNEXT_fun n z) := by sorry

private def _pot_meas_tc (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potentialNEXT_fun n z) :=
  potentialNEXT_measurable n

/- @end_stage -/


-- =========================================================================
-- STAGE 9f – Package as a Potential structure
-- =========================================================================

/- @stage
name: ConstructPotentialStructure
problem_name: ConstructPotential
expected_defs: potentialNEXT
expected_thms: potentialNEXT_type
names_to_replace: potentialNEXT, potentialNEXT_type
depends_on_defs: potentialNEXT_fun, potentialNEXT_measurable, potentialNEXT_nonneg,
                 potentialNEXT_ub, potentialNEXT_fun_opt
select: false
-/

/- @task
Assemble the Potential record from the named Stage 9b–9e artifacts, exactly as Stage 8 assembles
the BlackBoxAlgorithm from Stages 1/7. EVERY field is a ONE-LINER:

  g          := potentialNEXT_fun n
  measurable := potentialNEXT_measurable n
  nonneg     := potentialNEXT_nonneg n
  ub         := potentialNEXT_ub n
  opt        := potentialNEXT_fun_opt n

potentialNEXT_type is `rfl`-shaped. If a field does NOT unify with its lemma, the lemma's
statement drifted from the structure field's type — that is a Stage-9b/9c statement bug, not
something to re-prove here; report it rather than inlining a fresh proof.
-/

noncomputable def potentialNEXT (n : PNat) : Potential (problemClass n) (algorithmNEXT n) where
  g          := potentialNEXT_fun n
  measurable := sorry
  nonneg     := sorry
  ub         := sorry
  opt        := sorry

theorem potentialNEXT_type (n : PNat) (n_gt_two : 2 < n) :
    (potentialNEXT n : Potential (problemClass n) (algorithmNEXT n)) = potentialNEXT n := by sorry

/- @end_stage -/




-- =========================================================================
-- STAGE 10a – Drift design (informal): εNEXT, pGoodNEXT, pjNEXT and the four draw sets
-- =========================================================================

/- @stage
name: DriftDesign
problem_name: DriftDesign
depends_on_defs: algorithmNEXT, potentialNEXT
uses_ledger: potential_g, bias_lt_one, state_layout
emit_to_ledger: drift_design   -- constants + set definitions + per-obligation argument, for 10b–10i
-/

/- @task
You have implemented algorithmNEXT and potentialNEXT_fun. This informal stage works out the ENTIRE
drift argument, so that Stages 10b–10j are transcription rather than discovery. Everything you fix
here is frozen: Stage 10b writes your constants verbatim, Stage 10d writes your sets verbatim, and
Stages 10e–10i prove exactly the statements those choices generate.

READ FIRST: the COMBINATORIAL RUNTIME FRAMEWORK block in the global prompt, in particular facts
F1–F4. They are the four ways a plausible-looking drift design turns out to be unprovable.

The runtime bound you are aiming at is

    E[runtime] ≤ 4 / (εNEXT n * pGoodNEXT n)

so the product εNEXT·pGoodNEXT is the ONLY thing that determines the quality of the result. A large ε
with a tiny p is worth nothing, and vice versa. Design for the product.

Fill out every field below (prose and formulas — no Lean code).

  1. RECALL the committed design (read the `potential_g` ledger entry for the exact accepted g):
       g z s = potentialNEXT_fun n z s = ____                (exact formula)
       [LEARNED] component that g reads: ____
       the sampler used by algorithmNEXT_step: ____          (scalar rand_bits_of_rand2, or the
                                                              per-bit rand_bits_of_rand2_vec)

  2. THE GOOD SET AND εNEXT (Stage 10f will have to prove this pointwise).
     Describe `GoodNEXT n z s` — a set of DRAWS `u : ℕ → Set.Icc (0:ℝ) 1`, allowed to depend on the
     state s — such that EVERY draw in it decreases the potential by at least εNEXT n:
       GoodNEXT n z s = ____                                 (as a set-builder over u)
       εNEXT n = ____                                        (exact closed form)
       WHY every u ∈ GoodNEXT n z s satisfies
         g z (algorithmNEXT_step n (u, s, f)) ≤ g z s − εNEXT n
       for every REACHABLE, non-optimal s: ____
     ⚠ F1: this must hold for the WORST reachable non-optimal s, not a typical one. Name the worst
     case explicitly and check it. ⚠ F4: g ∈ [0,1], so a one-improving-bit step on a normalised
     potential gives εNEXT ≈ 1/n, not 1.

  3. pGoodNEXT — the mass of the Good set (Stage 10h).
       pGoodNEXT n = ____                                        (exact closed form)
       the probability computation showing pGoodNEXT n ≤ P[draw ∈ GoodNEXT n z s] for EVERY
       non-optimal reachable s: ____
     ⚠ F1 again: pGoodNEXT is a MINIMUM over states. If the Good set shrinks as the algorithm
     approaches the optimum, pGoodNEXT is its size AT the optimum-adjacent states.
     ⚠ You may define pGoodNEXT as any convenient LOWER BOUND on that probability — it does not have to
     be the exact value. Choosing a clean lower bound (e.g. e⁻¹/n rather than (1−1/n)^(n−1)/n) costs
     nothing in the runtime bound and makes Stages 10c and 10h dramatically easier.

  4. THE NEGATIVE SETS (Stages 10g, 10h).
     `WorsenNEXT n z s` must contain EVERY draw that increases the potential, and
     `BigWorsenNEXT n z s` every draw that increases it by more than εNEXT n. Both may be any
     SUPERSET of those draws — a coarse set with a computable mass beats the exact one.
     First DETERMINE (do not assume) whether your step rule can increase the potential at all:
       can g z (algorithmNEXT_step n (u, s, f)) exceed g z s for some draw u and some reachable
       non-optimal s?                                          ____ (yes/no, with the reason)

     IF NO — the potential is non-increasing (this is what a keep-the-better-of selection rule
     gives you, but a rule that only ever concentrates the learned bias can also qualify):
       WorsenNEXT n z s = ∅ and BigWorsenNEXT n z s = ∅.
       state the one-line fact that Stage 10g will use:
         "a draw that increases g would contradict ____"       ____

     IF YES — this is the general case and is perfectly workable; the sets are then genuine:
       WorsenNEXT n z s = ____                                 (as a set-builder over u)
       BigWorsenNEXT n z s = ____                              (likewise; may equal WorsenNEXT,
                                                                since a superset is allowed)
       P[draw ∈ WorsenNEXT n z s]    ≤ pGoodNEXT n / 2             — the computation: ____
       P[draw ∈ BigWorsenNEXT n z s] ≤ εNEXT n * pGoodNEXT n / 4   — the computation: ____
     ⚠ READ THE `≤ pGoodNEXT n / 2` BOUND AS A DESIGN CONSTRAINT, NOT A PROOF BURDEN. It says an
     IMPROVING draw must be at least twice as likely as a WORSENING one, uniformly over reachable
     non-optimal states. That is a real property of the step rule, and it is the thing to check
     NOW: if worsening is comparable in probability to improving, the design has no net drift and
     no choice of sets will hide that. Check it at the states where improvement is rarest.
     ⚠ The `BigWorsen` bound is much weaker than the `Worsen` one (it carries the extra factor
     εNEXT/2), because a draw has to overshoot by a whole εNEXT to land in it. If your step can
     regress by at most one "unit" while εNEXT is one unit, BigWorsenNEXT can often be taken ∅
     even when WorsenNEXT cannot — say so if that applies.
     ⚠ F3: `worsens` is a CONTRAPOSITIVE — you prove any potential-increasing draw is IN the set,
     so `∅` is the claim "no draw increases the potential", nothing weaker.

  5. THE JUMP SET AND pjNEXT (Stages 10g, 10i).
       JumpNEXT n z s = ____                                  (as a set-builder over u)
       pjNEXT n = ____                                        (exact closed form, with 0 < pjNEXT n < 1)
       why every u ∈ JumpNEXT n z s makes the potential EXACTLY 0 in one step: ____
       why P[draw ∈ JumpNEXT n z s] ≥ pjNEXT n for EVERY reachable state s: ____
     ⚠ F2 — THE MOST COMMONLY MISSED CONSTRAINT. The jump mass obligation carries NO
     "not yet optimal" hypothesis. It must hold at every reachable state, including already-
     optimal ones and states your algorithm reaches late in the run. It DOES carry a reachability
     hypothesis, so any invariant you proved at Stages 2–6 (a bias clamp above all) is usable here.
     The cheapest design is still a Jump set whose probability does not depend on s at all —
     typically "the draw that makes the sampler output one FIXED optimal point of z", which you
     name using THE PROBLEM's optimality fact. If your Jump set is defined relative to a stored
     best-so-far or a learned bias, its mass DOES vary with s, and you must bound it below
     uniformly over REACHABLE states — say which invariant supplies that bound, or redesign.

  6. THE SPEEDUP CERTIFICATE (Stage 10c).
     algorithmPREV has certified constants εPREV, pGoodPREV. For iteration 1 (random search) they
     are εPREV n = 1 and pGoodPREV n = 2⁻ⁿ, so the product is 2⁻ⁿ. For a later iteration they are
     the εPREV and pGoodPREV that algorithmPREV's own Stage 10b defined (shown in the context under
     `@from_generation_PREV`), so the product to beat is polynomial, not 2⁻ⁿ. Give:
       εNEXT n * pGoodNEXT n = ____                               (simplified closed form)
       a concrete δ > 0 and threshold n0 with
         (1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n   for all n > n0: ____
       the symbolic argument: ____
     ⚠ The (1+δ) multiplies the PREVIOUS product. ⚠ An unconditional ∀n is usually FALSE — a
     polynomial product only overtakes an exponential one past a crossover, so the ∃n0 is doing
     real work. Compute the crossover; do not guess it.
     ⚠ If the inequality you need is of the form "polynomial > exponential for large n" (e.g.
     2⁻ⁿ < c/n²), say so here: it needs an induction with an explicit base case, and it is often
     the single hardest arithmetic obligation in the pipeline. Name the base case.

  7. LEAN PROVABILITY CHECK — one line per formal obligation:
       Stage 10e (four MeasurableSet goals): which of idioms (i)/(ii)/(iii) applies to each of your
         four sets? (See MEASURABILITY OF A DRAW SET in the global prompt.) ____
       Stage 10f (GoodNEXT_improves): which Stage-2..6 invariant do you need, and does it come via
         `reachableState_of_reachableWith`? ____
       Stage 10h (GoodNEXT_mass): which prob_rand_bits_* lemma closes it —
         `prob_rand_bits_of_unif3_toReal` for a scalar bias, `prob_rand_bits_vec_of_unif3_toReal`
         for a per-bit one? And where does its `hps` side condition (each rate in [0,1]) come
         from — which clamp in your update rule? ____
       Stage 10i (JumpNEXT_mass): same question, plus the F2 uniformity argument. ____

HONESTY CLAUSE. If any of steps 2–6 does not work out — the worst-case ε is smaller than you hoped,
pGoodNEXT collapses near the optimum, worsening is as likely as improving, the Jump mass cannot be
bounded below uniformly, or
the product does not beat εPREV·pGoodPREV — report it explicitly and stop. Do NOT inflate a constant to
make the certificate go through. A design reported as failing here costs one informal stage; the
same design discovered failing at Stage 10f costs five formal stages, and a design whose drift
statement is simply FALSE cannot be rescued by any amount of proof effort downstream.
-/

-- (no Lean declaration; drift design is consumed by Stages 10b/10d via the ledger)

/- @end_stage -/


-- =========================================================================
-- STAGE 10b – Define the drift constants εNEXT, pGoodNEXT, pjNEXT
-- =========================================================================

/- @stage
name: DefineDriftConstants
problem_name: DefineDriftConstants
expected_defs: εNEXT, pGoodNEXT, pjNEXT
handoff: yes   -- generation t+1 needs εPREV / pGoodPREV for driftNEXT_beats_driftPREV
names_to_replace: εNEXT, pGoodNEXT, pjNEXT
depends_on_defs: algorithmNEXT, potentialNEXT
uses_ledger: drift_design
-/

/- @task
Write the three constants accepted in Stage 10a as closed-form Lean definitions. These originate
at Stage 10a — Stage 0 deliberately committed to NO numeric value, because neither the potential
(Stage 9b) nor the algorithm (Stage 1) existed yet. Transcribe the accepted Stage-10a forms exactly;
do not re-derive or "improve" them here, or Stages 10f–10i will be proving a different theorem than
the one Stage 10a checked.

  noncomputable def εNEXT  (n : PNat) : ℝ := <the per-good-draw potential drop>
  noncomputable def pGoodNEXT  (n : PNat) : ℝ := <a LOWER BOUND on the Good-set probability>
  noncomputable def pjNEXT (n : PNat) : ℝ := <a LOWER BOUND on the Jump-set probability>

Each must be a closed-form real expression: no `sorry`, no `Classical.choose`, no reference to a
state or an instance. Use `(n : ℝ)` for the numeric cast; `Real.exp`, `^`, `/` and the field
operations are all fine.

REMINDERS THAT DECIDE WHETHER THE LATER STAGES CLOSE:
  • pGoodNEXT and pjNEXT need only be LOWER BOUNDS (Stages 10h/10i prove `pGoodNEXT n ≤ …` and
    `pjNEXT n ≤ …`). Pick the cleanest bound, not the exact probability — e.g. prefer
    `Real.exp (-1) / n` over `(1 - 1/(n:ℝ))^((n:ℕ)-1) * (1/(n:ℝ))`. The runtime bound is unaffected
    and Stages 10c/10h become norm_num-shaped instead of requiring you to carry `(1-1/n)^(n-1)`
    through an induction.
  • εNEXT must be an UPPER bound on nothing — it is the amount the potential is GUARANTEED to drop,
    so making it larger makes Stage 10f harder and making it smaller makes Stage 10c harder.
    Stage 10a fixed the trade-off; honour it.
  • 0 < pjNEXT n < 1 is required (Stage 10c). A pjNEXT of exactly 1 is rejected by the framework.

After the definitions, add a one-line comment for each naming the component of the step or the
potential that justifies the value.
-/

noncomputable def εNEXT  (n : PNat) : ℝ := sorry
noncomputable def pGoodNEXT  (n : PNat) : ℝ := sorry
noncomputable def pjNEXT (n : PNat) : ℝ := sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10c – Properties of the drift constants + the speedup certificate
-- =========================================================================

/- @stage
name: DriftConstantProperties
problem_name: DriftConstantProperties
expected_thms: epsNEXT_pos, pGoodNEXT_pos, pjNEXT_pos, pjNEXT_lt_one, driftNEXT_beats_driftPREV
names_to_replace: epsNEXT_pos, pGoodNEXT_pos, pjNEXT_pos, pjNEXT_lt_one, driftNEXT_beats_driftPREV
depends_on_defs: εNEXT, pGoodNEXT, pjNEXT
uses_ledger: drift_design
select: false
-/

/- @task
Five pure-arithmetic obligations. None of them mentions the algorithm, the potential, or the
measure — unfold the definitions and compute.

  epsNEXT_pos   : 0 < εNEXT n
  pGoodNEXT_pos     : 0 < pGoodNEXT n
  pjNEXT_pos    : 0 < pjNEXT n
  pjNEXT_lt_one : pjNEXT n < 1

The first four are `unfold` + `positivity` / `norm_num` / `field_simp` in almost every case. Note
what is NOT here: the framework does not require εNEXT < 1 or pGoodNEXT < 1 (v7 asked for
`epsNEXT_lt_one`; it is not an obligation of `runtime_bbalg_of_combinatorial_natural` and has been
dropped). Only pjNEXT needs the upper bound.

  driftNEXT_beats_driftPREV :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n

THIS is the asymptotic-speedup certificate, and the only obligation in the pipeline that mentions
algorithmPREV. Three things to get right:

  (a) DIRECTION. The (1+δ) multiplies the PREVIOUS product. Written the other way round the
      statement is satisfied by an algorithm that is WORSE than its predecessor — take
      εNEXT·pGoodNEXT = 0.9·(εPREV·pGoodPREV) and δ > 1/9 — and certifies nothing. If you find yourself
      proving the reversed inequality, stop: you are proving the wrong theorem.
  (b) THE THRESHOLD IS NECESSARY. An unconditional `∀ n` is normally FALSE. For iteration 1,
      εPREV n * pGoodPREV n = 2⁻ⁿ, and a polynomial product only overtakes it past a crossover: e.g.
      1/(e·n²) exceeds 2⁻ⁿ only from n = 7 upward, and is SMALLER for n = 2…6. Supply the n0 that
      Stage 10a computed. Do not try to prove it from n = 1.
  (c) THE HARD PART IS "POLYNOMIAL BEATS EXPONENTIAL". After `refine ⟨δ, by norm_num, n0, ?_⟩` and
      `intro n hn`, the goal typically reduces to something like `c * 2⁻ⁿ < 1/n²`, i.e.
      `n² < 2ⁿ / c`. That is an INDUCTION with an explicit base case, not a `norm_num`:
        induction on `n` from the base case Stage 10a named, with the step using
        `2^(n+1) = 2 * 2^n` and `(n+1)² ≤ 2 * n²` for `n ≥ 3`.
      Prove the pure-ℕ or pure-ℝ inequality as a standalone `have` FIRST, then apply it; do not try
      to do the induction inside the goal with the ε/p definitions still unfolded.
      `pow_pos`, `one_div_lt_one_div_iff`, `div_lt_div_iff` and `Nat.one_lt_two_pow` are the usual
      supporting lemmas.

If driftNEXT_beats_driftPREV is unprovable for your constants, the Stage-10a design did not
actually improve on algorithmPREV. Report it — do not weaken the statement.
-/

lemma epsNEXT_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < εNEXT n  := by sorry
lemma pGoodNEXT_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGoodNEXT n  := by sorry
lemma pjNEXT_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pjNEXT n := by sorry
lemma pjNEXT_lt_one (n : PNat) (n_gt_two : 2 < n) : pjNEXT n < 1 := by sorry

lemma driftNEXT_beats_driftPREV :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n := by sorry

private def _eps_pos_tc     (n : PNat) (h : 2 < n) : 0 < εNEXT n  := epsNEXT_pos n h
private def _p_pos_tc       (n : PNat) (h : 2 < n) : 0 < pGoodNEXT n  := pGoodNEXT_pos n h
private def _pj_pos_tc      (n : PNat) (h : 2 < n) : 0 < pjNEXT n := pjNEXT_pos n h
private def _pj_lt_one_tc   (n : PNat) (h : 2 < n) : pjNEXT n < 1 := pjNEXT_lt_one n h
private def _speedup_tc :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (εPREV n * pGoodPREV n) < εNEXT n * pGoodNEXT n := driftNEXT_beats_driftPREV

/- @end_stage -/


-- =========================================================================
-- STAGE 10d – Define the four draw sets
-- =========================================================================

/- @stage
name: DefineDriftSets
problem_name: DefineDriftSets
expected_defs: GoodNEXT, WorsenNEXT, BigWorsenNEXT, JumpNEXT
names_to_replace: GoodNEXT, WorsenNEXT, BigWorsenNEXT, JumpNEXT
depends_on_defs: algorithmNEXT, potentialNEXT, εNEXT, pGoodNEXT, pjNEXT
uses_ledger: drift_design, state_layout
-/

/- @task
Write the four sets of draws accepted in Stage 10a as Lean definitions. Each is a set of
`u : ℕ → Set.Icc (0:ℝ) 1` — ONE draw of the random stream — indexed by the algorithm's own state.
There is no separate "classification" to invent: the index type IS `(algorithmNEXT n).State`.

  GoodNEXT      — draws that decrease the potential by at least εNEXT n
  WorsenNEXT    — a superset of the draws that INCREASE the potential
  BigWorsenNEXT — a superset of the draws that increase the potential by more than εNEXT n
  JumpNEXT      — draws that take the potential to exactly 0 in one step

WRITE THEM IN TERM MODE as set-builders, exactly as Stage 1 requires for the step function: a
`{ u | <condition on u and s> }`, or `∅`. Do NOT use tactic mode. The conditions must be built from
the same vocabulary as your step function — typically `sampler u = <some bitstring>` — because
Stage 10e's measurability idioms only recognise those shapes, and Stages 10f–10i must be able to
`dsimp` the membership hypothesis into a usable equation.

THE THREE SHAPES THAT WORK (see MEASURABILITY OF A DRAW SET in the global prompt):
  • `∅`                                                   — for a negative set only when Stage 10a
                                                            determined the potential cannot increase
  • `{ u | rand_bits_of_rand2 n p u = <constant bitstring> }`
                                                          — state-independent; the default for
                                                            JumpNEXT, and the only shape needing no
                                                            uniform bound on a varying mass
  • `{ u | rand_bits_of_rand2_vec n (biasVecOf s) u = <a function of s> }`
                                                          — state-dependent; fine for GoodNEXT
A set defined by a numeric inequality on the potential (e.g. `{u | g (step (u,s,f)) ≤ g s - ε}`) is
legal Lean but a TRAP: it makes Stage 10f trivial and Stage 10h impossible, because you then have to
compute the probability of a set you have no combinatorial description of. Describe the draws, not
their effect.

THE NEGATIVE SETS. Write whichever of the two cases Stage 10a step 4 recorded — both are normal:
  • potential cannot increase  →  WorsenNEXT n z s := ∅ and BigWorsenNEXT n z s := ∅, and
    Stages 10g/10h become four one-liners;
  • potential can increase     →  write the genuine sets Stage 10a described, as set-builders in
    the same sampler vocabulary as GoodNEXT. Remember both may be any SUPERSET of the draws they
    must contain, so prefer the coarsest set whose mass you can actually compute at Stage 10h —
    an exactly-characterised Worsen set with an intractable probability is strictly worse than a
    generous one with a clean product formula. It is also legitimate for BigWorsenNEXT to be ∅
    while WorsenNEXT is not, when no single step can overshoot by a whole εNEXT.
Do not substitute ∅ for a set Stage 10a said was non-empty: Stage 10g would then be unprovable, and
the failure would surface as a proof problem rather than as the definition bug it is.
-/

noncomputable def GoodNEXT (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithmNEXT n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := sorry

noncomputable def WorsenNEXT (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithmNEXT n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := sorry

noncomputable def BigWorsenNEXT (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithmNEXT n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := sorry

noncomputable def JumpNEXT (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithmNEXT n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10e – Measurability of the four draw sets
-- =========================================================================

/- @stage
name: DriftSetMeasurability
problem_name: DriftSetMeasurability
expected_thms: ms_GoodNEXT, ms_WorsenNEXT, ms_BigWorsenNEXT, ms_JumpNEXT
names_to_replace: ms_GoodNEXT, ms_WorsenNEXT, ms_BigWorsenNEXT, ms_JumpNEXT
depends_on_defs: GoodNEXT, WorsenNEXT, BigWorsenNEXT, JumpNEXT
select: false
-/

/- @task
Four measurability goals, one per set. These are the GRAPH sets — subsets of
`(algorithmNEXT n).State × (ℕ → Set.Icc (0:ℝ) 1)` — not functions, so `measurable_tuple` does NOT
apply here (it is a tactic for tuple-structured FUNCTIONS; see C8). Use the three idioms from the
global prompt. Each proof is ONE `exact`.

  (i) EMPTY SET — for a negative set Stage 10a determined to be empty:
        exact MeasurableSet.const False
      (`{q | q.2 ∈ ∅}` is `{q | False}`, and `MeasurableSet.const` closes it directly. `by simp
      [WorsenNEXT]` also works and is more readable; either is accepted.)

  (ii) STATE-INDEPENDENT `{ u | sampler u = c }` for a CONSTANT bitstring c — the expected shape
      for JumpNEXT:
        exact ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
          (measurableSet_singleton c)
      WHY THIS WORKS, so you can adapt it: `Measurable f` unfolds to
      `∀ S, MeasurableSet S → MeasurableSet (f ⁻¹' S)`, so a `Measurable` fact is a FUNCTION you
      APPLY to a `MeasurableSet` argument. `f ⁻¹' {c}` is definitionally `{q | f q = c}`, which is
      the goal — no `Set.preimage_singleton` rewrite and no `dsimp` of the set definition is needed.
      `MeasurableSet {c}` is free because `Bitstring n` carries the ⊤ σ-algebra.
      For the per-bit sampler use `measurable_rand_bits_of_rand2_vec_joint` in place of
      `measurable_rand_bits_of_rand2`, supplying the bias argument with `measurable_proj`.

  (iii) STATE-DEPENDENT `{ u | sampler u = target s }` — the expected shape for GoodNEXT:
        exact measurableSet_eq_fun_of_countable
          ((measurable_rand_bits_of_rand2 n p).comp measurable_snd)
          ((measurable_from_top (f := fun s => <your target function>)).comp measurable_fst)
      `measurable_from_top` discharges ANY function out of `Bitstring n` (or any finite/discrete
      type) with no side conditions, so the second argument is always this shape as long as your
      target is computed from stored bitstring components. If the target is computed from a
      `Fin n → ENNReal` bias component instead, that component is NOT discrete — compose
      `measurable_pi_apply` with `measurable_proj` as in the Stage-9c leaf idioms.

IF A GOAL DOES NOT MATCH ANY OF THE THREE, the Stage-10d definition has the wrong shape (most
often: a set defined by an inequality on the potential rather than by an equation on the sampler
output — see the TRAP note in Stage 10d). That is a Stage-10d definition bug; report it rather than
fighting the goal here, because the same shape will make Stage 10h impossible regardless.
-/

lemma ms_GoodNEXT (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithmNEXT n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ GoodNEXT n z q.1} := by
  sorry

lemma ms_WorsenNEXT (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithmNEXT n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ WorsenNEXT n z q.1} := by
  sorry

lemma ms_BigWorsenNEXT (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithmNEXT n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsenNEXT n z q.1} := by
  sorry

lemma ms_JumpNEXT (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithmNEXT n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ JumpNEXT n z q.1} := by
  sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10f – Positive drift: every Good draw drops the potential by εNEXT
-- =========================================================================

/- @stage
name: PositiveDrift
problem_name: PositiveDrift
expected_thms: GoodNEXT_improves
names_to_replace: GoodNEXT_improves
depends_on_defs: algorithmNEXT, potentialNEXT, εNEXT, GoodNEXT
uses_ledger: drift_design, bias_lt_one, potential_g
select: false
-/

/- @task
THE MATHEMATICAL HEART OF THE PIPELINE. Everything else in Stages 10b–10j is transcription or
arithmetic; this is the statement that is true only if the algorithm design is actually good.

  GoodNEXT_improves : for every REACHABLE, not-yet-optimal state s and every draw u ∈ GoodNEXT n z s,
    g z (algorithmNEXT_step n (u, s, f z (query s))) ≤ g z s − εNEXT n

It is a POINTWISE statement. There is no measure, no time index, no conditional expectation, no
filtration — one state, one draw, one application of `algorithmNEXT_step`. Prove it the way you
would prove any equational fact about your step function.

PROOF SHAPE:
  intro s hreach hpos u hu
  -- 1. turn the membership into a usable equation about the sampler output
  dsimp [GoodNEXT] at hu
  -- 2. reduce `query (step (u, s, …))` to the sampler output (cookbook C7 — query reads state.1,
  --    which is independent of the selection `if`), then rewrite with hu
  have hq : (algorithmNEXT n).query (algorithmNEXT_step n (u, s, _)) = _ := by
    unfold algorithmNEXT_step algorithmNEXT_query; simp only []
  -- 3. unfold the potential on both sides and compute
  dsimp [potentialNEXT, potentialNEXT_fun]
  ...

THE THREE THINGS THAT GO WRONG HERE:

  1. YOU NEED A REACHABILITY INVARIANT AND IT IS STATED FOR THE WRONG RELATION. `hreach` is
     `ReachableWith ((problemClass n).F z) (algorithmNEXT n) s`, but every invariant proved in
     Stages 2–6 (the `bias_lt_one` ledger entry above all) is stated for
     `ReachableState (algorithmNEXT_init n) (algorithmNEXT_step n) s`. Convert, do not re-prove:
       have hrs : ReachableState (algorithmNEXT n).init (algorithmNEXT n).step s :=
         reachableState_of_reachableWith _ _ hreach
     `(algorithmNEXT n).init` and `(algorithmNEXT n).step` are `algorithmNEXT_init n` and
     `algorithmNEXT_step n` by `rfl` (Stage 8 built the record from exactly those), so a Stage-2
     lemma applies directly — insert `dsimp [algorithmNEXT] at hrs` if the elaborator needs help.

  2. THE WORST CASE. `εNEXT n` must be dropped for EVERY reachable non-optimal s, not a typical
     one. If the proof needs "the state is far from the optimum" you have proved a weaker theorem
     than the one stated. The states where the drop is smallest are the ones adjacent to the
     optimum; check the argument there specifically.

  3. `hpos : 0 < g z s` IS AVAILABLE AND IS USUALLY ESSENTIAL. It is what rules out the optimal
     state, where no further drop is possible. If your proof never uses it, either the statement is
     stronger than it needs to be (fine) or you have mis-stated the potential (not fine — the drop
     from an optimal state cannot be positive because g is already 0 and g ≥ 0).

IF THIS OBLIGATION IS FALSE for your design — the drop is smaller than εNEXT, or holds only for
some reachable states — that is a DESIGN failure, not a proof failure. Report it as such: the outer
loop must restart from Stage 0 with a smaller εNEXT or a different step rule. No amount of proof
effort recovers a false statement, and the pipeline cannot tell the two apart unless you say which
it is.
-/

lemma GoodNEXT_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      ∀ u ∈ GoodNEXT n z s,
        (potentialNEXT n).g z
            ((algorithmNEXT n).step (u, s, (problemClass n).F z ((algorithmNEXT n).query s)))
          ≤ (potentialNEXT n).g z s - εNEXT n := by
  sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10g – Negative drift and the jump: three pointwise obligations
-- =========================================================================

/- @stage
name: NegativeDriftAndJump
problem_name: NegativeDriftAndJump
expected_thms: WorsenNEXT_worsens, BigWorsenNEXT_bigworsens, JumpNEXT_jumps
names_to_replace: WorsenNEXT_worsens, BigWorsenNEXT_bigworsens, JumpNEXT_jumps
depends_on_defs: algorithmNEXT, potentialNEXT, εNEXT, WorsenNEXT, BigWorsenNEXT, JumpNEXT
uses_ledger: drift_design, bias_lt_one
select: false
-/

/- @task
Three more pointwise obligations. Like Stage 10f, none of them mentions a measure.

  WorsenNEXT_worsens    : any draw that INCREASES the potential lies in WorsenNEXT n z s
  BigWorsenNEXT_bigworsens : any draw that increases it by MORE THAN εNEXT n lies in BigWorsenNEXT n z s
  JumpNEXT_jumps        : every draw in JumpNEXT n z s sends the potential to EXACTLY 0

READ THE FIRST TWO AS CONTRAPOSITIVES. You are not describing what the sets contain; you are
proving that nothing OUTSIDE them can increase the potential. Which proof you write depends on
which case Stage 10a step 4 recorded.

CASE A — Stage 10a determined the potential cannot increase, so the sets are `∅`. The statement is
then "no draw increases the potential from a reachable non-optimal state", and the proof is:

  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr <the non-increase fact, applied to s and u>)

Prove that fact ONCE as a `have` — for a keep-the-better-of selection rule it comes from the `if`
in `algorithmNEXT_step` by `split_ifs` plus the potential's monotonicity in the stored component —
and reuse it for both lemmas. `BigWorsenNEXT_bigworsens` then follows from the SAME fact plus
`epsNEXT_pos`, since `g s + ε < g s'` implies `g s < g s'`:

  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (epsNEXT_pos n n_gt_two)) hlt)
    (not_lt.mpr <the same fact>)

CASE B — the sets are genuine. You must show that any draw increasing the potential LIES IN the
set you defined at Stage 10d. This is usually the easier direction of the two, because you get to
argue contrapositively from the set's own description:

  intro s hreach hpos u hlt
  by_contra hu
  dsimp [WorsenNEXT] at hu            -- hu : the sampler output is NOT of the described shape
  -- derive from hu that g z (step (u, s, …)) ≤ g z s, contradicting hlt
  exact absurd hlt (not_lt.mpr <the bound that holds off the Worsen set>)

The looser your Stage-10d set, the easier this is — a set that already contains every draw you
cannot easily reason about turns this into a short case split. Note that
`BigWorsenNEXT_bigworsens` may still be CASE A (with `BigWorsenNEXT = ∅`) even when
`WorsenNEXT_worsens` is CASE B: it only has to catch draws that overshoot by a whole εNEXT.

JumpNEXT_jumps is the mirror image of Stage 10f and usually EASIER, because the conclusion is an
equation rather than an inequality: reduce `query (step (u, s, …))` with cookbook C7, rewrite with
the membership hypothesis (which by construction says the sampler output IS an optimal point of z,
named via THE PROBLEM's optimality fact), then `dsimp [potentialNEXT,
potentialNEXT_fun]` and finish from `potentialNEXT_fun_opt` (Stage 9c), whose whole content is that
the potential's zero set is exactly the optimal-query states. For a g with an `if` guard on the
query this is `if_pos rfl`; for a gap-shaped g it is arithmetic that the gap is 0 there.

NOTE the missing hypothesis in JumpNEXT_jumps: there is NO `0 < g z s`. The statement must hold
from every reachable state, including one that is already optimal. If your JumpNEXT set is the
"sampler outputs a fixed optimal point of z" set, this is automatic — the next query is optimal
regardless
of where you started. If it is not, this is the first place that will break, and Stage 10i is the
second.

IF A CASE-A PROOF WILL NOT CLOSE — you find a concrete draw that increases the potential — then
Stage 10a step 4 answered its question wrongly, and the fix is at Stage 10d: replace `∅` with a
genuine set and pay for it at Stage 10h with the `≤ pGoodNEXT n / 2` mass bound. Report that
specifically, WITH the offending draw. Do not weaken the statement here, and do not conclude that
the design is unworkable: a non-empty Worsen set is an ordinary outcome, not a failure.
-/

lemma WorsenNEXT_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      ∀ u, (potentialNEXT n).g z s
             < (potentialNEXT n).g z
                 ((algorithmNEXT n).step (u, s, (problemClass n).F z ((algorithmNEXT n).query s))) →
        u ∈ WorsenNEXT n z s := by
  sorry

lemma BigWorsenNEXT_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      ∀ u, (potentialNEXT n).g z s + εNEXT n
             < (potentialNEXT n).g z
                 ((algorithmNEXT n).step (u, s, (problemClass n).F z ((algorithmNEXT n).query s))) →
        u ∈ BigWorsenNEXT n z s := by
  sorry

lemma JumpNEXT_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      ∀ u ∈ JumpNEXT n z s,
        (potentialNEXT n).g z
            ((algorithmNEXT n).step (u, s, (problemClass n).F z ((algorithmNEXT n).query s))) = 0 := by
  sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10h – Mass of the drift sets
-- =========================================================================

/- @stage
name: DriftSetMass
problem_name: DriftSetMass
expected_thms: GoodNEXT_mass, WorsenNEXT_mass, BigWorsenNEXT_mass
names_to_replace: GoodNEXT_mass, WorsenNEXT_mass, BigWorsenNEXT_mass
depends_on_defs: algorithmNEXT, potentialNEXT, εNEXT, pGoodNEXT, GoodNEXT, WorsenNEXT, BigWorsenNEXT
uses_ledger: drift_design
select: false
-/

/- @task
Three probability obligations. Each is the measure of ONE explicitly-described set of draws — an
UNCONDITIONAL probability, with no conditioning on the past and no filtration. The `∀ t` is
vacuous: the bound is the same at every time index because `rand_unif3` makes the draws
identically distributed, so you will `intro t s hreach hpos` and never use `t` again.

  GoodNEXT_mass      : pGoodNEXT n ≤ P[draw ∈ GoodNEXT n z s]                   for every reachable non-optimal s
  WorsenNEXT_mass    : P[draw ∈ WorsenNEXT n z s]    ≤ pGoodNEXT n / 2          for every reachable non-optimal s
  BigWorsenNEXT_mass : P[draw ∈ BigWorsenNEXT n z s] ≤ εNEXT n * (pGoodNEXT n / 4)

EACH CARRIES `hreach : ReachableWith ((problemClass n).F z) (algorithmNEXT n) s`, exactly as the
pointwise obligations of Stages 10f/10g do. So every Stage-2..6 invariant is available here too —
convert with `reachableState_of_reachableWith` and do not re-prove it:
  have hrs : ReachableState (algorithmNEXT n).init (algorithmNEXT n).step s :=
    reachableState_of_reachableWith _ _ hreach
This is what makes a state-dependent bias vector tractable at this stage: the `hps` side condition
of the per-bit draw lemma below is a clamp fact about `s`, and the clamp is only true on reachable
states. If a proof here needs no invariant, `intro t s _ hpos` and ignore it.

IF STAGE 10d MADE A NEGATIVE SET EMPTY, its mass obligation is trivial. With
`WorsenNEXT n z s = ∅`:
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ WorsenNEXT n z s} = ∅ := by exact rfl
  rw [h]; simp
  positivity     -- or: exact div_nonneg (le_of_lt (pGoodNEXT_pos n n_gt_two)) zero_le_two
The `rfl` works because membership in `∅` reduces to `False`; do not reach for `Set.eq_empty_iff`.

IF THE NEGATIVE SETS ARE GENUINE, their mass obligations are the SAME recipe as GoodNEXT_mass
below, with the inequality pointing the other way (`≤ pGoodNEXT n / 2`, `≤ εNEXT n * (pGoodNEXT n / 4)`)
— rewrite the event into sampler form, apply the draw-probability lemma, then bound the resulting
product ABOVE. Bounding a product above is usually easier than below: `Finset.prod_le_prod` with a
per-factor bound, or a union bound over the finitely many draw shapes in the set. If Stage 10a's
computation does not reproduce here, the Stage-10d set was drawn too tightly to compute with —
report that rather than attempting an exact characterisation.

GoodNEXT_mass IS THE REAL ONE. Rewrite the event into the sampler form, then apply the draw-
probability lemma from the global prompt:
  intro t s hreach hpos
  have hset : {ω | rand (t+1) ω ∈ GoodNEXT n z s}
      = {ω | rand_bits_of_rand2 n <bias> (rand (t+1) ω) = <target>} := by exact rfl
  rw [hset, prob_rand_bits_of_unif3_toReal n <bias> <hp> rand h_rand (t+1) <target>]
  -- goal is now a pure product inequality: pGoodNEXT n ≤ ∏ i, if getBit target i then … else …
  ...
The `hp : p.toReal ∈ Set.Icc (0:ℝ) 1` side condition comes from your Stage-2 `bias_lt_one` ledger
entry (`le_of_lt`) together with `ENNReal.toReal_nonneg`. Because pGoodNEXT is only a LOWER bound
(Stage 10b), the final step is an inequality between closed forms — `Finset.prod_le_prod`,
`Real.add_pow_le_pow_mul_pow_of_sq_le_sq`, or a direct `gcongr`/`norm_num`, depending on the shape
Stage 10a chose.

PER-BIT SAMPLERS ARE FULLY SUPPORTED. If `algorithmNEXT_step` samples with
`rand_bits_of_rand2_vec n (biasVecOf s)` rather than the scalar `rand_bits_of_rand2 n p`, use the
per-bit lemma instead — the recipe is identical:
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n (biasVecOf s) <hps> rand h_rand (t+1) <target>]
Its side condition is per-index, `hps : ∀ i, ((biasVecOf s) i).toReal ∈ Set.Icc (0:ℝ) 1`. Build it
from your clamp: the lower half is `ENNReal.toReal_nonneg` (free, no hypothesis), the upper half is
the Stage-2 `bias_lt_one` ledger entry through `le_of_lt`, routed from `hreach` via
`reachableState_of_reachableWith` as shown above. The clamp is only true on reachable states, which
is precisely why `hreach` is in the statement — use it rather than looking for a bound that holds at
an arbitrary `s`.

⚠ F1 REMINDER: the bound must hold for EVERY non-optimal reachable s with the SAME pGoodNEXT n. If your
computation produces a state-dependent probability, you must take its minimum over states — and
that minimum is what pGoodNEXT should have been defined as in Stage 10b.
-/

lemma GoodNEXT_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      pGoodNEXT n ≤ (μ {ω | rand (t+1) ω ∈ GoodNEXT n z s}).toReal := by
  sorry

lemma WorsenNEXT_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      (μ {ω | rand (t+1) ω ∈ WorsenNEXT n z s}).toReal ≤ pGoodNEXT n / 2 := by
  sorry

lemma BigWorsenNEXT_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      0 < (potentialNEXT n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsenNEXT n z s}).toReal ≤ εNEXT n * (pGoodNEXT n / 4) := by
  sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10i – Mass of the jump set (NO not-yet-optimal hypothesis)
-- =========================================================================

/- @stage
name: JumpMass
problem_name: JumpMass
expected_thms: JumpNEXT_mass
names_to_replace: JumpNEXT_mass
depends_on_defs: algorithmNEXT, potentialNEXT, pjNEXT, JumpNEXT
uses_ledger: drift_design
select: false
-/

/- @task
One probability obligation, separated from Stage 10h because of a difference that is easy to miss
and expensive to discover late:

  JumpNEXT_mass : ∀ t, ∀ s, ReachableWith … s → pjNEXT n ≤ P[draw ∈ JumpNEXT n z s]

COMPARE with `GoodNEXT_mass`, which reads `∀ t, ∀ s, ReachableWith … s → 0 < g z s → pGoodNEXT n ≤ …`.
The reachability hypothesis is the SAME; what is missing here is `0 < (potentialNEXT n).g z s`. The
bound must hold at every reachable state — including already-optimal ones, and including states your
algorithm reaches only after many steps. That is not an oversight in the framework: the jump
condition is what makes the hitting time integrable, and that argument does not get to assume the
run is still unfinished.

WHAT THIS MEANS IN PRACTICE. If `JumpNEXT n z s` was defined (Stage 10d) as a STATE-INDEPENDENT set
— "the draw that makes the sampler output a fixed optimal point of z" — the proof is Stage 10h's
GoodNEXT_mass recipe with the positivity hypothesis dropped, and neither the state nor its
reachability is ever used:
  intro t s _
  have hset : {ω | rand (t+1) ω ∈ JumpNEXT n z s}
      = {ω | rand_bits_of_rand2 n <bias> (rand (t+1) ω) = <optimal point of z>} := by exact rfl
  rw [hset, prob_rand_bits_of_unif3_toReal n <bias> <hp> rand h_rand (t+1) _]
  ...

If instead the set depends on s — for instance on a stored best-so-far or on the learned bias vector
— then `<bias>` and `<target>` vary with s, and you must bound the resulting product BELOW uniformly
over REACHABLE s. This is where `hreach` earns its place: name it and convert it,
  intro t s hreach
  have hrs : ReachableState (algorithmNEXT n).init (algorithmNEXT n).step s :=
    reachableState_of_reachableWith _ _ hreach
and the bound you need is a two-sided clamp on the bias, holding on reachable states only — the
Stage-2 `bias_lt_one` ledger entry for the upper half, plus whatever positive lower clamp your
update rule enforces for the lower. pjNEXT must then have been defined at Stage 10b as the worst
case over that clamped range. If your clamp is one-sided — bias < 1 but no positive lower bound —
the product can still be driven to 0 on reachable states and this obligation is FALSE. Report that
as a DESIGN failure requiring a Stage-0 revision (add a lower clamp), not as a proof failure:
reachability does not manufacture a bound your update rule never enforced.

⚠ For a per-bit sampler use `prob_rand_bits_vec_of_unif3_toReal` exactly as at Stage 10h, and get
its per-index `hps` side condition from the clamp via `hrs`, exactly as at Stage 10h. The one thing
you still cannot lean on is `0 < g z s`, so an argument that works only away from the optimum does
not close this goal.
-/

lemma JumpNEXT_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithmNEXT n) s →
      pjNEXT n ≤ (μ {ω | rand (t+1) ω ∈ JumpNEXT n z s}).toReal := by
  sorry

/- @end_stage -/


-- =========================================================================
-- STAGE 10j – Assemble the runtime bound
-- =========================================================================

/- @stage
name: RuntimeBound
problem_name: RuntimeBound
expected_thms: algorithmNEXT_runtime
names_to_replace: algorithmNEXT_runtime
depends_on_defs: algorithmNEXT, potentialNEXT, εNEXT, pGoodNEXT, pjNEXT,
                 GoodNEXT, WorsenNEXT, BigWorsenNEXT, JumpNEXT
select: false
-/

/- @task
Assemble the runtime bound from the named artifacts of Stages 10b–10i. This stage contains NO new
mathematics: every argument is a lemma you have already proved, supplied in the order
`runtime_bbalg_of_combinatorial_natural` expects (the signature is in the global prompt — read the
argument order off it, do not guess).

  algorithmNEXT_runtime :
    ∫ ω, (runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω).toReal ∂μ
      ≤ 4 / (εNEXT n * pGoodNEXT n)

The proof is one `apply` followed by the arguments, exactly as `algorithm0_runtime` is written in
Leanec4.RandomSearch:

  apply runtime_bbalg_of_combinatorial_natural
    fm prob_meas rand
    h_rand.1                      -- ∀ t, StronglyMeasurable (rand t)
    h_rand.2.1                    -- iIndepFun …
    (problemClass n) z (algorithmNEXT n) (potentialNEXT n)
    (εNEXT n) (pGoodNEXT n)
    (epsNEXT_pos n n_gt_two) (pGoodNEXT_pos n n_gt_two)
    (GoodNEXT n z) (WorsenNEXT n z) (BigWorsenNEXT n z) (JumpNEXT n z)
    (ms_GoodNEXT n z) (ms_WorsenNEXT n z) (ms_BigWorsenNEXT n z) (ms_JumpNEXT n z)
  -- remaining goals, in this order:
  apply GoodNEXT_improves n n_gt_two              -- improves
  apply WorsenNEXT_worsens n n_gt_two             -- worsens
  apply BigWorsenNEXT_bigworsens n n_gt_two       -- bigworsens
  apply JumpNEXT_jumps n n_gt_two                 -- jumps
  apply pjNEXT_pos n n_gt_two                     -- pj_pos  (this also FIXES pj := pjNEXT n)
  apply pjNEXT_lt_one n n_gt_two                  -- pj_lt_one
  apply GoodNEXT_mass n n_gt_two z rand h_rand    -- p_mass
  apply WorsenNEXT_mass n n_gt_two z rand h_rand  -- q_mass
  apply BigWorsenNEXT_mass n n_gt_two z rand h_rand -- r_mass
  apply JumpNEXT_mass n n_gt_two z rand h_rand    -- jump_mass

TWO THINGS TO KNOW ABOUT THAT SCRIPT:

  • `pj` is NEVER SUPPLIED EXPLICITLY — it is solved by unification when you `apply pjNEXT_pos`,
    which sets `pj := pjNEXT n`. This is why `JumpNEXT_mass` must be stated with `pjNEXT n` and not
    with `pGoodNEXT n` or any other constant: if the two disagree, the failure surfaces four lines later
    at `jump_mass` with a mismatch that does not mention `pj`.
  • The obligations are POSITIONAL. If an `apply` fails with a goal that looks like a different
    obligation, you have the order wrong — re-read the signature in the global prompt rather than
    reordering by trial and error.

IF AN `apply` FAILS ON A STATEMENT MISMATCH (not on a proof gap), the corresponding Stage 10e–10i
lemma was stated with the wrong shape — a different set, a missing `0 < g z s`, a swapped bound.
That is a bug in the earlier stage's STATEMENT, not something to patch here with a fresh inline
proof: report which lemma and how its type differs from the slot.
-/

set_option maxHeartbeats 3200000 in
theorem algorithmNEXT_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((εNEXT n) * (pGoodNEXT n)) := by
  sorry

private def _runtime_tc
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (h : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (hr : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithmNEXT n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((εNEXT n) * (pGoodNEXT n)) :=
  algorithmNEXT_runtime fm prob_meas n h z rand hr

/- @end_stage -/
