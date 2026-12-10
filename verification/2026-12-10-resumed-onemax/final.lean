-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0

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

  Diagnosed on run pleasant-elevator-712 (job 6302520): the run spent its entire 24h wall-clock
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
-- × ℝ)`, the design job 6280762 was carrying. MEASURED on that exact type: every FACTOR resolves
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

-- ==================== Stage 0 ====================
-- @design_rationale_start
-- ```lean
-- /- @design_rationale  — algorithm1 : "Credit-Locked Reference Mutation" (CLRM)
-- 
-- ══════════════════════════ FILLED FIRST ══════════════════════════
-- 
-- 0's step rule, in one sentence:
--   Draw a fresh uniform bitstring every step (rand_bits_of_rand2 n (1/2) rand), ignoring the state,
--   and keep the best-so-far only as bookkeeping. Nothing that is stored feeds back into the draw.
-- 
-- WHERE 0 LOSES ε·p:
--   At EVERY reachable non-optimal state, and worst of all at the states one bit from the optimum.
--   There the best-so-far already differs from the optimum in a single coordinate, but the next
--   query is uniform and independent of it. An improving draw must hit the optimum (or another point
--   beating the best) out of 2ⁿ equally likely outcomes, so pGood0 = 2⁻ⁿ while ε0 = 1 (0/1
--   indicator potential). The loss is that the query map never reads the state, so information the
--   run has already paid for (a point with n−1 correct bits) is thrown away every step.
-- 
-- THE CHANGE that raises ε·p at exactly that state:
--   The next query becomes a SPARSE PERTURBATION OF THE STORED BEST:
--       nextQuery = xorBitstring best mask
--   where mask is drawn with per-coordinate flip rates ps i ∈ [lo, hi], lo = 1/(2(n+2)) and
--   hi = 1/(n+2). From a best with one wrong bit, the single-flip mask that fixes it has probability
--   ≥ lo·(1−hi)^(n−1) = Θ(1/n) instead of 2⁻ⁿ.
--   The per-coordinate rates are a NEW [LEARNED] state component, updated from the fitness
--   comparison by credit assignment over the run's own masks:
--     · after a SUCCESSFUL move (f' > fbest), the coordinates that move flipped are LOCKED to lo;
--     · after a FAILED move, the coordinates it flipped are damped (×3/4), and the coordinates it
--       did not flip recover by +(hi−lo)/(n+2).
--   Everything is clamped to [lo, hi], so full support and the Θ(1/n) lower bound hold at every state.
-- 
-- WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
--   KEPT:
--     · the components (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar);
--     · the positive `if isInitialised` guard;
--     · query = state.1. P1 (non-injective query) is inherited unchanged;
--     · init's uniform first query, with the rate vector added.
--   REDESIGNED:
--     (i)   STATE LAYOUT: adds `r : Fin n → ℝ`, the per-coordinate rate vector [LEARNED];
--     (ii)  QUERY SHAPE: an XOR composition `best ⊕ mask(rand; r)` replaces the free uniform draw.
--           O1 is re-argued via rand_inverse_vec plus xor_bitstring_xxy;
--     (iii) UPDATE RULE: selection becomes strict (f' > fbest), and the same comparison drives the
--           rate update. O2, O3 and O4 are re-argued (P2–P5 below).
-- 
-- EXPECTED EFFECT on ε·p:
--   2⁻ⁿ → Θ(1/n²) at the worst reachable state, from ε ≈ 1/(n+1) and p ≈ 1/(2e·(n+2)).
--   ⚠ This is asymptotic only. For small n (roughly n ≲ 10), 2⁻ⁿ is LARGER than the Θ(1/n²)
--   product. Stage 10c must therefore carry a lower bound on n (or compare for n ≥ n₀); no
--   normalised fitness-level design avoids this.
-- 
-- ALTERNATIVE SKETCHED (changes a different structural element), and why it was not chosen:
--   (B) PBIL-style: drop the reference point, keep only a per-bit SAMPLING bias b ∈ [1/n, 1−1/n]ⁿ,
--       move b toward the bits of the best on success, and query rand_bits_of_rand2_vec n b rand.
--   · It passes O1–O4.
--   · It fails O5 quantitatively. A reachable state can have k biases parked at the wrong clamp, so
--     the probability of a query beating the best is ≥ (1/n)^k only; the worst case is exponentially
--     small again.
--   · Every query is a fresh full draw, so the potential (which must read the query) can rise on
--     most draws. That makes Worsen essentially everything, and μ(Worsen) ≤ p/2 is unprovable.
--   CLRM keeps (B)'s idea of a learned per-coordinate vector, but applies it to the FLIP rates of a
--   mask around an elitist reference point. The reference point gives monotonicity (Worsen = ∅) and
--   the clamp gives a Θ(1/n) worst case.
-- 
-- ════════════════════════ DESIGN-LOCK FORM ════════════════════════
-- 
-- STATE tuple + meaning of each component:
--   abbrev Alg1State (n : PNat) := (Bitstring n × Bool × Bitstring n × ℝ × (Fin n → ℝ))
--   (nextQuery, isInitialised, best, fbest, r)
--     nextQuery      : the point to be evaluated next.
--     isInitialised  : false only in the init state.
--     best [LEARNED] : elitist reference point, the best queried point so far. Replaced only when the
--                      observed f' strictly exceeds fbest. D depends on it through the XOR.
--     fbest          : stored fitness of best (fitness bookkeeping for the comparison).
--     r [LEARNED]    : per-coordinate flip rates, real and kept in [lo, hi]. Updated from the outcome
--                      of the comparison f' > fbest. D depends on it as the mask's bias vector.
-- 
-- query expression:
--   def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1
-- 
-- init expression:
--   def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
--     (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0,
--      fun _ => 1 / ((n:ℝ) + 2))
-- 
-- step expression (term mode, positive guards, atomic guards only):
--   def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
--     let (rand, state, fx') := p
--     let (x', isInitialised, x, fx, r) := state
--     let lo : ℝ := 1 / (2 * ((n:ℝ) + 2))
--     let hi : ℝ := 1 / ((n:ℝ) + 2)
--     -- elitist selection, strict improvement only
--     let (best, fbest) :=
--       if isInitialised then
--         (if fx' > fx then (x', fx') else (x, fx))
--       else
--         (x', fx')
--     -- credit assignment on the run's own last mask (bit i "flipped" ⇔ getBit x' i ≠ getBit x i)
--     let rRaw : Fin n → ℝ := fun i =>
--       if isInitialised then
--         (if fx' > fx then
--            (if getBit x' i = getBit x i then r i else lo)                        -- success: lock flipped
--          else
--            (if getBit x' i = getBit x i then r i + (hi - lo) / ((n:ℝ) + 2)       -- failure: recover untouched
--             else (3/4) * r i))                                                   --          damp flipped
--       else hi
--     let rNew : Fin n → ℝ := fun i =>
--       if rRaw i > hi then hi else if rRaw i < lo then lo else rRaw i
--     -- sampling bias clamped AT THE POINT OF USE (Stage 2 CASE A: no reachability needed)
--     let ps : Fin n → ENNReal := fun i =>
--       if rNew i > hi then ENNReal.ofReal hi
--       else if rNew i < lo then ENNReal.ofReal lo
--       else ENNReal.ofReal (rNew i)
--     let mask := rand_bits_of_rand2_vec n ps rand
--     (xorBitstring best mask, true, best, fbest, rNew)
-- 
--   Measurability notes:
--     · guards are `isInitialised` (Bool), `fx' > fx` and `rRaw i > hi` / `< lo` (ℝ, ite_gt/ite_lt),
--       and `getBit x' i = getBit x i` (ite_eq_countable on two getBit-of-plain-field leaves);
--     · the sampler is the state-dependent `_vec_joint` leaf;
--     · ps matches measurable_ENNReal_ofReal_clamp exactly.
-- 
-- P1 non-injective query — a concrete witnessing pair of states:
--   s1 := (all_zeros_bitstring n, false, all_zeros_bitstring n, 0, fun _ => 0)
--   s2 := (all_zeros_bitstring n, true,  all_zeros_bitstring n, 0, fun _ => 0)
--   s1 ≠ s2 (Bool component, C4), yet algorithm1_query n s1 = algorithm1_query n s2 = all_zeros (rfl).
-- 
-- P2 not-random-search — why nextQuery ≠ rand_bits_of_rand2 n (1/2) rand:
--   Every ps i ≤ hi = 1/(n+2) ≤ 1/3 < 1/2, so the mask is not uniform and nextQuery is not a
--   relabelling of the uniform draw.
--   Explicit witness:
--     · reachable state s := step(_, init(fun _ => 1), _), whose best = all_zeros
--       (init with all coordinates 1 gives the all-zeros query; isInit=false ⇒ best := x');
--     · seed u := fun _ => ⟨9/20, _⟩;
--     · then ps i ≤ 1/3 < 9/20, so mask = all_zeros and nextQuery = all_zeros;
--     · but rand_bits_of_rand2 n (1/2) u = all_ones (9/20 ≤ 1/2);
--     · and all_ones_ne_all_zeros closes it.
-- 
-- P3 completeness1 (O1):
--   nextQuery = xorBitstring best (rand_bits_of_rand2_vec n ps rand), where
--       best = if isInitialised then (if f > fx then x' else x) else x'
--   (determined by the state and f alone; not by rand).
--   For an ARBITRARY target x : Bitstring n take
--       S := xorBitstring best x,   rand := rand_of_bitstring n S.
--   Chain:
--       algorithm1_query n (algorithm1_step n (rand_of_bitstring n S, s, f))
--     = xorBitstring best (rand_bits_of_rand2_vec n ps (rand_of_bitstring n S))   -- C7, unfold; simp only []
--     = xorBitstring best S                     -- rand_inverse_vec n ps hps S
--     = xorBitstring best (xorBitstring best x) -- def of S
--     = x                                       -- xor_bitstring_xxy
--   hps : ∀ i, ps i < 1 holds for EVERY state, by the point-of-use clamp: each branch is
--   ENNReal.ofReal v with v ≤ 1/(n+2) < 1, discharged with ENNReal.ofReal_lt_one.mpr.
-- 
-- P4 non-absorbing — for EVERY state and f, two rands giving distinct next queries:
--   rand₁ := rand_of_bitstring n (all_zeros_bitstring n)
--   rand₂ := rand_of_bitstring n (all_ones_bitstring n)
--   By rand_inverse_vec the queries are xorBitstring best all_zeros and xorBitstring best all_ones.
--   If they were equal, applying xorBitstring best to both sides and using xor_bitstring_xxy gives
--   all_zeros = all_ones, contradicting all_ones_ne_all_zeros.
-- 
-- P5 adaptive — which fitness comparison changes the next state:
--   `fx' > fx` (observed fitness of the last query vs stored best fitness, under isInitialised = true).
--     · true  ⇒ best := x', fbest := fx', and flipped coordinates' rates := lo;
--     · false ⇒ best kept, flipped rates ×3/4, untouched rates +(hi−lo)/(n+2).
--   Both outcomes change D: the XOR centre and the bias vector.
-- 
-- P6 search-not-decoding:
--   · best : the best point the run itself has QUERIED, a trajectory statistic, not a reconstructed
--     target. The next query is a random perturbation sampled around it.
--   · r : a recency-weighted success/failure record of WHICH COORDINATES THE RUN'S OWN MASKS
--     TOUCHED. It says nothing about the VALUE of any coordinate of the instance (a rate at lo does
--     not say whether z's bit is 0 or 1). It only shapes how often a coordinate is perturbed.
--   No probe phase: every query is a candidate solution sampled near the best. No solve or
--   enumeration step: nextQuery is always `best ⊕ sample`, never an argmax over a stored model.
-- 
-- DRIFT STORY (qualitative):
--   what the potential should MEASURE:
--     The fitness shortfall of the better of (stored best, pending query), normalised by n+1 so it
--     lies in [0,1], and set to 0 exactly when the pending query is fitness-maximal. It falls only
--     when a query is actually BETTER than everything seen before.
--     (For the non-initialised init state, read only the pending query's fitness.)
--   which STATE COMPONENT it reads:
--     best [LEARNED] (via the objective), together with nextQuery and isInitialised.
--   update statement:
--     best ← x' iff f' > fbest (strict elitism), so the shortfall of the better of (best, pending
--     query) never increases. r ← clamp[lo,hi] of the credit update above.
--   drift story:
--     · Elitism plus the max in the potential make g NON-INCREASING at every reachable state, so
--       Worsen = BigWorsen = ∅ (F3, first bullet; one `absurd` line).
--     · Good s := the draws whose mask makes best ⊕ mask strictly fitter than the new best, or
--       optimal. It contains every single-coordinate mask flipping a wrong bit of the new best.
--       Each such mask has probability ≥ lo·(1−hi)^(n−1) = Θ(1/n) by the clamp, and g drops by
--       ≥ 1/(n+1) on it.
--     · Jump s := {u | best ⊕ mask(u) = the optimum}. Its mass is ≥ lo^n at EVERY reachable state,
--       optimal ones included, since every per-bit factor is ≥ min(lo, 1−hi) = lo.
--     · So pGood goes from 2⁻ⁿ to Θ(1/n), and ε·p from 2⁻ⁿ to Θ(1/n²).
--     · Heuristically the credit mechanism helps further: just-fixed coordinates are protected at lo,
--       and coordinates that failed when flipped are damped. On OneMax this concentrates flips on
--       not-yet-tested, more-likely-wrong coordinates. It is NOT what the certificate measures.
--   what could make it FAIL (read this as "WHERE 1 LOSES ε·p"):
--     (a) The worst case is set by the CLAMP, not the learning.
--         · The weakest reachable state has one wrong bit whose rate sits at lo, with all other rates
--           at hi. This is reachable: a multi-bit success that also flipped that bit to wrong LOCKS
--           it at lo, and repeated failures damp it.
--         · There p ≈ lo·(1−hi)^(n−1) ≈ 1/(2e(n+2)), about a factor 2 WORSE than a fixed rate hi.
--         · The credit rule can therefore point the wrong way at exactly the weak state, and its
--           benefit is invisible to a min-over-reachable-states certificate. A successor should
--           make the worst-case rate at a wrong bit provably large: e.g. never lock below hi on
--           multi-bit successes, or add a component that forces periodic recovery to hi.
--     (b) The fitness-level potential has ε = 1/(n+1), so 4/(ε·p) = Θ(n²) even though the true
--         behaviour is near n·log n. Beating Θ(1/n²) needs a larger p at the one-wrong-bit state
--         (a mask that concentrates on the remaining wrong coordinate), not a larger ε.
--     (c) Small n: 2⁻ⁿ exceeds Θ(1/n²) for n ≲ 10. Stage 10c needs an n ≥ n₀ hypothesis.
--     (d) Proof cost: the step compares against STORED fbest, while the potential reads the true
--         fitness of best. Stages 10f–10i need the invariant
--             isInitialised = true → fbest = (problemClass n).F z best
--         proved by induction on ReachableWith. It does NOT hold under ReachableState, which feeds
--         arbitrary f. Alternatively, let the potential read fbest, clamped to [0, n].
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================
abbrev Alg1State (n : PNat) : Type :=
  (Bitstring n × Bool × Bitstring n × ℝ × (Fin n → ℝ))

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0,
   fun _ => 1 / ((n:ℝ) + 2))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, r) := state
  let lo : ℝ := 1 / (2 * ((n:ℝ) + 2))
  let hi : ℝ := 1 / ((n:ℝ) + 2)
  -- elitist selection, strict improvement only
  let (best, fbest) :=
    if isInitialised then
      (if fx' > fx then (x', fx') else (x, fx))
    else
      (x', fx')
  -- credit assignment on the run's own last mask
  let rRaw : Fin n → ℝ := fun i =>
    if isInitialised then
      (if fx' > fx then
         (if getBit x' i = getBit x i then r i else lo)
       else
         (if getBit x' i = getBit x i then r i + (hi - lo) / ((n:ℝ) + 2)
          else (3/4) * r i))
    else hi
  let rNew : Fin n → ℝ := fun i =>
    if rRaw i > hi then hi else if rRaw i < lo then lo else rRaw i
  -- sampling bias clamped at the point of use
  let ps : Fin n → ENNReal := fun i =>
    if rNew i > hi then ENNReal.ofReal hi
    else if rNew i < lo then ENNReal.ofReal lo
    else ENNReal.ofReal (rNew i)
  let mask := rand_bits_of_rand2_vec n ps rand
  (xorBitstring best mask, true, best, fbest, rNew)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  -- the new query `xorBitstring best mask` (left as a leaf by measurable_tuple)
  all_goals try (
    have hxor0 : Measurable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2) := by
      first
        | exact measurable_of_countable _
        | exact measurable_of_finite _
        | (haveI hc : Countable (Bitstring n) := by
              unfold Bitstring; infer_instance
           exact measurable_of_countable _)
    have key : ∀ (f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n),
        Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
      intro f g hf hg
      first
        | exact hxor0.comp (hf.prodMk hg)
        | exact hxor0.comp (hf.prod_mk hg)
        | exact hxor0.comp (Measurable.prod hf hg)
    have hpair : ∀ {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n}
        {g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → ℝ},
        Measurable f → Measurable g → Measurable (fun a => (f a, g a)) := by
      intro f g hf hg
      first
        | exact hf.prodMk hg
        | exact hf.prod_mk hg
        | exact Measurable.prod hf hg
    have hb : Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
        (if a.2.1.2.1 = true then
          (if a.2.2 > a.2.1.2.2.2.1 then (a.2.1.1, a.2.2) else (a.2.1.2.2.1, a.2.1.2.2.2.1))
         else (a.2.1.1, a.2.2)).1) := by
      apply Measurable.fst
      refine Measurable.ite ?_ ?_ ?_
      · first
          | exact (show Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => a.2.1.2.1) by
              measurable_proj) (measurableSet_singleton true)
          | exact measurableSet_eq_fun_of_countable
              (show Measurable (fun a : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ => a.2.1.2.1) by
                measurable_proj) measurable_const
          | measurability
      · refine Measurable.ite ?_ ?_ ?_
        · refine measurableSet_lt ?_ ?_ <;> measurable_proj
        · refine hpair ?_ ?_ <;> measurable_proj
        · refine hpair ?_ ?_ <;> measurable_proj
      · refine hpair ?_ ?_ <;> measurable_proj
    refine key _ _ ?_ ?_
    · first
        | exact hb
        | (refine Measurable.fst ?_; measurable_tuple)
        | (refine Measurable.fst ?_; refine Measurable.ite ?_ ?_ ?_ <;> measurable_tuple)
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
      (try measurable_tuple) <;> (try measurable_proj))
  -- any other state-dependent-bias sampler leaves
  all_goals try (refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
    (try measurable_tuple) <;> (try measurable_proj))
  -- getBit reads of plain state fields
  all_goals try (refine (measurable_getBit _).comp ?_ <;> measurable_proj)
  -- reads of the stored rate vector at index i
  all_goals try (refine (measurable_pi_apply _).comp ?_; measurable_proj)
  -- remaining plain projections
  all_goals try measurable_proj

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hhi : (1:ℝ) / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlo : (1:ℝ) / (2 * ((n:ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlt : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v) < 1 := by
    intro v
    split_ifs with h1 h2
    · exact ENNReal.ofReal_lt_one.mpr hhi
    · exact ENNReal.ofReal_lt_one.mpr hlo
    · exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (not_lt.mp h1) hhi)
  obtain ⟨q, isInit, b, fb, r⟩ := state
  cases isInit with
  | false =>
    refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
    unfold algorithm1_query algorithm1_step
    simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
    rw [rand_inverse_vec]
    all_goals first
      | (intro i; exact hlt _)
      | exact xor_bitstring_xxy
      | exact xor_bitstring_xxy _ _
      | exact xor_bitstring_xxy _ _ _
      | simp [xor_bitstring_xxy]
  | true =>
    by_cases h : (0:ℝ) > fb
    · refine ⟨rand_of_bitstring n (xorBitstring q x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
      rw [rand_inverse_vec]
      all_goals first
        | (intro i; exact hlt _)
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _
        | exact xor_bitstring_xxy _ _ _
        | simp [xor_bitstring_xxy]
    · refine ⟨rand_of_bitstring n (xorBitstring b x), 0, ?_⟩
      unfold algorithm1_query algorithm1_step
      simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
      rw [rand_inverse_vec]
      all_goals first
        | (intro i; exact hlt _)
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _
        | exact xor_bitstring_xxy _ _ _
        | simp [xor_bitstring_xxy]

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hhi : (1:ℝ) / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlo : (1:ℝ) / (2 * ((n:ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlt : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v) < 1 := by
    intro v
    split_ifs with h1 h2
    · exact ENNReal.ofReal_lt_one.mpr hhi
    · exact ENNReal.ofReal_lt_one.mpr hlo
    · exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (not_lt.mp h1) hhi)
  have hinv : ∀ x : Bitstring n, ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
      algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
    intro x
    obtain ⟨q, isInit, b, fb, r⟩ := state
    cases isInit with
    | false =>
      refine ⟨rand_of_bitstring n (xorBitstring q x), ?_⟩
      unfold algorithm1_query algorithm1_step
      simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
      rw [rand_inverse_vec]
      all_goals first
        | (intro i; exact hlt _)
        | exact xor_bitstring_xxy
        | exact xor_bitstring_xxy _ _
        | exact xor_bitstring_xxy _ _ _
        | simp [xor_bitstring_xxy]
    | true =>
      by_cases h : f > fb
      · refine ⟨rand_of_bitstring n (xorBitstring q x), ?_⟩
        unfold algorithm1_query algorithm1_step
        simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
        rw [rand_inverse_vec]
        all_goals first
          | (intro i; exact hlt _)
          | exact xor_bitstring_xxy
          | exact xor_bitstring_xxy _ _
          | exact xor_bitstring_xxy _ _ _
          | simp [xor_bitstring_xxy]
      · refine ⟨rand_of_bitstring n (xorBitstring b x), ?_⟩
        unfold algorithm1_query algorithm1_step
        simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
        rw [rand_inverse_vec]
        all_goals first
          | (intro i; exact hlt _)
          | exact xor_bitstring_xxy
          | exact xor_bitstring_xxy _ _
          | exact xor_bitstring_xxy _ _ _
          | simp [xor_bitstring_xxy]
  obtain ⟨rand1, h1⟩ := hinv (all_zeros_bitstring n)
  obtain ⟨rand2, h2⟩ := hinv (all_ones_bitstring n)
  refine ⟨rand1, rand2, ?_⟩
  rw [h1, h2]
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
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hhi : (1:ℝ) / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlo : (1:ℝ) / (2 * ((n:ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlt : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v) < 1 := by
    intro v
    split_ifs with h1 h2
    · exact ENNReal.ofReal_lt_one.mpr hhi
    · exact ENNReal.ofReal_lt_one.mpr hlo
    · exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (not_lt.mp h1) hhi)
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  rw [rand_inverse' n (all_zeros_bitstring n)]
  unfold algorithm1_query algorithm1_step algorithm1_init
  simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
  rw [rand_inverse_vec, rand_inverse']
  all_goals first
    | (apply bitstring_uneq
       refine ⟨⟨0, n.pos⟩, ?_⟩
       simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros]
       all_goals first
         | exact getBit_all_ones _ _
         | (simp only [instDecidableEqBool, Bool.decEq]; exact getBit_all_ones _ _)
         | rfl)
    | (intro i; exact hlt _)
    | (intro i
       simp only []
       split_ifs with h1 h2
       · exact ENNReal.ofReal_lt_one.mpr hhi
       · exact ENNReal.ofReal_lt_one.mpr hlo
       · exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (not_lt.mp h1) hhi))

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hhi : (1:ℝ) / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlo : (1:ℝ) / (2 * ((n:ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlt : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v) < 1 := by
    intro v
    split_ifs with h1 h2
    · exact ENNReal.ofReal_lt_one.mpr hhi
    · exact ENNReal.ofReal_lt_one.mpr hlo
    · exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_lt (not_lt.mp h1) hhi)
  -- first step from an uninitialised state
  have hfirst : ∀ (q b : Bitstring n) (fb : ℝ) (r : Fin n → ℝ) (f : ℝ) (y : Bitstring n),
      ∃ r' : Fin n → ℝ,
        algorithm1_step n (rand_of_bitstring n y, (q, false, b, fb, r), f)
          = (xorBitstring q y, true, q, f, r') := by
    intro q b fb r f y
    refine ⟨(algorithm1_step n (rand_of_bitstring n y, (q, false, b, fb, r), f)).2.2.2.2, ?_⟩
    have hq : (algorithm1_step n (rand_of_bitstring n y, (q, false, b, fb, r), f)).1
        = xorBitstring q y := by
      unfold algorithm1_step
      simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
      rw [rand_inverse_vec]
      all_goals first
        | rfl
        | (intro i; exact hlt _)
        | exact xor_bitstring_xxy
        | (simp only [instDecidableEqBool, Bool.decEq]; done)
        | (simp; done)
    refine Prod.ext hq (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
    all_goals first
      | rfl
      | (unfold algorithm1_step
         simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
         done)
      | (unfold algorithm1_step
         simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte]
         rfl)
  -- second step, strict improvement: the query becomes the new best
  have hgt : ∀ (q b : Bitstring n) (fb : ℝ) (r : Fin n → ℝ) (f : ℝ) (y : Bitstring n),
      f > fb →
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n y, (q, true, b, fb, r), f))
        = xorBitstring q y := by
    intro q b fb r f y h
    unfold algorithm1_query algorithm1_step
    simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
    rw [rand_inverse_vec]
    all_goals first
      | rfl
      | (intro i; exact hlt _)
      | (simp only [instDecidableEqBool, Bool.decEq]; done)
      | (simp [h]; done)
  -- second step, no improvement: the stored best is kept
  have hle : ∀ (q b : Bitstring n) (fb : ℝ) (r : Fin n → ℝ) (f : ℝ) (y : Bitstring n),
      ¬ (f > fb) →
      algorithm1_query n (algorithm1_step n (rand_of_bitstring n y, (q, true, b, fb, r), f))
        = xorBitstring b y := by
    intro q b fb r f y h
    unfold algorithm1_query algorithm1_step
    simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte, h]
    rw [rand_inverse_vec]
    all_goals first
      | rfl
      | (intro i; exact hlt _)
      | (simp only [instDecidableEqBool, Bool.decEq]; done)
      | (simp [h]; done)
  have hinit : algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n))
      = (all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ),
         fun _ => 1 / ((n:ℝ) + 2)) := by
    unfold algorithm1_init
    rw [rand_inverse']
  obtain ⟨r1, hr1⟩ := hfirst (all_zeros_bitstring n) (all_zeros_bitstring n) 0
    (fun _ => 1 / ((n:ℝ) + 2)) 0 (all_ones_bitstring n)
  obtain ⟨r2, hr2⟩ := hfirst (all_zeros_bitstring n) (all_zeros_bitstring n) 0
    (fun _ => 1 / ((n:ℝ) + 2)) 1 (all_ones_bitstring n)
  refine ⟨algorithm1_init n (rand_of_bitstring n (all_zeros_bitstring n)),
    ReachableState.base _,
    rand_of_bitstring n (all_ones_bitstring n),
    rand_of_bitstring n (all_zeros_bitstring n), 0, 1, 1/2, ?_⟩
  rw [hinit, hr1, hr2,
    hgt (xorBitstring (all_zeros_bitstring n) (all_ones_bitstring n)) (all_zeros_bitstring n)
      0 r1 (1/2) (all_zeros_bitstring n) (by norm_num),
    hle (xorBitstring (all_zeros_bitstring n) (all_ones_bitstring n)) (all_zeros_bitstring n)
      1 r2 (1/2) (all_zeros_bitstring n) (by norm_num)]
  apply bitstring_uneq
  refine ⟨⟨0, n.pos⟩, ?_⟩
  simp only [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros]
  all_goals first
    | decide
    | simp
    | rfl

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_zeros_bitstring n, (0:ℝ), fun _ => (0:ℝ)),
          (all_zeros_bitstring n, false, all_zeros_bitstring n, (0:ℝ), fun _ => (0:ℝ)),
          rfl, ?_⟩
  intro h
  have h2 : (true : Bool) = false := congrArg (fun s : Alg1State n => s.2.1) h
  exact Bool.noConfusion h2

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
    | exact TopologicalSpace.pseudoMetrizableSpace_prod
    | infer_instance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by
  first
    | exact Prod.borelSpace
    | infer_instance

def Alg1State_sct   (n : PNat) : SecondCountableTopology (Alg1State n) := by
  first
    | exact instSecondCountableTopologyProd
    | exact TopologicalSpace.instSecondCountableTopologyProd
    | infer_instance

-- ==================== Stage 9 ====================
lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  first
    | exact (measurable_rand_bits_of_rand2 n (1/2)).prodMk measurable_const
    | exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk measurable_const
    | exact Measurable.prod (measurable_rand_bits_of_rand2 n (1/2)) measurable_const
    | (show Measurable (fun rand => algorithm1_init n rand)
       simp only [algorithm1_init]
       first
         | exact (measurable_rand_bits_of_rand2 n (1/2)).prodMk measurable_const
         | exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk measurable_const
         | exact Measurable.prod (measurable_rand_bits_of_rand2 n (1/2)) measurable_const)
    | (unfold algorithm1_init
       first
         | exact (measurable_rand_bits_of_rand2 n (1/2)).prodMk measurable_const
         | exact (measurable_rand_bits_of_rand2 n (1/2)).prod_mk measurable_const
         | measurability)

-- ==================== Stage 10 ====================
lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  first
    | exact measurable_fst
    | (unfold algorithm1_query; exact measurable_fst)
    | (show Measurable (fun s : Alg1State n => s.1); exact measurable_fst)
    | exact m_nth 0
    | (unfold algorithm1_query; measurable_proj)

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
-- # Stage 9a: Potential proposals (prose and formulas only)
-- 
-- ## Shared notation
-- 
-- - **State.** `s = (q, ι, x, φ, r)`: query, isInitialised, stored best, stored best fitness, and the **[LEARNED]** rate vector `r`.
-- - **Fitness.** `F := (problemClass n).F z`, so `F y = onemax (xorBitstring y z.val)`.
-- - **Optimum value.** `F* := F (bitstringCompl z.val)`. The proofs use only two facts about it:
--   - (F1) `∀ y, F y ≤ F*`, from `onemax_class_optimality … |>.mpr rfl`.
--   - (F2) `F*` is attained.
-- 
--   A problem-independent drop-in is `Finset.univ.sup' _ F`, if `Fintype (Bitstring n)` resolves. Either way, `F*` is a constant in the state, so it is free for measurability.
-- - **Range.** `0 ≤ F y ≤ F* ≤ n`, by `onemax_lb`, (F1) and `onemax_ub`.
-- - **Indicator.** `𝟙q := if F q < F* then 1 else 0`. This is an atomic guard (`Measurable.ite_lt`), and it equals 1 exactly when q is not fitness-maximal.
-- - **Step facts used below.** `lo = 1/(2(n+2))` and `hi = 1/(n+2)`. The sampling rates `ps_i` lie in `[lo, hi]` by the point-of-use clamp, for every state, with no invariant needed. Write `best'(s)` for the post-selection best. The new query is `q' = best'(s) ⊕ mask`.
-- - **Invariant used in Stage 10.** (I1) Under `ReachableWith F`, `ι = true → φ = F x`. This holds because the fitness fed to the step is the true `F q`. It is proved by induction on `ReachableWith`, and it is **not** derivable from `ReachableState`.
-- 
-- ---
-- 
-- ## Candidate A: incumbent gap plus query indicator
-- 
-- ```
-- g_A z s = ( F* − M_A(s) + 𝟙q ) / (n + 1),   M_A(s) = if ι = true then max(F q, F x) else F q
-- ```
-- 
-- **State components read:** q, ι, x. Neither r [LEARNED] nor φ is read.
-- 
-- **R1 opt-iff.** `g_A ≤ 0` holds exactly when q is fitness-maximal, because both summands are ≥ 0, since `F q ≤ M_A ≤ F*`.
-- - (→) If `g_A ≤ 0`, then `𝟙q = 0`, so `¬(F q < F*)`. Combined with (F1), this gives `∀ y, F y ≤ F q`.
-- - (←) If q is optimal, then `F q ≥ F*`. That gives `𝟙q = 0`, and `M_A ≥ F q ≥ F*` makes the first summand ≤ 0.
-- - This holds for every state of the type (any ι, x, φ, r) and every n ≥ 1. No `2 < n` is needed.
-- 
-- **R2 bounds.** `F* − M_A ∈ [0, F* − F q] ⊆ [0, n]` (range facts), and `𝟙q ∈ {0, 1}`. So the numerator lies in `[0, n+1]`.
-- 
-- **R3 measurability leaves.**
-- - `F` applied to the projections `s.1` and `s.2.2.1`. This is a new leaf idiom: `refine ((problemClass n).measurable z).comp ?_; measurable_proj`.
-- - The Bool guard `s.2.1 = true` (`ite_bool`) and the real guard `F q < F*` (`ite_lt`).
-- - `max`, subtraction, and division by a constant. The rest is measurable_tuple-compatible.
-- 
-- **R4 drift.**
-- - *No increase.* From a reachable non-optimal s, `F(best') = M_A(s)` by (I1). Since `M_A(s') ≥ F(best')` and `𝟙q' ≤ 1 = 𝟙q`, g never increases. So **Worsen = BigWorsen = ∅**.
-- - *Improving draws.* Good is the set of masks that flip exactly one coordinate wrong in `best'`, or the empty mask when `best'` is already optimal. Such a draw lowers g by at least `ε = 1/(n+1)`.
-- - *Probability.* `μ(Good) ≥ lo·(1−hi)^{n−1} ≈ 1/(2e(n+2))`.
-- - *Learned component.* It moves g only through the mask law: `r → ps`. A success sets the just-flipped coordinates to lo, and failures raise the rates of untouched coordinates toward hi.
-- - *Order.* The expected drop is Θ(1/n²) in normalised units per step, i.e. Θ(1/n) fitness levels, not 2⁻ⁿ. Bound ≈ `4/(εp) ≈ 8e(n+1)(n+2) = O(n²)`.
-- 
-- **R5 fine-grained.** Take `z = problemWitness n` and `s* = (all_zeros, true, bitstringCompl z.val, anything, anything)`.
-- - `F x = F*` holds by `rfl`, so `M_A = F*`.
-- - `q ≠ bitstringCompl z.val` (via `all_ones_ne_all_zeros` and the optimality lemma), so `𝟙q = 1`.
-- - Hence `g_A = 1/(n+1) ∈ (0,1)` for **every** n ≥ 1.
-- 
-- ---
-- 
-- ## Candidate B: fold the learned rates into the potential
-- 
-- **Critique of A.**
-- - A passes R1–R5, but r does not appear in g. The certified p uses only the clamp floor lo, so the learned credit assignment improves A's constants in expectation while being invisible to `4/(εp)`.
-- - Every pointwise obligation also needs (I1), because g reads `F x` while the step compares against φ.
-- 
-- B tries to repair the first weakness by making g respond directly to r on the coordinates that still matter.
-- 
-- ```
-- W(s)    = (1/n) Σ_i [F(flipBit x i) > F x] · (clamp(r_i, lo, hi) − lo)/(hi − lo)     ∈ [0,1]
-- g_B z s = ( F* − M_A(s) + 𝟙q · (1 − W(s)/2) ) / (n + 1)
-- ```
-- 
-- **State components read:** q, ι, x, and r [LEARNED]. "Improving coordinate" is defined by marginal gain, not by naming the optimum.
-- 
-- **R1.** Unchanged from A. The factor `1 − W/2 ≥ 1/2 > 0`, so the zero set is still `{𝟙q = 0}`. This holds for all states and all n.
-- 
-- **R2.** The numerator lies in `[0, n+1]`.
-- 
-- **R3 leaves.** As for A, plus:
-- - `F ∘ flipBit ∘ proj` (via `measurable_from_top`);
-- - the guard `ite_gt` on a ℝ comparison;
-- - the pi-read `r i`;
-- - a Finset sum and a clamp.
-- 
-- **R4: fails as certifiable.** r drives g both ways.
-- - A failed draw that flips an improving coordinate together with any other coordinate scales its rate by ×3/4, which raises g.
-- - Rates near hi saturate, so the favourable moves vanish.
-- - `worsens` therefore forces `Worsen ⊇ {flip an improving i plus ≥1 other}`. At k = 1 this has mass `≈ hi·(1−(1−lo)^{n−1}) ≈ 0.39/n`, while `p/2 ≈ 0.09/n`. So `q_mass` fails by a constant factor that no choice of ε fixes.
-- - The expected drift is still positive, but only because the fitness term dominates.
-- 
-- **R5.** The same `s*` gives `g_B ∈ [1/(2(n+1)), 1/(n+1)] ⊂ (0,1)`.
-- 
-- ---
-- 
-- ## Candidate C: incumbent gap read from the stored fitness
-- 
-- **Critique of A and B.**
-- - B shows that putting the learned rates into g itself is counter-productive in this framework: any r-term fluctuates and makes Worsen too heavy. r's correct role is in the *mass* stages, through ps.
-- - A's remaining weakness is that its monotonicity proof depends on (I1).
-- 
-- C keeps A's shape but reads the stored fitness φ, clamped. Its incumbent term is then the same `max` the step itself computes.
-- 
-- ```
-- M_C(s)  = if ι = true then max(F q, min(F*, φ)) else F q
-- g_C z s = ( F* − M_C(s) + 𝟙q ) / (n + 1)
-- ```
-- 
-- **State components read:** q, ι, φ. The learned r enters only through the step's sampling rates.
-- 
-- **R1.** `F q ≤ M_C ≤ F*` for every state, including garbage φ, because of the `min(F*, ·)` clamp. The argument is then identical to A: `g_C ≤ 0` exactly when q is fitness-maximal. This holds for all states and all n.
-- 
-- **R2.** `F* − M_C ∈ [0, n]` by the range facts and the clamp. `𝟙q ∈ {0,1}`. The numerator lies in `[0, n+1]`.
-- 
-- **R3 leaves.** `F(s.1)` is the only F-leaf. `s.2.2.2.1` is a plain projection. Guards are `ite_bool` and `ite_lt`, plus `max`/`min`. This is cheaper than A.
-- 
-- **R4 drift.**
-- - *No increase, without (I1).* The step sets `φ' = max(F q, φ)` when ι is true and `φ' = F q` otherwise. So `min(F*, φ') = M_C(s)`, which gives `M_C(s') ≥ M_C(s)`. Since `𝟙q' ≤ 1`, **Worsen = BigWorsen = ∅** with no invariant.
-- - *Improving draws.* (I1) is needed only for `improves`/`p_mass`, i.e. to know that a one-bit fix of `best'` beats φ'. With the same Good set and mass as A: `ε = 1/(n+1)`, `p = lo·(1−hi)^{n−1}`. Use this explicit form in Lean rather than e⁻¹.
-- - *Jump.* Jump is the set of masks equal to `best'(s) ⊕ opt`, with mass ≥ `lo^n`, since `lo ≤ 1−hi`.
-- - *Learned component and order.* Same as A: Θ(1/n²) normalised drop per step, O(n²) bound.
-- 
-- **R5.** Take `s* = (all_zeros, true, any x, F z (bitstringCompl z.val), any r)` with `z = problemWitness n`. Then `M_C = F*` and `𝟙q = 1`, so `g_C = 1/(n+1) ∈ (0,1)` for every n ≥ 1.
-- 
-- ---
-- 
-- ## Ranked shortlist
-- 
-- 1. **C.** It passes R1–R5. `worsens`/`bigworsens` are one-line `absurd`s that need no invariant, and it has the fewest measurability leaves.
-- 2. **A.** It passes R1–R5 with the same ε and p. Every pointwise obligation routes through (I1), so it is slightly costlier.
-- 3. **B is rejected.** It passes R1, R2, R3 and R5, but fails R4 as certifiable: `μ(Worsen) ≈ 4·(p/2)` at k = 1.
-- 
-- **Caveat for the outer loop.** In both passing candidates the certified bound depends only on the clamp `[lo, hi]`. The learned credit assignment does move the potential through the mask distribution, so the gate is passed. However, a single-ε, single-p framework cannot credit it: the same O(n²) bound would hold with r frozen.
-- 
-- ```
-- LEDGER potential_proposals:
--   F*  := F z (bitstringCompl z.val)   [uses only: ∀y, F y ≤ F*  (optimality lemma .mpr rfl)]
--   ind := if F (s.1) < F* then 1 else 0
--   #1 g_C := (F* − (if s.2.1 = true then max(F s.1, min(F*, s.2.2.2.1)) else F s.1) + ind)/(n+1)
--   #2 g_A := (F* − (if s.2.1 = true then max(F s.1, F s.2.2.1) else F s.1) + ind)/(n+1)
--   REJECTED g_B (r-weighted): Worsen mass ≈ 0.39/n > p/2 ≈ 0.09/n
--   9d witness: z = problemWitness n, s* = (all_zeros, true, _, F*, _) [C] / (all_zeros, true, bitstringCompl z.val, _, _) [A]; g = 1/(n+1)
--   10a plan: Worsen = BigWorsen = ∅; ε = 1/(n+1); Good = single wrong-bit flip of best' (empty mask if best' optimal);
--             p = lo·(1−hi)^(n−1), lo = 1/(2(n+2)), hi = 1/(n+2); Jump = {mask = best' ⊕ opt}, pj = lo^n
--   invariant needed (10f/10g, p_mass): I1  ReachableWith F s → s.2.1 = true → s.2.2.2.1 = F s.2.2.1
--   new leaf idiom: refine ((problemClass n).measurable z).comp ?_; measurable_proj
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
/-- Candidate C (Stage-9a rank #1).

  F*  := (problemClass n).F z (bitstringCompl z.val)            -- optimum value
  M_C := if s.2.1 = true then max (F s.1) (min F* s.2.2.2.1) else F s.1
  ind := if F s.1 < F* then 1 else 0
  g   := (F* − M_C + ind) / (n + 1)

ZERO-SET ARGUMENT.
* Both summands of the numerator are non-negative for every state:
  * `F s.1 ≤ M_C ≤ F*`, because of the `max` and the `min F*` clamp, so `F* − M_C ≥ 0`.
  * `ind ∈ {0,1}`.
* Hence `g = 0` forces `ind = 0`, i.e. `¬ (F s.1 < F*)`, i.e. the QUERY `s.1` is fitness-maximal.
* Conversely, if the query is fitness-maximal, then `ind = 0` and `M_C ≥ F s.1 ≥ F*`, which kills
  the gap term.
* No other component (bestSoFar, the [LEARNED] rates `r`, or the stored fitness `φ`) can drive `g`
  to 0 while `ind = 1`, because `ind` only reads the query. -/
noncomputable def potential1_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  ((problemClass n).F z (bitstringCompl z.val)
    - (if state.2.1 = true then
         max ((problemClass n).F z state.1)
             (min ((problemClass n).F z (bitstringCompl z.val)) state.2.2.2.1)
       else (problemClass n).F z state.1)
    + (if (problemClass n).F z state.1 < (problemClass n).F z (bitstringCompl z.val)
       then 1 else 0))
  / ((n:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
    (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
  have hq := hopt s.1
  unfold potential1_fun
  show (0:ℝ) ≤ _
  refine div_nonneg ?_ (by linarith)
  split_ifs <;>
    first
      | (have hm := max_le hq (min_le_left _ s.2.2.2.1); linarith)
      | linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
    (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
  have hFub : ∀ y, (problemClass n).F z y ≤ (n:ℝ) := by
    intro y
    first
      | exact onemax_ub _
      | exact onemax_ub (xorBitstring y z.val)
      | (have h := onemax_ub (xorBitstring y z.val); exact_mod_cast h)
      | (simp only [problemClass, onemax_class]; exact onemax_ub _)
  have hFlb : ∀ y, (0:ℝ) ≤ (problemClass n).F z y := by
    intro y
    first
      | exact onemax_lb _
      | exact onemax_lb (xorBitstring y z.val)
      | (simp only [problemClass, onemax_class]; exact onemax_lb _)
  have hq := hopt s.1
  have hs := hFub (bitstringCompl z.val)
  have hql := hFlb s.1
  unfold potential1_fun
  rw [div_le_one (by linarith : (0:ℝ) < (n:ℝ) + 1)]
  split_ifs <;>
    first
      | (have hm := le_max_left ((problemClass n).F z s.1)
            (min ((problemClass n).F z (bitstringCompl z.val)) s.2.2.2.1)
         linarith)
      | linarith

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hden : (0:ℝ) < (n:ℝ) + 1 := by linarith
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
    (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
  have key_iff : ∀ a : ℝ, a / ((n:ℝ) + 1) ≤ 0 ↔ a ≤ 0 := by
    intro a
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      have := div_pos hc hden
      linarith
    · intro h
      have heq : a / ((n:ℝ) + 1) = a * (1 / ((n:ℝ) + 1)) := by ring
      rw [heq]
      have hp : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      nlinarith
  unfold potential1_fun
  rw [key_iff]
  constructor
  · intro h y
    have hq := hopt s.1
    have key : (problemClass n).F z (bitstringCompl z.val) ≤ (problemClass n).F z s.1 := by
      by_contra hlt
      push_neg at hlt
      have hm := max_le hq
        (min_le_left ((problemClass n).F z (bitstringCompl z.val)) s.2.2.2.1)
      split_ifs at h <;>
        first
          | linarith
          | exact absurd hlt ‹_›
    exact le_trans (hopt y) key
  · intro h
    have hfs : (problemClass n).F z (bitstringCompl z.val) ≤ (problemClass n).F z s.1 :=
      h (bitstringCompl z.val)
    have hq := hopt s.1
    have hnlt : ¬ ((problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)) :=
      not_lt.mpr hfs
    have hm := le_max_left ((problemClass n).F z s.1)
      (min ((problemClass n).F z (bitstringCompl z.val)) s.2.2.2.1)
    split_ifs <;>
      first
        | linarith
        | exact absurd ‹_› hnlt

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have key : ∀ (z : (problemClass n).Instances) (q : Bitstring n),
      q ≠ bitstringCompl z.val →
      0 < potential1_fun n z ((q, true, q, (problemClass n).F z (bitstringCompl z.val),
            fun _ => (0:ℝ)) : Alg1State n) ∧
      potential1_fun n z ((q, true, q, (problemClass n).F z (bitstringCompl z.val),
            fun _ => (0:ℝ)) : Alg1State n) < 1 := by
    intro z q hq
    have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
      (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
    have hlt : (problemClass n).F z q < (problemClass n).F z (bitstringCompl z.val) := by
      by_contra hc
      push_neg at hc
      exact hq ((onemax_class_optimality n z q).mp (fun y => le_trans (hopt y) hc))
    have hval : potential1_fun n z ((q, true, q, (problemClass n).F z (bitstringCompl z.val),
            fun _ => (0:ℝ)) : Alg1State n) = 1 / ((n:ℝ) + 1) := by
      first
        | (show ((problemClass n).F z (bitstringCompl z.val)
              - (if (true:Bool) = true then
                  max ((problemClass n).F z q)
                    (min ((problemClass n).F z (bitstringCompl z.val))
                      ((problemClass n).F z (bitstringCompl z.val)))
                 else (problemClass n).F z q)
              + (if (problemClass n).F z q < (problemClass n).F z (bitstringCompl z.val)
                 then 1 else 0)) / ((n:ℝ) + 1) = 1 / ((n:ℝ) + 1)
           rw [if_pos rfl, if_pos hlt, min_self, max_eq_right (hopt q)]
           ring)
        | (unfold potential1_fun
           simp only [if_true, hlt, ↓reduceIte, min_self, max_eq_right (hopt q)]
           ring)
        | (unfold potential1_fun
           simp [hlt, max_eq_right (hopt q)])
    rw [hval]
    constructor
    · positivity
    · rw [div_lt_one (by linarith)]
      linarith
  refine ⟨problemWitness n, ?_⟩
  by_cases h : all_zeros_bitstring n = bitstringCompl (problemWitness n).val
  · refine ⟨_, key _ (all_ones_bitstring n) ?_⟩
    rw [← h]
    exact all_ones_ne_all_zeros n
  · exact ⟨_, key _ _ h⟩

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hF : Measurable (fun s : (algorithm1 n).State => (problemClass n).F z s.1) := by
    first
      | exact ((problemClass n).measurable z).comp measurable_fst
      | (refine ((problemClass n).measurable z).comp ?_; measurable_proj)
  have hφ : Measurable (fun s : (algorithm1 n).State => s.2.2.2.1) := by
    first
      | measurable_proj
      | exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hb : MeasurableSet {s : (algorithm1 n).State | s.2.1 = true} := by
    first
      | exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
      | exact (show Measurable (fun s : (algorithm1 n).State => s.2.1) by measurable_proj)
          (measurableSet_singleton true)
      | exact measurableSet_eq_fun
          (show Measurable (fun s : (algorithm1 n).State => s.2.1) by measurable_proj)
          measurable_const
      | measurability
  have hlt : MeasurableSet {s : (algorithm1 n).State |
      (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)} :=
    measurableSet_lt hF measurable_const
  unfold potential1_fun
  first
    | exact Measurable.div_const
        (Measurable.add
          (Measurable.sub measurable_const
            (Measurable.ite hb (Measurable.max hF (Measurable.min measurable_const hφ)) hF))
          (Measurable.ite hlt measurable_const measurable_const)) _
    | (refine Measurable.div_const ?_ _
       refine Measurable.add (Measurable.sub measurable_const ?_) ?_
       · refine Measurable.ite hb ?_ hF
         exact Measurable.max hF (Measurable.min measurable_const hφ)
       · exact Measurable.ite hlt measurable_const measurable_const)
    | (dsimp only
       measurable_tuple
       all_goals first
         | exact hF
         | exact hφ
         | exact measurable_const
         | (refine ((problemClass n).measurable z).comp ?_; measurable_proj)
         | measurable_proj)

-- ==================== Stage 17 ====================
noncomputable def potential1 (n : PNat) : Potential (problemClass n) (algorithm1 n) where
  g          := potential1_fun n
  measurable := potential1_measurable n
  nonneg     := potential1_nonneg n
  ub         := potential1_ub n
  opt        := potential1_fun_opt n
theorem potential1_type (n : PNat) (n_gt_two : 2 < n) :
    (potential1 n : Potential (problemClass n) (algorithm1 n)) = potential1 n := by rfl

-- ==================== Stage 18 ====================
-- @design_rationale_start
-- # Stage 10a: drift design for algorithm1 / potential1
-- 
-- **Verdict:** the design works. ε1·pGood1 = 1/(6(n+1)(n+2)), which gives E[runtime] ≤ 24(n+1)(n+2). This beats random search for all n > 10.
-- 
-- Three costs surface here rather than at 10f–10i:
-- 
-- - **A new invariant.** Stage 10h needs a ReachableWith-only invariant on the stored fitness. It is not in the Stage 2–6 ledger and cannot come through `reachableState_of_reachableWith`, because ReachableState allows arbitrary fitness values.
-- - **Two OneMax-specific computations.** Stage 10h needs two facts about the objective that THE PROBLEM does not list:
--   - flipping one wrong bit raises F by exactly 1;
--   - if no bit is wrong, F reaches F*.
-- - **One `exp` estimate.** Stage 10h needs (1 + 1/(n+1))^(n+1) ≤ e < 3.
-- 
-- ---
-- 
-- ## Shared abbreviations
-- 
-- These are used in every section below.
-- 
-- - **Optimal value:** F* := `(problemClass n).F z (bitstringCompl z.val)`. Optimality gives F y ≤ F* for every y.
-- - **Effective best value of s:**
--   `Mc1 n z s := if s.2.1 = true then max (F s.1) (min F* s.2.2.2.1) else F s.1`
-- - **Next query:** y(u, s) := `algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s)))`
-- 
-- **Key one-step identity (pointwise; no reachability needed).** Let s' = step(u, s, F(query s)). Its stored fitness φ' satisfies
-- 
--   min(F*, φ') = Mc1(s).
-- 
-- This is checked in three cases, using that the fitness fed to the step is F(s.1):
-- 
-- 1. *Uninitialised state:* φ' = F(s.1), so min(F*, φ') = F(s.1) = Mc1(s).
-- 2. *Initialised, f > φ:* φ' = F(s.1), and min(F*, φ) ≤ φ < F(s.1), so Mc1(s) = F(s.1).
-- 3. *Initialised, f ≤ φ:* φ' = φ, and F(s.1) ≤ min(F*, φ), so Mc1(s) = min(F*, φ).
-- 
-- Since s' always has `isInit = true`:
-- 
-- - g(s') = (F* − max(F y, Mc1 s) + [F y < F*]) / (n+1)
-- - g(s) = (F* − Mc1 s + 1) / (n+1) whenever g(s) > 0. Here g > 0 means the query is not optimal, so F(s.1) < F* (contrapositive of `potential1_fun_opt` combined with F ≤ F*).
-- 
-- ---
-- 
-- ## 1. Recall
-- 
-- - **Potential:** g z s = `potential1_fun n z s` = (F* − Mc1 n z s + [F(s.1) < F*]) / (n + 1)
-- - **[LEARNED] component that g reads:** none. g reads the query s.1, the flag s.2.1 and the stored fitness s.2.2.2.1. The learned rates r = s.2.2.2.2 enter only through the sampler, and the argument uses only their clamp range [lo, hi] = [1/(2(n+2)), 1/(n+2)]. The learning therefore contributes nothing to the certified bound; the clamp floor lo is what certifies it.
-- - **Sampler:** per-bit `rand_bits_of_rand2_vec n ps rand`. The rates ps are re-clamped to [lo, hi] at the point of use. The new query is `xorBitstring best mask`.
-- 
-- ## 2. Good set and ε1
-- 
-- - **Good1 n z s** = { u | min(Mc1 n z s + 1, F*) ≤ F (y(u, s)) }
-- - **ε1 n** = 1/(n+1)
-- 
-- **Why every u in Good1 drops g by at least ε1.** This holds for every s with g(s) > 0; reachability is not used. Write v = F(y(u, s)). Since v ≤ F*, there are two cases:
-- 
-- - **v = F*:** then g(s') = 0. Also g(s) ≥ 1/(n+1), because F* − Mc1 ≥ 0 (each branch of Mc1 is at most F*). So the drop is at least ε1.
-- - **v < F*:** then the min must be Mc1 + 1, so v ≥ Mc1 + 1. This gives g(s') ≤ (F* − Mc1 − 1 + 1)/(n+1) = g(s) − 1/(n+1).
-- 
-- **Worst case (F1).** The worst case is a state whose best has exactly one wrong bit. One improving step then moves Mc1 by exactly one fitness unit, which is 1/(n+1) in g.
-- 
-- ## 3. pGood1
-- 
-- - **pGood1 n** = 1/(6(n+2))
-- 
-- **Setup.** Fix a reachable s with g(s) > 0. Let B be the best chosen by the step and p_j ∈ [lo, hi] the clamped rates. Neither depends on u. A draw u is in Good1 s whenever the mask equals a specific target m*:
-- 
-- - **(a) Some bit i has `getBit B i = getBit z.val i`** (a wrong bit, contributing 0 to OneMax).
--   - Take m* = `flipBit (all_zeros_bitstring n) i`.
--   - Then F(B ⊕ m*) = F(B) + 1.
--   - The invariant **I** below gives F(B) = Mc1(s). So F(y) = Mc1 + 1 ≥ min(Mc1 + 1, F*).
--   - P[mask = m*] = p_i ∏_{j≠i}(1 − p_j) ≥ lo·(1 − hi)^(n−1) ≥ lo·(1 − hi)^(n+1).
-- - **(b) No bit is wrong.**
--   - Every OneMax term is 1, so F(B) = n ≥ F* (by `onemax_ub`).
--   - Take m* = all-zeros. Then y = B (`xor_bitstring_all_zeros`), and F(y) ≥ F* ≥ the threshold.
--   - P[mask = m*] = ∏(1 − p_j) ≥ (1 − hi)^n ≥ lo·(1 − hi)^(n+1).
-- 
-- **Closing the bound.** (1 − hi)^(n+1) = ((n+1)/(n+2))^(n+1) = (1 + 1/(n+1))^(−(n+1)). By `Real.add_one_le_exp`, `pow_le_pow_left` and `Real.exp_nat_mul`, (1 + 1/(n+1))^(n+1) ≤ exp 1 < 3 (`Real.exp_one_lt_d9`). Therefore P[Good1 s] ≥ lo/3 = 1/(6(n+2)).
-- 
-- **Invariant I** (ReachableWith only): `s.2.1 = true → s.2.2.2.1 = F z s.2.2.1`.
-- 
-- - *Proof:* induction on `ReachableWith`. In the base case the flag is false, so it is vacuous. In the step case, the stored pair is either (query, F(query)), because the fitness fed is the true one, or the old pair, by the induction hypothesis.
-- - *Use:* in case f ≤ φ it gives Mc1 = min(F*, F x) = F x = F(B). In the other cases F(B) = Mc1 by the key identity.
-- - *Why it must be proved fresh:* it is false for ReachableState.
-- 
-- ## 4. Negative sets
-- 
-- **Can g increase from a non-optimal state?** No. From the key identity,
-- 
--   (n+1)(g(s') − g(s)) = (Mc1 − max(F y, Mc1)) + ([F y < F*] − 1) ≤ 0.
-- 
-- This holds pointwise for every u whenever g(s) > 0. It needs no reachability and no invariant.
-- 
-- - **Worsen1 n z s** = ∅ and **BigWorsen1 n z s** = ∅.
-- - **Fact for Stage 10g:** "a draw that increases g would contradict g(s') ≤ g(s), which follows from min(F*, φ') = Mc1(s) and [F y < F*] ≤ 1 = [F(s.1) < F*]."
-- - **Masses:** μ ∅ = 0 ≤ pGood1/2 and 0 ≤ ε1·pGood1/4.
-- 
-- ## 5. Jump set
-- 
-- - **Jump1 n z s** = { u | F* ≤ F (y(u, s)) }
-- - **pj1 n** = (1/(2(n+2)))^n. Then 0 < pj1 because the base is positive, and pj1 < 1 because the base is below 1 and n ≥ 1.
-- 
-- **Why the potential becomes exactly 0.** F(query s') ≥ F* ≥ F y′ for every y′. So by `potential1_fun_opt`, g(s') ≤ 0, and with `potential1_nonneg`, g(s') = 0. This needs no g > 0 guard and no reachability.
-- 
-- **Why the mass bound holds at every reachable state (F2).** Jump1 s contains { mask = B ⊕ `bitstringCompl z.val` }, since y = B ⊕ (B ⊕ opt) = opt by `xor_bitstring_xxy`. Every factor of the product is either p_j ≥ lo or 1 − p_j ≥ 1 − hi ≥ lo. So the mass is at least lo^n = pj1.
-- 
-- The bound holds uniformly, including at optimal and late-run states, because the rates are clamped at the point of use. This is pointwise, not a reachability invariant.
-- 
-- ## 6. Speedup certificate
-- 
-- - **Product:** ε1·pGood1 = 1/(6(n+1)(n+2)). The runtime bound is 4/(ε1·pGood1) = 24(n+1)(n+2).
-- - **Baseline:** ε0·pGood0 = 2^(−n).
-- - **Choice:** δ = 1 and n0 = 10. The claim is 2·2^(−n) < 1/(6(n+1)(n+2)) for all n > 10, i.e. 12(n+1)(n+2) < 2^n.
-- 
-- **Crossover (computed):**
-- 
-- | n | 12(n+1)(n+2) | 2^n | holds? |
-- |---|---|---|---|
-- | 10 | 1584 | 1024 | no |
-- | 11 | 1872 | 2048 | yes |
-- 
-- **Argument:** this is a polynomial-below-exponential inequality, so it needs induction on n ≥ 11.
-- 
-- - *Base case:* n = 11 (1872 < 2048).
-- - *Step:* 12(n+2)(n+3) = 12(n+1)(n+2)·(n+3)/(n+1) ≤ 2·12(n+1)(n+2) < 2·2^n, since n+3 ≤ 2(n+1).
-- 
-- In Lean, prove it in ℕ and cast. Use `Nat.le_induction` from 11, with the base case closed by `norm_num`.
-- 
-- ## 7. Lean provability check
-- 
-- **Stage 10e** (four measurability goals):
-- 
-- - **Worsen1, BigWorsen1:** idiom (i), `MeasurableSet.const False`.
-- - **Good1, Jump1:** none of (i)–(iii). Use `measurableSet_le f g`.
--   - *Right-hand side:* `((problemClass n).measurable z).comp ((algorithm1_query_meas n).comp ((algorithm1_step_meas n).comp (measurable_snd.prodMk (measurable_fst.prodMk (((problemClass n).measurable z).comp ((algorithm1_query_meas n).comp measurable_fst))))))`.
--   - *Left-hand side:* `Mc1 ∘ fst`, with `.add_const` and `.min measurable_const`. Its measurability reuses the pieces of `potential1_measurable`.
--   - *Recommendation:* define `Mc1` once and prove `Measurable (Mc1 n z)`.
--   - *Watch:* the `Alg1State_ms` vs `Prod` instance should agree by defeq.
-- 
-- **Stage 10f** (Good1_improves): no Stage 2–6 invariant and no reachability. It needs only:
-- 
-- - the key identity (destructure `obtain ⟨q, b, x, φ, r⟩ := s` and `cases b`, `by_cases f > φ`);
-- - F ≤ F* (`onemax_class_optimality`);
-- - g > 0 → F(s.1) < F* (contrapositive of `potential1_fun_opt`).
-- 
-- Stage 10g's `worsens` and `jumps` likewise need no reachability.
-- 
-- **Stage 10h** (Good1_mass):
-- 
-- - *Probability lemma:* `prob_rand_bits_vec_of_unif3_toReal` on the target mask, then `measure_mono` and `ENNReal.toReal_mono`. The finiteness for the latter comes from `IsProbabilityMeasure`. If that is absent, derive μ univ = 1 from `h_rand.2.2` with I = ∅, using randBox ∅ = univ.
-- - *`hps` side condition and [lo, hi] bounds:* both come from the point-of-use clamp on `ps` (three branches, `ENNReal.toReal_ofReal` with lo > 0), not from any reachability invariant.
-- - *Reachability:* needed only for invariant **I**, which is a new induction on `ReachableWith` and not via `reachableState_of_reachableWith`.
-- - *OneMax helper lemmas:* the flip-gain and all-correct facts, proved by `Finset.add_sum_erase` with `getBit_xorBitstring`, `getBit_flipBit_same/ne` and `getBit_all_zeros`, plus unfolding `bool_to_real`, whose definition is not listed in the API.
-- - *Arithmetic:* the e < 3 bound from §3.
-- - *Recommendation:* first prove a decomposition lemma `query (step (u, (q,b,x,φ,r), f)) = xorBitstring B (rand_bits_of_rand2_vec n PS u)`, with u-free B and PS, after destructuring.
-- 
-- **Stage 10i** (Jump1_mass): the same probability lemma and clamp, with each factor ≥ lo, via `Finset.prod_le_prod` and `Finset.prod_const`. Uniformity over all reachable states, optimal ones included, comes from the clamp and needs no invariant. The only problem fact used is `xor_bitstring_xxy`.
-- 
-- **Honesty notes:**
-- 
-- - The bound is O(n²), not the O(n log n) a (1+1)-EA-like process achieves, because F1 forces the one-wrong-bit worst case into p.
-- - Only Stage 10h (pGood1) depends on OneMax structure. The pointwise stages use only F ≤ F* and the opt-iff.
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := 1 / (6 * ((n:ℝ) + 2))

noncomputable def pj1 (n : PNat) : ℝ := (1 / (2 * ((n:ℝ) + 2))) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  unfold ε1
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  unfold pGood1
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h0 : (0:ℝ) ≤ 1 / (2 * ((n:ℝ) + 2)) := by positivity
  have h1 : (1:ℝ) / (2 * ((n:ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hne : (n:ℕ) ≠ 0 := by have := n.pos; omega
  unfold pj1
  first
    | exact pow_lt_one₀ h0 h1 hne
    | exact pow_lt_one h0 h1 hne

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * pGood0 n) < ε1 n * pGood1 n := by
  -- polynomial beats exponential: 12 (m+1)(m+2) < 2^m for m ≥ 11
  have key : ∀ m : ℕ, 11 ≤ m → (12:ℝ) * ((m:ℝ) + 1) * ((m:ℝ) + 2) < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (11:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      have hstep : (12:ℝ) * ((k:ℝ) + 2) * ((k:ℝ) + 3)
          ≤ 2 * ((12:ℝ) * ((k:ℝ) + 1) * ((k:ℝ) + 2)) := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  refine ⟨1, by norm_num, ⟨10, by norm_num⟩, ?_⟩
  intro n hn
  have h10 : (10:ℕ) < (n:ℕ) := by
    first
      | exact_mod_cast hn
      | exact (PNat.coe_lt_coe _ _).mpr hn
      | exact hn
  have hn' : 11 ≤ (n:ℕ) := by omega
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h0 : ε0 n * pGood0 n = (1/2:ℝ) ^ (n:ℕ) := by
    first
      | (simp [ε0, pGood0, p0]; done)
      | (simp [ε0, pGood0, p0, one_div, inv_pow]; done)
      | (norm_num [ε0, pGood0, p0]; done)
      | (norm_num [ε0, pGood0, p0, one_div, inv_pow]; done)
      | (simp [ε0, pGood0, p0, punif_n]; done)
      | (simp [ε0, pGood0, p0, punif_n, ENNReal.toReal_inv, ENNReal.toReal_pow,
          one_div, inv_pow]; done)
      | (norm_num [ε0, pGood0, p0, punif_n, ENNReal.toReal_inv, ENNReal.toReal_pow,
          ENNReal.toReal_div, one_div, inv_pow]; done)
      | (unfold ε0 pGood0 p0; simp; done)
      | (unfold ε0 pGood0 p0; norm_num; done)
      | (unfold ε0 pGood0 p0; ring; done)
      | (unfold ε0 pGood0 p0; simp [one_div, inv_pow]; done)
      | (unfold ε0 pGood0 p0; field_simp; done)
      | (unfold ε0 pGood0 p0; simp [one_div, inv_pow]; rfl)
      | (simp [ε0, pGood0]; done)
      | (unfold ε0 pGood0; simp; rfl)
      | (unfold ε0 pGood0; simp [one_div, inv_pow]; done)
  have hk := key (n:ℕ) hn'
  have hp : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  rw [h0]
  unfold ε1 pGood1
  have h1 : (1/2:ℝ) ^ (n:ℕ) = 1 / 2 ^ (n:ℕ) := by rw [one_div_pow]
  have h2 : (1:ℝ) / ((n:ℝ) + 1) * (1 / (6 * ((n:ℝ) + 2)))
      = 1 / (((n:ℝ) + 1) * (6 * ((n:ℝ) + 2))) := by
    rw [one_div_mul_one_div]
  have h3 : (1 + 1 : ℝ) * (1 / 2 ^ (n:ℕ)) = 2 / 2 ^ (n:ℕ) := by ring
  rw [h1, h2, h3]
  have hpos : (0:ℝ) < ((n:ℝ) + 1) * (6 * ((n:ℝ) + 2)) := by positivity
  first
    | (rw [div_lt_div_iff₀ hp hpos]; nlinarith)
    | (rw [div_lt_div_iff hp hpos]; nlinarith)

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  let best : Bitstring n :=
    if s.2.1 = true then
      (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1)
    else s.1
  let lo : ℝ := 1 / (2 * ((n:ℝ) + 2))
  let hi : ℝ := 1 / ((n:ℝ) + 2)
  let rNew : Fin n → ℝ := fun i =>
    let rRaw : ℝ :=
      if s.2.1 = true then
        (if (problemClass n).F z s.1 > s.2.2.2.1 then
           (if getBit s.1 i = getBit s.2.2.1 i then s.2.2.2.2 i else lo)
         else
           (if getBit s.1 i = getBit s.2.2.1 i then s.2.2.2.2 i + (hi - lo) / ((n:ℝ) + 2)
            else (3/4) * s.2.2.2.2 i))
      else hi
    if rRaw > hi then hi else if rRaw < lo then lo else rRaw
  let ps : Fin n → ENNReal := fun i =>
    if rNew i > hi then ENNReal.ofReal hi
    else if rNew i < lo then ENNReal.ofReal lo
    else ENNReal.ofReal (rNew i)
  { u | (∃ i : Fin n, getBit best i = getBit (z.val : Bitstring n) i ∧
            rand_bits_of_rand2_vec n ps u = flipBit (all_zeros_bitstring n) i)
        ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z best) ∧
            rand_bits_of_rand2_vec n ps u = all_zeros_bitstring n) }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  let best : Bitstring n :=
    if s.2.1 = true then
      (if (problemClass n).F z s.1 > s.2.2.2.1 then s.1 else s.2.2.1)
    else s.1
  let lo : ℝ := 1 / (2 * ((n:ℝ) + 2))
  let hi : ℝ := 1 / ((n:ℝ) + 2)
  let rNew : Fin n → ℝ := fun i =>
    let rRaw : ℝ :=
      if s.2.1 = true then
        (if (problemClass n).F z s.1 > s.2.2.2.1 then
           (if getBit s.1 i = getBit s.2.2.1 i then s.2.2.2.2 i else lo)
         else
           (if getBit s.1 i = getBit s.2.2.1 i then s.2.2.2.2 i + (hi - lo) / ((n:ℝ) + 2)
            else (3/4) * s.2.2.2.2 i))
      else hi
    if rRaw > hi then hi else if rRaw < lo then lo else rRaw
  let ps : Fin n → ENNReal := fun i =>
    if rNew i > hi then ENNReal.ofReal hi
    else if rNew i < lo then ENNReal.ofReal lo
    else ENNReal.ofReal (rNew i)
  { u | rand_bits_of_rand2_vec n ps u = xorBitstring best (bitstringCompl z.val) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z q.1.1) := by
    first
      | exact ((problemClass n).measurable z).comp (measurable_fst.comp measurable_fst)
      | (refine ((problemClass n).measurable z).comp ?_; measurable_proj)
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)) := by
    first
      | exact (algorithm1_step_meas n).comp (measurable_snd.prodMk (measurable_fst.prodMk hFq))
      | exact (algorithm1_step_meas n).comp (measurable_snd.prod_mk (measurable_fst.prod_mk hFq))
      | (refine (algorithm1_step_meas n).comp ?_
         first
           | exact measurable_snd.prodMk (measurable_fst.prodMk hFq)
           | exact measurable_snd.prod_mk (measurable_fst.prod_mk hFq)
           | exact Measurable.prod measurable_snd (Measurable.prod measurable_fst hFq))
  have hpair : Measurable (fun s : Alg1State n => (s.2.2.1, s.1)) := by
    first
      | exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst
      | exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prod_mk measurable_fst
      | measurable_tuple
      | (apply Measurable.prod <;> measurable_proj)
  have hS : MeasurableSet {p : Bitstring n × Bitstring n |
      (∃ i : Fin n, getBit p.1 i = getBit (z.val : Bitstring n) i ∧
          xorBitstring p.1 p.2 = flipBit (all_zeros_bitstring n) i)
      ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z p.1) ∧
          xorBitstring p.1 p.2 = all_zeros_bitstring n)} := by
    first
      | exact (Set.to_countable _).measurableSet
      | exact Set.Countable.measurableSet (Set.to_countable _)
      | exact (Set.toFinite _).measurableSet
      | exact MeasurableSet.of_discrete
      | (haveI : Countable (Bitstring n) := by unfold Bitstring; infer_instance
         exact (Set.to_countable _).measurableSet)
      | measurability
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1}
      = (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          ((algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).2.2.1,
           (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1)) ⁻¹'
        {p : Bitstring n × Bitstring n |
          (∃ i : Fin n, getBit p.1 i = getBit (z.val : Bitstring n) i ∧
              xorBitstring p.1 p.2 = flipBit (all_zeros_bitstring n) i)
          ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z p.1) ∧
              xorBitstring p.1 p.2 = all_zeros_bitstring n)} := by
    ext ⟨⟨x', b, x, fx, r⟩, u⟩
    unfold Good1
    generalize (problemClass n).F z = g
    cases b with
    | false =>
      unfold algorithm1_step
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
        if_true, if_false, ↓reduceIte, xor_bitstring_xxy]
      all_goals first
        | exact Iff.rfl
        | rfl
        | (constructor <;> intro hh <;> exact hh)
    | true =>
      by_cases h : g x' > fx
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
  first
    | (rw [hset]; exact (hpair.comp hΦ) hS)
    | exact hset ▸ (hpair.comp hΦ) hS

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen1]
    | (unfold Worsen1; simp)

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen1]
    | (unfold BigWorsen1; simp)

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z q.1.1) := by
    first
      | exact ((problemClass n).measurable z).comp (measurable_fst.comp measurable_fst)
      | (refine ((problemClass n).measurable z).comp ?_; measurable_proj)
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)) := by
    first
      | exact (algorithm1_step_meas n).comp (measurable_snd.prodMk (measurable_fst.prodMk hFq))
      | exact (algorithm1_step_meas n).comp (measurable_snd.prod_mk (measurable_fst.prod_mk hFq))
      | (refine (algorithm1_step_meas n).comp ?_
         first
           | exact measurable_snd.prodMk (measurable_fst.prodMk hFq)
           | exact measurable_snd.prod_mk (measurable_fst.prod_mk hFq)
           | exact Measurable.prod measurable_snd (Measurable.prod measurable_fst hFq))
  have hpair : Measurable (fun s : Alg1State n => (s.2.2.1, s.1)) := by
    first
      | exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk measurable_fst
      | exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).prod_mk measurable_fst
      | measurable_tuple
      | (apply Measurable.prod <;> measurable_proj)
  have hS : MeasurableSet {p : Bitstring n × Bitstring n |
      xorBitstring p.1 p.2 = xorBitstring p.1 (bitstringCompl z.val)} := by
    first
      | exact (Set.to_countable _).measurableSet
      | exact Set.Countable.measurableSet (Set.to_countable _)
      | exact (Set.toFinite _).measurableSet
      | exact MeasurableSet.of_discrete
      | (haveI : Countable (Bitstring n) := by unfold Bitstring; infer_instance
         exact (Set.to_countable _).measurableSet)
      | measurability
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1}
      = (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          ((algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).2.2.1,
           (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1)) ⁻¹'
        {p : Bitstring n × Bitstring n |
          xorBitstring p.1 p.2 = xorBitstring p.1 (bitstringCompl z.val)} := by
    ext ⟨⟨x', b, x, fx, r⟩, u⟩
    unfold Jump1
    generalize (problemClass n).F z = g
    cases b with
    | false =>
      unfold algorithm1_step
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
        if_true, if_false, ↓reduceIte, xor_bitstring_xxy]
      all_goals first
        | exact Iff.rfl
        | rfl
        | (constructor <;> intro hh <;> exact hh)
    | true =>
      by_cases h : g x' > fx
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
  first
    | (rw [hset]; exact (hpair.comp hΦ) hS)
    | exact hset ▸ (hpair.comp hΦ) hS

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  have hden : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
    (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
  -- flipping a wrong bit raises the fitness by exactly one
  have hflip : ∀ (b : Bitstring n) (i : Fin n), getBit b i = getBit (z.val : Bitstring n) i →
      (problemClass n).F z (xorBitstring b (flipBit (all_zeros_bitstring n) i))
        = (problemClass n).F z b + 1 := by
    intro b i hb
    show ∑ j : Fin n, bool_to_real (getBit (xorBitstring (xorBitstring b
            (flipBit (all_zeros_bitstring n) i)) (z.val : Bitstring n)) j)
        = ∑ j : Fin n, bool_to_real (getBit (xorBitstring b (z.val : Bitstring n)) j) + 1
    have hterm : ∀ j : Fin n, bool_to_real (getBit (xorBitstring (xorBitstring b
            (flipBit (all_zeros_bitstring n) i)) (z.val : Bitstring n)) j)
        = bool_to_real (getBit (xorBitstring b (z.val : Bitstring n)) j)
          + (if j = i then 1 else 0) := by
      intro j
      by_cases hji : j = i
      · rw [hji]
        rw [if_pos rfl]
        cases hz : getBit (z.val : Bitstring n) i <;>
          simp [getBit_xorBitstring, getBit_flipBit_same, getBit_all_zeros, hb, hz, bool_to_real]
      · rw [if_neg hji]
        have hne : i ≠ j := fun h => hji h.symm
        simp [getBit_xorBitstring, getBit_flipBit_ne, hne, hji, getBit_all_zeros]
    simp only [hterm, Finset.sum_add_distrib]
    first
      | simp
      | (rw [Finset.sum_ite_eq']; simp)
  -- xor with zeros does not change the fitness
  have hzero : ∀ b : Bitstring n,
      (problemClass n).F z (xorBitstring b (all_zeros_bitstring n)) = (problemClass n).F z b := by
    intro b
    show ∑ j : Fin n, bool_to_real (getBit (xorBitstring (xorBitstring b
            (all_zeros_bitstring n)) (z.val : Bitstring n)) j)
        = ∑ j : Fin n, bool_to_real (getBit (xorBitstring b (z.val : Bitstring n)) j)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [getBit_xorBitstring, getBit_all_zeros]
  -- pointwise facts about one step fed with the true fitness
  have hfacts : ∀ (g : Bitstring n → ℝ) (Fs : ℝ), (∀ y, g y ≤ Fs) →
      ∀ (s : Alg1State n), (s.2.1 = true → s.2.2.2.1 = g s.2.2.1) →
      ∀ (u : ℕ → Set.Icc (0:ℝ) 1),
        (algorithm1_step n (u, s, g s.1)).2.1 = true ∧
        (algorithm1_step n (u, s, g s.1)).2.2.2.1 = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
        (if s.2.1 = true then max (g s.1) (min Fs s.2.2.2.1) else g s.1)
          = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
        g s.1 ≤ g (algorithm1_step n (u, s, g s.1)).2.2.1 := by
    intro g Fs hgub s hs u
    obtain ⟨x', b, x, fx, r⟩ := s
    cases b with
    | false =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (unfold algorithm1_step
         try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
           le_refl])
        <;> first
          | rfl
          | trivial
          | exact le_refl _
    | true =>
      have hfx : fx = g x := hs rfl
      subst hfx
      by_cases h : g x' > g x
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (unfold algorithm1_step
           try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
             le_refl, h])
          <;> first
            | exact max_eq_left (le_trans (min_le_right _ _) (le_of_lt h))
            | rfl
            | trivial
            | exact le_refl _
            | linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (unfold algorithm1_step
           try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
             le_refl, h])
          <;> first
            | exact not_lt.mp h
            | (rw [min_eq_right (hgub x)]; exact max_eq_right (not_lt.mp h))
            | rfl
            | trivial
            | exact le_refl _
            | linarith
  -- invariant: stored fitness is the true fitness of the stored best
  have hinv : ∀ s : (algorithm1 n).State,
      ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      exfalso
      first
        | exact Bool.noConfusion h
        | cases h
        | (have h2 : (algorithm1_init n rand).2.1 = true := h
           simp [algorithm1_init] at h2)
        | simp [algorithm1, algorithm1_init] at h
    | next rand _ ih =>
      intro _
      exact (hfacts ((problemClass n).F z) ((problemClass n).F z (bitstringCompl z.val))
        hopt _ ih rand).2.1
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1}
      = (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          ((algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).2.2.1,
           (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1)) ⁻¹'
        {p : Bitstring n × Bitstring n |
          (∃ i : Fin n, getBit p.1 i = getBit (z.val : Bitstring n) i ∧
              xorBitstring p.1 p.2 = flipBit (all_zeros_bitstring n) i)
          ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z p.1) ∧
              xorBitstring p.1 p.2 = all_zeros_bitstring n)} := by
    ext ⟨⟨x', b, x, fx, r⟩, u⟩
    unfold Good1
    generalize (problemClass n).F z = g
    cases b with
    | false =>
      unfold algorithm1_step
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
        if_true, if_false, ↓reduceIte, xor_bitstring_xxy]
      all_goals first
        | exact Iff.rfl
        | rfl
        | (constructor <;> intro hh <;> exact hh)
    | true =>
      by_cases h : g x' > fx
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
  have posnum : ∀ c : ℝ, 0 < c / ((n:ℝ) + 1) → 0 < c := by
    intro c hc
    by_contra hneg
    push_neg at hneg
    have heq : c / ((n:ℝ) + 1) = c * (1 / ((n:ℝ) + 1)) := by ring
    have hp : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
    rw [heq] at hc
    nlinarith
  have hdiv : ∀ c d : ℝ, c ≤ d - 1 →
      c / ((n:ℝ) + 1) ≤ d / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1) := by
    intro c d h
    have hinvpos : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
    have e : d / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1) - c / ((n:ℝ) + 1)
        = (d - 1 - c) * (1 / ((n:ℝ) + 1)) := by ring
    have hm : (0:ℝ) ≤ (d - 1 - c) * (1 / ((n:ℝ) + 1)) := mul_nonneg (by linarith) hinvpos
    linarith
  intro s hreach hpos u hu
  have hs := hinv s hreach
  obtain ⟨hK1, -, hK3, hK3b⟩ := hfacts ((problemClass n).F z)
    ((problemClass n).F z (bitstringCompl z.val)) hopt s hs u
  have hmem : (s, u) ∈ {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
      q.2 ∈ Good1 n z q.1} := hu
  rw [hset] at hmem
  have hfinal : ∀ t : Alg1State n,
      ((∃ i : Fin n, getBit t.2.2.1 i = getBit (z.val : Bitstring n) i ∧
          xorBitstring t.2.2.1 t.1 = flipBit (all_zeros_bitstring n) i)
        ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z t.2.2.1) ∧
          xorBitstring t.2.2.1 t.1 = all_zeros_bitstring n)) →
      (problemClass n).F z s.1 ≤ (problemClass n).F z t.2.2.1 →
      0 < (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
          + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
             then 1 else 0) →
      (problemClass n).F z (bitstringCompl z.val)
          - max ((problemClass n).F z t.1)
              (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1)
          + (if (problemClass n).F z t.1 < (problemClass n).F z (bitstringCompl z.val)
             then 1 else 0)
        ≤ (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
          + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
             then 1 else 0) - 1 := by
    intro t hK4 hle hB
    have hmx := le_max_left ((problemClass n).F z t.1)
      (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1)
    have hbub := hopt t.2.2.1
    have haub := hopt t.1
    rcases hK4 with ⟨i, hi, he⟩ | ⟨hall, he0⟩
    · have hq : xorBitstring t.2.2.1 (flipBit (all_zeros_bitstring n) i) = t.1 := by
        rw [← he, xor_bitstring_xxy]
      have ha := hflip t.2.2.1 i hi
      rw [hq] at ha
      split_ifs at hB ⊢ <;>
        first
          | linarith
          | (simp only [not_lt] at *; linarith)
    · have hq : xorBitstring t.2.2.1 (all_zeros_bitstring n) = t.1 := by
        rw [← he0, xor_bitstring_xxy]
      have ha := hzero t.2.2.1
      rw [hq] at ha
      have hbs := hall (bitstringCompl z.val)
      split_ifs at hB ⊢ <;>
        first
          | linarith
          | (simp only [not_lt] at *; linarith)
  change potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
    ≤ potential1_fun n z s - ε1 n
  change 0 < potential1_fun n z s at hpos
  unfold potential1_fun at hpos ⊢
  rw [if_pos hK1, hK3]
  rw [hK3] at hpos
  have hB := posnum _ hpos
  unfold ε1
  apply hdiv
  exact hfinal (algorithm1_step n (u, s, (problemClass n).F z s.1)) hmem hK3b hB

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hni : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z
              ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
            ≤ (potential1 n).g z s := by
    have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
      (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
    have hfacts : ∀ (g : Bitstring n → ℝ) (Fs : ℝ), (∀ y, g y ≤ Fs) →
        ∀ (s : Alg1State n), (s.2.1 = true → s.2.2.2.1 = g s.2.2.1) →
        ∀ (u : ℕ → Set.Icc (0:ℝ) 1),
          (algorithm1_step n (u, s, g s.1)).2.1 = true ∧
          (algorithm1_step n (u, s, g s.1)).2.2.2.1 = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
          (if s.2.1 = true then max (g s.1) (min Fs s.2.2.2.1) else g s.1)
            = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
          g s.1 ≤ g (algorithm1_step n (u, s, g s.1)).2.2.1 := by
      intro g Fs hgub s hs u
      obtain ⟨x', b, x, fx, r⟩ := s
      cases b with
      | false =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (unfold algorithm1_step
           try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
             le_refl])
          <;> first
            | rfl
            | trivial
            | exact le_refl _
      | true =>
        have hfx : fx = g x := hs rfl
        subst hfx
        by_cases h : g x' > g x
        · refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (unfold algorithm1_step
             try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
               le_refl, h])
            <;> first
              | exact max_eq_left (le_trans (min_le_right _ _) (le_of_lt h))
              | rfl
              | trivial
              | exact le_refl _
              | linarith
        · refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (unfold algorithm1_step
             try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
               le_refl, h])
            <;> first
              | exact not_lt.mp h
              | (rw [min_eq_right (hgub x)]; exact max_eq_right (not_lt.mp h))
              | rfl
              | trivial
              | exact le_refl _
              | linarith
    have hinv : ∀ s : (algorithm1 n).State,
        ReachableWith ((problemClass n).F z) (algorithm1 n) s →
        s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
      intro s hr
      induction hr with
      | base rand =>
        intro h
        exfalso
        first
          | exact Bool.noConfusion h
          | cases h
          | (have h2 : (algorithm1_init n rand).2.1 = true := h
             simp [algorithm1_init] at h2)
          | simp [algorithm1, algorithm1_init] at h
      | next rand _ ih =>
        intro _
        exact (hfacts ((problemClass n).F z) ((problemClass n).F z (bitstringCompl z.val))
          hopt _ ih rand).2.1
    have posnum : ∀ c : ℝ, 0 < c / ((n:ℝ) + 1) → 0 < c := by
      intro c hc
      by_contra hneg
      push_neg at hneg
      have heq : c / ((n:ℝ) + 1) = c * (1 / ((n:ℝ) + 1)) := by ring
      have hp : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      rw [heq] at hc
      nlinarith
    have hdiv2 : ∀ c d : ℝ, c ≤ d → c / ((n:ℝ) + 1) ≤ d / ((n:ℝ) + 1) := by
      intro c d h
      have hinvpos : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      have e : d / ((n:ℝ) + 1) - c / ((n:ℝ) + 1) = (d - c) * (1 / ((n:ℝ) + 1)) := by ring
      have hm : (0:ℝ) ≤ (d - c) * (1 / ((n:ℝ) + 1)) := mul_nonneg (by linarith) hinvpos
      linarith
    intro s hreach hpos u
    have hs := hinv s hreach
    obtain ⟨hK1, hK2, hK3, hK3b⟩ := hfacts ((problemClass n).F z)
      ((problemClass n).F z (bitstringCompl z.val)) hopt s hs u
    have key : ∀ t : Alg1State n,
        t.2.2.2.1 = (problemClass n).F z t.2.2.1 →
        (problemClass n).F z s.1 ≤ (problemClass n).F z t.2.2.1 →
        0 < (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
            + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0) →
        (problemClass n).F z (bitstringCompl z.val)
            - max ((problemClass n).F z t.1)
                (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1)
            + (if (problemClass n).F z t.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0)
          ≤ (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
            + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0) := by
      intro t ht hle hB
      have hbub := hopt t.2.2.1
      have hmx : (problemClass n).F z t.2.2.1 ≤ max ((problemClass n).F z t.1)
          (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1) := by
        rw [ht, min_eq_right hbub]
        exact le_max_right _ _
      split_ifs at hB ⊢ <;>
        first
          | linarith
          | (simp only [not_lt] at *; linarith)
    change potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      ≤ potential1_fun n z s
    change 0 < potential1_fun n z s at hpos
    unfold potential1_fun at hpos ⊢
    rw [if_pos hK1, hK3]
    rw [hK3] at hpos
    have hB := posnum _ hpos
    apply hdiv2
    exact key (algorithm1_step n (u, s, (problemClass n).F z s.1)) hK2 hK3b hB
  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr (hni s hreach hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hni : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z
              ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
            ≤ (potential1 n).g z s := by
    have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (bitstringCompl z.val) :=
      (onemax_class_optimality n z (bitstringCompl z.val)).mpr rfl
    have hfacts : ∀ (g : Bitstring n → ℝ) (Fs : ℝ), (∀ y, g y ≤ Fs) →
        ∀ (s : Alg1State n), (s.2.1 = true → s.2.2.2.1 = g s.2.2.1) →
        ∀ (u : ℕ → Set.Icc (0:ℝ) 1),
          (algorithm1_step n (u, s, g s.1)).2.1 = true ∧
          (algorithm1_step n (u, s, g s.1)).2.2.2.1 = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
          (if s.2.1 = true then max (g s.1) (min Fs s.2.2.2.1) else g s.1)
            = g (algorithm1_step n (u, s, g s.1)).2.2.1 ∧
          g s.1 ≤ g (algorithm1_step n (u, s, g s.1)).2.2.1 := by
      intro g Fs hgub s hs u
      obtain ⟨x', b, x, fx, r⟩ := s
      cases b with
      | false =>
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (unfold algorithm1_step
           try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
             le_refl])
          <;> first
            | rfl
            | trivial
            | exact le_refl _
      | true =>
        have hfx : fx = g x := hs rfl
        subst hfx
        by_cases h : g x' > g x
        · refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (unfold algorithm1_step
             try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
               le_refl, h])
            <;> first
              | exact max_eq_left (le_trans (min_le_right _ _) (le_of_lt h))
              | rfl
              | trivial
              | exact le_refl _
              | linarith
        · refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (unfold algorithm1_step
             try simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false, ↓reduceIte,
               le_refl, h])
            <;> first
              | exact not_lt.mp h
              | (rw [min_eq_right (hgub x)]; exact max_eq_right (not_lt.mp h))
              | rfl
              | trivial
              | exact le_refl _
              | linarith
    have hinv : ∀ s : (algorithm1 n).State,
        ReachableWith ((problemClass n).F z) (algorithm1 n) s →
        s.2.1 = true → s.2.2.2.1 = (problemClass n).F z s.2.2.1 := by
      intro s hr
      induction hr with
      | base rand =>
        intro h
        exfalso
        first
          | exact Bool.noConfusion h
          | cases h
          | (have h2 : (algorithm1_init n rand).2.1 = true := h
             simp [algorithm1_init] at h2)
          | simp [algorithm1, algorithm1_init] at h
      | next rand _ ih =>
        intro _
        exact (hfacts ((problemClass n).F z) ((problemClass n).F z (bitstringCompl z.val))
          hopt _ ih rand).2.1
    have posnum : ∀ c : ℝ, 0 < c / ((n:ℝ) + 1) → 0 < c := by
      intro c hc
      by_contra hneg
      push_neg at hneg
      have heq : c / ((n:ℝ) + 1) = c * (1 / ((n:ℝ) + 1)) := by ring
      have hp : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      rw [heq] at hc
      nlinarith
    have hdiv2 : ∀ c d : ℝ, c ≤ d → c / ((n:ℝ) + 1) ≤ d / ((n:ℝ) + 1) := by
      intro c d h
      have hinvpos : (0:ℝ) ≤ 1 / ((n:ℝ) + 1) := by positivity
      have e : d / ((n:ℝ) + 1) - c / ((n:ℝ) + 1) = (d - c) * (1 / ((n:ℝ) + 1)) := by ring
      have hm : (0:ℝ) ≤ (d - c) * (1 / ((n:ℝ) + 1)) := mul_nonneg (by linarith) hinvpos
      linarith
    intro s hreach hpos u
    have hs := hinv s hreach
    obtain ⟨hK1, hK2, hK3, hK3b⟩ := hfacts ((problemClass n).F z)
      ((problemClass n).F z (bitstringCompl z.val)) hopt s hs u
    have key : ∀ t : Alg1State n,
        t.2.2.2.1 = (problemClass n).F z t.2.2.1 →
        (problemClass n).F z s.1 ≤ (problemClass n).F z t.2.2.1 →
        0 < (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
            + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0) →
        (problemClass n).F z (bitstringCompl z.val)
            - max ((problemClass n).F z t.1)
                (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1)
            + (if (problemClass n).F z t.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0)
          ≤ (problemClass n).F z (bitstringCompl z.val) - (problemClass n).F z t.2.2.1
            + (if (problemClass n).F z s.1 < (problemClass n).F z (bitstringCompl z.val)
               then 1 else 0) := by
      intro t ht hle hB
      have hbub := hopt t.2.2.1
      have hmx : (problemClass n).F z t.2.2.1 ≤ max ((problemClass n).F z t.1)
          (min ((problemClass n).F z (bitstringCompl z.val)) t.2.2.2.1) := by
        rw [ht, min_eq_right hbub]
        exact le_max_right _ _
      split_ifs at hB ⊢ <;>
        first
          | linarith
          | (simp only [not_lt] at *; linarith)
    change potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1))
      ≤ potential1_fun n z s
    change 0 < potential1_fun n z s at hpos
    unfold potential1_fun at hpos ⊢
    rw [if_pos hK1, hK3]
    rw [hK3] at hpos
    have hB := posnum _ hpos
    apply hdiv2
    exact key (algorithm1_step n (u, s, (problemClass n).F z s.1)) hK2 hK3b hB
  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr (hni s hreach hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have hset : {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1}
      = (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          ((algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).2.2.1,
           (algorithm1_step n (q.2, q.1, (problemClass n).F z q.1.1)).1)) ⁻¹'
        {p : Bitstring n × Bitstring n |
          xorBitstring p.1 p.2 = xorBitstring p.1 (bitstringCompl z.val)} := by
    ext ⟨⟨x', b, x, fx, r⟩, u⟩
    unfold Jump1
    generalize (problemClass n).F z = g
    cases b with
    | false =>
      unfold algorithm1_step
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
        if_true, if_false, ↓reduceIte, xor_bitstring_xxy]
      all_goals first
        | exact Iff.rfl
        | rfl
        | (constructor <;> intro hh <;> exact hh)
    | true =>
      by_cases h : g x' > fx
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
      · unfold algorithm1_step
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Bool.false_eq_true, eq_self_iff_true,
          if_true, if_false, ↓reduceIte, xor_bitstring_xxy, h]
        all_goals first
          | exact Iff.rfl
          | rfl
          | (constructor <;> intro hh <;> exact hh)
  have xorcancel : ∀ b q c : Bitstring n, xorBitstring b q = xorBitstring b c → q = c := by
    intro b q c h
    have h1 := congrArg (fun w => xorBitstring b w) h
    first
      | (simp only [xor_bitstring_xxy] at h1; exact h1)
      | (rwa [xor_bitstring_xxy, xor_bitstring_xxy] at h1)
      | simpa [xor_bitstring_xxy] using h1
  intro s _hreach u hu
  have hmem : (s, u) ∈ {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) |
      q.2 ∈ Jump1 n z q.1} := hu
  rw [hset] at hmem
  have hmem' : xorBitstring (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1
      (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
      = xorBitstring (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1
          (bitstringCompl z.val) := hmem
  have hq : (algorithm1_step n (u, s, (problemClass n).F z s.1)).1 = bitstringCompl z.val :=
    xorcancel _ _ _ hmem'
  change potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z s.1)) = 0
  unfold potential1_fun
  rw [hq]
  first
    | rw [if_neg (lt_irrefl _)]
    | simp only [lt_self_iff_false, if_false, ↓reduceIte]
  split_ifs
  · rw [max_eq_left (min_le_left _ _)]
    first
      | simp only [sub_self, add_zero, zero_div]
      | simp
  · first
      | simp only [sub_self, add_zero, zero_div]
      | simp

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s _hreach _hpos
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hlo_pos : (0:ℝ) < 1 / (2 * ((n:ℝ) + 2)) := by positivity
  have hhi_pos : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity
  have hlo_le_hi : 1 / (2 * ((n:ℝ) + 2)) ≤ 1 / ((n:ℝ) + 2) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hhi_lt : 1 / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hclamp : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v).toReal
        ∈ Set.Icc (1 / (2 * ((n:ℝ) + 2))) (1 / ((n:ℝ) + 2)) := by
    intro v
    split_ifs with h1 h2
    · rw [ENNReal.toReal_ofReal (le_of_lt hhi_pos)]
      exact Set.mem_Icc.mpr ⟨hlo_le_hi, le_refl _⟩
    · rw [ENNReal.toReal_ofReal (le_of_lt hlo_pos)]
      exact Set.mem_Icc.mpr ⟨le_refl _, hlo_le_hi⟩
    · have a1 : v ≤ 1 / ((n:ℝ) + 2) := not_lt.mp h1
      have a2 : 1 / (2 * ((n:ℝ) + 2)) ≤ v := not_lt.mp h2
      rw [ENNReal.toReal_ofReal (le_trans (le_of_lt hlo_pos) a2)]
      exact Set.mem_Icc.mpr ⟨a2, a1⟩
  have hthird : (1/3:ℝ) ≤ (1 - 1 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
    have ha : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hne1 : (n:ℝ) + 1 ≠ 0 := ne_of_gt ha
    have hne2 : (n:ℝ) + 2 ≠ 0 := ne_of_gt (by linarith)
    have h1 : 1 + 1 / ((n:ℝ) + 1) ≤ Real.exp (1 / ((n:ℝ) + 1)) := by
      have := Real.add_one_le_exp (1 / ((n:ℝ) + 1)); linarith
    have h2 : (1 + 1 / ((n:ℝ) + 1)) ^ (n:ℕ) ≤ Real.exp (1 / ((n:ℝ) + 1)) ^ (n:ℕ) := by
      first
        | gcongr
        | exact pow_le_pow_left (by positivity) h1 _
        | exact pow_le_pow_left₀ (by positivity) h1 _
    have h3 : Real.exp (1 / ((n:ℝ) + 1)) ^ (n:ℕ)
        = Real.exp ((n:ℝ) * (1 / ((n:ℝ) + 1))) := by
      rw [← Real.exp_nat_mul]
    have h4 : Real.exp ((n:ℝ) * (1 / ((n:ℝ) + 1))) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      rw [mul_one_div, div_le_one ha]; linarith
    have h5 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hQ : (1 + 1 / ((n:ℝ) + 1)) ^ (n:ℕ) < 3 := by
      rw [h3] at h2; linarith
    have hprod : (1 - 1 / ((n:ℝ) + 2)) * (1 + 1 / ((n:ℝ) + 1)) = 1 := by
      first
        | (field_simp; ring)
        | field_simp
    have hpow : (1 - 1 / ((n:ℝ) + 2)) ^ (n:ℕ) * (1 + 1 / ((n:ℝ) + 1)) ^ (n:ℕ) = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hP : (0:ℝ) ≤ (1 - 1 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
      apply pow_nonneg; linarith
    nlinarith [mul_nonneg hP (le_of_lt (sub_pos.mpr hQ))]
  have huniv : ∀ (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool),
      {ω | rand (t+1) ω ∈ randBox ∅ p b} = Set.univ := by
    intro p b
    ext ω
    first
      | simp [randBox]
      | simp [randBox, Set.mem_iInter]
  have hfin : ∀ A : Set (ℕ → Set.Icc (0:ℝ) 1), μ {ω | rand (t+1) ω ∈ A} ≠ ⊤ := by
    intro A
    have hbox := h_rand.2.2 (t+1) ∅
      (fun _ => (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0:ℝ) 1)) (fun _ => true)
    rw [huniv, Finset.prod_empty, ENNReal.ofReal_one] at hbox
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono (Set.subset_univ _))
    rw [hbox]
    exact ENNReal.one_ne_top
  have core : ∀ (best : Bitstring n) (ps : Fin n → ENNReal) (A : Set (ℕ → Set.Icc (0:ℝ) 1)),
      (∀ i, (ps i).toReal ∈ Set.Icc (1 / (2 * ((n:ℝ) + 2))) (1 / ((n:ℝ) + 2))) →
      (∀ u, ((∃ i : Fin n, getBit best i = getBit (z.val : Bitstring n) i ∧
            rand_bits_of_rand2_vec n ps u = flipBit (all_zeros_bitstring n) i)
          ∨ ((∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z best) ∧
            rand_bits_of_rand2_vec n ps u = all_zeros_bitstring n)) → u ∈ A) →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ A}).toReal := by
    intro best ps A hps hA
    have hps01 : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1 := fun i =>
      Set.mem_Icc.mpr ⟨ENNReal.toReal_nonneg, le_trans (hps i).2 (le_of_lt hhi_lt)⟩
    have hmono : ∀ x : Bitstring n, (∀ u, rand_bits_of_rand2_vec n ps u = x → u ∈ A) →
        (μ {ω | rand_bits_of_rand2_vec n ps (rand (t+1) ω) = x}).toReal
          ≤ (μ {ω | rand (t+1) ω ∈ A}).toReal := by
      intro x hx
      exact ENNReal.toReal_mono (hfin A)
        (MeasureTheory.measure_mono (fun ω hω => hx (rand (t+1) ω) hω))
    have hnn : (0:ℝ) ≤ 1 - 1 / ((n:ℝ) + 2) := by linarith
    by_cases hopt : ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z best
    · have h1 := hmono (all_zeros_bitstring n) (fun u hu => hA u (Or.inr ⟨hopt, hu⟩))
      rw [prob_rand_bits_vec_of_unif3_toReal n ps hps01 rand h_rand (t+1)
        (all_zeros_bitstring n)] at h1
      have hfac0 : ∀ j : Fin n, (1 - 1 / ((n:ℝ) + 2)) ≤
          (if getBit (all_zeros_bitstring n) j then (ps j).toReal else 1 - (ps j).toReal) := by
        intro j
        first
          | (rw [getBit_all_zeros, if_neg Bool.false_ne_true]
             linarith [(hps j).2])
          | (simp only [getBit_all_zeros, Bool.false_eq_true, if_false, ↓reduceIte]
             linarith [(hps j).2])
      have hG := Finset.prod_le_prod (fun (j : Fin n) (_ : j ∈ Finset.univ) => hnn)
        (fun (j : Fin n) (_ : j ∈ Finset.univ) => hfac0 j)
      have hc : ∏ _j : Fin n, ((1:ℝ) - 1 / ((n:ℝ) + 2))
          = ((1:ℝ) - 1 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hc] at hG
      refine le_trans ?_ (le_trans hG h1)
      unfold pGood1
      have h3 : 1 / (6 * ((n:ℝ) + 2)) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, getBit best i = getBit (z.val : Bitstring n) i := by
        by_contra hcon
        push_neg at hcon
        apply hopt
        intro y
        have hval : (problemClass n).F z best = (n:ℝ) := by
          show ∑ j : Fin n, bool_to_real (getBit (xorBitstring best (z.val : Bitstring n)) j)
            = (n:ℝ)
          have hterm : ∀ j : Fin n,
              bool_to_real (getBit (xorBitstring best (z.val : Bitstring n)) j) = 1 := by
            intro j
            have hj := hcon j
            rw [getBit_xorBitstring]
            cases hb : getBit best j <;> cases hz : getBit (z.val : Bitstring n) j <;>
              simp_all [bool_to_real]
          rw [Finset.sum_congr rfl (fun (j : Fin n) (_ : j ∈ Finset.univ) => hterm j)]
          simp
        rw [hval]
        first
          | exact onemax_ub _
          | exact onemax_ub (xorBitstring y z.val)
          | (have h := onemax_ub (xorBitstring y z.val); exact_mod_cast h)
          | (simp only [problemClass, onemax_class]; exact onemax_ub _)
      have h1 := hmono (flipBit (all_zeros_bitstring n) i)
        (fun u hu => hA u (Or.inl ⟨i, hi, hu⟩))
      rw [prob_rand_bits_vec_of_unif3_toReal n ps hps01 rand h_rand (t+1)
        (flipBit (all_zeros_bitstring n) i)] at h1
      have hfac : ∀ j : Fin n,
          (if j = i then 1 / (2 * ((n:ℝ) + 2)) else 1) * (1 - 1 / ((n:ℝ) + 2)) ≤
          (if getBit (flipBit (all_zeros_bitstring n) i) j then (ps j).toReal
            else 1 - (ps j).toReal) := by
        intro j
        by_cases hj : j = i
        · rw [hj]
          have hb : getBit (flipBit (all_zeros_bitstring n) i) i = true := by
            simp [getBit_flipBit_same, getBit_all_zeros]
          first
            | rw [if_pos (rfl : i = i), if_pos hb]
            | simp only [eq_self_iff_true, if_true, hb, ↓reduceIte]
          have h2 := (hps i).1
          nlinarith [mul_nonneg (le_of_lt hlo_pos) (le_of_lt hhi_pos)]
        · have hne : i ≠ j := fun h => hj h.symm
          have hb : getBit (flipBit (all_zeros_bitstring n) i) j = false := by
            first
              | (rw [getBit_flipBit_ne _ _ _ hne, getBit_all_zeros])
              | simp [getBit_flipBit_ne, hne, getBit_all_zeros]
          first
            | (rw [if_neg hj, hb, if_neg Bool.false_ne_true, one_mul]
               linarith [(hps j).2])
            | (simp only [hj, hb, if_false, Bool.false_eq_true, ↓reduceIte, one_mul]
               linarith [(hps j).2])
      have hG0 : ∀ j : Fin n,
          (0:ℝ) ≤ (if j = i then 1 / (2 * ((n:ℝ) + 2)) else 1) * (1 - 1 / ((n:ℝ) + 2)) := by
        intro j
        refine mul_nonneg ?_ hnn
        split_ifs
        · exact le_of_lt hlo_pos
        · exact zero_le_one
      have hG := Finset.prod_le_prod (fun (j : Fin n) (_ : j ∈ Finset.univ) => hG0 j)
        (fun (j : Fin n) (_ : j ∈ Finset.univ) => hfac j)
      have hprodG : ∏ j : Fin n,
          ((if j = i then 1 / (2 * ((n:ℝ) + 2)) else 1) * (1 - 1 / ((n:ℝ) + 2)))
          = 1 / (2 * ((n:ℝ) + 2)) * (1 - 1 / ((n:ℝ) + 2)) ^ (n:ℕ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        simp
      rw [hprodG] at hG
      refine le_trans ?_ (le_trans hG h1)
      unfold pGood1
      have hsix : 1 / (6 * ((n:ℝ) + 2)) = 1 / (2 * ((n:ℝ) + 2)) * (1 / 3) := by
        first
          | (rw [one_div_mul_one_div]; congr 1; ring)
          | (rw [one_div_mul_one_div, mul_comm (2 * ((n:ℝ) + 2)) 3, ← mul_assoc]; norm_num)
          | (have hne : (n:ℝ) + 2 ≠ 0 := by positivity
             field_simp
             ring)
      rw [hsix]
      exact mul_le_mul_of_nonneg_left hthird (le_of_lt hlo_pos)
  first
    | (refine core _ _ (Good1 n z s) ?_ (fun u hu => hu)
       intro i
       exact hclamp _)
    | (refine core ?best ?ps (Good1 n z s) ?hb ?hm
       case hm =>
         intro u hu
         simp only [Good1, Set.mem_setOf_eq]
         exact hu
       case hb =>
         intro i
         exact hclamp _)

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
  have h0 : (0:ENNReal).toReal = 0 := by
    first
      | exact ENNReal.zero_toReal
      | exact ENNReal.toReal_zero
      | simp
      | rfl
  rw [h, MeasureTheory.measure_empty, h0]
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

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
  have h0 : (0:ENNReal).toReal = 0 := by
    first
      | exact ENNReal.zero_toReal
      | exact ENNReal.toReal_zero
      | simp
      | rfl
  rw [h, MeasureTheory.measure_empty, h0]
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _hreach
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hlo_pos : (0:ℝ) < 1 / (2 * ((n:ℝ) + 2)) := by positivity
  have hhi_pos : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity
  have hlo_le_hi : 1 / (2 * ((n:ℝ) + 2)) ≤ 1 / ((n:ℝ) + 2) := by
    apply one_div_le_one_div_of_le (by positivity); linarith
  have hhi_lt : 1 / ((n:ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hhi_half : 1 / ((n:ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hclamp : ∀ v : ℝ, (if v > 1 / ((n:ℝ) + 2) then ENNReal.ofReal (1 / ((n:ℝ) + 2))
      else if v < 1 / (2 * ((n:ℝ) + 2)) then ENNReal.ofReal (1 / (2 * ((n:ℝ) + 2)))
      else ENNReal.ofReal v).toReal
        ∈ Set.Icc (1 / (2 * ((n:ℝ) + 2))) (1 / ((n:ℝ) + 2)) := by
    intro v
    split_ifs with h1 h2
    · rw [ENNReal.toReal_ofReal (le_of_lt hhi_pos)]
      exact Set.mem_Icc.mpr ⟨hlo_le_hi, le_refl _⟩
    · rw [ENNReal.toReal_ofReal (le_of_lt hlo_pos)]
      exact Set.mem_Icc.mpr ⟨le_refl _, hlo_le_hi⟩
    · have a1 : v ≤ 1 / ((n:ℝ) + 2) := not_lt.mp h1
      have a2 : 1 / (2 * ((n:ℝ) + 2)) ≤ v := not_lt.mp h2
      rw [ENNReal.toReal_ofReal (le_trans (le_of_lt hlo_pos) a2)]
      exact Set.mem_Icc.mpr ⟨a2, a1⟩
  have huniv : ∀ (p : ℕ → Set.Icc (0:ℝ) 1) (b : ℕ → Bool),
      {ω | rand (t+1) ω ∈ randBox ∅ p b} = Set.univ := by
    intro p b
    ext ω
    first
      | simp [randBox]
      | simp [randBox, Set.mem_iInter]
  have hfin : ∀ A : Set (ℕ → Set.Icc (0:ℝ) 1), μ {ω | rand (t+1) ω ∈ A} ≠ ⊤ := by
    intro A
    have hbox := h_rand.2.2 (t+1) ∅
      (fun _ => (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0:ℝ) 1)) (fun _ => true)
    rw [huniv, Finset.prod_empty, ENNReal.ofReal_one] at hbox
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono (Set.subset_univ _))
    rw [hbox]
    exact ENNReal.one_ne_top
  have core : ∀ (x : Bitstring n) (ps : Fin n → ENNReal) (A : Set (ℕ → Set.Icc (0:ℝ) 1)),
      (∀ i, (ps i).toReal ∈ Set.Icc (1 / (2 * ((n:ℝ) + 2))) (1 / ((n:ℝ) + 2))) →
      (∀ u, rand_bits_of_rand2_vec n ps u = x → u ∈ A) →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ A}).toReal := by
    intro x ps A hps hA
    have hps01 : ∀ i, (ps i).toReal ∈ Set.Icc (0:ℝ) 1 := fun i =>
      Set.mem_Icc.mpr ⟨ENNReal.toReal_nonneg, le_trans (hps i).2 (le_of_lt hhi_lt)⟩
    have h1 : (μ {ω | rand_bits_of_rand2_vec n ps (rand (t+1) ω) = x}).toReal
        ≤ (μ {ω | rand (t+1) ω ∈ A}).toReal :=
      ENNReal.toReal_mono (hfin A)
        (MeasureTheory.measure_mono (fun ω hω => hA (rand (t+1) ω) hω))
    rw [prob_rand_bits_vec_of_unif3_toReal n ps hps01 rand h_rand (t+1) x] at h1
    have hfac : ∀ j : Fin n, 1 / (2 * ((n:ℝ) + 2)) ≤
        (if getBit x j then (ps j).toReal else 1 - (ps j).toReal) := by
      intro j
      split_ifs
      · exact (hps j).1
      · have := (hps j).2
        linarith
    have hG := Finset.prod_le_prod
      (fun (j : Fin n) (_ : j ∈ Finset.univ) => le_of_lt hlo_pos)
      (fun (j : Fin n) (_ : j ∈ Finset.univ) => hfac j)
    have hc : ∏ _j : Fin n, (1 / (2 * ((n:ℝ) + 2)))
        = (1 / (2 * ((n:ℝ) + 2))) ^ (n:ℕ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc] at hG
    unfold pj1
    exact le_trans hG h1
  first
    | (refine core _ _ (Jump1 n z s) ?_ (fun u hu => hu)
       intro i
       exact hclamp _)
    | (refine core _ _ (Jump1 n z s) ?_ (fun u hu => hu)
       intro i
       simp only []
       exact hclamp _)
    | (unfold Jump1
       dsimp only
       refine core _ _ _ ?_ (fun u hu => hu)
       intro i
       exact hclamp _)

-- ==================== Stage 27 ====================
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  first
    | exact runtime_bbalg_of_combinatorial_natural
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
    | (apply runtime_bbalg_of_combinatorial_natural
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
       · exact Jump1_mass n n_gt_two z rand h_rand)