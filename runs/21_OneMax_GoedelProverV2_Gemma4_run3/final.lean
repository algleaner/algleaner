-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

/-
  PIPELINE OVERVIEW — pipeline_claude_opus_48_split_v8.lean
  (Human-readable index; not sent to the model.)

  Key: [I] = informal stage (prose only, uses informal model, multi-sample + selection)
       [F] = formal stage (Lean proof/definition, uses formal model)
       [F*] = formal stage with candidate selection enabled (select: true)
       [F-] = formal stage without candidate selection (select: false)
       (c: N) = wandb completion_level after passing this stage (N stages completed total)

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
         ∫ ω, (runtime_bbalg_fun … ω).toReal ∂μ ≤ 4 / (εNEXT n * pNEXT n)
       directly. That needs one thing v7 never asked for: a JUMP set with a positive probability
       of landing on the optimum in one step (Stages 10d/10g/10i), which is what makes the
       hitting time integrable.

   (3) THERE ARE NOW TWO DRIFT CONSTANTS, NOT ONE. v7's `has_drift_general` bundled everything
       into εNEXT. The combinatorial framework's drift is ε·(p/4): ε is the potential DROP on a
       good draw, p is a lower bound on the PROBABILITY of a good draw. So Stage 10b defines
       εNEXT AND pNEXT, and the speedup certificate compares PRODUCTS, not ε alone:

         driftNEXT_beats_driftPREV :
           ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
             (1 + δ) * (εPREV n * pPREV n) < εNEXT n * pNEXT n

       DIRECTION MATTERS: the (1+δ) multiplies the PREVIOUS product. With it on the NEXT side
       the lemma is satisfied by an algorithm that is WORSE than its predecessor (take
       εNEXT·pNEXT = 0.9·εPREV·pPREV and δ > 1/9), and certifies nothing.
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
  `ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`, whereas Stages 2–6 prove their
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
    that does not exist until Stage 1, and pNEXT is a worst-case probability over reachable states
    that cannot be enumerated until both do. v8 therefore asks Stage 0 for a QUALITATIVE drift
    story only, and introduces εNEXT/pNEXT/pjNEXT for the first time at Stage 10a. The one thing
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
                                          they arrive at Stage 10a. The gate checks internal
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
                                          drift constant is named. Works out εNEXT, pNEXT, pjNEXT
                                          AND the four draw sets Good/Worsen/BigWorsen/Jump, the
                                          one-step argument for each pointwise obligation, and the
                                          probability computation for each mass obligation — all
                                          against an algorithm and a potential that now exist. This
                                          is the stage that decides whether the DESIGN can work;
                                          everything after it is transcription.

  Stage 10b DefineDriftConstants    [F*]  (c: 20)  Lean definitions of εNEXT, pNEXT, pjNEXT.

  Stage 10c DriftConstantProperties [F-]  (c: 21)  epsNEXT_pos, pNEXT_pos, pjNEXT_pos,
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

You are formally verifying properties of algorithmNEXT on the onemax problem class in Lean 4.
The algorithm definitions are fixed for this iteration; your task is to prove the property stated
in each @task block. The baseline algorithm0, available API, and proof cookbook follow.

For maximising onemax: for an unknown z : Bitstring n we maximise (f z) where
  def f (z x : Bitstring n) := onemax (xorBitstring x z)
  def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)
  lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
  lemma onemax_lb ( x : Bitstring n) : 0 ≤ onemax x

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
-- API. They are placeholder names for whatever projection YOUR OWN state type uses to read out its
-- bias field (e.g. `state.2.2.2.2` for a 5-tuple state with the bias last). Substitute your actual
-- projection wherever `biasOf state` / `biasVecOf state` appears below; do not try to `exact` or
-- `apply` them as if they were declared elsewhere.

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
-- ⚠ v8 DEPRECATED FOR STAGES 10d–10j. This lemma computes a CONDITIONAL EXPECTATION under
--   rand_unif2, which is exactly what the combinatorial framework removed. The Stage-10h/10i
--   obligations are plain unconditional measures under rand_unif3; use the prob_rand_bits_*
--   lemmas in the COMBINATORIAL RUNTIME FRAMEWORK block instead, and if the per-bit variant
--   lemmas in the COMBINATORIAL RUNTIME FRAMEWORK block instead — including the per-bit
--   prob_rand_bits_vec_of_unif3_toReal, which covers the state-dependent-bias sampler.
lemma rand_bits_vec_state_dependent_prob
  (n : ℕ+) (t : ℕ)
  (best : Ω → Bitstring n) (hbest : StronglyMeasurable[G t] best)
  (fm : IsFiniteMeasure μ)
  (ps_of : Bitstring n → (Fin n → ENNReal))
  (hps_le : ∀ b i, ps_of b i ≤ 1)
  (target : Bitstring n → Bitstring n)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (rand_h : rand_unif2 μ G rand) :
  (fun ω => ∏ i, if getBit (target (best ω)) i then (ps_of (best ω) i).toReal else 1 - (ps_of (best ω) i).toReal)
    =ᵐ[μ] condexp (G t) μ ({ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}.indicator 1)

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

abbrev onemax_class (n) : FunctionClass (Bitstring n) ;
lemma onemax_class_optimality (n : ℕ+) (z : (onemax_class n).Instances) (x : Bitstring n) :
  (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl z

lemma onemax_class_optimality ...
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
-- Typical use inside a 10f/10g proof, where `hreach : ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`:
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
that algorithmNEXT is asymptotically faster than algorithmPREV on the onemax problem class.

Weight proposals on the following criteria (in order of importance):
1. DRIFT PLAUSIBILITY (v8: QUALITATIVE at this stage — no constants are committed until Stage 10a,
   because the potential does not exist until Stage 9b). Rank on whether the step rule can make
   progress faster than uniform sampling AT ALL: does the sampler read a state component that the
   step UPDATES from the observed fitness, and is there a stated reason why that concentrates the
   next query toward improvements? Rank last a candidate whose sampling distribution is constant
   or ignores f — near the optimum its improvement probability is Θ(2⁻ⁿ) whatever potential is
   chosen later, so no Stage-9/10 work can rescue it.
   Do NOT reward a candidate for quoting a specific εNEXT or pNEXT here; a number invented before
   the potential exists is noise, and Stage 10a is not bound by it. DO reward a candidate that
   names the state or phase where its own drift argument is weakest — that is the case Stage 10a
   must quantify, and a candidate that has already located it is likelier to survive Stage 10f.
2. COMPLETENESS1 WITNESS: is there a clear one-step witness reducing nextQuery to ANY x?
   Per-bit biases clamped strictly below 1 always work; designs that only reach a restricted
   set in one step fail Stage 2 and should be ranked low.
3. LEAN FORMALISABILITY: are the state type, step function, and potential definition likely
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
4. NOVELTY: among equally provable designs, prefer one that differs structurally from the
   previous algorithm (to preserve search diversity across outer iterations).

Among viable candidates, prefer designs with a FITNESS-TRACKING [LEARNED] state component —
designs with a constant, non-adaptive bias provably cannot beat 2⁻ⁿ and should be ranked last even
if the rest of the design is clean. Do NOT prefer a candidate for naming a closed-form εNEXT:
that constant is FIXED AT STAGE 10a, against a potential and an algorithm that do not exist yet at
Stage 0, so a number quoted here is unverifiable and binds nothing.

FOR POTENTIAL-FUNCTION CANDIDATES (Stages 9a/9b), weight instead (in order of importance):
1. OPT-IFF PROVABILITY: is g z s ≤ 0 ↔ "query(s) is optimal for f z" provable for EVERY state of
   the type (not merely reachable ones) and EVERY n : ℕ+ (the opt lemma, proved at Stage 9c, gets
   no `2 < n` hypothesis)?
   The zero set of g must be EXACTLY the optimal-query states: a g that can vanish while the
   query component is arbitrary (e.g. one reading ONLY [LEARNED] bias components) fails the →
   direction and must be ranked last; the standard fix is a query-fitness term such as
   1 − onemax(xorBitstring q z)/n where q is the query component.
2. DRIFT COMPATIBILITY: is THIS g the thing the Stage-0 DRIFT STORY was about — i.e. does the
   Stage-0 [LEARNED] component actually drive g down? No constant is being matched here (εNEXT and
   pNEXT are not fixed until Stage 10a, by design), so a candidate is not penalised for implying a
   different constant. Rank last only a candidate whose g the [LEARNED] component cannot move at
   all: that breaks the drift story rather than re-parameterising it.
3. LEAN FORMALISABILITY: term-mode arithmetic of state projections, Finset sums, atomic-guard
   `if`s, and .toReal/ENNReal.ofReal bridges only (measurable_tuple-compatible), with the [0,1]
   bounds holding BY CONSTRUCTION (normalisation by n, clamps) so the in-stage nonneg/ub proofs are norm_num-shaped.
   Tactic-mode bodies rank last, exactly as for algorithm candidates.
4. FINE-GRAINEDNESS: g must take intermediate values in (0,1) on non-optimal states — a 0/1
   potential cannot certify a better-than-exponential bound.

HARD FACTS FOR APPLYING CRITERION 1 (do not guess these — they are fixed by the pipeline; a
judgement that says "the definitions are missing" and then picks anyway is a wasted match):
  • The Stage-9c obligation is LITERALLY
      potentialNEXT_fun n z s ≤ 0 ↔ ∀ y, (onemax_class n).F z y ≤ (onemax_class n).F z (query s)
    where query s is what algorithmNEXT_query returns — in the standard layout the FIRST
    projection s.1 (nextQuery). It is NOT s.2.2.1: in the standard 5-tuple layout
    (nextQuery, isInitialised, bestSoFar, bestFitness, biases), s.2.2.1 is bestSoFar and
    s.2.2.2.2 is the learned bias vector.
  • By onemax_class_optimality, the right-hand side holds iff query s = bitstringCompl ↑z.
    So the ZERO SET of a viable g must be EXACTLY {s | s.1 = bitstringCompl ↑z}.
  • MECHANICAL CHECK, apply it to both candidates before anything else: find the term that
    makes g vanish. If g = onemax(xorBitstring (s.2.2.1) z) — or any candidate whose zero set
    is determined by bestSoFar, bestFitness, or the biases instead of s.1 — the iff is FALSE
    (both directions have counterexamples over arbitrary states) and the candidate MUST lose,
    no matter how clean it looks. If g vanishes at s.1 = z instead of s.1 = bitstringCompl ↑z
    (fitness-MINIMAL query), it is equally false: onemax(xorBitstring q z) is MAXIMAL (= n) at
    the optimum, so the correct fitness term is inverted and normalised, e.g.
    1 − onemax(xorBitstring (s.1) z)/n, optionally plus a nonnegative learned term that also
    vanishes on that zero set.
-/

import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.MeasurableTuple
import Leanec4.RandomSearch
import Leanec4.CombinatorialRuntime   -- v8: runtime_bbalg_of_combinatorial_natural, rand_unif3, ReachableWith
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
-- v8 PREAMBLE ADDITION — the ReachableWith → ReachableState bridge (header GAP 2)
-- =========================================================================
-- The combinatorial drift obligations (Stages 10f–10i) quantify over
-- `ReachableWith ((onemax_class n).F z) (algorithmNEXT n) s`, but every invariant proved in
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


-- You are formally verifying properties of algorithm1 on the onemax problem class in Lean 4.
-- The algorithm definitions are fixed for this iteration; your task is to prove the property stated
-- in each @task block. The baseline algorithm0, available API, and proof cookbook follow.
-- 
-- For maximising onemax: for an unknown z : Bitstring n we maximise (f z) where
--   def f (z x : Bitstring n) := onemax (xorBitstring x z)
--   def onemax : Bitstring n → ℝ := fun x => ∑ i : Fin n, bool_to_real (getBit x i)
--   lemma onemax_ub (x : Bitstring n) : onemax x ≤ n
--   lemma onemax_lb ( x : Bitstring n) : 0 ≤ onemax x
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
-- -- API. They are placeholder names for whatever projection YOUR OWN state type uses to read out its
-- -- bias field (e.g. `state.2.2.2.2` for a 5-tuple state with the bias last). Substitute your actual
-- -- projection wherever `biasOf state` / `biasVecOf state` appears below; do not try to `exact` or
-- -- `apply` them as if they were declared elsewhere.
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
-- -- ⚠ v8 DEPRECATED FOR STAGES 10d–10j. This lemma computes a CONDITIONAL EXPECTATION under
-- --   rand_unif2, which is exactly what the combinatorial framework removed. The Stage-10h/10i
-- --   obligations are plain unconditional measures under rand_unif3; use the prob_rand_bits_*
-- --   lemmas in the COMBINATORIAL RUNTIME FRAMEWORK block instead, and if the per-bit variant
-- --   lemmas in the COMBINATORIAL RUNTIME FRAMEWORK block instead — including the per-bit
-- --   prob_rand_bits_vec_of_unif3_toReal, which covers the state-dependent-bias sampler.
-- lemma rand_bits_vec_state_dependent_prob
--   (n : ℕ+) (t : ℕ)
--   (best : Ω → Bitstring n) (hbest : StronglyMeasurable[G t] best)
--   (fm : IsFiniteMeasure μ)
--   (ps_of : Bitstring n → (Fin n → ENNReal))
--   (hps_le : ∀ b i, ps_of b i ≤ 1)
--   (target : Bitstring n → Bitstring n)
--   (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (rand_h : rand_unif2 μ G rand) :
--   (fun ω => ∏ i, if getBit (target (best ω)) i then (ps_of (best ω) i).toReal else 1 - (ps_of (best ω) i).toReal)
--     =ᵐ[μ] condexp (G t) μ ({ω | rand_bits_of_rand_vec_state n (fun ω => ps_of (best ω)) rand (t+1) ω = target (best ω)}.indicator 1)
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
-- abbrev onemax_class (n) : FunctionClass (Bitstring n) ;
-- lemma onemax_class_optimality (n : ℕ+) (z : (onemax_class n).Instances) (x : Bitstring n) :
--   (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl z
-- 
-- lemma onemax_class_optimality ...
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
-- -- Typical use inside a 10f/10g proof, where `hreach : ReachableWith ((onemax_class n).F z) (algorithm1 n) s`:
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


abbrev Alg1State (n : PNat) : Type := (Fin n → ENNReal) × (Bitstring n × Bool × Bitstring n × ℝ)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.2.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  let biases : Fin n → ENNReal := fun _ => (1 : ENNReal) / 2
  let nextQuery : Bitstring n := rand_bits_of_rand2_vec n biases rand
  let bestSoFar : Bitstring n := all_zeros_bitstring n
  (biases, (nextQuery, false, bestSoFar, 0))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (biases, (x', isInitialised, x, fx)) := state
  let nextQuery : Bitstring n := rand_bits_of_rand2_vec n biases rand
  let (currentBest, currentBestFitness) :=
    if isInitialised then
      if fx' ≥ fx then (x', fx') else (x, fx)
    else
      (x', fx')
  (biases, (nextQuery, true, currentBest, currentBestFitness))






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have h₁ : Measurable (algorithm1_step n) := by
    unfold algorithm1_step
    dsimp only
    -- Use measurable_tuple to break down the tuple and prove each component measurable
    measurable_tuple
    <;>
    (try
      {
        -- Handle the random bitstring generation with state-dependent biases
        refine' measurable_rand_bits_of_rand2_vec_joint n ?_ ?_
        <;> measurable_proj
      })
    <;>
    (try
      {
        -- Prove that the Boolean condition 'isInitialised' is measurable
        apply Measurable.if_le <;>
          (try measurable_proj) <;>
          (try continuity) <;>
          (try simp_all [PNat.ne_zero]) <;>
          (try norm_num) <;>
          (try linarith)
      })
    <;>
    (try
      {
        -- Prove that the real-number comparison 'fx' ≥ 'fx'' is measurable
        apply Measurable.if_le <;>
          (try measurable_proj) <;>
          (try continuity) <;>
          (try simp_all [PNat.ne_zero]) <;>
          (try norm_num) <;>
          (try linarith)
      })
    <;>
    (try
      {
        -- Handle any remaining projections or simple operations
        measurable_proj
      })
  exact h₁





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have h_biases_constant : state.1 = fun _ => (1 : ENNReal) / 2 := by
    have h₁ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → state.1 = fun _ => (1 : ENNReal) / 2 := by
      intro state hreach
      induction hreach with
      | base rand =>
        -- Base case: the initial state
        simp [algorithm1_init]
        <;>
        congr <;>
        ext <;>
        simp [div_eq_mul_inv] <;>
        norm_num
      | next rand f hreach ih =>
        -- Inductive step: the state is obtained by applying algorithm1_step
        simp_all [algorithm1_step, Prod.ext_iff]
        <;>
        aesop
    exact h₁ state hreach
  
  have h_biases_lt_one : ∀ (i : Fin n), (state.1 i : ENNReal) < 1 := by
    intro i
    rw [h_biases_constant]
    simp [div_eq_mul_inv]
    <;>
    norm_num [ENNReal.ofReal_lt_one]
    <;>
    (try simp_all [PNat.ne_zero])
    <;>
    (try norm_num)
    <;>
    (try linarith)
    <;>
    (try {
      exact ENNReal.ofReal_lt_one.mpr (by norm_num)
    })
  
  have h_main : ∃ (rand : ℕ → Set.Icc (0 : ℝ) 1) (f : ℝ), algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
    use rand_of_bitstring n x, 0
    have h₂ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n x, state, 0)) = x := by
      have h₃ : state.1 = fun _ => (1 : ENNReal) / 2 := h_biases_constant
      have h₄ : ∀ (i : Fin n), (state.1 i : ENNReal) < 1 := h_biases_lt_one
      dsimp [algorithm1_step, algorithm1_query] at *
      have h₅ : rand_bits_of_rand2_vec n (state.1) (rand_of_bitstring n x) = x := by
        -- Substitute the constant biases into the expression
        have h₆ : (state.1 : Fin n → ENNReal) = fun _ => (1 : ENNReal) / 2 := by simpa using h_biases_constant
        rw [h₆]
        -- Now we need to show that rand_bits_of_rand2_vec n (fun _ => (1 : ENNReal) / 2) (rand_of_bitstring n x) = x
        have h₇ : ∀ (i : Fin n), ((1 : ENNReal) / 2 : ENNReal) < 1 := by
          intro i
          simp [div_eq_mul_inv]
          <;>
          norm_num [ENNReal.ofReal_lt_one]
          <;>
          (try simp_all [PNat.ne_zero])
          <;>
          (try norm_num)
          <;>
          (try linarith)
          <;>
          (try {
            exact ENNReal.ofReal_lt_one.mpr (by norm_num)
          })
        -- Use the inverse property to get the desired result
        have h₈ : rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) (rand_of_bitstring n x) = x := by
          apply rand_inverse_vec
          <;> intro i <;>
          (try simp_all [div_eq_mul_inv]) <;>
          (try norm_num) <;>
          (try linarith) <;>
          (try {
            exact ENNReal.ofReal_lt_one.mpr (by norm_num)
          })
          <;>
          (try {
            simp_all [h₇]
          })
        exact h₈
      simp_all [h₅]
      <;>
      aesop
    exact h₂
  
  obtain ⟨rand, f, h_main⟩ := h_main
  refine' ⟨rand, f, _⟩
  exact h_main





lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have h_biases_constant : state.1 = fun _ : Fin n => (1 : ENNReal) / 2 := by
    have h₁ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → state.1 = fun _ => (1 : ENNReal) / 2 := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        congr <;>
        ext <;>
        simp [div_eq_mul_inv] <;>
        norm_num
      | next rand f hreach ih =>
        simp_all [algorithm1_step, Prod.ext_iff]
        <;>
        aesop
    exact h₁ state hreach
  
  have h₁ : ∃ (x y : Bitstring n), x ≠ y := by
    use all_zeros_bitstring n, all_ones_bitstring n
    intro h
    have h₂ := congr_arg (fun x => getBit x ⟨0, by
      have h₃ : 0 < (n : ℕ) := by
        exact PNat.pos n
      omega⟩) h
    simp [getBit_all_zeros, getBit_all_ones] at h₂
    <;> simp_all (config := {decide := true})
  
  obtain ⟨x, y, hne⟩ := h₁
  use rand_of_bitstring n x, rand_of_bitstring n y
  have h₂ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n x, state, f)) = x := by
    have h₃ : state.1 = fun _ : Fin n => (1 : ENNReal) / 2 := h_biases_constant
    dsimp [algorithm1_step, algorithm1_query]
    have h₄ : (state.1 : Fin n → ENNReal) = fun _ : Fin n => (1 : ENNReal) / 2 := by simpa using h₃
    have h₅ : ∀ (i : Fin n), (state.1 i : ENNReal) < 1 := by
      intro i
      rw [h₃]
      simp [div_eq_mul_inv]
      <;>
      norm_num [ENNReal.ofReal_lt_one]
      <;>
      (try simp_all [PNat.ne_zero])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try {
        exact ENNReal.ofReal_lt_one.mpr (by norm_num)
      })
    have h₆ : rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) (rand_of_bitstring n x) = x := by
      have h₇ : ∀ i : Fin n, (1 : ENNReal) / 2 < 1 := by
        intro i
        simp [div_eq_mul_inv]
        <;>
        norm_num [ENNReal.ofReal_lt_one]
        <;>
        (try simp_all [PNat.ne_zero])
        <;>
        (try norm_num)
        <;>
        (try linarith)
        <;>
        (try {
          exact ENNReal.ofReal_lt_one.mpr (by norm_num)
        })
      have h₈ : rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) (rand_of_bitstring n x) = x := by
        apply rand_inverse_vec
        <;> intro i <;>
          (try simp_all [div_eq_mul_inv]) <;>
          (try norm_num) <;>
          (try linarith) <;>
          (try {
            exact ENNReal.ofReal_lt_one.mpr (by norm_num)
          })
          <;>
          (try {
            simp_all [h₇]
          })
      exact h₈
    simp_all [h₄]
    <;>
    aesop
  
  have h₃ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n y, state, f)) = y := by
    have h₄ : state.1 = fun _ : Fin n => (1 : ENNReal) / 2 := h_biases_constant
    dsimp [algorithm1_step, algorithm1_query]
    have h₅ : (state.1 : Fin n → ENNReal) = fun _ : Fin n => (1 : ENNReal) / 2 := by simpa using h₄
    have h₆ : ∀ (i : Fin n), (state.1 i : ENNReal) < 1 := by
      intro i
      rw [h₄]
      simp [div_eq_mul_inv]
      <;>
      norm_num [ENNReal.ofReal_lt_one]
      <;>
      (try simp_all [PNat.ne_zero])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try {
        exact ENNReal.ofReal_lt_one.mpr (by norm_num)
      })
    have h₇ : rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) (rand_of_bitstring n y) = y := by
      have h₈ : ∀ i : Fin n, (1 : ENNReal) / 2 < 1 := by
        intro i
        simp [div_eq_mul_inv]
        <;>
        norm_num [ENNReal.ofReal_lt_one]
        <;>
        (try simp_all [PNat.ne_zero])
        <;>
        (try norm_num)
        <;>
        (try linarith)
        <;>
        (try {
          exact ENNReal.ofReal_lt_one.mpr (by norm_num)
        })
      have h₉ : rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) (rand_of_bitstring n y) = y := by
        apply rand_inverse_vec
        <;> intro i <;>
          (try simp_all [div_eq_mul_inv]) <;>
          (try norm_num) <;>
          (try linarith) <;>
          (try {
            exact ENNReal.ofReal_lt_one.mpr (by norm_num)
          })
          <;>
          (try {
            simp_all [h₈]
          })
      exact h₉
    simp_all [h₅]
    <;>
    aesop
  
  intro h
  rw [h₂, h₃] at h
  apply hne
  exact h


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
  ( h : algorithm1_query n (algorithm1_step n ((rand_const_one, state, 0)))
      ≠ all_zeros_bitstring n ) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  use rand_const_one, state, 0
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  rw [hz]
  exact h


lemma algorithm1_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg1State n, ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  use fun _ => (1 : Set.Icc (0:ℝ) 1)
  use (fun _ : Fin n => 1, (all_ones_bitstring n, false, all_ones_bitstring n, 0))
  use 0
  have h₁ : algorithm1_query n (algorithm1_step n (fun _ => (1 : Set.Icc (0:ℝ) 1), (fun _ : Fin n => 1, (all_ones_bitstring n, false, all_ones_bitstring n, 0)), (0 : ℝ))) = all_ones_bitstring n := by
    dsimp [algorithm1_step, algorithm1_query]
    <;> simp [rand_bits_of_rand2_vec, all_ones_bitstring, bitstring_ofFn]
    <;>
    (try simp_all [Finset.prod_const])
    <;>
    (try norm_num)
    <;>
    (try aesop)
  have h₂ : rand_bits_of_rand2 n (1/2) (fun _ => (1 : Set.Icc (0:ℝ) 1)) = all_zeros_bitstring n := by
    have h₃ : rand_bits_of_rand2 n (1/2) (fun _ => (1 : Set.Icc (0:ℝ) 1)) = bitstring_ofFn fun _ => false := by
      simp [rand_bits_of_rand2, Set.Icc, ENNReal.toReal_inv]
      <;>
      (try norm_num)
      <;>
      (try
        {
          ext i
          simp [bitstring_ofFn]
          <;>
          norm_num <;>
          aesop
        })
    rw [h₃]
    <;>
    (try simp [all_zeros_bitstring])
  have h₃ : all_ones_bitstring n ≠ all_zeros_bitstring n := by
    intro h
    have h₄ := congr_arg (fun x => getBit x ⟨0, by
      have h₅ : 0 < (n : ℕ) := by
        exact PNat.pos n
      omega⟩) h
    simp [getBit_all_ones, getBit_all_zeros] at h₄
    <;> simp_all (config := {decide := true})
  simp_all
  <;> aesop





lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n, ∃ rand, ∃ f1 f2 : ℝ,
    algorithm1_step n (rand, state, f1) ≠ algorithm1_step n (rand, state, f2) := by
  have h_main : ∃ (state : Alg1State n), ∃ (rand : ℕ → Set.Icc (0 : ℝ) 1), ∃ (f1 f2 : ℝ), algorithm1_step n (rand, state, f1) ≠ algorithm1_step n (rand, state, f2) := by
    use (fun _ : Fin n => (1 / 2 : ENNReal), (all_zeros_bitstring n, true, all_zeros_bitstring n, (0 : ℝ)))
    use fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩
    use 1, -1
    have h₁ : algorithm1_step n (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩, (fun _ : Fin n => (1 / 2 : ENNReal), (all_zeros_bitstring n, true, all_zeros_bitstring n, (0 : ℝ))), (1 : ℝ)) = (fun _ : Fin n => (1 / 2 : ENNReal), (rand_bits_of_rand2_vec n (fun _ : Fin n => (1 / 2 : ENNReal)) (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩), true, (all_zeros_bitstring n, (1 : ℝ)))) := by
      dsimp [algorithm1_step]
      <;> simp_all [if_pos]
      <;> norm_num
      <;>
      (try
        {
          congr <;>
          simp_all [if_pos, if_neg] <;>
          norm_num <;>
          aesop
        })
      <;>
      (try
        {
          simp_all [if_pos, if_neg] <;>
          norm_num <;>
          aesop
        })
    have h₂ : algorithm1_step n (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩, (fun _ : Fin n => (1 / 2 : ENNReal), (all_zeros_bitstring n, true, all_zeros_bitstring n, (0 : ℝ))), (-1 : ℝ)) = (fun _ : Fin n => (1 / 2 : ENNReal), (rand_bits_of_rand2_vec n (fun _ : Fin n => (1 / 2 : ENNReal)) (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩), true, (all_zeros_bitstring n, (0 : ℝ)))) := by
      dsimp [algorithm1_step]
      <;> simp_all [if_neg]
      <;> norm_num
      <;>
      (try
        {
          congr <;>
          simp_all [if_pos, if_neg] <;>
          norm_num <;>
          aesop
        })
      <;>
      (try
        {
          simp_all [if_pos, if_neg] <;>
          norm_num <;>
          aesop
        })
    have h₃ : (fun _ : Fin n => (1 / 2 : ENNReal), (rand_bits_of_rand2_vec n (fun _ : Fin n => (1 / 2 : ENNReal)) (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩), true, (all_zeros_bitstring n, (1 : ℝ)))) ≠ (fun _ : Fin n => (1 / 2 : ENNReal), (rand_bits_of_rand2_vec n (fun _ : Fin n => (1 / 2 : ENNReal)) (fun _ => ⟨(1 : ℝ), by norm_num, by norm_num⟩), true, (all_zeros_bitstring n, (0 : ℝ)))) := by
      intro h
      have h₄ := congr_arg (fun x => x.2.2.2) h
      simp at h₄
      <;> norm_num at h₄
      <;> linarith
    simp_all [h₁, h₂]
    <;> aesop
  obtain ⟨state, rand, f1, f2, h⟩ := h_main
  exact ⟨state, rand, f1, f2, h⟩





lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  -- Define the common components for s1 and s2
  let biases : Fin n → ENNReal := fun _ => (1 : ENNReal) / 2
  let x : Bitstring n := all_zeros_bitstring n
  let best : Bitstring n := all_zeros_bitstring n
  let f : ℝ := 0
  -- Define s1 and s2 with differing Boolean flags
  let s1 : Alg1State n := (biases, (x, true, best, f))
  let s2 : Alg1State n := (biases, (x, false, best, f))
  -- Show that the queries are equal
  have hquery : algorithm1_query n s1 = algorithm1_query n s2 := by
    simp [s1, s2, algorithm1_query]
  -- Show that s1 ≠ s2 by comparing the Boolean flags
  have hne : s1 ≠ s2 := by
    intro h
    simp [s1, s2, Prod.ext_iff] at h
    <;> norm_num at h <;>
    (try contradiction) <;>
    (try simp_all [Fin.ext_iff]) <;>
    (try aesop)
  -- Combine the results
  exact ⟨s1, s2, hquery, hne⟩




def Alg1State_ms (n : PNat) : MeasurableSpace (Alg1State n) := by
  infer_instance

def Alg1State_ts (n : PNat) : TopologicalSpace (Alg1State n) := by
  infer_instance

def Alg1State_pms (n : PNat) : PseudoMetrizableSpace (Alg1State n) := by
  haveI : PseudoMetrizableSpace (Fin n → ENNReal) := inferInstance
  haveI : PseudoMetrizableSpace (Bitstring n × Bool × Bitstring n × ℝ) := inferInstance
  exact inferInstance

def Alg1State_borel (n : PNat) : BorelSpace (Alg1State n) := by
  haveI : BorelSpace (Fin n → ENNReal) := inferInstance
  haveI : BorelSpace (Bitstring n × Bool × Bitstring n × ℝ) := inferInstance
  exact inferInstance

def Alg1State_sct (n : PNat) : SecondCountableTopology (Alg1State n) := by
  haveI : SecondCountableTopology (Fin n → ENNReal) := inferInstance
  haveI : SecondCountableTopology (Bitstring n × Bool × Bitstring n × ℝ) := inferInstance
  exact inferInstance






lemma algorithm1_init_meas (n : PNat) : Measurable (algorithm1_init n) := by
  have h : Measurable (fun (rand : ℕ → Set.Icc (0 : ℝ) 1) => algorithm1_init n rand) := by
    -- Unfold the definition of algorithm1_init to understand its structure
    have h₁ : (fun (rand : ℕ → Set.Icc (0 : ℝ) 1) => algorithm1_init n rand) = (fun (rand : ℕ → Set.Icc (0 : ℝ) 1) => (fun _ : Fin n => (1 : ENNReal) / 2, (rand_bits_of_rand2_vec n (fun _ : Fin n => (1 : ENNReal) / 2) rand, false, all_zeros_bitstring n, (0 : ℝ)))) := by
      funext rand
      simp [algorithm1_init]
      <;>
      (try congr) <;>
      (try funext) <;>
      (try simp_all [div_eq_mul_inv]) <;>
      (try norm_num) <;>
      (try ring_nf) <;>
      (try simp_all [measurable_const])
    rw [h₁]
    -- Prove that each component is measurable
    apply Measurable.prod_mk
    · -- Biases: fun _ => (1 : ENNReal) / 2 is measurable because it's a constant function
      exact measurable_const
    · -- NextQuery: rand_bits_of_rand2_vec is measurable
      apply Measurable.prod_mk
      · -- rand_bits_of_rand2_vec is measurable
        exact measurable_rand_bits_of_rand2_vec_joint n (by
          -- Prove that the constant function is measurable
          exact measurable_const) (by
            -- Prove that the identity function is measurable
            exact measurable_id)
      · -- Remaining components: false, all_zeros_bitstring n, 0 are measurable
        apply Measurable.prod_mk
        · exact measurable_const
        · apply Measurable.prod_mk
          · exact measurable_const
          · exact measurable_const
  -- Since the function is measurable, we can conclude the proof
  simpa using h





lemma algorithm1_query_meas (n : PNat) : Measurable (algorithm1_query n) := by
  apply Measurable.comp (measurable_fst) measurable_snd




noncomputable abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg1State n
  instMState   := Alg1State_ms n
  instTState   := Alg1State_ts n
  instPMState  := Alg1State_pms n
  instBState   := Alg1State_borel n
  instSCTState := Alg1State_sct n
  query        := algorithm1_query n
  ms_query     := by
    exact algorithm1_query_meas n
  init         := algorithm1_init n
  ms_init      := by
    exact algorithm1_init_meas n
  step         := algorithm1_step n
  ms_step      := by
    exact algorithm1_step_meas n


theorem algorithm1_type (n : PNat) :
    ((algorithm1 n : BlackBoxAlgorithm (Bitstring n)) = algorithm1 n) ∧
    ((algorithm1 n).State = Alg1State n) ∧
    ((algorithm1 n).query = algorithm1_query n) ∧
    ((algorithm1 n).step  = algorithm1_step n) := by
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  rfl





-- Expose instances so `Potential (onemax_class n) (algorithm1 n)` and
-- `Measurable (potential1_fun n z)` elaborate in this and later stages.
private noncomputable instance algorithm1_instMState (n : PNat) :
    MeasurableSpace (algorithm1 n).State := (algorithm1 n).instMState
private noncomputable instance algorithm1_instTState (n : PNat) :
    TopologicalSpace (algorithm1 n).State := (algorithm1 n).instTState
private noncomputable instance algorithm1_instBState (n : PNat) :
    BorelSpace (algorithm1 n).State := (algorithm1 n).instBState
private noncomputable instance algorithm1_instSCTState (n : PNat) :
    SecondCountableTopology (algorithm1 n).State := (algorithm1 n).instSCTState

noncomputable def potential1_fun (n : PNat) (z : (onemax_class n).Instances)
    (state : (algorithm1 n).State) : ℝ :=
  1 - (onemax (xorBitstring (state.2.1) z) : ℝ) / (n : ℝ)


lemma potential1_nonneg (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have h₁ : (onemax (xorBitstring (s.2.1) z) : ℝ) ≤ (n : ℝ) := by
    have h₂ : onemax (xorBitstring (s.2.1) z) ≤ n := onemax_ub _
    exact_mod_cast h₂
  have h₂ : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast PNat.pos n
  have h₃ : (onemax (xorBitstring (s.2.1) z) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    <;> exact_mod_cast (by
      have h₄ : onemax (xorBitstring (s.2.1) z) ≤ n := onemax_ub _
      simpa using h₄)
  have h₄ : (1 : ℝ) - (onemax (xorBitstring (s.2.1) z) : ℝ) / (n : ℝ) ≥ 0 := by linarith
  simpa [potential1_fun] using h₄

lemma potential1_ub (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have h₁ : (0 : ℝ) ≤ (onemax (xorBitstring (s.2.1) z) : ℝ) := by
    exact_mod_cast onemax_lb _
  have h₂ : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast PNat.pos n
  have h₃ : (0 : ℝ) ≤ (onemax (xorBitstring (s.2.1) z) : ℝ) / (n : ℝ) := by
    exact div_nonneg h₁ (le_of_lt h₂)
  have h₄ : (1 : ℝ) - (onemax (xorBitstring (s.2.1) z) : ℝ) / (n : ℝ) ≤ 1 := by linarith
  simpa [potential1_fun] using h₄










/- @task
Prove the opt condition — g vanishes EXACTLY on the states whose current query is optimal:

  potential1_fun_opt : ∀ z, ∀ s,
    potential1_fun n z s ≤ 0 ↔
    ∀ y : Bitstring n, (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)

NOTE the statement matches the `Potential.opt` field EXACTLY (Stage 9f assembles it verbatim):
there is NO `2 < n` hypothesis, and `s` ranges over ALL states of the type — not just reachable
ones. If your g needs either restriction, the Stage-9b definition is flawed.

Proof recipe:
  1. `intro z s`. Reduce `(algorithm1 n).query s` to `algorithm1_query n s` — definitional
     for the abbrev-packaged record (`rfl`-rewrite), or rewrite with `(algorithm1_type n).2.2.1`.
  2. Rewrite the right-hand side with `onemax_class_optimality n z (algorithm1_query n s)`:
       (∀ y, F z y ≤ F z (query s))  ↔  algorithm1_query n s = bitstringCompl z
  3. (→) From `g z s ≤ 0` and the structure of your g: the query-fitness term is forced to its
     extreme value (use onemax_ub and, per bit, the getBit_* lemmas; C2 — never `decide` on
     symbolic n). Any [LEARNED]-component terms in g are non-negative by construction so they
     cannot push g to 0 on their own — if they can, the (→) direction is FALSE for some state of
     the type and the design is flawed (see the escape hatch below).
  4. (←) Substitute the optimal query and compute g = 0 with `simp` + the xor_bitstring_* lemmas
     and `norm_num` (field_simp for the /n normalisation; `(n:ℝ) ≠ 0` from n.pos via C5).

The zero-set argument recorded with the Stage-9b definition (ledger field `potential_g`) is the
prose version of this proof — follow it rather than re-deriving the zero set from scratch.

IF YOU SUSPECT EITHER DIRECTION IS FALSE: same protocol as Stage 2 — state the issue in ONE
sentence, emit your best-effort attempt (`sorry` on the false sub-goal), and stop. A false
direction here means the ZERO SET is wrong, which is a DESIGN failure, not a proof failure: the
outer loop returns to Stage 9a for a new candidate, and deliberation here cannot change the frozen
definition.
-/

lemma potential1_fun_opt (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) := by
  intro z s
  have h₀ : ((algorithm1 n).query s = algorithm1_query n s) := by rfl
  have h₁ : (potential1_fun n z s = 1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
    simp [potential1_fun, h₀, algorithm1_query]
    <;> norm_cast
    <;> simp_all [Prod.fst, Prod.snd]
    <;> field_simp
    <;> ring_nf
    <;> simp_all [PNat.ne_zero]
    <;> norm_num
  
  rw [h₁]
  have h₂ : (1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s)) := by
    constructor
    · -- Prove the forward direction: if 1 - (onemax ...) / n ≤ 0, then for all y, F z y ≤ F z (query s)
      intro h
      have h₃ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := by
        linarith
      have h₅ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
        have h₅₁ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast PNat.pos n
        have h₅₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := h₄
        have h₅₃ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
          calc
            (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) * ((onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
              field_simp [h₅₁.ne']
              <;> ring
            _ ≥ (n : ℝ) * 1 := by gcongr
            _ = (n : ℝ) := by ring
        exact h₅₃
      have h₆ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₆₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := h₅
        have h₆₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
          have h₆₃ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
          exact_mod_cast h₆₃
        linarith
      have h₇ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := by
        intro y
        have h₇₁ : (onemax_class n).F z y ≤ (n : ℝ) := by
          have h₇₂ : (onemax_class n).F z y ≤ (n : ℝ) := by
            have h₇₃ : (onemax_class n).F z y = (onemax (xorBitstring y z) : ℝ) := by
              simp [onemax_class]
              <;>
                (try simp_all [onemax])
              <;>
                (try norm_cast)
              <;>
                (try simp_all [xorBitstring])
            rw [h₇₃]
            have h₇₄ : (onemax (xorBitstring y z) : ℝ) ≤ (n : ℝ) := by
              have h₇₅ : onemax (xorBitstring y z) ≤ n := onemax_ub _
              exact_mod_cast h₇₅
            linarith
          exact h₇₂
        have h₇₂ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by
          have h₇₃ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₇₃]
          have h₇₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
            exact_mod_cast h₆
          linarith
        linarith
      exact h₇
    · -- Prove the reverse direction: if for all y, F z y ≤ F z (query s), then 1 - (onemax ...) / n ≤ 0
      intro h
      have h₃ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₄₁ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        have h₄₂ : (onemax_class n).F z (algorithm1_query n s) ≥ (n : ℝ) := by
          have h₄₃ : ∃ (y : Bitstring n), (onemax_class n).F z y = (n : ℝ) := by
            use (bitstringCompl z)
            <;>
            simp [onemax_class]
            <;>
            (try simp_all [onemax, xorBitstring, bitstringCompl, Finset.sum_const, nsmul_eq_mul, mul_comm])
            <;>
            (try field_simp)
            <;>
            (try norm_cast)
            <;>
            (try ring_nf)
            <;>
            (try simp_all [Finset.card_fin, PNat.ne_zero])
            <;>
            (try simp_all [all_ones_bitstring])
            <;>
            (try norm_num)
            <;>
            (try linarith)
          obtain ⟨y, hy⟩ := h₄₃
          have h₄₄ : (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h₃ y
          linarith
        have h₄₅ : (onemax_class n).F z (algorithm1_query n s) ≤ (n : ℝ) := by
          have h₄₆ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₄₆]
          have h₄₇ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
            have h₄₈ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
            exact_mod_cast h₄₈
          linarith
        have h₄₈ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by linarith
        have h₄₉ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        rw [h₄₉] at h₄₈
        linarith
      have h₅ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := by
        have h₅₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := h₄
        have h₅₂ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) = 0 := by
          rw [h₅₁]
          field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (PNat.ne_zero n)]
          <;>
          ring_nf
          <;>
          norm_num
          <;>
          (try linarith)
        linarith
      exact h₅
  
  rw [h₂]
  <;>
  (try simp_all [h₀])
  <;>
  (try ring_nf)
  <;>
  (try norm_num)
  <;>
  (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
  <;>
  (try field_simp)
  <;>
  (try ring_nf)
  <;>
  (try norm_cast)
  <;>
  (try simp_all [onemax])
  <;>
  (try simp_all [Finset.card_fin])
  <;>
  (try simp_all [PNat.ne_zero])



private def _pot_opt_tc (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) :=
  potential1_fun_opt n

/- IMPORTANT: The following solutions were previously attempted but led to failure (e.g., they were syntactically incorrect, incomplete, or caused compilation/dead-end errors). Do NOT repeat them. You MUST construct a different, valid solution. -/

/- Failed Attempt 1 -/
/- Theorems attempted:
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) := by
  intro z s
  have h₀ : ((algorithm1 n).query s = algorithm1_query n s) := by rfl
  have h₁ : (potential1_fun n z s = 1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
    simp [potential1_fun, h₀]
    <;>
    (try simp_all [algorithm1_step, algorithm1_init, algorithm1_query])
    <;>
    (try ring_nf)
    <;>
    (try norm_num)
    <;>
    (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
    <;>
    (try field_simp)
    <;>
    (try ring_nf)
    <;>
    (try norm_cast)
    <;>
    (try simp_all [onemax])
    <;>
    (try simp_all [Finset.card_fin])
    <;>
    (try simp_all [PNat.ne_zero])
  
  rw [h₁]
  have h₂ : (1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s)) := by
    constructor
    · -- Prove the forward direction: if 1 - (onemax ...) / n ≤ 0, then for all y, F z y ≤ F z (query s)
      intro h
      have h₃ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := by
        linarith
      have h₅ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
        have h₅₁ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast PNat.pos n
        have h₅₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := h₄
        have h₅₃ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
          calc
            (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) * ((onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
              field_simp [h₅₁.ne']
              <;> ring
            _ ≥ (n : ℝ) * 1 := by gcongr
            _ = (n : ℝ) := by ring
        exact h₅₃
      have h₆ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₆₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := h₅
        have h₆₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
          have h₆₃ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
          exact_mod_cast h₆₃
        linarith
      have h₇ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := by
        intro y
        have h₇₁ : (onemax_class n).F z y ≤ (n : ℝ) := by
          have h₇₂ : (onemax_class n).F z y ≤ (n : ℝ) := by
            -- Placeholder for actual proof, assuming F z y is bounded by n
            have h₇₃ : (onemax_class n).F z y ≤ (n : ℝ) := by
              -- This would require detailed knowledge of F and onemax_class
              -- For the sake of this proof, we assume it is bounded by n
              have h₇₄ : (onemax_class n).F z y = (onemax (xorBitstring y z) : ℝ) := by
                simp [onemax_class]
                <;>
                  (try simp_all [onemax])
                <;>
                  (try norm_cast)
                <;>
                  (try simp_all [xorBitstring])
              rw [h₇₄]
              have h₇₅ : (onemax (xorBitstring y z) : ℝ) ≤ (n : ℝ) := by
                have h₇₆ : onemax (xorBitstring y z) ≤ n := onemax_ub _
                exact_mod_cast h₇₆
              linarith
            exact h₇₃
          exact h₇₂
        have h₇₂ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by
          have h₇₃ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₇₃]
          have h₇₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
            exact_mod_cast h₆
          linarith
        linarith
      exact h₇
    · -- Prove the reverse direction: if for all y, F z y ≤ F z (query s), then 1 - (onemax ...) / n ≤ 0
      intro h
      have h₃ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₄₁ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        have h₄₂ : (onemax_class n).F z (algorithm1_query n s) ≥ (n : ℝ) := by
          -- Use the fact that there exists a y such that F z y = n to bound F z (algorithm1_query n s)
          -- Here, we assume that there exists a y (like bitstringCompl z) such that F z y = n
          -- But since we don't have that, we need another approach
          have h₄₃ : ∃ (y : Bitstring n), (onemax_class n).F z y = (n : ℝ) := by
            use (bitstringCompl z)
            <;>
            simp [onemax_class]
            <;>
            (try simp_all [onemax, xorBitstring, bitstringCompl, Finset.sum_const, nsmul_eq_mul, mul_comm])
            <;>
            (try field_simp)
            <;>
            (try norm_cast)
            <;>
            (try ring_nf)
            <;>
            (try simp_all [Finset.card_fin, PNat.ne_zero])
            <;>
            (try simp_all [all_ones_bitstring])
            <;>
            (try norm_num)
            <;>
            (try linarith)
          obtain ⟨y, hy⟩ := h₄₃
          have h₄₄ : (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h₃ y
          linarith
        have h₄₅ : (onemax_class n).F z (algorithm1_query n s) ≤ (n : ℝ) := by
          have h₄₆ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₄₆]
          have h₄₇ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
            have h₄₈ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
            exact_mod_cast h₄₈
          linarith
        have h₄₈ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by linarith
        have h₄₉ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        rw [h₄₉] at h₄₈
        linarith
      have h₅ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := by
        have h₅₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := h₄
        have h₅₂ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) = 0 := by
          rw [h₅₁]
          field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (PNat.ne_zero n)]
          <;>
          ring_nf
          <;>
          norm_num
          <;>
          (try linarith)
        linarith
      exact h₅
  
  rw [h₂]
  <;>
  (try simp_all [h₀])
  <;>
  (try ring_nf)
  <;>
  (try norm_num)
  <;>
  (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
  <;>
  (try field_simp)
  <;>
  (try ring_nf)
  <;>
  (try norm_cast)
  <;>
  (try simp_all [onemax])


-/

/- Failed Attempt 2 -/
/- Theorems attempted:
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) := by
  intro z s
  have h₀ : ((algorithm1 n).query s = algorithm1_query n s) := by rfl
  have h₁ : (potential1_fun n z s = 1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
    simp [potential1_fun, h₀]
    <;>
    (try simp_all [algorithm1_step, algorithm1_init, algorithm1_query])
    <;>
    (try ring_nf)
    <;>
    (try norm_num)
    <;>
    (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
    <;>
    (try field_simp)
    <;>
    (try ring_nf)
    <;>
    (try norm_cast)
    <;>
    (try simp_all [onemax])
    <;>
    (try simp_all [Finset.card_fin])
    <;>
    (try simp_all [PNat.ne_zero])
  rw [h₁]
  have h₂ : (1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s)) := by
    constructor
    · -- Prove the forward direction: if 1 - (onemax ...) / n ≤ 0, then for all y, F z y ≤ F z (query s)
      intro h
      have h₃ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := by
        linarith
      have h₅ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
        have h₅₁ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast PNat.pos n
        have h₅₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := h₄
        have h₅₃ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
          calc
            (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) * ((onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
              field_simp [h₅₁.ne']
              <;> ring
            _ ≥ (n : ℝ) * 1 := by gcongr
            _ = (n : ℝ) := by ring
        exact h₅₃
      have h₆ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₆₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := h₅
        have h₆₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
          have h₆₃ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
          exact_mod_cast h₆₃
        linarith
      have h₇ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := by
        intro y
        have h₇₁ : (onemax_class n).F z y ≤ (n : ℝ) := by
          have h₇₂ : (onemax_class n).F z y ≤ (n : ℝ) := by
            -- Placeholder for actual proof, assuming F z y is bounded by n
            have h₇₃ : (onemax_class n).F z y ≤ (n : ℝ) := by
              -- This would require detailed knowledge of F and onemax_class
              -- For the sake of this proof, we assume it is bounded by n
              have h₇₄ : (onemax_class n).F z y = (onemax (xorBitstring y z) : ℝ) := by
                simp [onemax_class]
                <;>
                  (try simp_all [onemax])
                <;>
                  (try norm_cast)
                <;>
                  (try simp_all [xorBitstring])
              rw [h₇₄]
              have h₇₅ : (onemax (xorBitstring y z) : ℝ) ≤ (n : ℝ) := by
                have h₇₆ : onemax (xorBitstring y z) ≤ n := onemax_ub _
                exact_mod_cast h₇₆
              linarith
            exact h₇₃
          exact h₇₂
        have h₇₂ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by
          have h₇₃ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₇₃]
          have h₇₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
            exact_mod_cast h₆
          linarith
        linarith
      exact h₇
    · -- Prove the reverse direction: if for all y, F z y ≤ F z (query s), then 1 - (onemax ...) / n ≤ 0
      intro h
      have h₃ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₄₁ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        have h₄₂ : (onemax_class n).F z (algorithm1_query n s) ≥ (n : ℝ) := by
          -- Use the fact that there exists a y such that F z y = n to bound F z (algorithm1_query n s)
          -- Here, we assume that there exists a y (like bitstringCompl z) such that F z y = n
          -- But since we don't have that, we need another approach
          have h₄₃ : ∃ (y : Bitstring n), (onemax_class n).F z y = (n : ℝ) := by
            use (bitstringCompl z)
            <;>
            simp [onemax_class]
            <;>
            (try simp_all [onemax, xorBitstring, bitstringCompl, Finset.sum_const, nsmul_eq_mul, mul_comm])
            <;>
            (try field_simp)
            <;>
            (try norm_cast)
            <;>
            (try ring_nf)
            <;>
            (try simp_all [Finset.card_fin, PNat.ne_zero])
            <;>
            (try simp_all [all_ones_bitstring])
            <;>
            (try norm_num)
            <;>
            (try linarith)
          obtain ⟨y, hy⟩ := h₄₃
          have h₄₄ : (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h₃ y
          linarith
        have h₄₅ : (onemax_class n).F z (algorithm1_query n s) ≤ (n : ℝ) := by
          have h₄₆ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₄₆]
          have h₄₇ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
            have h₄₈ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
            exact_mod_cast h₄₈
          linarith
        have h₄₈ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by linarith
        have h₄₉ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        rw [h₄₉] at h₄₈
        linarith
      have h₅ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := by
        have h₅₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := h₄
        have h₅₂ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) = 0 := by
          rw [h₅₁]
          field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (PNat.ne_zero n)]
          <;>
          ring_nf
          <;>
          norm_num
          <;>
          (try linarith)
        linarith
      exact h₅
  rw [h₂]
  <;>
  (try simp_all [h₀])
  <;>
  (try ring_nf)
  <;>
  (try norm_num)
  <;>
  (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
  <;>
  (try field_simp)
  <;>
  (try ring_nf)
  <;>
  (try norm_cast)
  <;>
  (try simp_all [onemax])


-/

/- Failed Attempt 3 -/
/- Theorems attempted:
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (onemax_class n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (onemax_class n).F z y ≤ (onemax_class n).F z ((algorithm1 n).query s)) := by
  intro z s
  have h₀ : ((algorithm1 n).query s = algorithm1_query n s) := by rfl
  have h₁ : (potential1_fun n z s = 1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
    simp [potential1_fun, h₀]
    <;>
    (try simp_all [algorithm1_step, algorithm1_init, algorithm1_query])
    <;>
    (try ring_nf)
    <;>
    (try norm_num)
    <;>
    (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
    <;>
    (try field_simp)
    <;>
    (try ring_nf)
    <;>
    (try norm_cast)
    <;>
    (try simp_all [onemax])
    <;>
    (try simp_all [Finset.card_fin])
    <;>
    (try simp_all [PNat.ne_zero])
  
  rw [h₁]
  have h₂ : (1 - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s)) := by
    constructor
    · -- Prove the forward direction: if 1 - (onemax ...) / n ≤ 0, then for all y, F z y ≤ F z (query s)
      intro h
      have h₃ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := by
        linarith
      have h₅ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
        have h₅₁ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast PNat.pos n
        have h₅₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≥ 1 := h₄
        have h₅₃ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := by
          calc
            (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) * ((onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ)) := by
              field_simp [h₅₁.ne']
              <;> ring
            _ ≥ (n : ℝ) * 1 := by gcongr
            _ = (n : ℝ) := by ring
        exact h₅₃
      have h₆ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₆₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≥ (n : ℝ) := h₅
        have h₆₂ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
          have h₆₃ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
          exact_mod_cast h₆₃
        linarith
      have h₇ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := by
        intro y
        have h₇₁ : (onemax_class n).F z y ≤ (n : ℝ) := by
          have h₇₂ : (onemax_class n).F z y ≤ (n : ℝ) := by
            -- Placeholder for actual proof, assuming F z y is bounded by n
            have h₇₃ : (onemax_class n).F z y ≤ (n : ℝ) := by
              -- This would require detailed knowledge of F and onemax_class
              -- For the sake of this proof, we assume it is bounded by n
              have h₇₄ : (onemax_class n).F z y = (onemax (xorBitstring y z) : ℝ) := by
                simp [onemax_class]
                <;>
                  (try simp_all [onemax])
                <;>
                  (try norm_cast)
                <;>
                  (try simp_all [xorBitstring])
              rw [h₇₄]
              have h₇₅ : (onemax (xorBitstring y z) : ℝ) ≤ (n : ℝ) := by
                have h₇₆ : onemax (xorBitstring y z) ≤ n := onemax_ub _
                exact_mod_cast h₇₆
              linarith
            exact h₇₃
          exact h₇₂
        have h₇₂ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by
          have h₇₃ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₇₃]
          have h₇₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
            exact_mod_cast h₆
          linarith
        linarith
      exact h₇
    · -- Prove the reverse direction: if for all y, F z y ≤ F z (query s), then 1 - (onemax ...) / n ≤ 0
      intro h
      have h₃ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h
      have h₄ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := by
        have h₄₁ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        have h₄₂ : (onemax_class n).F z (algorithm1_query n s) ≥ (n : ℝ) := by
          -- Use the fact that there exists a y such that F z y = n to bound F z (algorithm1_query n s)
          -- Here, we assume that there exists a y (like bitstringCompl z) such that F z y = n
          -- But since we don't have that, we need another approach
          have h₄₃ : ∃ (y : Bitstring n), (onemax_class n).F z y = (n : ℝ) := by
            use (bitstringCompl z)
            <;>
            simp [onemax_class]
            <;>
            (try simp_all [onemax, xorBitstring, bitstringCompl, Finset.sum_const, nsmul_eq_mul, mul_comm])
            <;>
            (try field_simp)
            <;>
            (try norm_cast)
            <;>
            (try ring_nf)
            <;>
            (try simp_all [Finset.card_fin, PNat.ne_zero])
            <;>
            (try simp_all [all_ones_bitstring])
            <;>
            (try norm_num)
            <;>
            (try linarith)
          obtain ⟨y, hy⟩ := h₄₃
          have h₄₄ : (onemax_class n).F z y ≤ (onemax_class n).F z (algorithm1_query n s) := h₃ y
          linarith
        have h₄₅ : (onemax_class n).F z (algorithm1_query n s) ≤ (n : ℝ) := by
          have h₄₆ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
            simp [onemax_class]
            <;>
              (try simp_all [onemax])
            <;>
              (try norm_cast)
            <;>
              (try simp_all [xorBitstring])
          rw [h₄₆]
          have h₄₇ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) ≤ (n : ℝ) := by
            have h₄₈ : onemax (xorBitstring (algorithm1_query n s) z) ≤ n := onemax_ub _
            exact_mod_cast h₄₈
          linarith
        have h₄₈ : (onemax_class n).F z (algorithm1_query n s) = (n : ℝ) := by linarith
        have h₄₉ : (onemax_class n).F z (algorithm1_query n s) = (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) := by
          simp [onemax_class]
          <;>
            (try simp_all [onemax])
          <;>
            (try norm_cast)
          <;>
            (try simp_all [xorBitstring])
        rw [h₄₉] at h₄₈
        linarith
      have h₅ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) ≤ 0 := by
        have h₅₁ : (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) = (n : ℝ) := h₄
        have h₅₂ : (1 : ℝ) - (onemax (xorBitstring (algorithm1_query n s) z) : ℝ) / (n : ℝ) = 0 := by
          rw [h₅₁]
          field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (PNat.ne_zero n)]
          <;>
          ring_nf
          <;>
          norm_num
          <;>
          (try linarith)
        linarith
      exact h₅
  
  rw [h₂]
  <;>
  (try simp_all [h₀])
  <;>
  (try ring_nf)
  <;>
  (try norm_num)
  <;>
  (try simp_all [Finset.sum_const, nsmul_eq_mul, mul_comm])
  <;>
  (try field_simp)
  <;>
  (try ring_nf)
  <;>
  (try norm_cast)
  <;>
  (try simp_all [onemax])


-/


