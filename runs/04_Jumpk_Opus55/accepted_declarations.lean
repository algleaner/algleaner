-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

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