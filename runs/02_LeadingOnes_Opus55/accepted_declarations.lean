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
  let rate : ENNReal := ENNReal.ofReal (1 / (max current_best_fitness 0 + 2))
  let mask := rand_bits_of_rand2_vec n (fun _ => rate) rand
  let nextQuery := xorBitstring current_best mask
  (nextQuery, true, current_best, current_best_fitness)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  have hx : Measurable (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2) :=
    measurable_of_countable _
  obtain ⟨sel, hsel_eq⟩ : ∃ sel : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n × ℝ,
      sel = fun p => if p.2.1.2.1 = true then
        (if p.2.2 ≥ p.2.1.2.2.2 then (p.2.1.1, p.2.2) else (p.2.1.2.2.1, p.2.1.2.2.2))
        else (p.2.1.1, p.2.2) := ⟨_, rfl⟩
  have hsel : Measurable sel := by
    rw [hsel_eq]
    first
      | (refine Measurable.ite ?_ ?_ ?_
         · exact measurableSet_eq_fun (by measurable_proj) measurable_const
         · refine Measurable.ite ?_ ?_ ?_
           · exact measurableSet_le (by measurable_proj) (by measurable_proj)
           · exact Measurable.prod_mk (by measurable_proj) (by measurable_proj)
           · exact Measurable.prod_mk (by measurable_proj) (by measurable_proj)
         · exact Measurable.prod_mk (by measurable_proj) (by measurable_proj))
      | (measurable_tuple; all_goals measurable_proj)
  have heq : algorithm1_step n = fun p =>
      (xorBitstring (sel p).1
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max (sel p).2 0 + 2))) p.1),
       true, (sel p).1, (sel p).2) := by
    subst hsel_eq
    funext p
    obtain ⟨r, ⟨x', b, x, fx⟩, f⟩ := p
    cases b <;> rfl
  rw [heq]
  refine Measurable.prod_mk ?_ (Measurable.prod_mk measurable_const
    ((measurable_fst.comp hsel).prod_mk (measurable_snd.comp hsel)))
  refine hx.comp (Measurable.prod_mk (measurable_fst.comp hsel) ?_)
  refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_fst
  refine measurable_pi_lambda _ (fun _ => ?_)
  exact ENNReal.measurable_ofReal.comp
    (measurable_const.div (((measurable_snd.comp hsel).max measurable_const).add_const 2))

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have hrate : ∀ c : ℝ, ENNReal.ofReal (1 / (max c 0 + 2)) < 1 := by
    intro c
    rw [ENNReal.ofReal_lt_one]
    have h : (0:ℝ) ≤ max c 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  have hqs : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool)
      (bx : Bitstring n) (fx f : ℝ),
      algorithm1_query n (algorithm1_step n (rand, (q, b, bx, fx), f)) =
        xorBitstring (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).1
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
            (1 / (max (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).2 0 + 2)))
            rand) := by
    intro rand q b bx fx f
    cases b <;> rfl
  obtain ⟨q, b, bx, fx⟩ := state
  refine ⟨rand_of_bitstring n (xorBitstring
    (if b = true then (if (0:ℝ) ≥ fx then (q, (0:ℝ)) else (bx, fx)) else (q, (0:ℝ))).1 x), 0, ?_⟩
  rw [hqs]
  first
    | rw [rand_inverse_vec n _ (fun _ => hrate _)]
    | (rw [rand_inverse_vec]; intro _; exact hrate _)
  first
    | exact xor_bitstring_xxy ..
    | simp [xor_bitstring_xxy]

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  have hrate : ∀ c : ℝ, ENNReal.ofReal (1 / (max c 0 + 2)) < 1 := by
    intro c
    rw [ENNReal.ofReal_lt_one]
    have h : (0:ℝ) ≤ max c 0 := le_max_right _ _
    rw [div_lt_one (by linarith)]
    linarith
  have hqs : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool)
      (bx : Bitstring n) (fx f : ℝ),
      algorithm1_query n (algorithm1_step n (rand, (q, b, bx, fx), f)) =
        xorBitstring (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).1
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
            (1 / (max (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).2 0 + 2)))
            rand) := by
    intro rand q b bx fx f
    cases b <;> rfl
  intro state _ f
  obtain ⟨q, b, bx, fx⟩ := state
  refine ⟨rand_of_bitstring n (xorBitstring
      (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).1 (all_zeros_bitstring n)),
    rand_of_bitstring n (xorBitstring
      (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).1 (all_ones_bitstring n)),
    ?_⟩
  rw [hqs, hqs]
  first
    | rw [rand_inverse_vec n _ (fun _ => hrate _), rand_inverse_vec n _ (fun _ => hrate _)]
    | (rw [rand_inverse_vec, rand_inverse_vec] <;> first | (intro _; exact hrate _) | skip)
  rw [xor_bitstring_xxy, xor_bitstring_xxy]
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
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ → Set.Icc (0:ℝ) 1, ∀ i, (r0 i : ℝ) = 0 :=
    ⟨fun _ => ⟨0, by norm_num⟩, fun _ => rfl⟩
  refine not_rs_corollary1 n (algorithm1_init n r0) (ReachableState.base r0) ?_
  intro h
  have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
  simp only at h0
  rw [getBit_all_zeros] at h0
  change getBit (xorBitstring (rand_bits_of_rand2 n (1/2) r0)
    (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max (0:ℝ) 0 + 2))) rand_const_one))
    ⟨0, n.pos⟩ = false at h0
  rw [rand_bits_of_rand2_vec_const, getBit_xorBitstring] at h0
  unfold rand_bits_of_rand2 at h0
  rw [getBit_ofFn, getBit_ofFn] at h0
  have hhalf : ((1:ENNReal) / 2).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div]; simp
  have hrt : (ENNReal.ofReal (1 / (max (0:ℝ) 0 + 2))).toReal = 1 / 2 := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hone : ((rand_const_one 0 : Set.Icc (0:ℝ) 1) : ℝ) = 1 := rfl
  simp only [hhalf, hrt, hr0, rand_const_one] at h0
  norm_num at h0

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hqs : ∀ (rand : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (b : Bool)
      (bx : Bitstring n) (fx f : ℝ),
      algorithm1_query n (algorithm1_step n (rand, (q, b, bx, fx), f)) =
        xorBitstring (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).1
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
            (1 / (max (if b = true then (if f ≥ fx then (q, f) else (bx, fx)) else (q, f)).2 0 + 2)))
            rand) := by
    intro rand q b bx fx f
    cases b <;> rfl
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ → Set.Icc (0:ℝ) 1, ∀ i, (r0 i : ℝ) = 0 :=
    ⟨fun _ => ⟨0, by norm_num⟩, fun _ => rfl⟩
  obtain ⟨rq, hrq⟩ : ∃ rq : ℕ → Set.Icc (0:ℝ) 1, ∀ i, (rq i : ℝ) = 1 / 4 :=
    ⟨fun _ => ⟨1 / 4, by norm_num, by norm_num⟩, fun _ => rfl⟩
  have hs1 : ∀ fi : ℝ, algorithm1_step n (r0, algorithm1_init n r0, fi) =
      (xorBitstring (rand_bits_of_rand2 n (1/2) r0)
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (max fi 0 + 2))) r0),
       true, rand_bits_of_rand2 n (1/2) r0, fi) := fun fi => rfl
  refine ⟨algorithm1_init n r0, ReachableState.base r0, r0, rq, 0, 10, -1, ?_⟩
  rw [hs1, hs1, hqs, hqs]
  have c1 : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  have c2 : ¬ ((-1:ℝ) ≥ 10) := by norm_num
  simp only [↓reduceIte, if_neg c1, if_neg c2]
  intro h
  have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
  simp only [rand_bits_of_rand2_vec_const, getBit_xorBitstring] at h0
  unfold rand_bits_of_rand2 at h0
  simp only [getBit_ofFn] at h0
  have hhalf : ((1:ENNReal) / 2).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div]; simp
  have hrt1 : (ENNReal.ofReal (1 / (max (0:ℝ) 0 + 2))).toReal = 1 / 2 := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hrt2 : (ENNReal.ofReal (1 / (max (10:ℝ) 0 + 2))).toReal = 1 / 12 := by
    rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num
  simp only [hhalf, hrt1, hrt2, hr0, hrq] at h0
  norm_num at h0

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_ones_bitstring n, 0),
          (all_zeros_bitstring n, false, all_ones_bitstring n, 0), rfl, ?_⟩
  intro h
  have := congrArg (fun s : Alg1State n => s.2.1) h
  simp at this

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
-- /- potential_proposals
-- 
-- Notation. F := (problemClass n).F z (so F x = value_v n (permBitstring z.val.p (xorBitstring x z.val.z))).
-- A state is s = (q, isInit, best, fbest). Write
--    M z s := if isInit = true then max (F q) (F best) else F q
-- ("the best TRUE fitness known once the current query is taken into account"; it reads F best, not
-- the stored fbest, so it is meaningful for every state of the type; on ReachableWith-states with
-- isInit = true the invariant fbest = F best holds, so M z s = F(cb) where cb is the point the step
-- selects as the new XOR reference point).
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────
-- CANDIDATE 1 (gap of the best-known fitness, with an exact-optimum override)
--   g z s = if q = bitstringCompl z.val.z then 0 else ((n:ℝ) + 1 − M z s) / ((n:ℝ) + 1)
--   state components read: q (query), isInit, best [LEARNED] (through F best).
--   R1 OPT-IFF (zero set = "query is fitness-maximal"):
--     (→) if g z s ≤ 0 then the guard must be true (the else-branch is ≥ 1/(n+1) > 0 because
--         M z s ≤ n, as 0 ≤ F ≤ n), so q = bitstringCompl z.val.z, which is optimal by obj_optimality.
--     (←) if q is optimal then q = bitstringCompl z.val.z by obj_optimality (→ direction), so the
--         guard fires and g = 0.
--     Holds for every state of the type and every n ≥ 1 (no reachability, no 2 < n needed).
--   R2 BOUNDS: F x = value_v … is a sum of n products of bool_to_real values in {0,1}, so
--     0 ≤ F x ≤ n (Finset.prod_nonneg / Finset.prod_le_one with bool_to_real_nonneg /
--     bool_to_real_le_one, and the sum of n terms ≤ 1). Hence 0 ≤ M ≤ n, and the else-branch lies in
--     [1/(n+1), 1]; the then-branch is 0.
--   R3 MEASURABILITY STYLE: one guard `q = c` (equality of Bitstring values — countable type, the
--     `ite_eq_countable` / measurableSet singleton shape), one Bool guard on isInit, `max`, real
--     arithmetic, and two leaves `F (projection)` closed by ((problemClass n).measurable z).comp
--     (projection). Leaves: Measurable fun s => F s.1, Measurable fun s => F s.2.2.1.
--   R4 DRIFT: the step sets cb := better of (q, best) (true fitness, by the invariant), rate
--     r = 1/(F cb + 2), next query = cb XOR mask. With m := F cb = number of leading correct
--     positions of cb in the hidden order p:
--       · g never increases on reachable non-optimal states: the new state has isInit = true and
--         M(s') = max(F q', F cb) ≥ F cb = M(s)  ⇒ Worsen = BigWorsen = ∅.
--       · Good draws: mask leaves the m correct leading positions untouched and flips the (m+1)-st
--         (probability r(1−r)^m, a randBox event), which gives F q' ≥ m+1, so g drops by ≥ 1/(n+1).
--         If cb is already optimal (m = n) but q is not (g = 1/(n+1)), the all-zero mask
--         (probability (1−r)^n) makes q' optimal and g drops to 0.
--       · r(1−r)^m with r = 1/(m+2) is ≥ 2/(m+2)^2 ≥ 2/(n+1)^2 (Bernoulli), and (1−r)^n ≥ 2/(n+2).
--     Order: ε ≈ 1/n per improving step, p ≈ 1/n² (provable) / 1/(en) (true) — polynomial, not 2⁻ⁿ.
--   R5 FINE-GRAINED: on problemWitness n (F = value_v), the state
--     (flipBit (all_zeros_bitstring n) ⟨0,n.pos⟩, false, all_zeros_bitstring n, 0) has F q = 1
--     (obj_witness_F_flip_zero) and q ≠ all_ones = bitstringCompl all_zeros for n ≥ 2, so
--     g = n/(n+1) ∈ (0,1).
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────
-- Critique of candidate 1: sound on R1–R5. Its weakest point is that the override guard names the
-- unique optimum (bitstringCompl z) — fine for this run (obj_optimality is supplied), but not
-- problem-independent; and the drop ε = 1/(n+1) is uniform, so the potential does not reward the
-- cheaper early improvements.
-- 
-- CANDIDATE 2 (fitness-maximality guard instead of a named optimum)
--   g z s = if F q ≥ n then 0 else ((n:ℝ) + 1 − M z s) / ((n:ℝ) + 1)
--   state components read: q, isInit, best [LEARNED].
--   R1: (→) g ≤ 0 forces F q ≥ n, and F ≤ n everywhere, so F y ≤ n ≤ F q for all y — optimal
--       (problem-independent argument given the range fact). (←) optimal ⇒ F q ≥ F(bitstringCompl z)
--       = n, which requires proving F(bitstringCompl z) = n (xor_complement + permBitstring of all-ones
--       + value_v of all-ones = n) — NOT supplied, must be proved.
--   R2: as candidate 1. R3: real guard `F q ≥ n` (ite_ge) instead of a countable equality.
--   R4: identical to candidate 1 (same else-branch). R5: same witness state.
--   Extra proof cost: value_v (all_ones) = n and the ≥ n ⇒ optimal argument.
-- 
-- ────────────────────────────────────────────────────────────────────────────────────────────
-- Critique of candidates 1–2: both read the query only through the guard and otherwise track the
-- best-known fitness, which is exactly what the elitist update drives down. A structurally different
-- alternative is to read ONLY the query:
-- CANDIDATE 3 (query-only gap)
--   g z s = (n − F q) / n
--   R1: g ≤ 0 ⇔ F q ≥ n ⇔ optimal (needs value_v(all_ones) = n as in cand. 2). R2: 0 ≤ F ≤ n.
--   R3: trivially measurable. R5: flipBit witness gives (n−1)/n.
--   R4: FAILS in practice — q' is a fresh random perturbation of cb, and a mutation that destroys
--   one of the m leading positions (probability ≈ m·r ≈ constant) increases g by up to m/n, so
--   Worsen has mass Θ(1) ≫ p/2 and BigWorsen mass ≫ ε·p/4. Rejected on drift.
-- 
-- RANKED SHORTLIST
--   1. Candidate 1 — passes R1–R5; opt-iff is a one-line consequence of obj_optimality and the
--      range fact 0 ≤ F ≤ n; Worsen = BigWorsen = ∅ by elitism; ε = 1/(n+1).
--   2. Candidate 2 — same drift, problem-independent guard, but needs the extra fact
--      F(bitstringCompl z) = n.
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
  if state.1 = bitstringCompl z.val.z then 0
  else ((n:ℝ) + 1 -
    (if state.2.1 = true then
      max ((problemClass n).F z state.1) ((problemClass n).F z state.2.2.1)
     else (problemClass n).F z state.1)) / ((n:ℝ) + 1)
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm : max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) ≤ n := max_le a1 b1
  unfold potential1_fun
  split_ifs
  all_goals first
    | exact div_nonneg (by linarith) hn.le
    | exact le_refl _
    | simp

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm0 : 0 ≤ max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) :=
    le_max_of_le_left a0
  unfold potential1_fun
  split_ifs
  all_goals first
    | (rw [div_le_one hn]; linarith)
    | exact zero_le_one
    | simp

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  show _ ↔ ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  rw [obj_optimality]
  obtain ⟨a0, a1⟩ := hF s.1
  obtain ⟨b0, b1⟩ := hF s.2.2.1
  have hm : max ((problemClass n).F z s.1) ((problemClass n).F z s.2.2.1) ≤ n := max_le a1 b1
  unfold potential1_fun
  constructor
  · intro h
    by_contra hne
    rw [if_neg hne] at h
    first
      | rw [div_le_iff₀ hn] at h
      | rw [div_le_iff hn] at h
    split_ifs at h <;> linarith
  · intro h
    rw [if_pos h]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  have h2n : (2:ℕ) ≤ (n:ℕ) := by exact_mod_cast hn
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0), ?_⟩
  have hne : flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩ ≠ bitstringCompl (problemWitness n).val.z := by
    intro h
    have h2 : xorBitstring (bitstringCompl (problemWitness n).val.z) (problemWitness n).val.z
        = all_ones_bitstring n := xor_complement ..
    rw [← h] at h2
    have h3 : (problemWitness n).val.z = all_zeros_bitstring n := rfl
    rw [h3, xor_bitstring_all_zeros] at h2
    have h4 := congrArg (fun y => getBit y ⟨1, by omega⟩) h2
    simp only at h4
    have hij : (⟨0, n.pos⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro hh
      rw [Fin.ext_iff] at hh
      simp at hh
    rw [getBit_flipBit_ne _ _ _ hij, getBit_all_zeros, getBit_all_ones] at h4
    exact Bool.false_ne_true h4
  have hF1 : (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) = 1 :=
    obj_witness_F_flip_zero n
  have hn0 : (0:ℝ) < n := by positivity
  unfold potential1_fun
  simp only [hne, ↓reduceIte, Bool.false_eq_true, hF1]
  constructor
  · apply div_pos <;> linarith
  · rw [div_lt_one (by linarith)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  have hFm : Measurable ((problemClass n).F z) := (problemClass n).measurable z
  unfold potential1_fun
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurable_fst (measurableSet_singleton _)
  · refine Measurable.div_const ?_ _
    refine Measurable.sub measurable_const ?_
    refine Measurable.ite ?_ ?_ ?_
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact (hFm.comp measurable_fst).max
        (hFm.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    · exact hFm.comp measurable_fst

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
-- /- drift_design
-- 
-- Notation: F := (problemClass n).F z. s = (q, b, bx, fx). The step (with the true fitness f = F q)
-- selects cb := if b then (if F q ≥ fx then q else bx) else q, fcb := the matching fitness,
-- r := ENNReal.ofReal (1/(max fcb 0 + 2)), mask := rand_bits_of_rand2_vec n (fun _ => r) u,
-- x' := xorBitstring cb mask, and returns s' = (x', true, cb, fcb).
-- INVARIANT (ReachableWith, proved by induction on the ReachableWith derivation): b = true → fx = F bx.
-- Consequences on reachable states: fcb = F cb, 0 ≤ fcb ≤ n, r.toReal = 1/(F cb + 2) ∈ [1/(n+2), 1/2],
-- and M z s = F cb where M z s := if b then max (F q) (F bx) else F q.
-- Write y := permBitstring z.p (xorBitstring cb z.z) (bit j of y = "position p j of cb is correct").
-- 
-- 1. RECALL
--    g z s = if q = bitstringCompl z.val.z then 0 else ((n:ℝ) + 1 − M z s)/((n:ℝ) + 1).
--    [LEARNED] component read: best (s.2.2.1) via F best, together with the query q.
--    Sampler: per-bit rand_bits_of_rand2_vec n (fun _ => r) (constant vector), XORed onto cb.
-- 
-- 2. GOOD SET AND ε1
--    Good1 n z s = {u | potential1_fun n z (algorithm1_step n (u, s, F (algorithm1_query n s)))
--                         ≤ potential1_fun n z s − ε1 n}
--    ε1 n = 1/((n:ℝ) + 1).
--    Pointwise obligation (10f) holds by definition of the set (membership IS the inequality).
--    The content moves to the mass bound (10h), via a combinatorial SUBSET B(s) ⊆ Good1 n z s:
--      Let k := the first index (in the order of y) with y_k = false, or k := n if y = all ones.
--      B(s) := randBox I pr bb with I := {(p j : ℕ) | j : Fin n, j ≤ k} (all positions if k = n),
--      pr ≡ r.toReal, bb i := (i = p k) — i.e. "mask bit at p j is 0 for every j < k and 1 at p k".
--    Why B(s) ⊆ Good1 n z s for reachable s with g s > 0 (so q ≠ bitstringCompl z and
--    g s = (n+1−F cb)/(n+1)): bit j of the new pattern y' = permBitstring p (xorBitstring x' z) is
--    xor y_j (mask (p j)), so y'_j = true for all j ≤ k.
--      · k < n: value_v y' ≥ k+1 (the first k+1 prefix products are 1), and value_v y ≤ k (every
--        prefix product with index ≥ k contains the factor y_k = 0), so F x' ≥ F cb + 1 and
--        g s' ≤ (n+1 − max(F x', F cb))/(n+1) ≤ g s − 1/(n+1).
--      · k = n (cb already optimal, the case q non-optimal but best optimal): mask = 0 on every
--        position, x' = cb, y' = all ones, so xorBitstring x' z = all ones (permBitstring_eq_all_ones_iff)
--        hence x' = bitstringCompl z (xor_complement + xor_bitstring_reduce) and g s' = 0
--        ≤ g s − 1/(n+1) because g s ≥ 1/(n+1) (F cb ≤ n).
--    WORST CASE: every reachable non-optimal state drops by exactly ≥ 1/(n+1) on B(s); no state is
--    worse (ε is uniform).
-- 
-- 3. pGood1
--    pGood1 n = 1/((n:ℝ) + 2)^2.
--    P[u ∈ B(s)] = ∏_{i ∈ I} (if bb i then r else 1 − r) (rand_unif3's third component, h_rand.2.2)
--      = r·(1−r)^k (k < n)   or   (1−r)^n (k = n);   in both cases ≥ r·(1−r)^k.
--    With c := F cb we have k ≤ c ≤ n (value_v y ≥ k since its first k prefix products are 1;
--    0 ≤ F ≤ n) and r = 1/(c+2). Bernoulli (one_add_mul_le_pow, a = −r ≥ −2):
--      (1−r)^k ≥ 1 − k r ≥ 1 − c/(c+2) = 2/(c+2), so P ≥ 2/(c+2)^2 ≥ 2/(n+2)^2 ≥ 1/(n+2)^2.
--    Then P[u ∈ Good1] ≥ P[u ∈ B(s)] by monotonicity of μ (B(s) ⊆ Good1), and toReal is monotone
--    because μ is a probability measure.
--    The worst state is c = n (best already n-fit, rate 1/(n+2)) or c = n−1, both ≥ 1/(n+2)^2.
-- 
-- 4. NEGATIVE SETS
--    Can g increase from a reachable non-optimal state? NO. g s = (n+1 − F cb)/(n+1) (invariant),
--    and s' has isInit = true and best = cb, so g s' is either 0 or (n+1 − max(F x', F cb))/(n+1)
--    ≤ (n+1 − F cb)/(n+1) = g s.
--    Worsen1 n z s = ∅, BigWorsen1 n z s = ∅.
--    "a draw that increases g would contradict max(F x', F cb) ≥ F cb = M z s (elitist selection
--     + invariant fx = F bx), i.e. g s' ≤ g s."
--    q_mass / r_mass: μ ∅ = 0 ≤ pGood1/2 and ≤ ε1·pGood1/4.
-- 
-- 5. JUMP SET AND pj1
--    Jump1 n z s = {u | potential1_fun n z (algorithm1_step n (u, s, F (algorithm1_query n s))) = 0}
--    pj1 n = (1/((n:ℝ) + 2))^(n:ℕ)   (0 < pj1 n < 1 since 1/(n+2) ∈ (0,1) and n ≥ 1).
--    jumps (10g): by definition of the set.
--    jump_mass (10i), at EVERY reachable state (no g > 0 guard needed): the event
--      {ω | rand_bits_of_rand2_vec n (fun _ => r) (rand (t+1) ω) = xorBitstring cb (bitstringCompl z.val.z)}
--    is contained in Jump1 (then x' = xorBitstring cb (xorBitstring cb c) = c = bitstringCompl z, so
--    the guard of g fires and g s' = 0). Its mass is, by prob_rand_bits_vec_of_unif3_toReal,
--    ∏_i (if bit then r else 1 − r) ≥ ∏_i r = r^n ≥ (1/(n+2))^n, because r ≤ 1/2 ≤ 1 − r and
--    r = 1/(F cb + 2) ≥ 1/(n+2) (invariant ⇒ fcb = F cb ∈ [0, n]; for the uninitialised init
--    state cb = q, fcb = F q ∈ [0, n] too). Uniform over reachable states via the invariant.
-- 
-- 6. SPEEDUP CERTIFICATE
--    ε1 n · pGood1 n = 1/((n+1)(n+2)^2).
--    δ = 1, n0 = 12: for n > 12, 2·2⁻ⁿ < 1/((n+1)(n+2)^2), i.e. 2(n+1)(n+2)^2 < 2^n.
--    Base case n = 13: 2·14·225 = 6300 < 8192. Step: for n ≥ 13,
--    2(n+2)(n+3)^2 ≤ 2·[2(n+1)(n+2)^2] since (n+3)^2 ≤ 2(n+1)(n+2) (true for n ≥ 1), so the
--    left side at most doubles while 2^n doubles. (Crossover: fails at n = 12: 5096 > 4096.)
--    Polynomial-vs-exponential induction with base case n = 13.
-- 
-- 7. LEAN PROVABILITY
--    10e: Good1/Jump1 are {q | h(q) ≤ h'(q)} / {q | h(q) = 0} with h(q) = potential1_fun n z
--         (algorithm1_step n (q.2, q.1, F (algorithm1_query n q.1))) — measurableSet_le /
--         measurableSet_eq_fun of (potential1_measurable n z).comp ((algorithm1_step_meas n).comp
--         (measurable_snd.prod_mk (measurable_fst.prod_mk (((problemClass n).measurable z).comp
--         ((algorithm1_query_meas n).comp measurable_fst))))) against (potential1_measurable n z).comp
--         measurable_fst; Worsen1/BigWorsen1 are idiom (i) (empty).
--    10f: none — membership is the inequality.
--    10g: worsens/bigworsens need the invariant b = true → fx = F bx, proved by induction on
--         ReachableWith (the ReachableState bridge is not enough: it forgets the true fitness).
--         jumps: by definition.
--    10h: rand_unif3's h_rand.2.2 (randBox mass), plus measure_mono; hps-type bound from
--         r.toReal = 1/(c+2) ∈ [0,1]; Bernoulli one_add_mul_le_pow.
--    10i: prob_rand_bits_vec_of_unif3_toReal with ps = fun _ => r; hps from r.toReal ∈ [0, 1/2];
--         the invariant bounds r below by 1/(n+2) uniformly over reachable states.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 / ((n:ℝ) + 1)

noncomputable def pGood1  (n : PNat) : ℝ := 1 / ((n:ℝ) + 2) ^ 2

noncomputable def pj1 (n : PNat) : ℝ := (1 / ((n:ℝ) + 2)) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1; positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1; positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1; positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < n := by positivity
  have h1 : 1 / ((n:ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h0 : 0 ≤ 1 / ((n:ℝ) + 2) := by positivity
  have hne : (n:ℕ) ≠ 0 := n.ne_zero
  first
    | exact pow_lt_one h0 h1 hne
    | exact pow_lt_one₀ h0 h1 hne
    | exact (pow_lt_one_iff_of_nonneg h0 hne).mpr h1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  have hnat : ∀ m : ℕ, 13 ≤ m → 2 * (m + 1) * (m + 2) ^ 2 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k + 3) ^ 2 ≤ 2 * (k + 1) * (k + 2) := by nlinarith
      have h2 : (k + 2) * (k + 3) ^ 2 ≤ (k + 2) * (2 * (k + 1) * (k + 2)) :=
        Nat.mul_le_mul_left _ h1
      calc 2 * (k + 1 + 1) * (k + 1 + 2) ^ 2 = 2 * ((k + 2) * (k + 3) ^ 2) := by ring
        _ ≤ 2 * ((k + 2) * (2 * (k + 1) * (k + 2))) := Nat.mul_le_mul_left _ h2
        _ = 2 * (2 * (k + 1) * (k + 2) ^ 2) := by ring
        _ < 2 * 2 ^ k := by linarith
        _ = 2 ^ (k + 1) := by ring
  refine ⟨1, by norm_num, 12, ?_⟩
  intro n hn
  have h13 : (12:ℕ) < (n:ℕ) := by exact_mod_cast hn
  have key : (2:ℝ) * ((n:ℝ) + 1) * ((n:ℝ) + 2) ^ 2 < 2 ^ (n:ℕ) := by
    exact_mod_cast hnat (n:ℕ) (by omega)
  have hprod : ε0 n * p0 n = (1/2:ℝ) ^ (n:ℕ) := by
    first
      | (unfold ε0 p0; simp [punif_n]; rw [ENNReal.toReal_inv, inv_pow]; simp)
      | (unfold ε0 p0; simp [punif_n]; rw [ENNReal.toReal_inv]; norm_num)
      | (unfold ε0 p0; simp [punif_n]; norm_num [ENNReal.toReal_inv])
  rw [hprod]
  unfold ε1 pGood1
  have hA : (0:ℝ) < ((n:ℝ) + 1) * ((n:ℝ) + 2) ^ 2 := by positivity
  have h2 : (0:ℝ) < 2 ^ (n:ℕ) := by positivity
  have e1 : (1 + 1) * (1/2:ℝ) ^ (n:ℕ) = 2 / 2 ^ (n:ℕ) := by rw [one_div_pow]; ring
  have e2 : 1 / ((n:ℝ) + 1) * (1 / ((n:ℝ) + 2) ^ 2) = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 2) ^ 2) := by
    rw [one_div_mul_one_div]
  rw [e1, e2]
  first
    | (rw [div_lt_div_iff₀ h2 hA]; nlinarith)
    | (rw [div_lt_div_iff h2 hA]; nlinarith)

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
  have hstep : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      algorithm1_step n (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1))) :=
    (algorithm1_step_meas n).comp (measurable_snd.prod_mk (measurable_fst.prod_mk
      ((((problemClass n).measurable z).comp (algorithm1_query_meas n)).comp measurable_fst)))
  have hg : Measurable (potential1_fun n z) := potential1_measurable n z
  simp only [Good1, Set.mem_setOf_eq]
  exact measurableSet_le (hg.comp hstep) ((hg.comp measurable_fst).sub measurable_const)

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  simp [Worsen1]

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  simp [BigWorsen1]

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hstep : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      algorithm1_step n (q.2, q.1, (problemClass n).F z (algorithm1_query n q.1))) :=
    (algorithm1_step_meas n).comp (measurable_snd.prod_mk (measurable_fst.prod_mk
      ((((problemClass n).measurable z).comp (algorithm1_query_meas n)).comp measurable_fst)))
  have hg : Measurable (potential1_fun n z) := potential1_measurable n z
  simp only [Jump1, Set.mem_setOf_eq]
  exact measurableSet_eq_fun (hg.comp hstep) measurable_const

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s _ _ u hu
  exact hu

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hinv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      change false = true at h
      exact absurd h Bool.false_ne_true
    | @next s rand _ ih =>
      intro _
      obtain ⟨q, b, bx, fx⟩ := s
      cases b
      · rfl
      · have hfx : fx = (problemClass n).F z bx := ih rfl
        show (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2
          = (problemClass n).F z
              (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
        split_ifs
        · rfl
        · exact hfx
  have hmono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hr hpos u
    have hi := hinv s hr
    obtain ⟨q, b, bx, fx⟩ := s
    have hq : q ≠ bitstringCompl z.val.z := by
      intro h
      have h0 : potential1_fun n z (q, b, bx, fx) = 0 := by
        unfold potential1_fun
        dsimp only
        rw [if_pos h]
      have h1 : (potential1 n).g z (q, b, bx, fx) = potential1_fun n z (q, b, bx, fx) := rfl
      linarith
    obtain ⟨a0, a1⟩ := hF q
    obtain ⟨b0, b1⟩ := hF bx
    show potential1_fun n z (algorithm1_step n (u, (q, b, bx, fx), (problemClass n).F z q))
      ≤ potential1_fun n z (q, b, bx, fx)
    cases b
    · have hs : algorithm1_step n (u, (q, false, bx, fx), (problemClass n).F z q) =
          (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) u),
           true, q, (problemClass n).F z q) := rfl
      rw [hs]
      unfold potential1_fun
      dsimp only
      simp only [if_neg hq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact div_nonneg (by linarith) hn.le
      · apply div_le_div_of_nonneg_right _ hn.le
        apply sub_le_sub_left
        exact le_max_right _ _
    · have hfx : fx = (problemClass n).F z bx := hi rfl
      have hs0 : algorithm1_step n (u, (q, true, bx, fx), (problemClass n).F z q) =
          (xorBitstring
            (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
              (1 / (max (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q)
                          else (bx, fx)).2 0 + 2))) u),
           true,
           (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1,
           (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2) := rfl
      rw [hs0]
      by_cases hc : (problemClass n).F z q ≥ fx
      · rw [if_pos hc]
        unfold potential1_fun
        dsimp only
        simp only [if_neg hq, ↓reduceIte]
        have hM : max ((problemClass n).F z q) ((problemClass n).F z bx) = (problemClass n).F z q :=
          max_eq_left (by linarith)
        rw [hM]
        split_ifs
        · exact div_nonneg (by linarith) hn.le
        · apply div_le_div_of_nonneg_right _ hn.le
          apply sub_le_sub_left
          exact le_max_right _ _
      · rw [if_neg hc]
        unfold potential1_fun
        dsimp only
        simp only [if_neg hq, ↓reduceIte]
        have hM : max ((problemClass n).F z q) ((problemClass n).F z bx) = (problemClass n).F z bx :=
          max_eq_right (by linarith)
        rw [hM, ← hfx]
        split_ifs
        · rw [hfx]; exact div_nonneg (by linarith) hn.le
        · apply div_le_div_of_nonneg_right _ hn.le
          apply sub_le_sub_left
          rw [hfx]
          exact le_max_right _ _
  intro s hr hpos u hlt
  exact absurd hlt (not_lt.mpr (hmono s hr hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hinv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      change false = true at h
      exact absurd h Bool.false_ne_true
    | @next s rand _ ih =>
      intro _
      obtain ⟨q, b, bx, fx⟩ := s
      cases b
      · rfl
      · have hfx : fx = (problemClass n).F z bx := ih rfl
        show (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2
          = (problemClass n).F z
              (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
        split_ifs
        · rfl
        · exact hfx
  have hmono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hr hpos u
    have hi := hinv s hr
    obtain ⟨q, b, bx, fx⟩ := s
    have hq : q ≠ bitstringCompl z.val.z := by
      intro h
      have h0 : potential1_fun n z (q, b, bx, fx) = 0 := by
        unfold potential1_fun
        dsimp only
        rw [if_pos h]
      have h1 : (potential1 n).g z (q, b, bx, fx) = potential1_fun n z (q, b, bx, fx) := rfl
      linarith
    obtain ⟨a0, a1⟩ := hF q
    obtain ⟨b0, b1⟩ := hF bx
    show potential1_fun n z (algorithm1_step n (u, (q, b, bx, fx), (problemClass n).F z q))
      ≤ potential1_fun n z (q, b, bx, fx)
    cases b
    · have hs : algorithm1_step n (u, (q, false, bx, fx), (problemClass n).F z q) =
          (xorBitstring q (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (max ((problemClass n).F z q) 0 + 2))) u),
           true, q, (problemClass n).F z q) := rfl
      rw [hs]
      unfold potential1_fun
      dsimp only
      simp only [if_neg hq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact div_nonneg (by linarith) hn.le
      · apply div_le_div_of_nonneg_right _ hn.le
        apply sub_le_sub_left
        exact le_max_right _ _
    · have hfx : fx = (problemClass n).F z bx := hi rfl
      have hs0 : algorithm1_step n (u, (q, true, bx, fx), (problemClass n).F z q) =
          (xorBitstring
            (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
            (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
              (1 / (max (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q)
                          else (bx, fx)).2 0 + 2))) u),
           true,
           (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1,
           (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2) := rfl
      rw [hs0]
      by_cases hc : (problemClass n).F z q ≥ fx
      · rw [if_pos hc]
        unfold potential1_fun
        dsimp only
        simp only [if_neg hq, ↓reduceIte]
        have hM : max ((problemClass n).F z q) ((problemClass n).F z bx) = (problemClass n).F z q :=
          max_eq_left (by linarith)
        rw [hM]
        split_ifs
        · exact div_nonneg (by linarith) hn.le
        · apply div_le_div_of_nonneg_right _ hn.le
          apply sub_le_sub_left
          exact le_max_right _ _
      · rw [if_neg hc]
        unfold potential1_fun
        dsimp only
        simp only [if_neg hq, ↓reduceIte]
        have hM : max ((problemClass n).F z q) ((problemClass n).F z bx) = (problemClass n).F z bx :=
          max_eq_right (by linarith)
        rw [hM, ← hfx]
        split_ifs
        · rw [hfx]; exact div_nonneg (by linarith) hn.le
        · apply div_le_div_of_nonneg_right _ hn.le
          apply sub_le_sub_left
          rw [hfx]
          exact le_max_right _ _
  intro s hr hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr (hmono s hr hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s _ u hu
  exact hu

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  classical
  intro t s hreach hpos
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hinv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      change false = true at h
      exact absurd h Bool.false_ne_true
    | @next s rand _ ih =>
      intro _
      obtain ⟨q, b, bx, fx⟩ := s
      cases b
      · rfl
      · have hfx : fx = (problemClass n).F z bx := ih rfl
        show (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2
          = (problemClass n).F z
              (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
        split_ifs
        · rfl
        · exact hfx
  -- counting helper
  have hcardm : ∀ m : ℕ, m ≤ (n:ℕ) →
      (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
    intro m hm
    have hmap : (Finset.univ.filter (fun i : Fin n => i.val < m)).map Fin.valEmbedding
        = Finset.range m := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
  have hsumk : ∀ m : ℕ, m ≤ (n:ℕ) → ∑ i : Fin n, (if i.val < m then (1:ℝ) else 0) = m := by
    intro m hm
    rw [Finset.sum_boole, hcardm m hm]
  -- value_v lower bound from a correct prefix
  have hA : ∀ w : Bitstring n, ∀ m : ℕ, m ≤ (n:ℕ) →
      (∀ j : Fin n, j.val < m → getBit w j = true) → (m:ℝ) ≤ value_v n w := by
    intro w m hm hw
    rw [← hsumk m hm]
    unfold value_v
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · apply le_of_eq
      symm
      apply Finset.prod_eq_one
      intro j hj
      rw [Finset.mem_Iic] at hj
      have hj' : j.val ≤ i.val := hj
      rw [hw j (by omega)]
      first | rfl | simp [bool_to_real]
    · exact Finset.prod_nonneg (fun j _ => bool_to_real_nonneg _)
  -- value_v upper bound from a wrong position
  have hB : ∀ w : Bitstring n, ∀ kk : Fin n, getBit w kk = false → value_v n w ≤ (kk.val : ℝ) := by
    intro w kk hw
    rw [← hsumk kk.val (le_of_lt kk.isLt)]
    unfold value_v
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact Finset.prod_le_one (fun j _ => bool_to_real_nonneg _) (fun j _ => bool_to_real_le_one _)
    · apply le_of_eq
      apply Finset.prod_eq_zero (i := kk)
      · rw [Finset.mem_Iic]
        exact (show kk.val ≤ i.val by omega)
      · rw [hw]
        first | rfl | simp [bool_to_real]
  have hx3 : ∀ a m c : Bool, xor (xor a m) c = xor (xor a c) m := by decide
  have hpinj : Function.Injective (fun j : Fin n => ((z.val.p j : Fin n) : ℕ)) :=
    fun a b h => z.val.p.injective (Fin.ext h)
  have huniv : μ Set.univ = 1 := by
    simpa [randBox] using h_rand.2.2 0 ∅ (fun _ => (0 : Set.Icc (0:ℝ) 1)) (fun _ => false)
  -- the main argument, for a state whose step is described by (cb, fcb)
  have main : ∀ cb : Bitstring n, ∀ fcb : ℝ, fcb = (problemClass n).F z cb →
      (∀ u, algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s)) =
        (xorBitstring cb (rand_bits_of_rand2_vec n
          (fun _ => ENNReal.ofReal (1 / (max fcb 0 + 2))) u), true, cb, fcb)) →
      potential1_fun n z s = ((n:ℝ) + 1 - (problemClass n).F z cb) / ((n:ℝ) + 1) →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
    intro cb fcb hfcb hstep hgs
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (problemClass n).F z cb = c := ⟨_, rfl⟩
    obtain ⟨c0, c1⟩ := hF cb
    rw [hc] at hfcb hgs c0 c1
    rw [hfcb, max_eq_left c0] at hstep
    set rr := (ENNReal.ofReal (1 / (c + 2))).toReal with hrr_def
    have hrr : rr = 1 / (c + 2) := ENNReal.toReal_ofReal (by positivity)
    have hrr0 : 0 ≤ rr := by rw [hrr]; positivity
    have hrr1 : rr ≤ 1 := by rw [hrr, div_le_one (by linarith)]; linarith
    obtain ⟨y, hy⟩ : ∃ y, permBitstring z.val.p (xorBitstring cb z.val.z) = y := ⟨_, rfl⟩
    have hcy : c = value_v n y := by rw [← hc, obj_F_eq, hy]
    -- first wrong position k (k = n if none)
    have hk : ∃ k : ℕ, k ≤ (n:ℕ) ∧ (∀ j : Fin n, j.val < k → getBit y j = true) ∧
        (∀ j : Fin n, j.val = k → getBit y j = false) := by
      by_cases hex : ∃ m : ℕ, ∃ hm : m < (n:ℕ), getBit y ⟨m, hm⟩ = false
      · refine ⟨Nat.find hex, ?_, ?_, ?_⟩
        · obtain ⟨hm, _⟩ := Nat.find_spec hex
          omega
        · intro j hj
          by_contra hne
          have hfalse : getBit y j = false := by simpa using hne
          exact Nat.find_min hex hj ⟨j.isLt, hfalse⟩
        · intro j hj
          obtain ⟨hm, hf⟩ := Nat.find_spec hex
          have hjj : j = ⟨Nat.find hex, hm⟩ := Fin.ext hj
          rw [hjj]
          exact hf
      · refine ⟨n, le_refl _, ?_, ?_⟩
        · intro j _
          by_contra hne
          have hfalse : getBit y j = false := by simpa using hne
          exact hex ⟨j.val, j.isLt, hfalse⟩
        · intro j hj
          exact absurd hj (Nat.ne_of_lt j.isLt)
    obtain ⟨k, hkn, hpre, hat⟩ := hk
    have hkc : (k:ℝ) ≤ c := by rw [hcy]; exact hA y k hkn hpre
    -- the box
    set I : Finset ℕ := Finset.image (fun j : Fin n => ((z.val.p j : Fin n) : ℕ))
      (Finset.univ.filter (fun j : Fin n => j.val ≤ k)) with hI
    set bb : ℕ → Bool := fun i => decide (∃ j : Fin n, j.val = k ∧ i = ((z.val.p j : Fin n) : ℕ))
      with hbb_def
    set pr : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨rr, hrr0, hrr1⟩ with hpr
    have hbb : ∀ j : Fin n, bb ((z.val.p j : Fin n) : ℕ) = decide (j.val = k) := by
      intro j
      rw [hbb_def]
      simp only [decide_eq_decide]
      constructor
      · rintro ⟨j', hj', he⟩
        have hjj : j = j' := hpinj he
        rw [hjj]
        exact hj'
      · intro h
        exact ⟨j, h, rfl⟩
    have hmem : ∀ j : Fin n, j.val ≤ k → ((z.val.p j : Fin n) : ℕ) ∈ I := by
      intro j hj
      rw [hI]
      exact Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩
    -- the box is inside Good1
    have hsub : randBox I pr bb ⊆ Good1 n z s := by
      intro u hu
      unfold randBox at hu
      have hu' : ∀ i ∈ I, u ∈ (if bb i then {v : ℕ → Set.Icc (0:ℝ) 1 | v i ≤ pr i}
          else {v | pr i < v i}) := fun i hi => Set.mem_iInter₂.mp hu i hi
      have hmask : ∀ i : Fin n, getBit (rand_bits_of_rand2_vec n
          (fun _ => ENNReal.ofReal (1 / (c + 2))) u) i = (if (u i : ℝ) ≤ rr then true else false) := by
        intro i
        rw [rand_bits_of_rand2_vec_const]
        unfold rand_bits_of_rand2
        rw [getBit_ofFn]
      have hmF : ∀ j : Fin n, j.val < k → getBit (rand_bits_of_rand2_vec n
          (fun _ => ENNReal.ofReal (1 / (c + 2))) u) (z.val.p j) = false := by
        intro j hj
        have h1 := hu' _ (hmem j (le_of_lt hj))
        rw [hbb j, decide_eq_false (by omega : ¬ j.val = k)] at h1
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at h1
        have hlt : rr < (u ((z.val.p j : Fin n) : ℕ) : ℝ) := h1
        rw [hmask, if_neg (not_le.mpr hlt)]
      have hmT : ∀ j : Fin n, j.val = k → getBit (rand_bits_of_rand2_vec n
          (fun _ => ENNReal.ofReal (1 / (c + 2))) u) (z.val.p j) = true := by
        intro j hj
        have h1 := hu' _ (hmem j (le_of_eq hj))
        rw [hbb j, decide_eq_true hj] at h1
        simp only [↓reduceIte, Set.mem_setOf_eq] at h1
        have hle : (u ((z.val.p j : Fin n) : ℕ) : ℝ) ≤ rr := h1
        rw [hmask, if_pos hle]
      have hy' : ∀ j : Fin n, getBit (permBitstring z.val.p (xorBitstring (xorBitstring cb
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) u)) z.val.z)) j
          = xor (getBit y j) (getBit (rand_bits_of_rand2_vec n
              (fun _ => ENNReal.ofReal (1 / (c + 2))) u) (z.val.p j)) := by
        intro j
        rw [← hy]
        simp only [getBit_permBitstring, getBit_xorBitstring]
        exact hx3 _ _ _
      have hall : ∀ j : Fin n, j.val ≤ k → getBit (permBitstring z.val.p (xorBitstring
          (xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) u))
          z.val.z)) j = true := by
        intro j hj
        rw [hy' j]
        rcases lt_or_eq_of_le hj with h | h
        · rw [hpre j h, hmF j h]; rfl
        · rw [hat j h, hmT j h]; rfl
      have key : xorBitstring cb (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (c + 2))) u) = bitstringCompl z.val.z ∨
          c + 1 ≤ (problemClass n).F z (xorBitstring cb (rand_bits_of_rand2_vec n
            (fun _ => ENNReal.ofReal (1 / (c + 2))) u)) := by
        by_cases hkn' : k < (n:ℕ)
        · right
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ value_v n (permBitstring z.val.p (xorBitstring
              (xorBitstring cb (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) u))
              z.val.z)) := hA _ (k + 1) (by omega) (fun j hj => hall j (by omega))
          have h2 : value_v n y ≤ ((⟨k, hkn'⟩ : Fin n).val : ℝ) := hB y ⟨k, hkn'⟩ (hat _ rfl)
          rw [obj_F_eq]
          push_cast at h1 h2
          linarith
        · left
          have hy1 : permBitstring z.val.p (xorBitstring (xorBitstring cb
              (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) u)) z.val.z)
              = all_ones_bitstring n := by
            rw [← bitstring_ext_iff]
            intro j
            rw [getBit_all_ones]
            exact hall j (by omega)
          rw [permBitstring_eq_all_ones_iff] at hy1
          have hc2 : xorBitstring (bitstringCompl z.val.z) z.val.z = all_ones_bitstring n :=
            xor_complement ..
          have h3 := hy1.trans hc2.symm
          first
            | exact xor_bitstring_reduce _ _ _ h3
            | exact xor_bitstring_reduce h3
      rw [obj_F_eq] at key
      show potential1_fun n z (algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s)))
        ≤ potential1_fun n z s - ε1 n
      rw [hstep u, hgs]
      unfold potential1_fun
      dsimp only
      simp only [↓reduceIte]
      rw [hy, ← hcy]
      unfold ε1
      rcases key with h | h
      · rw [if_pos h, div_sub_div_same]
        exact div_nonneg (by linarith) hn.le
      · have hm := le_trans h (le_max_left _ c)
        split_ifs
        · rw [div_sub_div_same]
          exact div_nonneg (by linarith) hn.le
        · rw [div_sub_div_same]
          apply div_le_div_of_nonneg_right _ hn.le
          linarith
    -- mass of the box
    have hmeasB : μ {ω | rand (t+1) ω ∈ randBox I pr bb}
        = ENNReal.ofReal (∏ i ∈ I, if bb i then (pr i : ℝ) else 1 - (pr i : ℝ)) :=
      h_rand.2.2 (t+1) I pr bb
    have hprod_nonneg : 0 ≤ ∏ i ∈ I, (if bb i then (pr i : ℝ) else 1 - (pr i : ℝ)) := by
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact (pr i).2.1
      · linarith [(pr i).2.2]
    set T := Finset.univ.filter (fun j : Fin n => j.val ≤ k) with hT
    have hprod : ∏ i ∈ I, (if bb i then (pr i : ℝ) else 1 - (pr i : ℝ))
        = ∏ j ∈ T, (if decide (j.val = k) = true then rr else 1 - rr) := by
      rw [hI, Finset.prod_image (fun a _ b _ h => hpinj h)]
      apply Finset.prod_congr rfl
      intro j _
      rw [hbb j]
    have hE : (T.filter (fun j : Fin n => j.val = k)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    have hD : (T.filter (fun j : Fin n => ¬ j.val = k)).card ≤ k := by
      have hsubT : T.filter (fun j : Fin n => ¬ j.val = k) ⊆
          Finset.univ.filter (fun i : Fin n => i.val < k) := by
        intro j hj
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        omega
      have hle : (T.filter (fun j : Fin n => ¬ j.val = k)).card ≤
          (Finset.univ.filter (fun i : Fin n => i.val < k)).card := by
        first
          | exact Finset.card_le_card hsubT
          | exact Finset.card_le_of_subset hsubT
      rw [hcardm k hkn] at hle
      exact hle
    have h1r0 : 0 ≤ 1 - rr := by linarith
    have h1r1 : 1 - rr ≤ 1 := by linarith
    have hlow : rr * (1 - rr) ^ k ≤ ∏ j ∈ T, (if decide (j.val = k) = true then rr else 1 - rr) := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun j : Fin n => j.val = k)]
      have e1 : ∏ j ∈ T.filter (fun j : Fin n => j.val = k),
          (if decide (j.val = k) = true then rr else 1 - rr)
          = rr ^ (T.filter (fun j : Fin n => j.val = k)).card := by
        rw [Finset.prod_congr rfl (fun j hj => (show (if decide (j.val = k) = true then rr else 1 - rr)
          = rr by rw [Finset.mem_filter] at hj; simp [hj.2])), Finset.prod_const]
      have e2 : ∏ j ∈ T.filter (fun j : Fin n => ¬ j.val = k),
          (if decide (j.val = k) = true then rr else 1 - rr)
          = (1 - rr) ^ (T.filter (fun j : Fin n => ¬ j.val = k)).card := by
        rw [Finset.prod_congr rfl (fun j hj => (show (if decide (j.val = k) = true then rr else 1 - rr)
          = 1 - rr by rw [Finset.mem_filter] at hj; simp [hj.2])), Finset.prod_const]
      rw [e1, e2]
      have p1 : rr ≤ rr ^ (T.filter (fun j : Fin n => j.val = k)).card := by
        have := pow_le_pow_of_le_one hrr0 hrr1 hE
        rwa [pow_one] at this
      have p2 : (1 - rr) ^ k ≤ (1 - rr) ^ (T.filter (fun j : Fin n => ¬ j.val = k)).card :=
        pow_le_pow_of_le_one h1r0 h1r1 hD
      exact mul_le_mul p1 p2 (pow_nonneg h1r0 _) (pow_nonneg hrr0 _)
    have hbern : 1 - (k:ℝ) * rr ≤ (1 - rr) ^ k := by
      have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -rr by linarith) k
      have e : (1 + -rr) = 1 - rr := by ring
      rw [e] at h
      linarith
    have harith : pGood1 n ≤ rr * (1 - (k:ℝ) * rr) := by
      unfold pGood1
      have hc2 : (0:ℝ) < c + 2 := by linarith
      have ha : rr * (c + 2) = 1 := by rw [hrr]; field_simp
      have ha0 : 0 < rr := by rw [hrr]; positivity
      have hb : 1 / ((n:ℝ) + 2) ≤ rr := by
        rw [hrr]; exact one_div_le_one_div_of_le hc2 (by linarith)
      have h1 : rr * (1 - c * rr) ≤ rr * (1 - (k:ℝ) * rr) := by
        apply mul_le_mul_of_nonneg_left _ hrr0
        nlinarith
      have h2 : 1 - c * rr = 2 * rr := by linarith
      have h3 : (1 / ((n:ℝ) + 2)) ^ 2 ≤ rr ^ 2 := pow_le_pow_left (by positivity) hb 2
      rw [← one_div_pow]
      nlinarith [h1, h2, h3, sq_nonneg rr]
    have hGoodfin : μ {ω | rand (t+1) ω ∈ Good1 n z s} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
    calc pGood1 n ≤ rr * (1 - (k:ℝ) * rr) := harith
      _ ≤ rr * (1 - rr) ^ k := mul_le_mul_of_nonneg_left hbern hrr0
      _ ≤ ∏ j ∈ T, (if decide (j.val = k) = true then rr else 1 - rr) := hlow
      _ = (μ {ω | rand (t+1) ω ∈ randBox I pr bb}).toReal := by
          rw [hmeasB, ENNReal.toReal_ofReal hprod_nonneg, hprod]
      _ ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal :=
          ENNReal.toReal_mono hGoodfin (measure_mono (fun ω hω => hsub hω))
  -- establish the description of the step for the concrete state
  have hi := hinv s hreach
  obtain ⟨q, b, bx, fx⟩ := s
  have hq : q ≠ bitstringCompl z.val.z := by
    intro h
    have h0 : potential1_fun n z (q, b, bx, fx) = 0 := by
      unfold potential1_fun
      dsimp only
      rw [if_pos h]
    have h1 : (potential1 n).g z (q, b, bx, fx) = potential1_fun n z (q, b, bx, fx) := rfl
    linarith
  cases b
  · refine main q ((problemClass n).F z q) rfl (fun u => rfl) ?_
    unfold potential1_fun
    dsimp only
    rw [if_neg hq]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · have hfx : fx = (problemClass n).F z bx := hi rfl
    obtain ⟨a0, a1⟩ := hF q
    obtain ⟨b0, b1⟩ := hF bx
    have hs0 : ∀ u, algorithm1_step n (u, (q, true, bx, fx),
        (problemClass n).F z (algorithm1_query n (q, true, bx, fx))) =
        (xorBitstring
          (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
            (1 / (max (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q)
                        else (bx, fx)).2 0 + 2))) u),
         true,
         (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1,
         (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2) :=
      fun u => rfl
    by_cases hc : (problemClass n).F z q ≥ fx
    · refine main q ((problemClass n).F z q) rfl (fun u => by rw [hs0 u, if_pos hc]) ?_
      unfold potential1_fun
      dsimp only
      rw [if_neg hq]
      simp only [↓reduceIte]
      rw [max_eq_left (by linarith)]
    · refine main bx fx hfx (fun u => by rw [hs0 u, if_neg hc]) ?_
      unfold potential1_fun
      dsimp only
      rw [if_neg hq]
      simp only [↓reduceIte]
      rw [max_eq_right (by linarith)]

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := rfl
  rw [h, measure_empty, ENNReal.zero_toReal]
  exact div_nonneg (pGood1_pos n n_gt_two).le (by norm_num)

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := rfl
  rw [h, measure_empty, ENNReal.zero_toReal]
  exact mul_nonneg (eps1_pos n n_gt_two).le (div_nonneg (pGood1_pos n n_gt_two).le (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  classical
  intro t s hreach
  have hF : ∀ x : Bitstring n, 0 ≤ (problemClass n).F z x ∧ (problemClass n).F z x ≤ n := by
    intro x
    rw [obj_F_eq]
    unfold value_v
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.prod_nonneg
      intro j _
      exact bool_to_real_nonneg _
    · calc _ ≤ ∑ _i : Fin n, (1:ℝ) :=
            Finset.sum_le_sum (fun i _ => Finset.prod_le_one (fun j _ => bool_to_real_nonneg _)
              (fun j _ => bool_to_real_le_one _))
        _ = n := by simp
  have hinv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hr
    induction hr with
    | base rand =>
      intro h
      change false = true at h
      exact absurd h Bool.false_ne_true
    | @next s rand _ ih =>
      intro _
      obtain ⟨q, b, bx, fx⟩ := s
      cases b
      · rfl
      · have hfx : fx = (problemClass n).F z bx := ih rfl
        show (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2
          = (problemClass n).F z
              (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
        split_ifs
        · rfl
        · exact hfx
  have huniv : μ Set.univ = 1 := by
    simpa [randBox] using h_rand.2.2 0 ∅ (fun _ => (0 : Set.Icc (0:ℝ) 1)) (fun _ => false)
  have main : ∀ cb : Bitstring n, ∀ fcb : ℝ, fcb = (problemClass n).F z cb →
      (∀ u, algorithm1_step n (u, s, (problemClass n).F z (algorithm1_query n s)) =
        (xorBitstring cb (rand_bits_of_rand2_vec n
          (fun _ => ENNReal.ofReal (1 / (max fcb 0 + 2))) u), true, cb, fcb)) →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
    intro cb fcb hfcb hstep
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (problemClass n).F z cb = c := ⟨_, rfl⟩
    obtain ⟨c0, c1⟩ := hF cb
    rw [hc] at hfcb c0 c1
    rw [hfcb, max_eq_left c0] at hstep
    set rr := (ENNReal.ofReal (1 / (c + 2))).toReal with hrr_def
    have hrr : rr = 1 / (c + 2) := ENNReal.toReal_ofReal (by positivity)
    have hc2 : (0:ℝ) < c + 2 := by linarith
    have hrr0 : 0 ≤ rr := by rw [hrr]; positivity
    have hrrh : rr ≤ 1 / 2 := by rw [hrr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hrr1 : rr ≤ 1 := by linarith
    have hlow : 1 / ((n:ℝ) + 2) ≤ rr := by
      rw [hrr]; exact one_div_le_one_div_of_le hc2 (by linarith)
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hnh : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    set w := xorBitstring cb (bitstringCompl z.val.z) with hw
    have hsub : {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) (rand (t+1) ω) = w}
        ⊆ {ω | rand (t+1) ω ∈ Jump1 n z s} := by
      intro ω hω
      have hω' : rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2))) (rand (t+1) ω) = w := hω
      show potential1_fun n z (algorithm1_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm1_query n s))) = 0
      rw [hstep, hω', hw, xor_bitstring_xxy]
      unfold potential1_fun
      dsimp only
      rw [if_pos rfl]
    have hps : ∀ i : Fin n, ((fun _ : Fin n => ENNReal.ofReal (1 / (c + 2))) i).toReal ∈ Set.Icc (0:ℝ) 1 :=
      fun _ => ⟨hrr0, hrr1⟩
    have hmass := prob_rand_bits_vec_of_unif3_toReal n (fun _ => ENNReal.ofReal (1 / (c + 2))) hps
      rand h_rand (t+1) w
    have hJfin : μ {ω | rand (t+1) ω ∈ Jump1 n z s} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
    calc pj1 n = ∏ _i : Fin n, (1 / ((n:ℝ) + 2)) := by
          unfold pj1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin n, (if getBit w i then rr else 1 - rr) := by
          apply Finset.prod_le_prod
          · intro i _; positivity
          · intro i _
            split_ifs
            · exact hlow
            · linarith
      _ = (μ {ω | rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal (1 / (c + 2)))
            (rand (t+1) ω) = w}).toReal := hmass.symm
      _ ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal :=
          ENNReal.toReal_mono hJfin (measure_mono hsub)
  have hi := hinv s hreach
  obtain ⟨q, b, bx, fx⟩ := s
  cases b
  · exact main q ((problemClass n).F z q) rfl (fun u => rfl)
  · have hfx : fx = (problemClass n).F z bx := hi rfl
    have hs0 : ∀ u, algorithm1_step n (u, (q, true, bx, fx),
        (problemClass n).F z (algorithm1_query n (q, true, bx, fx))) =
        (xorBitstring
          (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1
          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal
            (1 / (max (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q)
                        else (bx, fx)).2 0 + 2))) u),
         true,
         (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).1,
         (if (problemClass n).F z q ≥ fx then (q, (problemClass n).F z q) else (bx, fx)).2) :=
      fun u => rfl
    by_cases hc : (problemClass n).F z q ≥ fx
    · exact main q ((problemClass n).F z q) rfl (fun u => by rw [hs0 u, if_pos hc])
    · exact main bx fx hfx (fun u => by rw [hs0 u, if_neg hc])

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
