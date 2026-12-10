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