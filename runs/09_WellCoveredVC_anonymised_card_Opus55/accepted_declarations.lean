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
  let (cb, cbf) :=
    if isInitialised then
      (if fx' ≥ fx then (x', fx') else (x, fx))
    else
      (x', fx')
  let hi : ENNReal := 1 / ((n:ENNReal) + 1)
  let lo : ENNReal := 1 / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
  let rates : Fin n → ENNReal :=
    if cbf ≥ -(n:ℝ) then
      (fun i => if getBit cb i then hi else lo)
    else
      (fun i => if getBit cb i then lo else hi)
  let nextQuery := xorBitstring cb (rand_bits_of_rand2_vec n rates rand)
  (nextQuery, true, cb, cbf)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  all_goals (
    have hxor : ∀ {f g : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ → Bitstring n},
        Measurable f → Measurable g → Measurable (fun a => xorBitstring (f a) (g a)) := by
      intro f g hf hg
      exact (measurable_of_countable
        (fun q : Bitstring n × Bitstring n => xorBitstring q.1 q.2)).comp
        (Measurable.prod (f := fun a => (f a, g a)) hf hg)
    refine hxor ?_ ?_)
  · measurable_tuple
  · refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_
    · measurable_tuple
      all_goals try (refine (measurable_getBit _).comp ?_ <;> measurable_tuple)
      all_goals try measurable_proj
    · measurable_proj

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  obtain ⟨q, isInit, best, fbest⟩ := state
  refine ⟨rand_of_bitstring n (xorBitstring q x), fbest, ?_⟩
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  cases isInit
  all_goals
    simp only [algorithm1_query, algorithm1_step, ge_iff_le, le_refl, if_true, if_false,
      Bool.false_eq_true, reduceIte]
    rw [rand_inverse_vec]
    all_goals first
      | exact xor_bitstring_xxy _ _
      | (simp only [xor_bitstring_xxy]; done)
      | (intro i
         split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
      | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  obtain ⟨q, isInit, best, fbest⟩ := state
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  have key : ∀ c : Bitstring n,
      xorBitstring c (all_zeros_bitstring n) ≠ xorBitstring c (all_ones_bitstring n) := by
    intro c h
    apply all_ones_ne_all_zeros n
    have h2 := congrArg (xorBitstring c) h
    rw [xor_bitstring_xxy, xor_bitstring_xxy] at h2
    exact h2.symm
  simp only [algorithm1_query, algorithm1_step]
  rw [rand_inverse_vec, rand_inverse_vec]
  all_goals first
    | exact key _
    | (intro i
       split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
    | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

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
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0,
    ReachableState.base _, ?_⟩
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  simp only [algorithm1_query, algorithm1_step, algorithm1_init, Bool.false_eq_true,
    if_false, reduceIte]
  rw [rand_inverse' n (all_zeros_bitstring n), rand_inverse' n (all_ones_bitstring n)]
  rw [rand_inverse_vec]
  all_goals first
    | (intro h
       have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
       generalize (instDecidableEqBool false true) = d at h0
       cases d <;> simp [getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h0)
    | (intro i
       split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
    | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have hhi : (1:ENNReal) / ((n:ENNReal) + 1) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < (n:ℕ) + 1 := by have := n.pos; omega
    exact_mod_cast h
  have hlo : (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) < 1 := by
    apply ENNReal.div_lt_of_lt_mul
    rw [one_mul]
    have h : (1:ℕ) < ((n:ℕ) + 1) * ((n:ℕ) + 1) := by have := n.pos; nlinarith
    exact_mod_cast h
  have H : ∀ (y q : Bitstring n) (b : Bool) (best : Bitstring n) (fb f : ℝ),
      algorithm1_step n (rand_of_bitstring n y, (q, b, best, fb), f) =
        (xorBitstring (if b then (if f ≥ fb then q else best) else q) y, true,
         (if b then (if f ≥ fb then q else best) else q),
         (if b then (if f ≥ fb then f else fb) else f)) := by
    intro y q b best fb f
    simp only [algorithm1_step]
    rw [rand_inverse_vec]
    all_goals first
      | (cases b <;> split_ifs <;> rfl)
      | (cases b <;> by_cases hc : f ≥ fb <;>
           simp only [hc, if_true, if_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
      | (intro i
         split_ifs <;> (try simp only []) <;> (try split_ifs) <;> first | exact hhi | exact hlo)
      | (intro i; simp only []; split_ifs <;> first | exact hhi | exact hlo)
  have hinit : algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)) =
      (all_ones_bitstring n, false, all_zeros_bitstring n, 0) := by
    rw [algorithm1_init, rand_inverse']
  refine ⟨algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n),
      algorithm1_init n (rand_of_bitstring n (all_ones_bitstring n)), 0),
    ReachableState.next _ _ (ReachableState.base _),
    rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_zeros_bitstring n),
    1, -1, 5, ?_⟩
  rw [hinit]
  simp only [H]
  intro h
  have h0 := congrArg (fun y => getBit y ⟨0, n.pos⟩) h
  norm_num [algorithm1_query, getBit_xorBitstring, getBit_all_ones, getBit_all_zeros] at h0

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
  refine Measurable.prod (f := fun rand =>
    (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, (0:ℝ))) ?_ ?_
  · exact measurable_rand_bits_of_rand2 n (1/2)
  · exact measurable_const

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
-- Notation (used by all candidates). F := (problemClass n).F z. A state is s = (q, b, best, fb)
-- (nextQuery, isInitialised, bestSoFar, bestFitnessSoFar). Define the SELECTED ANCHOR — exactly the
-- point algorithm1_step will anchor its next draw at when fed the true fitness F q (ReachableWith):
--     sel z s := if b then (if F q ≥ fb then q else best) else q.
-- Normaliser (instance-independent, depends on n only):
--     N n := ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2.
-- Range fact (to be proved from obj_F_eq; TRUE BUT NOT GIVEN): for every x,
--     -(((n:ℝ)+1) * card(Sym2 (Fin n)) + n) ≤ F z x ≤ 0,
-- because card_p n z.val x ≤ card z.G.edgeFinset (Finset.card_filter_le) ≤ card (Sym2 (Fin n))
-- (Finset.card_le_univ) and 0 ≤ onemax x ≤ n (onemax_lb / onemax_ub).
-- Invariant (Stage 2-style, by induction on ReachableWith): b = true → fb = F best. Base: init has
-- b = false. Next: the new state is (q', true, cb, cbf) with (cb, cbf) ∈ {(q, F q), (best, fb)}, and in
-- the second case the induction hypothesis gives fb = F best.
-- 
-- ════════ CANDIDATE 1 ════════
--   g z s = if (∀ y, F y ≤ F q) then 0 else (1 - F (sel z s)) / N n
--   state components read: q (query, for the opt-iff), b, best [LEARNED], fb [LEARNED].
--   R1 OPT-IFF: g z s ≤ 0 exactly when the query is fitness-maximal, because the non-optimal branch
--      is (1 - F sel)/N with 1 - F sel ≥ 1 (F ≤ 0) and N > 0, hence strictly positive.
--      (→) if g ≤ 0 then the else-branch is impossible (it is > 0), so the guard holds, i.e.
--          ∀ y, F y ≤ F q — exactly is_optimal (query s). Holds for EVERY s and every n (no 2 < n
--          needed: N ≥ 2 because the card term is ≥ 0).
--      (←) if the query is optimal the guard is true and g = 0.
--   R2 BOUNDS: 0 ≤ g since 1 - F sel ≥ 1 > 0 and N > 0. g ≤ 1 since 1 - F sel ≤ 1 + (n+1)·card(Sym2)
--      + n < N by the range fact above. Both hold for every s (sel is SOME bitstring, whatever b, fb).
--   R3 MEASURABILITY STYLE: for fixed z, g is a function of (q, b, best, fb). The real-valued leaves
--      are F z applied to a Bitstring projection (measurable_from_top / measurable_of_countable, since
--      Bitstring n is countable with ⊤ σ-algebra), composed with an atomic `if b` Bool guard and an
--      atomic real guard `F q ≥ fb` (Measurable.ite_ge); the opt guard depends on q only, so
--      `fun s => if (∀ y, F y ≤ F s.1) then 0 else h s` is `Measurable.ite` with the measurable set
--      (fun s => s.1) ⁻¹' {q | ∀ y, F y ≤ F q} (any set of Bitstring n is measurable). N is a constant.
--   R4 DRIFT COMPATIBILITY: the [LEARNED] pair (best, fb) is exactly what sel reads. Under
--      ReachableWith, the step's current_best IS sel z s (definitionally, since f = F q), and the
--      next state is (q', true, sel z s, F(sel z s)) (invariant). Hence
--        · NO WORSENING: sel of the next state is `if F q' ≥ F(sel s) then q' else sel s`, so
--          F(sel s') ≥ F(sel s) and g never increases from a non-optimal reachable state:
--          Worsen = BigWorsen = ∅.
--        · IMPROVEMENT by ≥ 1/N per good draw: if sel s is not optimal, there is a single bit v whose
--          flip raises F by ≥ 1 (covered regime F(sel) ≥ -n: card_p = 0, and by obj_property_m +
--          obj_optimality a non-minimum cover has a 1-bit v whose removal keeps property_q, F rises
--          by exactly 1; uncovered regime: some pair has both endpoints 0, setting one endpoint v to 1
--          lowers card_p by ≥ 1 and raises onemax by 1, F rises by ≥ n). The step draws exactly that
--          flip (mask = flipBit all_zeros v) with probability ≥ hi·(1-hi)^(n-1), because the regime
--          test F(sel) ≥ -n selects rate hi = 1/(n+1) for precisely the bit direction of v (1-bits in
--          the covered regime, 0-bits in the uncovered one) and every other bit stays with
--          probability ≥ 1 - hi. If sel s is already optimal (but q is not), mask = all_zeros makes
--          q' = sel s optimal, g drops to 0 ≥ 1/N. So ε1 ≈ 1/N = Θ(1/n³) and pGood1 ≈ 1/(e(n+1)).
--   R5 FINE-GRAINED: on problemWitness n (no pairs, F = -onemax), the state
--      s = (all_ones_bitstring n, false, all_zeros_bitstring n, 0) has non-optimal query (F = -n < 0
--      = F all_zeros), sel = all_ones, so g = (1 + n)/N with N = (n+1)·card(Sym2 (Fin n)) + n + 2 ≥
--      n + 2 > n + 1 > 0: strictly inside (0,1).
-- 
-- ════════ CANDIDATE 2 ════════
--   Critique of #1: ε1 = 1/N is Θ(1/n³) because the penalty weight n+1 times the maximal number of
--   pairs inflates the range, although only O(n) accepted improvements can ever occur in the covered
--   phase; the normaliser is dominated by the uncovered phase, where each improvement is actually
--   worth ≥ n fitness units.
--   g z s = if (∀ y, F y ≤ F q) then 0
--           else (1 + card_p n z.val (sel z s) + onemax (sel z s)) / (card(Sym2 (Fin n)) + n + 2)
--   state components read: q, b, best [LEARNED], fb [LEARNED].
--   R1: same argument as #1 (numerator ≥ 1, denominator > 0).
--   R2: card_p ≤ card(Sym2), onemax ≤ n.
--   R3: same leaves as #1 plus card_p/onemax of a Bitstring projection (functions out of a countable
--       discrete type).
--   R4: ε is Θ(1/n²) per improving step — BUT the numerator is NOT monotone in F: an accepted
--       multi-bit move with Δcard = -1, Δonemax = +k (k ≤ n) raises F by (n+1) - k > 0 yet raises the
--       numerator by k - 1. So Worsen ≠ ∅ and its mass (multi-flip draws, ≥ 2 bits at rate 1/(n+1))
--       must be shown ≤ p/2 and BigWorsen ≤ ε·p/4 — the latter fails (a 2-flip worsening draw has
--       probability Θ(1/n²) > ε·p/4 = Θ(1/n³)).
--   R5: as #1, g = (1 + n)/(card(Sym2)+n+2).
-- 
-- ════════ CANDIDATE 3 ════════
--   Critique of #1/#2: #2 gains a factor n in ε but loses monotonicity, which makes 10g/10h false;
--   #1 is monotone by construction. A structurally different option folds the QUERY into the
--   potential instead of the selected anchor.
--   g z s = if (∀ y, F y ≤ F q) then 0 else (1 - F q) / N n     (N as in #1)
--   state components read: q only (not [LEARNED]).
--   R1, R2, R5: as #1.
--   R4: FAILS the drift-story requirement: the query is a fresh sample, so after an improving draw the
--       NEXT query is again random around the anchor and g jumps up with probability Θ(1) (any draw
--       flipping a useful bit back): Worsen has mass Θ(1) > p/2. The [LEARNED] components do not
--       enter g at all, so the learned anchor cannot drive it down. Rejected.
-- 
-- RANKED SHORTLIST (passing R1–R5):
--   1. CANDIDATE 1 — monotone by construction (Worsen = BigWorsen = ∅ via the fb = F best
--      invariant), opt-iff trivial, bounds from card_p ≤ card(Sym2) and onemax ≤ n, drift ε1 = 1/N,
--      pGood1 = (1/(n+1))·(1 - 1/(n+1))^(n-1), pj1 = (1/((n+1)(n+1)))^n; ε1·pGood1 = Θ(n⁻⁴) ≫ 2⁻ⁿ.
--   2. CANDIDATE 2 — larger ε but non-monotone; BigWorsen mass bound fails; keep only as fallback.
--   (Candidate 3 fails R4.)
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
  @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z state.1)
    (Classical.propDecidable _) 0
    ((1 - (problemClass n).F z
        (if state.2.1 then
          (if (problemClass n).F z state.1 ≥ state.2.2.2 then state.1 else state.2.2.1)
        else state.1))
      / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2))
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have key : ∀ x : Bitstring n, 0 ≤ (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro x
    have hc0 : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have ho0 : (0:ℝ) ≤ (onemax x : ℝ) := by
      first
        | exact onemax_lb x
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n x
        | linarith [onemax_lb x]
        | linarith [onemax_lb n x]
        | (have h := onemax_lb x; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val x : ℝ) := mul_nonneg hn1 hc0
    apply div_nonneg
    · rw [obj_F_eq]
      linarith
    · positivity
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
  · rw [if_neg h]
    exact key _

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have key : ∀ x : Bitstring n, (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) ≤ 1 := by
    intro x
    have hc' : card_p n z.val x ≤ Fintype.card (Sym2 (Fin n)) := by
      unfold card_p
      exact (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)
    have hc : (card_p n z.val x : ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := by
      exact_mod_cast hc'
    have hon : (onemax x : ℝ) ≤ (n:ℝ) := by
      first
        | exact onemax_ub x
        | exact_mod_cast onemax_ub x
        | exact onemax_ub
        | exact_mod_cast onemax_ub
        | exact onemax_ub _
        | exact onemax_ub n x
        | exact_mod_cast onemax_ub n x
        | linarith [onemax_ub x]
        | linarith [onemax_ub n x]
        | (have h := onemax_ub x; exact_mod_cast h)
        | (have h := onemax_ub (n := n) x; exact_mod_cast h)
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm := mul_le_mul_of_nonneg_left hc hn1
    rw [div_le_one (by positivity), obj_F_eq]
    linarith
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
    norm_num
  · rw [if_neg h]
    exact key _

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  have key : ∀ x : Bitstring n, 0 < (1 - (problemClass n).F z x) /
      (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro x
    have hc0 : (0:ℝ) ≤ (card_p n z.val x : ℝ) := Nat.cast_nonneg _
    have ho0 : (0:ℝ) ≤ (onemax x : ℝ) := by
      first
        | exact onemax_lb x
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n x
        | linarith [onemax_lb x]
        | linarith [onemax_lb n x]
        | (have h := onemax_lb x; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
    have hn1 : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val x : ℝ) := mul_nonneg hn1 hc0
    apply div_pos
    · rw [obj_F_eq]
      linarith
    · positivity
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hq]
  unfold potential1_fun
  by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => le_refl 0⟩
  · rw [if_neg h]
    constructor
    · intro hle
      exact absurd hle (not_le.mpr (key _))
    · intro h'
      exact absurd h' h

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0), ?_⟩
  have hnot : ¬ ∀ y, (problemClass n).F (problemWitness n) y ≤
      (problemClass n).F (problemWitness n) (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩) := by
    intro h
    have h0 := h (all_zeros_bitstring n)
    rw [obj_witness_F_flip_zero, obj_witness_F] at h0
    first
      | (rw [onemax_all_zeros] at h0; norm_num at h0)
      | (simp [onemax_all_zeros] at h0; linarith)
      | (simp [onemax_all_zeros] at h0)
      | (have h1 : onemax (all_zeros_bitstring n) = 0 := (onemax_eq_zero_iff _).mpr rfl
         rw [h1] at h0; norm_num at h0)
  have hval : potential1_fun n (problemWitness n)
      (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, false, all_zeros_bitstring n, 0) =
      (1 - (-1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    unfold potential1_fun
    rw [if_neg hnot]
    rw [← obj_witness_F_flip_zero n]
    rfl
  rw [hval]
  have h1 : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1
  have hC : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) := by positivity
  constructor
  · apply div_pos
    · norm_num
    · positivity
  · rw [div_lt_one (by positivity)]
    linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  unfold potential1_fun
  apply Measurable.ite
  · exact measurable_fst (Set.to_countable {q : Bitstring n |
      ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q}).measurableSet
  · exact measurable_const
  · apply Measurable.div_const
    apply Measurable.const_sub
    refine (measurable_of_countable ((problemClass n).F z)).comp ?_
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        ((measurable_of_countable ((problemClass n).F z)).comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)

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
-- NOTATION (all sets/constants below are written with these abbreviations INLINED in Lean, since
-- auxiliary definitions are not extracted). F := (problemClass n).F z. For s : (algorithm1 n).State:
--   cb s  := if s.2.1 then (if F s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1
--   cbf s := if s.2.1 then (if F s.1 ≥ s.2.2.2 then F s.1 else s.2.2.2) else F s.1
--   hi := (1:ENNReal) / ((n:ENNReal) + 1),  lo := (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
--   R s : Fin n → ENNReal := if cbf s ≥ -(n:ℝ) then (fun i => if getBit (cb s) i then hi else lo)
--                                            else (fun i => if getBit (cb s) i then lo else hi)
--   mask s u := rand_bits_of_rand2_vec n (R s) u
-- These are EXACTLY the current_best / current_best_fitness / rates / sampler call that
-- algorithm1_step computes on input (u, s, F s.1) — the fitness fed under ReachableWith — so
--   algorithm1_step n (u, s, F s.1) = (xorBitstring (cb s) (mask s u), true, cb s, cbf s)   (STEP EQ).
--   N n := ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2.
-- Invariant INV (by induction on ReachableWith, NOT via ReachableState — it is false for arbitrary
-- fed fitness): s.2.1 = true → s.2.2.2 = F s.2.2.1. Consequence: cbf s = F (cb s) at every reachable s.
-- 
-- 1. RECALL.
--    g z s = if (∀ y, F y ≤ F s.1) then 0 else (1 - F (cb s)) / N n     (cb s is the potential's sel)
--    [LEARNED] components read: bestSoFar s.2.2.1 and bestFitnessSoFar s.2.2.2 (through cb s).
--    sampler: per-bit rand_bits_of_rand2_vec n (R s) u, XOR-composed with the anchor cb s.
-- 
-- 2. GOOD SET AND ε1.
--    Improving-bit predicate (β : Bool is the regime's favoured bit value):
--      Q x β v := F x + 1 ≤ F (flipBit x v) ∧ getBit x v = β
--    Target mask:
--      T s := if -(n:ℝ) ≤ cbf s then Tb (cb s) true else Tb (cb s) false, where
--      Tb x β := if (∃ v, Q x β v) then flipBit (all_zeros_bitstring n)
--                     (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => Q x β v))
--                else all_zeros_bitstring n
--    Good1 n z s = {u | rand_bits_of_rand2_vec n (R s) u = T s}
--    ε1 n = 1 / N n
--    WHY: take reachable s with g s > 0, so s.1 is not optimal and g s = (1 - F(cb s))/N.
--    By STEP EQ the new state is s' = (xorBitstring (cb s) (T s), true, cb s, cbf s), and by INV
--    cbf s = F(cb s).
--    (a) Then-branch (an improving bit v* = epsilon exists, Classical.epsilon_spec): new query
--        q' = xorBitstring (cb s) (flipBit zeros v*) = flipBit (cb s) v* with F q' ≥ F(cb s) + 1.
--        If q' is optimal, g s' = 0 ≤ g s - 1/N because 1 - F(cb s) ≥ 1 (F ≤ 0). Otherwise
--        cb s' = (if F q' ≥ cbf s then q' else cb s) = q', so g s' = (1 - F q')/N ≤ (1 - F(cb s) - 1)/N
--        = g s - 1/N.
--    (b) Else-branch (no improving bit in the favoured direction): then cb s is OPTIMAL. Covered
--        regime (-n ≤ F(cb s)): card_p (cb s) = 0 (a positive count forces F ≤ -(n+1)), so
--        property_q holds; if cb s were not optimal, obj_optimality gives a cover y with smaller
--        onemax, obj_property_m then refutes property_r (cb s), i.e. some v with getBit (cb s) v = true
--        keeps property_q after the flip, and F rises by exactly 1 — a Q-witness with β = true,
--        contradiction. Uncovered regime (F(cb s) < -n): card_p ≥ 1, pick an uncovered pair
--        e = s(a,b) (both bits false); flipping a covers e and uncovers nothing, so card_p drops by
--        ≥ 1 and onemax rises by 1: F rises by ≥ n ≥ 1 — a Q-witness with β = false, contradiction.
--        So cb s is optimal, T s = zeros, q' = xorBitstring (cb s) zeros = cb s is optimal and
--        g s' = 0 ≤ g s - 1/N.
--    WORST CASE: a covered, non-minimum anchor with exactly one removable vertex (the only good
--    draw is that single 1→0 flip); ε1 = 1/N is attained there (F rises by exactly 1).
-- 
-- 3. pGood1.
--    pGood1 n = (1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)
--    COMPUTATION (no invariant, no problem theory needed): by prob_rand_bits_vec_of_unif3_toReal,
--    P[mask = T s] = ∏ i, (if getBit (T s) i then (R s i).toReal else 1 - (R s i).toReal).
--    Every rate is hi or lo, hi.toReal = 1/(n+1), lo.toReal = 1/((n+1)(n+1)) ≤ hi.toReal, so every
--    "stay" factor 1 - r_i ≥ n/(n+1).
--    · T s = flipBit zeros v*: the factor at v* is (R s v*).toReal = hi.toReal = 1/(n+1), because
--      v* satisfies getBit (cb s) v* = β with β = true exactly when cbf s ≥ -n — which is exactly
--      the case split in R s that assigns hi (covered: 1-bits get hi; uncovered: 0-bits get hi).
--      The other n-1 factors are ≥ n/(n+1) (Finset.mul_prod_erase + Finset.prod_le_prod +
--      Finset.prod_const, card (univ.erase v*) = n - 1). Product ≥ pGood1 n.
--    · T s = zeros: product = ∏ (1 - r_i) ≥ (n/(n+1))^n = (n/(n+1))·(n/(n+1))^(n-1) ≥ pGood1 n since
--      n/(n+1) ≥ 1/(n+1).
--    Holds at EVERY state (reachable or not); the per-index hps side condition (R s i).toReal ∈ [0,1]
--    is ENNReal.toReal_nonneg plus hi, lo < 1.
-- 
-- 4. NEGATIVE SETS.
--    Can g increase from a reachable non-optimal s? NO. By STEP EQ + INV, cb s' = (if F q' ≥ F(cb s)
--    then q' else cb s), so F(cb s') ≥ F(cb s), hence g s' ∈ {0, (1 - F(cb s'))/N} ≤ (1 - F(cb s))/N = g s.
--    Worsen1 n z s = ∅ and BigWorsen1 n z s = ∅.
--    One-line fact for 10g: "a draw that increases g would contradict F(cb s') ≥ F(cb s), which is the
--    elitist selection `if F q' ≥ cbf s then q' else cb s` together with INV (cbf s = F (cb s))."
-- 
-- 5. JUMP SET AND pj1.
--    xstar := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, F y ≤ F x)
--    (an optimum exists: Bitstring n is finite — it injects into Fin n → Bool via getBit,
--    bitstring_ext_iff — so Set.exists_max_image on Set.univ gives one; epsilon_spec picks it).
--    Jump1 n z s = {u | rand_bits_of_rand2_vec n (R s) u = xorBitstring (cb s) xstar}
--    pj1 n = (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)      (0 < pj1 < 1 since the base is in (0,1)
--                                                            and n ≥ 1)
--    WHY g = 0: by STEP EQ the new query is xorBitstring (cb s) (xorBitstring (cb s) xstar) = xstar
--    (xor_bitstring_xxy), which is optimal, so the guard of g holds and g s' = 0. No invariant needed.
--    WHY mass ≥ pj1 at EVERY reachable state (F2): every factor of the product is ≥ lo.toReal =
--    1/((n+1)(n+1)): a "flip" factor is hi.toReal or lo.toReal, both ≥ lo.toReal; a "stay" factor is
--    ≥ 1 - hi.toReal = n/(n+1) ≥ 1/((n+1)(n+1)). Finset.prod_le_prod + prod_const + Finset.card_fin.
--    This holds for ALL states: R s is recomputed from constants each step.
-- 
-- 6. SPEEDUP CERTIFICATE.
--    ε1 n * pGood1 n = (1/N n) · (1/(n+1)) · (n/(n+1))^(n-1).
--    Lower bound: Fintype.card (Sym2 (Fin n)) ≤ n·n (Sym2.mk is a surjection from Fin n × Fin n,
--    Fintype.card_le_of_surjective), so N n ≤ (n+1)n² + n + 2 ≤ (n+1)³; Bernoulli
--    (one_add_mul_le_pow with a = -1/(n+1), m = n-1) gives (n/(n+1))^(n-1) ≥ 1 - (n-1)/(n+1) = 2/(n+1).
--    Hence ε1·pGood1 ≥ 2/(n+1)⁵.
--    With ε0 n · p0 n = 2⁻ⁿ take δ = 1 and n0 = 23: (1+1)·2⁻ⁿ < 2/(n+1)⁵ ⟺ (n+1)⁵ < 2ⁿ, which holds for
--    all n ≥ 23 (crossover: n = 22 fails, 23⁵ = 6436343 > 4194304 = 2²²; n = 23 holds, 24⁵ = 7962624
--    < 8388608 = 2²³).
--    This IS a polynomial-vs-exponential inequality: induction on n ≥ 23, base case n = 23 by
--    norm_num, step (k+1)⁵ ≤ 2k⁵ for k = n+1 ≥ 24 (since k⁵ ≥ 24k⁴ ≥ 5k⁴ + 10k³ + 10k² + 5k + 1).
-- 
-- 7. LEAN PROVABILITY CHECK.
--    10e: Good1 and Jump1 — idiom (iii): measurableSet_eq_fun_of_countable with the draw side
--         measurable_rand_bits_of_rand2_vec_joint (rates R measurable in the state as in Stage 1c) and
--         the state side a function of cb (and, for Good1, the real guard -n ≤ cbf via
--         Measurable.ite / measurableSet_le) composed with countable-domain maps
--         (measurable_of_countable). Worsen1, BigWorsen1 — idiom (i) MeasurableSet.const False / ∅.
--    10f: INV (fb = F best when initialised), proved by induction on the ReachableWith hypothesis
--         directly (it does NOT follow from ReachableState, which allows arbitrary fed fitness); plus
--         STEP EQ (unfold algorithm1_step, rand-independent selection) and the problem lemmas
--         obj_F_eq, obj_optimality, obj_property_m for the else-branch.
--    10h: prob_rand_bits_vec_of_unif3_toReal; hps from ENNReal.toReal_nonneg and hi, lo < 1
--         (ENNReal.div_lt_of_lt_mul), rates are constants recomputed each step (no clamp invariant).
--    10i: prob_rand_bits_vec_of_unif3_toReal again; uniform bound lo^n valid at every state, no
--         invariant needed.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1 (n : PNat) : ℝ :=
  1 / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)

noncomputable def pGood1 (n : PNat) : ℝ :=
  (1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)

noncomputable def pj1 (n : PNat) : ℝ :=
  (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have hC : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
  apply div_pos one_pos
  positivity

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  exact mul_pos (div_pos one_pos (by linarith)) (pow_pos (div_pos hn (by linarith)) _)

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  exact pow_pos (div_pos one_pos (by nlinarith)) _

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hb0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hb1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 := by
    rw [div_lt_one (by nlinarith)]
    nlinarith
  have hk : (n:ℕ) ≠ 0 := by have := n.pos; omega
  first
    | exact pow_lt_one₀ hb0 hb1 hk
    | exact pow_lt_one hb0 hb1 hk
    | exact (pow_lt_one_iff_of_nonneg hb0 hk).mpr hb1

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  -- polynomial beats exponential, in ℕ
  have hpowN : ∀ k : ℕ, 24 ≤ k → (k + 1) ^ 5 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h0 : 25 ≤ k + 1 := by omega
      have h1 : 25 * (k + 1) ≤ (k + 1) ^ 2 := by
        calc 25 * (k + 1) ≤ (k + 1) * (k + 1) := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 2 := by ring
      have h2 : 25 * (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by
        calc 25 * (k + 1) ^ 2 ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 3 := by ring
      have h3 : 25 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by
        calc 25 * (k + 1) ^ 3 ≤ (k + 1) * (k + 1) ^ 3 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 4 := by ring
      have h4 : 25 * (k + 1) ^ 4 ≤ (k + 1) ^ 5 := by
        calc 25 * (k + 1) ^ 4 ≤ (k + 1) * (k + 1) ^ 4 := Nat.mul_le_mul_right _ h0
          _ = (k + 1) ^ 5 := by ring
      have hstep : (k + 1 + 1) ^ 5 ≤ 2 * (k + 1) ^ 5 := by nlinarith
      calc (k + 1 + 1) ^ 5 ≤ 2 * (k + 1) ^ 5 := hstep
        _ < 2 * 2 ^ k := by linarith
        _ = 2 ^ (k + 1) := by ring
  refine ⟨1, by norm_num, 23, ?_⟩
  intro n hn
  unfold ε0 p0
  have hp : (punif_n n).toReal = ((2:ℝ) ^ (n:ℕ))⁻¹ := by
    have h2 : ((2:ENNReal)⁻¹).toReal = (2:ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv]
      norm_num
    first
      | (unfold punif_n; simp; rw [h2, inv_pow])
      | (unfold punif_n; simp only [ENNReal.toReal_pow, one_div, h2, inv_pow])
      | (unfold punif_n; simp [h2, inv_pow])
      | (simp [punif_n, h2, inv_pow])
      | (simp [punif_n]; rw [h2, inv_pow])
      | (unfold punif_n; simp [ENNReal.toReal_pow, ENNReal.toReal_inv, one_div, inv_pow])
  have hn' : (23:ℕ) < (n:ℕ) := by exact_mod_cast hn
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hpow : ((n:ℝ) + 1) ^ 5 < (2:ℝ) ^ (n:ℕ) := by
    have h := hpowN (n:ℕ) (by omega)
    exact_mod_cast h
  have hsurj : Function.Surjective (fun p : Fin n × Fin n => Sym2.mk p) := by
    first
      | exact fun s => Quot.exists_rep s
      | (intro s
         refine Sym2.ind (fun a b => ?_) s
         exact ⟨(a, b), rfl⟩)
      | (intro s
         induction s using Sym2.ind with
         | _ a b => exact ⟨(a, b), rfl⟩)
  have hC' : Fintype.card (Sym2 (Fin n)) ≤ (n:ℕ) * (n:ℕ) := by
    have h := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hC : (Fintype.card (Sym2 (Fin n)) : ℝ) ≤ (n:ℝ) * (n:ℝ) := by exact_mod_cast hC'
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2 := by positivity
  have hNle : ((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2 ≤ ((n:ℝ) + 1) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)
    nlinarith [hm, hn1, sq_nonneg (n:ℝ)]
  -- Bernoulli
  have hB : 2 / ((n:ℝ) + 1) ≤ ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) := by
    have ha1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have ha : (-2:ℝ) ≤ -(1 / ((n:ℝ) + 1)) := by linarith
    have h := one_add_mul_le_pow ha ((n:ℕ) - 1)
    have heq : (n:ℝ) / ((n:ℝ) + 1) = 1 + -(1 / ((n:ℝ) + 1)) := by
      field_simp
    have hm : (((n:ℕ) - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub n.pos]
      simp
    rw [heq]
    calc 2 / ((n:ℝ) + 1) = 1 + (((n:ℕ) - 1 : ℕ) : ℝ) * -(1 / ((n:ℝ) + 1)) := by
          rw [hm]
          field_simp
          ring
      _ ≤ (1 + -(1 / ((n:ℝ) + 1))) ^ ((n:ℕ) - 1) := h
  have key : 2 / ((n:ℝ) + 1) ^ 5 ≤ ε1 n * pGood1 n := by
    unfold ε1 pGood1
    calc 2 / ((n:ℝ) + 1) ^ 5
        = (1 / ((n:ℝ) + 1) ^ 3) * ((1 / ((n:ℝ) + 1)) * (2 / ((n:ℝ) + 1))) := by
          field_simp
          ring
      _ ≤ (1 / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) *
            ((1 / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)) := by
          apply mul_le_mul (one_div_le_one_div_of_le hN hNle)
            (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity) (by positivity)
  rw [hp]
  have h3 : (1:ℝ) / (2:ℝ) ^ (n:ℕ) < 1 / ((n:ℝ) + 1) ^ 5 :=
    one_div_lt_one_div_of_lt (by positivity) hpow
  have h4 : (1 + 1 : ℝ) * (1 * ((2:ℝ) ^ (n:ℕ))⁻¹) = 2 * (1 / (2:ℝ) ^ (n:ℕ)) := by ring
  rw [h4]
  calc 2 * (1 / (2:ℝ) ^ (n:ℕ)) < 2 * (1 / ((n:ℝ) + 1) ^ 5) := by linarith
    _ = 2 / ((n:ℝ) + 1) ^ 5 := by ring
    _ ≤ ε1 n * pGood1 n := key

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (if (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) ≥ -(n:ℝ) then
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / ((n:ENNReal) + 1)
            else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))
       else
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
            else (1:ENNReal) / ((n:ENNReal) + 1)))
      u =
    @ite (Bitstring n)
      (∃ v : Fin n,
        (problemClass n).F z (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤
          (problemClass n).F z (flipBit (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧
        getBit (if s.2.1 then
            (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v =
          (if -(n:ℝ) ≤ (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) then true else false))
      (Classical.propDecidable _)
      (flipBit (all_zeros_bitstring n)
        (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
          (problemClass n).F z (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤
            (problemClass n).F z (flipBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧
          getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v =
            (if -(n:ℝ) ≤ (if s.2.1 then
                (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
              else (problemClass n).F z s.1) then true else false))))
      (all_zeros_bitstring n) }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | rand_bits_of_rand2_vec n
      (if (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2)
            else (problemClass n).F z s.1) ≥ -(n:ℝ) then
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / ((n:ENNReal) + 1)
            else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))
       else
         (fun i => if getBit (if s.2.1 then
              (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i
            then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))
            else (1:ENNReal) / ((n:ENNReal) + 1)))
      u =
    xorBitstring (if s.2.1 then
        (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)
      (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  have hFm : Measurable ((problemClass n).F z) := measurable_of_countable _
  have hfst : Measurable (Prod.fst : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) →
      (algorithm1 n).State) := measurable_fst
  have hcb : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcbf : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ ?_ ?_) ?_
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact hFm.comp measurable_fst
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
    · exact hFm.comp measurable_fst
  have hdraw : ∀ (hiR loR : ENNReal), Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (if (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) q.1 ≥ -(n:ℝ) then
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then hiR else loR)
        else
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then loR else hiR))
        q.2) := by
    intro hiR loR
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le measurable_const (hcbf.comp measurable_fst)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
  have hβ : Measurable (fun s : (algorithm1 n).State =>
      if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false) :=
    Measurable.ite (measurableSet_le measurable_const hcbf) measurable_const measurable_const
  have hT := (measurable_of_countable (fun p : Bitstring n × Bool =>
          @ite (Bitstring n)
            (∃ v : Fin n, (problemClass n).F z p.1 + 1 ≤ (problemClass n).F z (flipBit p.1 v) ∧ getBit p.1 v = p.2)
            (Classical.propDecidable _)
            (flipBit (all_zeros_bitstring n)
              (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v =>
                (problemClass n).F z p.1 + 1 ≤ (problemClass n).F z (flipBit p.1 v) ∧ getBit p.1 v = p.2)))
            (all_zeros_bitstring n))).comp
      ((Measurable.prod (f := fun s : (algorithm1 n).State =>
          ((if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) hcb hβ).comp hfst)
  exact measurableSet_eq_fun_of_countable (hdraw ((1:ENNReal) / ((n:ENNReal) + 1)) ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))) hT

lemma ms_Worsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | (simp only [Worsen1, Set.mem_empty_iff_false, Set.setOf_false]; exact MeasurableSet.empty)
    | simp [Worsen1]

lemma ms_BigWorsen1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen1 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | (simp only [BigWorsen1, Set.mem_empty_iff_false, Set.setOf_false]; exact MeasurableSet.empty)
    | simp [BigWorsen1]

lemma ms_Jump1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump1 n z q.1} := by
  have hFm : Measurable ((problemClass n).F z) := measurable_of_countable _
  have hfst : Measurable (Prod.fst : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) →
      (algorithm1 n).State) := measurable_fst
  have hcb : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_fst ?_) measurable_fst
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hcbf : Measurable (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := by
    refine Measurable.ite ?_ (Measurable.ite ?_ ?_ ?_) ?_
    · exact (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    · exact measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
        (hFm.comp measurable_fst)
    · exact hFm.comp measurable_fst
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
    · exact hFm.comp measurable_fst
  have hdraw : ∀ (hiR loR : ENNReal), Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      rand_bits_of_rand2_vec n
        (if (fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) q.1 ≥ -(n:ℝ) then
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then hiR else loR)
        else
          (fun i => if getBit ((fun s : (algorithm1 n).State => (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) q.1) i then loR else hiR))
        q.2) := by
    intro hiR loR
    refine measurable_rand_bits_of_rand2_vec_joint n ?_ measurable_snd
    refine Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le measurable_const (hcbf.comp measurable_fst)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
    · exact measurable_pi_lambda _ (fun i => Measurable.ite
        (((measurable_of_countable (fun x : Bitstring n => getBit x i)).comp
          (hcb.comp measurable_fst)) (measurableSet_singleton true))
        measurable_const measurable_const)
  have hT := (measurable_of_countable (fun x : Bitstring n => xorBitstring x
      (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
        (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)))).comp (hcb.comp hfst)
  exact measurableSet_eq_fun_of_countable (hdraw ((1:ENNReal) / ((n:ENNReal) + 1)) ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)))) hT

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  -- ── generic facts ──
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hon : ∀ w : Bitstring n, onemax w ≤ (n:ℝ) := by
    intro w
    first
        | exact onemax_ub w
        | exact_mod_cast onemax_ub w
        | exact onemax_ub
        | exact_mod_cast onemax_ub
        | exact onemax_ub _
        | exact onemax_ub n w
        | exact_mod_cast onemax_ub n w
        | linarith [onemax_ub w]
        | linarith [onemax_ub n w]
        | (have h := onemax_ub w; exact_mod_cast h)
        | (have h := onemax_ub (n := n) w; exact_mod_cast h)
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have hxz : ∀ c : Bitstring n, xorBitstring c (all_zeros_bitstring n) = c := by
    intro c
    apply (bitstring_ext_iff _ _).mp
    intro i
    simp [getBit_xorBitstring, getBit_all_zeros]
  have hxf : ∀ (c : Bitstring n) (v : Fin n),
      xorBitstring c (flipBit (all_zeros_bitstring n) v) = flipBit c v := by
    intro c v
    apply (bitstring_ext_iff _ _).mp
    intro i
    by_cases hiv : v = i
    · subst hiv
      simp [getBit_xorBitstring, getBit_flipBit_same, getBit_all_zeros]
    · rw [getBit_xorBitstring, getBit_flipBit_ne _ _ _ hiv, getBit_flipBit_ne _ _ _ hiv,
        getBit_all_zeros]
      simp
  have hspec : ∀ (P : Fin n → Prop) (inst : Nonempty (Fin n)), (∃ v, P v) →
      P (@Classical.epsilon (Fin n) inst P) := fun P inst h => Classical.epsilon_spec h
  -- ── step equation ──
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  -- ── invariant: stored fitness is the fitness of the stored best ──
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  -- ── problem lemma: no favoured improving bit ⇒ the anchor is optimal ──
  have hard : ∀ (x : Bitstring n) (c : ℝ), c = (problemClass n).F z x →
      (¬ ∃ v : Fin n, (problemClass n).F z x + 1 ≤ (problemClass n).F z (flipBit x v) ∧
          getBit x v = (if -(n:ℝ) ≤ c then true else false)) →
      ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
    intro x c hc hno
    subst hc
    by_cases hcov : -(n:ℝ) ≤ (problemClass n).F z x
    · rw [if_pos hcov] at hno
      have hcard : card_p n z.val x = 0 := by
        by_contra hne
        have h1' : 1 ≤ card_p n z.val x := Nat.one_le_iff_ne_zero.mpr hne
        have h1 : (1:ℝ) ≤ (card_p n z.val x : ℝ) := by exact_mod_cast h1'
        have hm := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)
        rw [obj_F_eq] at hcov
        linarith [ho0 x]
      have hqx : property_q n z.val x := by
        unfold property_q
        intro e he
        by_contra hne
        have hmem : e ∈ z.val.G.edgeFinset.filter (fun e => ¬ property_p n x e) :=
          Finset.mem_filter.mpr ⟨he, hne⟩
        have h0 := Finset.card_eq_zero.mp hcard
        rw [h0] at hmem
        exact Finset.not_mem_empty _ hmem
      rw [obj_optimality]
      refine ⟨hqx, ?_⟩
      intro y hy
      by_contra hlt
      push_neg at hlt
      have hnotr : ¬ property_r n z.val x :=
        fun hr => absurd (obj_property_m n z x hr y hy) (not_le.mpr hlt)
      unfold property_r at hnotr
      push_neg at hnotr
      obtain ⟨v, hv1, hv2⟩ := hnotr hqx
      apply hno
      refine ⟨v, ?_, hv1⟩
      have hcard' : card_p n z.val (flipBit x v) = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro e he hne
        exact hne (hv2 e he)
      rw [obj_F_eq, obj_F_eq, hcard, hcard', onemax_flipBit_of_true x v hv1]
      push_cast
      linarith
    · rw [if_neg hcov] at hno
      push_neg at hcov
      have hcard : 0 < card_p n z.val x := by
        rcases Nat.eq_zero_or_pos (card_p n z.val x) with h00 | hp
        · exfalso
          rw [obj_F_eq, h00] at hcov
          push_cast at hcov
          linarith [hon x, ho0 x]
        · exact hp
      obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
      rw [Finset.mem_filter] at he
      obtain ⟨heE, hnp⟩ := he
      unfold property_p at hnp
      have hexa : ∃ a, a ∈ e := by
        first
          | (obtain ⟨⟨a, b⟩, rfl⟩ := Quot.exists_rep e
             exact ⟨a, Sym2.mem_mk_left a b⟩)
          | (induction e using Sym2.ind with
             | h a b => exact ⟨a, Sym2.mem_mk_left a b⟩)
      obtain ⟨a, ha⟩ := hexa
      have hxa : getBit x a = false := by
        by_contra hne
        apply hnp
        exact ⟨a, ha, by simpa using hne⟩
      exfalso
      apply hno
      refine ⟨a, ?_, hxa⟩
      have hlt' : card_p n z.val (flipBit x a) < card_p n z.val x := by
        unfold card_p
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨e, ?_, ?_⟩
        · intro e' he'
          simp only [Finset.mem_filter, property_p] at he' ⊢
          refine ⟨he'.1, ?_⟩
          rintro ⟨w, hw, hwx⟩
          apply he'.2
          refine ⟨w, hw, ?_⟩
          have hwa : a ≠ w := by
            rintro rfl
            rw [hxa] at hwx
            exact Bool.false_ne_true hwx
          rw [getBit_flipBit_ne x a w hwa]
          exact hwx
        · simp only [Finset.mem_filter, property_p]
          exact ⟨heE, hnp⟩
        · simp only [Finset.mem_filter, property_p, not_and, not_not]
          intro _
          exact ⟨a, ha, by simp [getBit_flipBit_same, hxa]⟩
      have hlt2 : card_p n z.val (flipBit x a) + 1 ≤ card_p n z.val x := hlt'
      have hlt3 : (card_p n z.val (flipBit x a) : ℝ) + 1 ≤ (card_p n z.val x : ℝ) := by
        exact_mod_cast hlt2
      have hm := mul_le_mul_of_nonneg_left hlt3 (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)
      rw [obj_F_eq, obj_F_eq, onemax_flipBit_of_false x a hxa]
      nlinarith [hm, hn1]
  -- ── potential evaluations ──
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  -- ── main argument ──
  intro s hreach hpos u hu
  have hpos' : 0 < potential1_fun n z s := hpos
  have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
    intro h
    have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
    linarith
  have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    unfold potential1_fun
    exact if_neg hq_notopt
  have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
    have hinv := inv s hreach
    split_ifs with h1 h2 <;> first | rfl | exact hinv h1
  have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
      (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
  show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
    ≤ potential1_fun n z s - ε1 n
  rw [hst, hgs]
  have hu' : rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u =
      @ite (Bitstring n) (∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) (Classical.propDecidable _)
        (flipBit (all_zeros_bitstring n) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) (all_zeros_bitstring n) := hu
  by_cases hex : ∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)
  · rw [if_pos hex] at hu'
    have hv := (hspec _ ⟨⟨0, n.pos⟩⟩ hex).1
    rw [hu', hxf]
    refine le_trans (hle' _ _ _) ?_
    have hge : (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) := by
      linarith [hCF, hv]
    rw [if_pos hge]
    unfold ε1
    rw [div_sub_div_same]
    first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith)
      | (rw [div_le_div_iff_of_pos_right hN]; linarith)
      | (rw [div_le_div_right hN]; linarith)
  · rw [if_neg hex] at hu'
    rw [hu', hxz]
    rw [hopt' _ _ _ (hard _ _ hCF hex)]
    unfold ε1
    rw [div_sub_div_same]
    refine div_nonneg ?_ hN.le
    linarith [hF0 (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)]

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have nonincr : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have hpos' : 0 < potential1_fun n z s := hpos
    have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
      intro h
      have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
      linarith
    have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
      unfold potential1_fun
      exact if_neg hq_notopt
    have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
      have hinv := inv s hreach
      split_ifs with h1 h2 <;> first | rfl | exact hinv h1
    have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
        (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
    show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      ≤ potential1_fun n z s
    rw [hst, hgs]
    refine le_trans (hle' _ _ _) ?_
    by_cases hge : (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)
    · rw [if_pos hge]
      have hFC : (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) ≤ (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) :=
        le_trans (le_of_eq hCF.symm) hge
      first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith [hFC])
      | (rw [div_le_div_iff_of_pos_right hN]; linarith [hFC])
      | (rw [div_le_div_right hN]; linarith [hFC])
    · rw [if_neg hge]
  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr (nonincr s hreach hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have inv : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      s.2.1 = true → s.2.2.2 = (problemClass n).F z s.2.2.1 := by
    intro s hs
    induction hs with
    | base rand =>
      intro h
      exact absurd h (by show ¬ (algorithm1_init n rand).2.1 = true; simp [algorithm1_init])
    | next rand _ ih =>
      intro _
      rw [show (algorithm1 n).step (rand, _, (problemClass n).F z ((algorithm1 n).query _)) = _
        from SE rand _ _]
      dsimp only
      split_ifs with h1 h2 <;> first | rfl | exact ih h1
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have nonincr : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hreach hpos u
    have hpos' : 0 < potential1_fun n z s := hpos
    have hq_notopt : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z s.1 := by
      intro h
      have h0 : potential1_fun n z s ≤ 0 := (potential1_fun_opt n z s).mpr h
      linarith
    have hgs : potential1_fun n z s = (1 - (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1)) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
      unfold potential1_fun
      exact if_neg hq_notopt
    have hCF : (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) = (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) := by
      have hinv := inv s hreach
      split_ifs with h1 h2 <;> first | rfl | exact hinv h1
    have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
        (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
    show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
      ≤ potential1_fun n z s
    rw [hst, hgs]
    refine le_trans (hle' _ _ _) ?_
    by_cases hge : (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) ≥ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)
    · rw [if_pos hge]
      have hFC : (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) ≤ (problemClass n).F z (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u)) :=
        le_trans (le_of_eq hCF.symm) hge
      first
      | (refine div_le_div_of_nonneg_right ?_ hN.le; linarith [hFC])
      | (rw [div_le_div_iff_of_pos_right hN]; linarith [hFC])
      | (rw [div_le_div_right hN]; linarith [hFC])
    · rw [if_neg hge]
  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr (nonincr s hreach hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by linarith
  have ho0 : ∀ w : Bitstring n, (0:ℝ) ≤ onemax w := by
    intro w
    first
        | exact onemax_lb w
        | exact onemax_lb
        | exact onemax_lb _
        | exact onemax_lb n w
        | linarith [onemax_lb w]
        | linarith [onemax_lb n w]
        | (have h := onemax_lb w; exact_mod_cast h)
        | (unfold onemax; positivity)
        | (unfold onemax; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
        | (simp only [onemax]; positivity)
        | positivity
  have hF0 : ∀ w : Bitstring n, (problemClass n).F z w ≤ 0 := by
    intro w
    rw [obj_F_eq]
    have hc0 : (0:ℝ) ≤ (card_p n z.val w : ℝ) := Nat.cast_nonneg _
    have hm0 : (0:ℝ) ≤ ((n:ℝ) + 1) * (card_p n z.val w : ℝ) := mul_nonneg (by linarith) hc0
    linarith [ho0 w]
  have hC0 : (0:ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
  have hN : 0 < (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by positivity
  have key_nonneg : ∀ w : Bitstring n, 0 ≤ (1 - (problemClass n).F z w) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro w
    exact div_nonneg (by linarith [hF0 w]) hN.le
  have SE : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (s : Alg1State n) (f : ℝ),
      algorithm1_step n (u, s, f) =
        (xorBitstring (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if f ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if f ≥ s.2.2.2 then f else s.2.2.2) else f)) := by
    intro u s f
    obtain ⟨q, b, best, fb⟩ := s
    first
      | ((cases b <;> by_cases hc : f ≥ fb <;>
          simp only [algorithm1_step, hc, if_true, if_false, ite_true, ite_false,
            Bool.false_eq_true, eq_self_iff_true, reduceIte] <;> (try rfl)) <;> done)
      | ((cases b <;> simp only [algorithm1_step] <;> split_ifs <;> rfl) <;> done)
      | ((cases b <;> by_cases hc : f ≥ fb <;> simp [algorithm1_step, hc]) <;> done)
      | (cases b <;> rfl)
  have hopt' : ∀ (q' C' : Bitstring n) (CF' : ℝ), (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') →
      potential1_fun n z (q', true, C', CF') = 0 := by
    intro q' C' CF' h
    unfold potential1_fun
    exact if_pos h
  have hle' : ∀ (q' C' : Bitstring n) (CF' : ℝ),
      potential1_fun n z (q', true, C', CF') ≤
        (1 - (problemClass n).F z (if (problemClass n).F z q' ≥ CF' then q' else C')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2) := by
    intro q' C' CF'
    show @ite ℝ (∀ y, (problemClass n).F z y ≤ (problemClass n).F z q') (Classical.propDecidable _) 0
        ((1 - (problemClass n).F z (if true then (if (problemClass n).F z q' ≥ CF' then q' else C') else q')) / (((n:ℝ) + 1) * (Fintype.card (Sym2 (Fin n)) : ℝ) + (n:ℝ) + 2)) ≤ _
    rw [if_pos (rfl : true = true)]
    by_cases h : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z q'
    · rw [if_pos h]
      exact key_nonneg _
    · rw [if_neg h]
  have hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  have hne : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hexm : ∃ x : Bitstring n, ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := Finite.exists_max _
  have hopt : ∀ y, (problemClass n).F z y ≤ (problemClass n).F z (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) := Classical.epsilon_spec hexm
  intro s hreach u hu
  have hst : (algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)) =
      (xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u), true, (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1), (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1)) := SE u s _
  show potential1_fun n z ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0
  rw [hst]
  have hu' : rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) u = xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x)) := hu
  rw [hu', xor_bitstring_xxy]
  exact hopt' _ _ _ hopt

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hhiR : ((1:ENNReal) / ((n:ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [ENNReal.toReal_div]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_add])
  have htoR : ((n:ENNReal) + 1).toReal = (n:ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  have hloR : ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    first
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, htoR]; simp)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add])
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]; simp)
  have hlohi : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / ((n:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hhi1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hrate : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / ((n:ℝ) + 1) ∨
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    intro c x i
    by_cases hc : c ≥ -(n:ℝ)
    · rw [if_pos hc]
      cases getBit x i
      · right; simpa using hloR
      · left; simpa using hhiR
    · rw [if_neg hc]
      cases getBit x i
      · left; simpa using hhiR
      · right; simpa using hloR
  have hstay : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal := by
    intro c x i
    have e1 : (n:ℝ) / ((n:ℝ) + 1) = 1 - 1 / ((n:ℝ) + 1) := by field_simp
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hle1 : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n), ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ≤ 1 := by
    intro c x i
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hvrate : ∀ (c : ℝ) (x : Bitstring n) (v : Fin n),
      getBit x v = (if -(n:ℝ) ≤ c then true else false) →
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) v).toReal = 1 / ((n:ℝ) + 1) := by
    intro c x v h
    by_cases hc : -(n:ℝ) ≤ c
    · have hc' : c ≥ -(n:ℝ) := hc
      rw [if_pos hc] at h
      rw [if_pos hc']
      simpa [h] using hhiR
    · have hc' : ¬ c ≥ -(n:ℝ) := hc
      rw [if_neg hc] at h
      rw [if_neg hc']
      simpa [h] using hhiR
  have prod1 : ∀ (r : Fin n → ℝ) (v : Fin n), (∀ i, (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - r i) →
      r v = 1 / ((n:ℝ) + 1) →
      pGood1 n ≤ ∏ i, (if getBit (flipBit (all_zeros_bitstring n) v) i then r i else 1 - r i) := by
    intro r v hst hrv
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    have h1 : (if getBit (flipBit (all_zeros_bitstring n) v) v then r v else 1 - r v) =
        1 / ((n:ℝ) + 1) := by
      simp [getBit_flipBit_same, getBit_all_zeros, hrv]
    have h2 : ∀ i ∈ Finset.univ.erase v,
        (if getBit (flipBit (all_zeros_bitstring n) v) i then r i else 1 - r i) = 1 - r i := by
      intro i hi
      have hne : v ≠ i := fun h => (Finset.ne_of_mem_erase hi) h.symm
      rw [getBit_flipBit_ne _ _ _ hne, getBit_all_zeros]
      simp
    rw [h1, Finset.prod_congr rfl h2]
    have hc : (Finset.univ.erase v).card = (n:ℕ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have h3 : ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) ≤ ∏ i ∈ Finset.univ.erase v, (1 - r i) := by
      have h := Finset.prod_le_prod (s := Finset.univ.erase v)
        (f := fun _ => (n:ℝ) / ((n:ℝ) + 1)) (g := fun i => 1 - r i)
        (fun i _ => by positivity) (fun i _ => hst i)
      rw [Finset.prod_const, hc] at h
      exact h
    unfold pGood1
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have prod0 : ∀ (r : Fin n → ℝ), (∀ i, (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - r i) →
      pGood1 n ≤ ∏ i, (if getBit (all_zeros_bitstring n) i then r i else 1 - r i) := by
    intro r hst
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (if getBit (all_zeros_bitstring n) i then r i else 1 - r i) = 1 - r i := by
      intro i _
      rw [getBit_all_zeros]
      simp
    rw [Finset.prod_congr rfl h2]
    have h3 : ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) ≤ ∏ i, (1 - r i) := by
      have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => (n:ℝ) / ((n:ℝ) + 1)) (g := fun i => 1 - r i)
        (fun i _ => by positivity) (fun i _ => hst i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hpow : ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) =
        ((n:ℝ) / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) := by
      rw [← _root_.pow_succ']
      congr 1
      omega
    have hge : 1 / ((n:ℝ) + 1) ≤ (n:ℝ) / ((n:ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    unfold pGood1
    calc 1 / ((n:ℝ) + 1) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1)
        ≤ ((n:ℝ) / ((n:ℝ) + 1)) * ((n:ℝ) / ((n:ℝ) + 1)) ^ ((n:ℕ) - 1) :=
          mul_le_mul_of_nonneg_right hge (by positivity)
      _ = ((n:ℝ) / ((n:ℝ) + 1)) ^ (n:ℕ) := hpow.symm
      _ ≤ _ := h3
  have hspec : ∀ (P : Fin n → Prop) (inst : Nonempty (Fin n)), (∃ v, P v) →
      P (@Classical.epsilon (Fin n) inst P) := fun P inst h => Classical.epsilon_spec h
  intro t s _ _
  have hset : {ω | rand (t+1) ω ∈ Good1 n z s} =
      {ω | rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) (rand (t+1) ω) = (@ite (Bitstring n) (∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)) (Classical.propDecidable _) (flipBit (all_zeros_bitstring n) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)))) (all_zeros_bitstring n))} := rfl
  have hps : ∀ i, ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, hle1 _ _ i⟩
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n _ hps rand h_rand (t+1) _]
  by_cases hex : ∃ v : Fin n, (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false)
  · rw [if_pos hex]
    exact prod1 (fun i => ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal) (@Classical.epsilon (Fin n) ⟨⟨0, n.pos⟩⟩ (fun v => (problemClass n).F z (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) + 1 ≤ (problemClass n).F z (flipBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v) ∧ getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) v = (if -(n:ℝ) ≤ (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) then true else false))) (fun i => hstay _ _ i)
      (hvrate _ _ _ (hspec _ ⟨⟨0, n.pos⟩⟩ hex).2)
  · rw [if_neg hex]
    exact prod0 (fun i => ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal) (fun i => hstay _ _ i)

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]
  simp
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  have h1N : (1:ℕ) ≤ (n:ℕ) := n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1N
  have hhiR : ((1:ENNReal) / ((n:ENNReal) + 1)).toReal = 1 / ((n:ℝ) + 1) := by
    first
      | exact one_div_succ_toReal n
      | (rw [ENNReal.toReal_div]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_add])
  have htoR : ((n:ENNReal) + 1).toReal = (n:ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  have hloR : ((1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    first
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, htoR]; simp)
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul]; simp)
      | (simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add])
      | (rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp)]; simp)
  have hlohi : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / ((n:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hhi1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hrate : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / ((n:ℝ) + 1) ∨
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by
    intro c x i
    by_cases hc : c ≥ -(n:ℝ)
    · rw [if_pos hc]
      cases getBit x i
      · right; simpa using hloR
      · left; simpa using hhiR
    · rw [if_neg hc]
      cases getBit x i
      · left; simpa using hhiR
      · right; simpa using hloR
  have hstay : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n),
      (n:ℝ) / ((n:ℝ) + 1) ≤ 1 - ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal := by
    intro c x i
    have e1 : (n:ℝ) / ((n:ℝ) + 1) = 1 - 1 / ((n:ℝ) + 1) := by field_simp
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hle1 : ∀ (c : ℝ) (x : Bitstring n) (i : Fin n), ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ≤ 1 := by
    intro c x i
    rcases hrate c x i with h | h <;> rw [h] <;> linarith
  have hvrate : ∀ (c : ℝ) (x : Bitstring n) (v : Fin n),
      getBit x v = (if -(n:ℝ) ≤ c then true else false) →
      ((if c ≥ -(n:ℝ) then (fun i => if getBit x i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit x i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) v).toReal = 1 / ((n:ℝ) + 1) := by
    intro c x v h
    by_cases hc : -(n:ℝ) ≤ c
    · have hc' : c ≥ -(n:ℝ) := hc
      rw [if_pos hc] at h
      rw [if_pos hc']
      simpa [h] using hhiR
    · have hc' : ¬ c ≥ -(n:ℝ) := hc
      rw [if_neg hc] at h
      rw [if_neg hc']
      simpa [h] using hhiR
  have hlo0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hnn : 1 / ((n:ℝ) + 1) ≤ (n:ℝ) / ((n:ℝ) + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have prodJ : ∀ (T : Bitstring n) (r : Fin n → ℝ),
      (∀ i, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ r i) →
      (∀ i, 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 - r i) →
      pj1 n ≤ ∏ i, (if getBit T i then r i else 1 - r i) := by
    intro T r h1 h2
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
      (g := fun i => if getBit T i then r i else 1 - r i)
      (fun i _ => hlo0)
      (fun i _ => by
        by_cases hb : getBit T i = true
        · simp only [hb, if_true]
          exact h1 i
        · simp only [hb, if_false, Bool.false_eq_true]
          exact h2 i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    unfold pj1
    exact h
  intro t s _
  have hset : {ω | rand (t+1) ω ∈ Jump1 n z s} =
      {ω | rand_bits_of_rand2_vec n (if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) (rand (t+1) ω) = xorBitstring (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x))} := rfl
  have hps : ∀ i, ((if (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then (problemClass n).F z s.1 else s.2.2.2) else (problemClass n).F z s.1) ≥ -(n:ℝ) then (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1))) else (fun i => if getBit (if s.2.1 then (if (problemClass n).F z s.1 ≥ s.2.2.2 then s.1 else s.2.2.1) else s.1) i then (1:ENNReal) / (((n:ENNReal) + 1) * ((n:ENNReal) + 1)) else (1:ENNReal) / ((n:ENNReal) + 1))) i).toReal ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨ENNReal.toReal_nonneg, hle1 _ _ i⟩
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n _ hps rand h_rand (t+1) _]
  apply prodJ
  · intro i
    rcases hrate _ _ i with h | h <;> rw [h] <;> linarith
  · intro i
    exact le_trans (le_trans hlohi hnn) (hstay _ _ i)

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
