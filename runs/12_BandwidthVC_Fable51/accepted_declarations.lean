-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- Accepted declarations of run `rosy-water-774` (Stages 0-10g), extracted from the pipeline
-- checkpoint `checkpoints/rosy-water-774/level_25.pkl.gz` (saved 2026-09-19T11:55:20),
-- field `inner.current_definitions`, from `abbrev Alg1State` onwards (the 184 lines before it are
-- the pipeline's prompt comments). The run did not pass Stage 10h, so there is no runtime theorem.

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




-- @design_rationale_start
-- ```lean4
-- /- POTENTIAL PROPOSALS (Stage 9a, revised after the previous iteration's Stage-10a finding).
-- 
-- Notation. s = (q, isInit, anchor, fAnchor, rDown, rUp); F := (problemClass n).F z; k := bandwidthBound;
-- OPT(s) := ∀ y, F z y ≤ F z q (the Potential.opt right-hand side, decided classically);
-- R := ((n:ℝ)+1)*(k*n) + n (range bound: −R ≤ F ≤ 0, vc_F_lb/vc_F_ub).
-- KEY LESSON FROM THE LAST ITERATION: in algorithm1_step the draw u only determines the NEXT query
-- anchor' ⊕ mask(u); the anchor update anchor' = (if isInit then (if F z q ≥ fAnchor then q else anchor)
-- else q) is fixed by s. A potential that reads the STORED anchor therefore has no draw-dependent
-- decrease (only "new query optimal" lowers it) and fails Stage 10f/10h. Every candidate below that is
-- worth anything reads the EFFECTIVE anchor
--     b(s) := if isInit then (if F z q ≥ F z anchor then q else anchor) else q
-- — the point the step is about to store (on initialised reachable states fAnchor = F z anchor, so b(s)
-- IS anchor'). Then the next state's effective anchor is the better of (b(s) ⊕ mask(u), b(s)), which
-- DOES depend on u.
-- 
-- ──────────────────────────────────────────────────────────────────────────────────────────────
-- CANDIDATE #1 — indicator + two-band lexicographic potential of the EFFECTIVE anchor
-- 
--   g z s = if OPT(s) then 0
--           else if F z b(s) ≥ −(n:ℝ) then 1/2 + (−F z b(s)) / (4 * n)          -- b(s) is a cover: [1/2, 3/4]
--           else 3/4 + (uncovered n k z.val b(s) : ℝ) / (4 * (k * n + 1))       -- b(s) non-cover: (3/4, 1)
--   with b(s) written out as nested atomic ifs: `if s.2.1 then (if F z s.1 ≥ F z s.2.2.1 then s.1 else
--   s.2.2.1) else s.1` (one Bool guard, one ℝ comparison).
--   state components read: q = s.1 (via OPT and b), isInit = s.2.1, anchor = s.2.2.1 [LEARNED].
--   R1 OPT-IFF: g ≤ 0 exactly when q is fitness-maximal — the two band branches are ≥ 1/2 (−F ≥ 0 by
--      vc_F_ub; uncovered ≥ 0), so g ≤ 0 forces the indicator branch, i.e. OPT(s); conversely OPT(s)
--      gives g = 0. All states of the type, all n (denominators 4n ≥ 4, 4(kn+1) ≥ 4).
--   R2 BOUNDS: cover branch: 0 ≤ −F z b ≤ n (vc_F_ub; guard) → [1/2, 3/4]. Non-cover branch:
--      uncovered ≤ kn (vc_uncovered_le) → [3/4, 1). Indicator 0. Hence g ∈ {0} ∪ [1/2, 1).
--   R3 MEASURABILITY STYLE: guards: OPT(s) (preimage under s.1 of a subset of the ⊤-space Bitstring n,
--      closed by Measurable.ite + measurable_fst), `s.2.1 = true` (Bool), `F z s.1 ≥ F z s.2.2.1` and
--      `F z b ≥ −n` (ℝ comparisons, Measurable.ite_ge); leaves: `fun s => F z (…)` and
--      `fun s => (uncovered … (…) : ℝ)` where (…) is s.1, s.2.2.1 or the if-expression b(s) — functions
--      out of the countable ⊤-space Bitstring n composed with measurable_tuple-peelable if/projections
--      (measurable_of_countable … |>.comp, then measurable_tuple / measurable_proj), plus the
--      bool_to_real (getBit · i) leaf pass used at Stages 1c/9e.
--   R4 DRIFT COMPATIBILITY: let s be reachable (ReachableWith, true fitness) and non-optimal, b := b(s),
--      s' := step(u, s, F z q). Then anchor(s') = b (the acceptance test compares F z q with fAnchor =
--      F z anchor), fAnchor(s') = F z b, q' = b ⊕ mask(u), and b(s') = (if F z q' ≥ F z b then q' else b),
--      so F z b(s') ≥ F z b. The band value is monotone non-increasing in fitness (cover → cover with
--      −F no larger; non-cover → non-cover with uncovered no larger, vc_uncovered_le_of_F_le; non-cover →
--      cover crosses from > 3/4 to ≤ 3/4), hence g z s' ≤ g z s: Worsen = BigWorsen = ∅. DECREASE: if
--      mask(u) = e_v for a vertex v with F z (flipBit b v) > F z b (an endpoint of an uncovered edge when
--      b is a non-cover, vc_F_flip_gt_of_uncovered_edge; a redundant chosen vertex when b is a
--      non-minimal cover, vc_F_flip_redundant), then b(s') = flipBit b v and the band drops by ≥
--      1/(4(kn+1)) (uncovered decreases by ≥ 1, or, in the cover band, size decreases by ≥ 1 giving
--      ≥ 1/(4n) ≥ 1/(4(kn+1))); if instead q' is optimal, g z s' = 0 ≤ g z s − 1/2. So ε1 = 1/(4(kn+1))
--      and Good1 = {u | mask(u) = e_v} has probability ps_v·∏_{i≠v}(1 − ps_i) ≥ (1/(2(n+4)))·
--      ((n+2)/(n+4))^(n−1) ≥ 1/(16(n+4)) — Θ(1/n) — at every state whose effective anchor has a 1-bit
--      improving flip.
--      WEAK STATE (honest, carried from Stage 0): a reachable s whose effective anchor is a MINIMAL but
--      not minimum cover has no 1-bit improving flip; there Good1 must be a multi-bit mask, of probability
--      as small as (2/(n+4))^n on a path instance. That obstruction is a property of the algorithm, not
--      of this potential, and Stage 10a will have to report it; this candidate is the best potential
--      the frozen algorithm admits, and it makes the drift PROVABLE at every 1-bit-improvable state.
--   R5 FINE-GRAINED: on problemWitness n (edgeless): s = (all_ones, true, flipBit all_zeros ⟨0,_⟩, −1,
--      rInit, rInit). Query all_ones is not optimal (vc_witness_optimality: optimal ↔ = all_zeros);
--      F (problemWitness n) all_ones = −n < −1 = F anchor, so b(s) = anchor with F = −1 ≥ −n: the cover
--      branch gives g = 1/2 + 1/(4n) ∈ (1/2, 3/4). Concrete point: anchor = flipBit (all_zeros_bitstring n)
--      ⟨0, n.pos⟩ (vc_witness_F_flip_zero), query = all_ones_bitstring n (vc_F_allOnes).
-- 
-- ──────────────────────────────────────────────────────────────────────────────────────────────
-- CRITIQUE of #1. It is exactly what Stage 10 needs, but its cover band charges only the size while the
-- non-cover band ignores size changes entirely; a full-range linear form would make every accepted
-- strict improvement a drop (not only uncovered-decreasing ones), at the price of ε ≈ 1/(2kn²).
-- 
-- CANDIDATE #2 — indicator + linear full-range shortfall of the EFFECTIVE anchor
--   g z s = if OPT(s) then 0 else 1/2 + (−F z b(s)) / (2 * R)          (b(s) as in #1)
--   state components read: s.1, s.2.1, s.2.2.1 [LEARNED].
--   R1: as #1 (the else-branch is ≥ 1/2).  R2: 0 ≤ −F z b ≤ R (vc_F_ub, vc_F_lb) → [1/2, 1].
--   R3: same leaf shapes as #1 minus the uncovered leaf.  R4: same monotonicity (F z b(s') ≥ F z b(s)),
--   Worsen = ∅; every accepted STRICT improvement (integer fitness, gain ≥ 1) drops g by ≥ 1/(2R) ≈
--   1/(2kn²), Θ(1/n) probability at 1-bit-improvable anchors — ε about n/2 times smaller than #1's.
--   R5: same witness point, g = 1/2 + 1/(2R) ∈ (1/2, 1).
-- 
-- ──────────────────────────────────────────────────────────────────────────────────────────────
-- CRITIQUE of #1/#2 vs the previous iteration's accepted potential. The previously accepted g read the
-- STORED anchor s.2.2.1 instead of b(s). It passes R1, R2, R3, R5 identically, but it FAILS R4 as
-- Stage 10 states it: g z (step(u, s, f)) = if (anchor' ⊕ mask(u)) optimal then 0 else band(anchor'),
-- independent of u except through the indicator, so the learned component's improvement is credited
-- one step late and the one-step Good set collapses to "the new query is optimal". It is listed only
-- to record the failure mode.
-- 
-- CANDIDATE #3 — the stored-anchor two-band potential (previous iteration)
--   g z s = if OPT(s) then 0 else if s.2.1 then (if F z s.2.2.1 ≥ −n then 1/2 + (−F z s.2.2.1)/(4n)
--           else 3/4 + uncovered(s.2.2.1)/(4(kn+1))) else 1
--   R1, R2, R3, R5 as before (all proved last iteration). R4: FAILS — no draw-dependent decrease at
--   states whose current query does not already improve the anchor (see critique). Not shortlisted.
-- 
-- ──────────────────────────────────────────────────────────────────────────────────────────────
-- RANKED SHORTLIST (candidates passing R1–R5):
--   1. CANDIDATE #1 — effective-anchor two-band potential: Worsen = ∅, one-step drop ε1 = 1/(4(kn+1)) on
--      the Θ(1/n)-mass set of single improving flips, provable with vc_F_flip_gt_of_uncovered_edge /
--      vc_F_flip_redundant and the fAnchor = F z anchor invariant.
--   2. CANDIDATE #2 — effective-anchor full-range potential: same provability, ε ≈ 1/(2kn²).
--   (CANDIDATE #3 excluded: fails R4 structurally.)
-- -/
-- ```
-- @design_rationale_end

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




-- @design_rationale_start
-- ```lean4
-- /- DRIFT DESIGN (Stage 10a), effective-anchor potential. Notation: q = s.1, isInit = s.2.1,
--    anchor = s.2.2.1; F := (problemClass n).F z; k := bandwidthBound;
--    b(s) := if isInit then (if F q ≥ F anchor then q else anchor) else q   (effective anchor);
--    band(x) := if F x ≥ −n then 1/2 + (−F x)/(4n) else 3/4 + uncovered(x)/(4(kn+1));
--    step_s(u) := (algorithm1 n).step (u, s, F q)  (the step with the TRUE fitness, as in the obligations);
--    q'(u) := (algorithm1 n).query (step_s u) = anchor' ⊕ mask(u), anchor' = stored anchor of step_s u.
--    INVARIANT (proved by induction on ReachableWith): on every reachable s with isInit = true,
--    fAnchor = F anchor; hence anchor' = b(s) on every reachable s (for isInit = false, anchor' = q = b(s)).
-- 
-- 1. RECALL
--    g z s = if (∀ y, F y ≤ F q) then 0 else band(b(s)).
--    [LEARNED] component read: anchor (through b(s)); also q and isInit.
--    Sampler: per-bit rand_bits_of_rand2_vec n ps u with ps i = ofReal(clamp r) for r ∈ {rD', rU'} chosen
--    by getBit anchor' i, clamp into [1/(2(n+4)), 2/(n+4)]; nextQuery = anchor' ⊕ mask.
-- 
-- 2. GOOD SET AND ε1
--    Good1 n z s = { u | ∃ v : Fin n,
--         ( (¬ isCover n k z.val (b s) ∧ ∃ w, z.val.G.Adj v w ∧ getBit (b s) v = false ∧ getBit (b s) w = false)
--         ∨ (isCover n k z.val (b s) ∧ getBit (b s) v = true ∧ ∀ w, z.val.G.Adj w v → getBit (b s) w = true) )
--         ∧ q'(u) = flipBit (b s) v }
--    i.e. the draws whose new query is b(s) with ONE structurally improving flip: an unchosen endpoint of
--    an uncovered edge (when b(s) is not a cover), or a redundant chosen vertex (when it is).
--    ε1 n = 1 / (4 * ((k + 1) * n + 1)).
--    WHY (for reachable non-optimal s, u ∈ Good1): anchor' = b(s) =: b by the invariant, q' = flipBit b v.
--    Non-cover case: vc_uncovered_flip_lt gives uncovered(q') < uncovered(b), so F q' > F b
--    (vc_F_lt_of_uncovered_lt), b(step) = q', and band(q') ≤ band(b) − 1/(4(kn+1)): either q' is still a
--    non-cover (uncovered drops by ≥ 1 in the 3/4-band) or q' is a cover (band ≤ 3/4 while band(b) ≥
--    3/4 + 1/(4(kn+1)) since uncovered(b) ≥ 1, vc_uncovered_pos_of_not_cover). Cover case:
--    vc_F_flip_redundant gives F q' = F b + 1, q' is a cover (vc_isCover_flip_of_redundant), b(step) = q',
--    band drops by exactly 1/(4n). Both drops are ≥ ε1 since 4((k+1)n+1) ≥ max(4n, 4(kn+1)). If q' is
--    optimal, g(step) = 0 ≤ g(s) − ε1 because g(s) ≥ 1/2 ≥ ε1. Worst case is covered: the bound is
--    uniform over states where Good1 is non-empty.
-- 
-- 3. pGood1
--    pGood1 n = 1 / (16 * (n + 4)).
--    Computation where Good1 ≠ ∅: {u | q'(u) = flipBit b v} = {u | mask(u) = e_v} has probability
--    ps_v · ∏_{i≠v} (1 − ps_i) ≥ (1/(2(n+4))) · ((n+2)/(n+4))^(n−1) ≥ (1/(2(n+4))) · 1/8, using
--    log(1−x) ≥ −x/(1−x) (Real.one_sub_inv_le_log_of_pos) with x = 2/(n+4): the product is
--    ≥ exp(−2(n−1)/(n+2)) ≥ exp(−2) > 1/8 (Real.exp_one_lt_d9).
--    ⚠ F1 — HONEST FAILURE: at a reachable non-optimal s whose effective anchor is a MINIMAL but not
--    minimum cover (e.g. the even vertices of a path, reachable as the first query), no vertex is
--    redundant and no edge is uncovered, so Good1 n z s = ∅ and its mass is 0 < pGood1 n. Good1_mass
--    (Stage 10h) is therefore FALSE for this design at those states, exactly as reported last iteration
--    (obstruction B): the only improving move there is a multi-bit mask of probability ≤ (2/(n+4))^n.
--    Everything else in this design is true and will be proved; 10h will carry the one honest sorry.
-- 
-- 4. NEGATIVE SETS — NO, the potential cannot increase. Worsen1 = BigWorsen1 = ∅.
--    Fact for 10g: g(step_s u) > g(s) would contradict F(b(step_s u)) ≥ F(b(s)) — b(step) is the better
--    of (q'(u), anchor') and anchor' = b(s) — together with the monotonicity of band in fitness
--    (cover→cover: −F no larger; non-cover→non-cover: uncovered no larger by vc_uncovered_le_of_F_le;
--    non-cover→cover: from > 3/4 to ≤ 3/4; cover→non-cover impossible by vc_isCover_iff_F_ge), and the
--    indicator branch is 0 ≤ anything.
-- 
-- 5. JUMP SET
--    x*(z) := Classical.choose of `∃ x, ∀ y, F y ≤ F x` (Finite.exists_max on Bitstring n — finite via
--    Finite.of_injective (fun x i => getBit x i) from bitstring_ext_iff, nonempty by all_zeros).
--    Jump1 n z s = { u | q'(u) = x*(z) }.   pj1 n = (1 / (2 * (n + 4)))^n.
--    Every u ∈ Jump1 makes the new query optimal, so g(step) = 0 by potential1_fun_opt.
--    Mass, for EVERY s (F2): q'(u) = anchor' ⊕ mask(u) = x* ⟺ mask(u) = anchor' ⊕ x* (xor_bitstring_xxy),
--    a single target; prob_rand_bits_vec_of_unif3_toReal gives ∏_i (ps_i or 1 − ps_i) with every factor
--    ≥ 1/(2(n+4)) (ps_i ∈ [1/(2(n+4)), 2/(n+4)] by the clamp at the point of use, and 1 − ps_i ≥ 1/2),
--    so ≥ (1/(2(n+4)))^n, independent of s. 0 < pj1 < 1.
-- 
-- 6. SPEEDUP CERTIFICATE (with the constants above; it compares constants only)
--    ε1 n · pGood1 n = 1 / (64 · ((k+1)n + 1)(n + 4)).  ε0 · p0 = 2^(−n).
--    δ = 1, n0 = n0(k) with 2^n > 128 ((k+1)n+1)(n+4) for all n > n0 — e.g. n0 = 20 + 4k works
--    (2^(20+4k) ≥ 2^20·16^k > 128·(k+1)·… crossover by induction: 2^(n+1) = 2·2^n and the quadratic
--    ((k+1)(n+1)+1)(n+5) ≤ 2((k+1)n+1)(n+4) for n ≥ 5). Symbolic argument: polynomial of degree 2 in n
--    (coefficients depending on k) versus 2^n; induction on n from the base case n0 with
--    (n+1)² ≤ 2n² for n ≥ 3. Note: this inequality is TRUE for the declared constants; what is false is
--    10h's claim that pGood1 lower-bounds the Good mass at every state (item 3).
-- 
-- 7. LEAN PROVABILITY
--    10e: Good1 = ⋃ v, ({(s,u) | ImprovingFlip v (b s)} ∩ {(s,u) | q'(u) = flipBit (b s) v}): the first is a
--         preimage of a set of bitstrings under the measurable (s,u) ↦ b(s) (Measurable.ite over
--         projections, as in 9e), the second is idiom (iii) via measurableSet_eq_fun_of_countable with
--         query∘step∘(u, s, F(query s)) measurable (algorithm1_step_meas, measurable_of_countable);
--         countable union. Worsen1/BigWorsen1 = ∅: idiom (i). Jump1: idiom (iii).
--    10f: needs the invariant fAnchor = F anchor (induction on ReachableWith, bridge not even needed) and
--         the flip lemmas of THE PROBLEM; the clamp bound is not needed (query equality is given by u).
--    10h: prob_rand_bits_vec_of_unif3_toReal with hps from the clamp; the single-flip product bound and
--         the exp(−2) > 1/8 estimate — TRUE only where Good1 ≠ ∅; FALSE at minimal-cover anchors (item 3):
--         best-effort proof with one sorry there.
--    10i: same lemma, uniform product bound (1/(2(n+4)))^n; F2 uniformity from the clamp at point of use.
-- -/
-- ```
-- @design_rationale_end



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
