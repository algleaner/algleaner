-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

abbrev Alg1State (n : PNat) : Type := Bitstring n × Bool × Bitstring n × ℝ

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

noncomputable def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2) rand, false, all_zeros_bitstring n, 0)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx) := state
  let best : Bitstring n := if isInitialised then (if fx' ≥ fx then x' else x) else x'
  let bestFit : ℝ := if isInitialised then (if fx' ≥ fx then fx' else fx) else fx'
  let y : Bitstring n := rand_bits_of_rand2 n (1/2) rand
  let m : Bitstring n := rand_bits_of_rand2 n (1/3) (fun j => rand (j + n))
  let L : ℕ := 2 * bandwidthBound + 1
  let windowFull : Bool := decide (∀ i : Fin n, (i:ℕ) < L → getBit y i = true)
  let nextQuery : Bitstring n :=
    bitstring_ofFn (fun i => if windowFull then
        (if (i:ℕ) < L then xor (getBit best i) (getBit m i) else getBit y i)
      else getBit y i)
  (nextQuery, true, best, bestFit)

-- ==================== Stage 2 ====================
lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  haveI hcount : Countable (Bitstring n) :=
    Function.Injective.countable (f := fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  -- the query assembly as a map out of a countable discrete type
  let Φ : Bitstring n × Bitstring n × Bitstring n → Bitstring n := fun w =>
    bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
          getBit w.1 i = true) then
        (if (i:ℕ) < 2 * bandwidthBound + 1 then xor (getBit w.2.2 i) (getBit w.2.1 i)
         else getBit w.1 i)
      else getBit w.1 i)
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hB : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 then (if p.2.2 ≥ p.2.1.2.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1) := by
    measurable_tuple <;> measurable_proj
  have hBF : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      if p.2.1.2.1 then (if p.2.2 ≥ p.2.1.2.2.2 then p.2.2 else p.2.1.2.2.2) else p.2.2) := by
    measurable_tuple <;> measurable_proj
  have hy : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      rand_bits_of_rand2 n (1/2) p.1) :=
    (measurable_rand_bits_of_rand2 n (1/2)).comp measurable_fst
  have hshift : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      fun j : ℕ => p.1 (j + n)) :=
    measurable_pi_lambda _ (fun j => (measurable_pi_apply (j + (n:ℕ))).comp measurable_fst)
  have hm : Measurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      rand_bits_of_rand2 n (1/3) (fun j : ℕ => p.1 (j + n))) :=
    (measurable_rand_bits_of_rand2 n (1/3)).comp hshift
  have heq : algorithm1_step n = fun p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ =>
      (Φ (rand_bits_of_rand2 n (1/2) p.1, rand_bits_of_rand2 n (1/3) (fun j : ℕ => p.1 (j + n)),
          if p.2.1.2.1 then (if p.2.2 ≥ p.2.1.2.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1),
       true,
       (if p.2.1.2.1 then (if p.2.2 ≥ p.2.1.2.2.2 then p.2.1.1 else p.2.1.2.2.1) else p.2.1.1),
       (if p.2.1.2.1 then (if p.2.2 ≥ p.2.1.2.2.2 then p.2.2 else p.2.1.2.2.2) else p.2.2)) := by
    funext p
    obtain ⟨r, ⟨a, b, c, d⟩, f⟩ := p
    rfl
  rw [heq]
  first
  | exact (hΦ.comp (hy.prod_mk (hm.prod_mk hB))).prod_mk
      (measurable_const.prod_mk (hB.prod_mk hBF))
  | exact (hΦ.comp (hy.prodMk (hm.prodMk hB))).prodMk
      (measurable_const.prodMk (hB.prodMk hBF))

-- ==================== Stage 3 ====================
lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  -- CASE A: both samplers use constant biases (1/2 and 1/3); reachability is not needed.
  obtain ⟨q, isInit, b, fb⟩ := state
  have h13 : (1/3 : ENNReal) < 1 := by
    rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  -- the incumbent the step will use (fitness fed = 0)
  have key : ∀ (B y m : Bitstring n), y = x → m = xorBitstring B x →
      bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
            getBit y i = true) then
          (if (i:ℕ) < 2 * bandwidthBound + 1 then xor (getBit B i) (getBit m i) else getBit y i)
        else getBit y i) = x := by
    intro B y m hy hm
    subst hy hm
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn]
    split_ifs
    · rw [getBit_xorBitstring]
      cases getBit B i <;> cases getBit y i <;> rfl
    · rfl
    · rfl
  refine ⟨fun j => if j < (n:ℕ) then rand_of_bitstring n x j
      else rand_of_bitstring n (xorBitstring
        (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) (j - n), 0, ?_⟩
  have hy : rand_bits_of_rand2 n (1/2) (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
      else rand_of_bitstring n (xorBitstring
        (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) (j - n)) = x := by
    have h1 : rand_bits_of_rand2 n (1/2) (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) (j - n))
        = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x) := by
      unfold rand_bits_of_rand2
      congr 1
      funext i
      simp [i.isLt]
    rw [h1]
    exact rand_inverse' n x
  have hm : rand_bits_of_rand2 n (1/3) (fun j => (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
      else rand_of_bitstring n (xorBitstring
        (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) (j - n)) (j + n))
      = xorBitstring (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x := by
    have h1 : (fun j => (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) (j - n)) (j + n))
        = rand_of_bitstring n (xorBitstring
          (if isInit then (if (0:ℝ) ≥ fb then q else b) else q) x) := by
      funext j
      simp
    rw [h1]
    exact rand_inverse_general' n (1/3) h13 _
  first
  | exact key _ _ _ hy hm
  | (unfold algorithm1_query algorithm1_step; exact key _ _ _ hy hm)
  | (unfold algorithm1_query algorithm1_step; dsimp only; exact key _ _ _ hy hm)

-- ==================== Stage 4 ====================
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state _hreach f
  obtain ⟨q, isInit, b, fb⟩ := state
  have h13 : (1/3 : ENNReal) < 1 := by
    rw [one_div]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  have key : ∀ (x B y m : Bitstring n), y = x → m = xorBitstring B x →
      bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
            getBit y i = true) then
          (if (i:ℕ) < 2 * bandwidthBound + 1 then xor (getBit B i) (getBit m i) else getBit y i)
        else getBit y i) = x := by
    intro x B y m hy hm
    subst hy hm
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn]
    split_ifs
    · rw [getBit_xorBitstring]
      cases getBit B i <;> cases getBit y i <;> rfl
    · rfl
    · rfl
  have hinv : ∀ x : Bitstring n,
      algorithm1_query n (algorithm1_step n (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if f ≥ fb then q else b) else q) x) (j - n), (q, isInit, b, fb), f)) = x := by
    intro x
    have hy : rand_bits_of_rand2 n (1/2) (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if f ≥ fb then q else b) else q) x) (j - n)) = x := by
      have h1 : rand_bits_of_rand2 n (1/2) (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
          else rand_of_bitstring n (xorBitstring
            (if isInit then (if f ≥ fb then q else b) else q) x) (j - n))
          = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x) := by
        unfold rand_bits_of_rand2
        congr 1
        funext i
        simp [i.isLt]
      rw [h1]
      exact rand_inverse' n x
    have hm : rand_bits_of_rand2 n (1/3) (fun j => (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if f ≥ fb then q else b) else q) x) (j - n)) (j + n))
        = xorBitstring (if isInit then (if f ≥ fb then q else b) else q) x := by
      have h1 : (fun j => (fun j => if j < (n:ℕ) then rand_of_bitstring n x j
          else rand_of_bitstring n (xorBitstring
            (if isInit then (if f ≥ fb then q else b) else q) x) (j - n)) (j + n))
          = rand_of_bitstring n (xorBitstring
            (if isInit then (if f ≥ fb then q else b) else q) x) := by
        funext j
        simp
      rw [h1]
      exact rand_inverse_general' n (1/3) h13 _
    first
    | exact key _ _ _ _ hy hm
    | (unfold algorithm1_query algorithm1_step; exact key _ _ _ _ hy hm)
    | (unfold algorithm1_query algorithm1_step; dsimp only; exact key _ _ _ _ hy hm)
  refine ⟨fun j => if j < (n:ℕ) then rand_of_bitstring n (all_zeros_bitstring n) j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if f ≥ fb then q else b) else q) (all_zeros_bitstring n)) (j - n),
    fun j => if j < (n:ℕ) then rand_of_bitstring n (all_ones_bitstring n) j
        else rand_of_bitstring n (xorBitstring
          (if isInit then (if f ≥ fb then q else b) else q) (all_ones_bitstring n)) (j - n), ?_⟩
  rw [hinv, hinv]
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
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  have h12r : ((1/2 : ENNReal)).toReal = 1/2 := by rw [ENNReal.toReal_div]; simp
  have h13r : ((1/3 : ENNReal)).toReal = 1/3 := by rw [ENNReal.toReal_div]; simp
  let R : ℕ → Set.Icc (0:ℝ) 1 := fun j =>
    if j < (n:ℕ) then (⟨0, by norm_num⟩ : Set.Icc (0:ℝ) 1) else ⟨1, by norm_num⟩
  have hY : rand_bits_of_rand2 n (1/2) R = all_ones_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_ones, if_pos]
    show ((R i : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/2 : ENNReal)).toReal
    rw [h12r]
    simp [R, i.isLt]
  have hM : rand_bits_of_rand2 n (1/3) (fun j => R (j + n)) = all_zeros_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_zeros, if_neg]
    show ¬ (((R (i + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/3 : ENNReal)).toReal)
    rw [h13r]
    simp [R]
    norm_num
  have hq : algorithm1_query n (algorithm1_step n (R, algorithm1_init n rand_const_one, 0)) =
      bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
            getBit (rand_bits_of_rand2 n (1/2) R) i = true) then
          (if (i:ℕ) < 2 * bandwidthBound + 1 then
            xor (getBit (rand_bits_of_rand2 n (1/2) rand_const_one) i)
              (getBit (rand_bits_of_rand2 n (1/3) (fun j => R (j + n))) i)
           else getBit (rand_bits_of_rand2 n (1/2) R) i)
        else getBit (rand_bits_of_rand2 n (1/2) R) i) := rfl
  refine ⟨R, algorithm1_init n rand_const_one, 0, ReachableState.base rand_const_one, ?_⟩
  rw [hq, hY, hM, hz]
  intro h
  have h0 := congrArg (fun w => getBit w ⟨0, n.pos⟩) h
  simp only [getBit_ofFn, getBit_all_ones, getBit_all_zeros] at h0
  rw [if_pos (by simp), if_pos (by simp)] at h0
  simp at h0

-- ==================== Stage 6 ====================
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  have allzeros : (bitstring_ofFn fun _ => false) = all_zeros_bitstring n := by rfl
  have hz : rand_bits_of_rand2 n (1/2) rand_const_one = all_zeros_bitstring n := by
    unfold rand_bits_of_rand2 rand_const_one
    norm_num [ENNReal.toReal_inv]
    exact allzeros
  have h12r : ((1/2 : ENNReal)).toReal = 1/2 := by rw [ENNReal.toReal_div]; simp
  have h13r : ((1/3 : ENNReal)).toReal = 1/3 := by rw [ENNReal.toReal_div]; simp
  -- R: zeros on the primary coordinates, ones on the shifted ones (window full, mask zero)
  let R : ℕ → Set.Icc (0:ℝ) 1 := fun j =>
    if j < (n:ℕ) then (⟨0, by norm_num⟩ : Set.Icc (0:ℝ) 1) else ⟨1, by norm_num⟩
  -- R0: zeros everywhere (window full, mask all-ones)
  let R0 : ℕ → Set.Icc (0:ℝ) 1 := fun _ => (⟨0, by norm_num⟩ : Set.Icc (0:ℝ) 1)
  have hY : rand_bits_of_rand2 n (1/2) R = all_ones_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_ones, if_pos]
    show ((R i : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/2 : ENNReal)).toReal
    rw [h12r]
    simp [R, i.isLt]
  have hM : rand_bits_of_rand2 n (1/3) (fun j => R (j + n)) = all_zeros_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_zeros, if_neg]
    show ¬ (((R (i + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/3 : ENNReal)).toReal)
    rw [h13r]
    simp [R]
    norm_num
  have hY0 : rand_bits_of_rand2 n (1/2) R0 = all_ones_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_ones, if_pos]
    show ((R0 i : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/2 : ENNReal)).toReal
    rw [h12r]
    simp [R0]
  have hM0 : rand_bits_of_rand2 n (1/3) (fun j => R0 (j + n)) = all_ones_bitstring n := by
    apply (bitstring_ext_iff _ _).mp
    intro i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, getBit_all_ones, if_pos]
    show ((R0 (i + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ ((1/3 : ENNReal)).toReal
    rw [h13r]
    simp [R0]
  have hL0 : ((⟨0, n.pos⟩ : Fin n) : ℕ) < 2 * bandwidthBound + 1 := by simp
  -- bit 0 of the next query under R is bit 0 of the incumbent
  have hbit : ∀ (q : Bitstring n) (i : Bool) (b : Bitstring n) (fb f : ℝ),
      getBit (algorithm1_query n (algorithm1_step n (R, (q, i, b, fb), f))) ⟨0, n.pos⟩
        = getBit (if i then (if f ≥ fb then q else b) else q) ⟨0, n.pos⟩ := by
    intro q i b fb f
    have hq : algorithm1_query n (algorithm1_step n (R, (q, i, b, fb), f)) =
        bitstring_ofFn (fun j => if decide (∀ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 →
              getBit (rand_bits_of_rand2 n (1/2) R) j = true) then
            (if (j:ℕ) < 2 * bandwidthBound + 1 then
              xor (getBit (if i then (if f ≥ fb then q else b) else q) j)
                (getBit (rand_bits_of_rand2 n (1/3) (fun t => R (t + n))) j)
             else getBit (rand_bits_of_rand2 n (1/2) R) j)
          else getBit (rand_bits_of_rand2 n (1/2) R) j) := rfl
    rw [hq, hY, hM, getBit_ofFn, if_pos (by simp [getBit_all_ones]), if_pos hL0,
      getBit_all_zeros]
    simp
  -- bit 0 of the next query under R0 is the negation of bit 0 of the incumbent
  have hbit0 : ∀ (q : Bitstring n) (i : Bool) (b : Bitstring n) (fb f : ℝ),
      getBit (algorithm1_query n (algorithm1_step n (R0, (q, i, b, fb), f))) ⟨0, n.pos⟩
        = xor (getBit (if i then (if f ≥ fb then q else b) else q) ⟨0, n.pos⟩) true := by
    intro q i b fb f
    have hq : algorithm1_query n (algorithm1_step n (R0, (q, i, b, fb), f)) =
        bitstring_ofFn (fun j => if decide (∀ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 →
              getBit (rand_bits_of_rand2 n (1/2) R0) j = true) then
            (if (j:ℕ) < 2 * bandwidthBound + 1 then
              xor (getBit (if i then (if f ≥ fb then q else b) else q) j)
                (getBit (rand_bits_of_rand2 n (1/3) (fun t => R0 (t + n))) j)
             else getBit (rand_bits_of_rand2 n (1/2) R0) j)
          else getBit (rand_bits_of_rand2 n (1/2) R0) j) := rfl
    rw [hq, hY0, hM0, getBit_ofFn, if_pos (by simp [getBit_all_ones]), if_pos hL0,
      getBit_all_ones]
  -- the reachable witness state s1 = step (R0, init rand_const_one, 0)
  have hinit : algorithm1_init n rand_const_one
      = (rand_bits_of_rand2 n (1/2) rand_const_one, false, all_zeros_bitstring n, 0) := rfl
  have hs1q : getBit (algorithm1_step n (R0, algorithm1_init n rand_const_one, 0)).1 ⟨0, n.pos⟩
      = true := by
    have h := hbit0 (rand_bits_of_rand2 n (1/2) rand_const_one) false (all_zeros_bitstring n) 0 0
    rw [← hinit] at h
    have h2 : algorithm1_query n (algorithm1_step n (R0, algorithm1_init n rand_const_one, 0))
        = (algorithm1_step n (R0, algorithm1_init n rand_const_one, 0)).1 := rfl
    rw [h2] at h
    rw [h, hz]
    simp [getBit_all_zeros]
  have hs1b : (algorithm1_step n (R0, algorithm1_init n rand_const_one, 0)).2.2.1
      = all_zeros_bitstring n :=
    (show (algorithm1_step n (R0, algorithm1_init n rand_const_one, 0)).2.2.1
        = rand_bits_of_rand2 n (1/2) rand_const_one from rfl).trans hz
  refine ⟨algorithm1_step n (R0, algorithm1_init n rand_const_one, 0),
    ReachableState.next R0 0 (ReachableState.base rand_const_one),
    rand_const_one, R, 1, -1, -2, ?_⟩
  -- name the intermediate states and expose their tuple form
  set s1 := algorithm1_step n (R0, algorithm1_init n rand_const_one, 0) with hs1
  have hs1i : s1.2.1 = true := rfl
  have hs1f : s1.2.2.2 = 0 := rfl
  have hT : ∀ g : ℝ, algorithm1_step n (rand_const_one, s1, g) =
      ((algorithm1_step n (rand_const_one, s1, g)).1, true,
        (if g ≥ 0 then s1.1 else s1.2.2.1), (if g ≥ 0 then g else 0)) := by
    intro g
    obtain ⟨a, b, c, d⟩ := s1
    simp only at hs1i hs1f
    subst hs1i hs1f
    rfl
  intro h
  have h0 := congrArg (fun w => getBit w ⟨0, n.pos⟩) h
  simp only at h0
  rw [hT 1, hT (-1), hbit, hbit] at h0
  have c1 : (1:ℝ) ≥ 0 := by norm_num
  have c2 : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  have c3 : ¬ ((-2:ℝ) ≥ 1) := by norm_num
  have c4 : ¬ ((-2:ℝ) ≥ 0) := by norm_num
  simp only [c1, c2, c3, c4, ↓reduceIte, if_true, if_false] at h0
  rw [hs1q, hs1b, getBit_all_zeros] at h0
  exact Bool.noConfusion h0

-- ==================== Stage 7 ====================
lemma algorithm1_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg1State n,
  algorithm1_query n s1 = algorithm1_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, true, all_zeros_bitstring n, 0),
          (all_zeros_bitstring n, false, all_zeros_bitstring n, 0), rfl, ?_⟩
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
  first
  | exact Measurable.prod_mk (measurable_rand_bits_of_rand2 n (1/2)) measurable_const
  | measurable_tuple <;> exact measurable_rand_bits_of_rand2 n (1/2)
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
    ((algorithm1 n).step  = algorithm1_step n) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================
-- @design_rationale_start
-- ```lean4
-- /- POTENTIAL PROPOSALS (Stage 8) — algorithm1 = window-repair random search, state (q, isInit, b, fb)
-- 
-- Notation (z fixed, F := (problemClass n).F z): Fopt := ⨆ y, F y (the optimum value; F ≤ 0 by vc_F_ub,
-- so the sup is finite); L := 2k+1 (k = bandwidthBound); η := 1/(4·3^L);
-- R := (n+1)·(k·n) + n; e(s) := if isInit then (if F q ≥ F b then q else b) else q (effective best:
-- the incumbent the next step keeps, on reachable states where fb = F b);
-- t(x) := min 1 ((Fopt − F x)/(R + 1)) ∈ [0,1] (normalised fitness gap, clamped).
-- 
-- CANDIDATE 1 (near-indicator, graded by the incumbent's gap)
--   g z s = if Fopt ≤ F q then 0 else (1 − η) + η · t(e s)
--   components read: q, isInit, b [LEARNED].
--   R1 OPT-IFF: the else-branch is ≥ 1 − η > 0, so g ≤ 0 ⇔ the guard holds ⇔ Fopt ≤ F q ⇔ q is
--      fitness-maximal (∀ y, F y ≤ Fopt by le_ciSup; conversely ciSup_le). Every state, every n.
--   R2 BOUNDS: 0 by the guard, or (1−η) + η·t with t ∈ [0,1] (clamp; numerator ≥ 0 by le_ciSup) and
--      0 < η < 1, so the value is in [1−η, 1] ⊆ [0,1].
--   R3 MEASURABILITY: depends on s only through (q, isInit, b), a countable discrete triple:
--      measurable_of_countable ∘ projection (same as the potential-measurability idiom).
--   R4 DRIFT: the drift is carried by the JUMP event, not by small steps. From every reachable state the
--      next query equals a fixed optimum x* with probability ≥ 2⁻ⁿ(1 + 3^{−L}) (two disjoint boxes:
--      y = x*, whose window is never all-ones since an optimum is a minimal cover and the window
--      contains every neighbour of vertex min(k, …); or y = ones on the window and x* elsewhere, with the
--      repair bits m_i = b_i xor x*_i, each of probability ≥ 1/3). That event drops g from ≥ 1−η to 0,
--      so ε1 = 1 − η. g never increases on reachable non-optimal states: elitism gives
--      F(e s') ≥ F(e s) (invariant fb = F b when isInit, via ReachableWith) so t cannot grow, and the
--      only other value is 0. Hence Worsen = BigWorsen = ∅.
--      ε1 · pGood1 = (1 − η)(1 + 3^{−L}) 2⁻ⁿ > (1 + 3^{−L}/4) 2⁻ⁿ: a CONSTANT-factor gain over random
--      search (honest: runtime still Θ(2ⁿ)).
--   R5 FINE-GRAINED: on problemWitness n (edgeless, optimum all-zeros, Fopt = 0), the state
--      (q, true, q, −1) with q = flipBit zeros ⟨0,_⟩ (F q = −1) has g = 1 − η + η/(R+1) ∈ (0,1).
-- 
-- CRITIQUE → CANDIDATE 2 (scaled indicator): g = if Fopt ≤ F q then 0 else 1 − η. Same ε1, same
--   Worsen = ∅ with NO invariant needed, and it does take the value 1 − η ∈ (0,1); but it is
--   two-valued — it carries no information about the incumbent, which the Stage-9d rationale asks us
--   to avoid. Ranked below 1 for that reason, though its proofs are shorter.
-- 
-- CRITIQUE → CANDIDATE 3 (pure normalised gap): g = min 1 ((Fopt − F e + [q not optimal])/(R+1)) (the
--   previous generation's potential). Graded and monotone, but ε = 1/(R+1) ≈ 1/(k n²): with this
--   design's pGood ≈ 2⁻ⁿ the product falls far below random search. Rejected on ε.
-- 
-- RANKED SHORTLIST (R1–R5 pass for all three):
--   1. CANDIDATE 1 — ε1 = 1 − η, Worsen = ∅, graded by the incumbent; cost: one reachability
--      invariant (isInit → fb = F b) at Stage 10g.
--   2. CANDIDATE 2 — same constants, simplest proofs, but only two-valued.
--   3. CANDIDATE 3 — graded but ε too small for this design's jump-driven drift.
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
  let Fopt : ℝ := ⨆ y : Bitstring n, (problemClass n).F z y
  let e : Bitstring n :=
    if state.2.1 then
      (if (problemClass n).F z state.1 ≥ (problemClass n).F z state.2.2.1 then state.1
       else state.2.2.1)
    else state.1
  let η : ℝ := 1 / (4 * 3 ^ (2 * bandwidthBound + 1))
  let R : ℝ := ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ)
  if Fopt ≤ (problemClass n).F z state.1 then 0
  else (1 - η) + η * min 1 ((Fopt - (problemClass n).F z e) / (R + 1))
lemma potential1_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≥ 0 := by
  intro z s
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hdef : potential1_fun n z s =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := rfl
  rw [hdef]
  have he := hle (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1)
  have hmin : 0 ≤ min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) :=
    le_min zero_le_one (div_nonneg (by linarith) hR.le)
  by_cases hg : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
  · rw [if_pos hg]
  · rw [if_neg hg]
    have := mul_nonneg hη0.le hmin
    linarith

lemma potential1_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    potential1_fun n z s ≤ 1 := by
  intro z s
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hdef : potential1_fun n z s =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := rfl
  rw [hdef]
  have hm1 := min_le_left (1:ℝ) (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1))
  by_cases hg : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
  · rw [if_pos hg]; norm_num
  · rw [if_neg hg]
    have := mul_le_mul_of_nonneg_left hm1 hη0.le
    linarith

-- ==================== Stage 14 ====================
lemma potential1_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm1 n).State,
    (potential1_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm1 n).query s)) := by
  intro z s
  haveI : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hdef : potential1_fun n z s =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := rfl
  have hq : (algorithm1 n).query s = s.1 := rfl
  rw [hdef, hq]
  have he := hle (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1)
  have hmin : 0 ≤ min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) :=
    le_min zero_le_one (div_nonneg (by linarith) hR.le)
  constructor
  · intro hg0
    by_cases hg : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
    · intro y
      exact le_trans (hle y) hg
    · rw [if_neg hg] at hg0
      have := mul_nonneg hη0.le hmin
      exfalso
      linarith
  · intro hopt
    have hFo : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1 := ciSup_le hopt
    rw [if_pos hFo]

-- ==================== Stage 15 ====================
lemma potential1_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm1 n).State,
    0 < potential1_fun n z s ∧ potential1_fun n z s < 1 := by
  haveI : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  have hn2 : (2:ℕ) ≤ (n:ℕ) := hn
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
  have hk : (0:ℝ) ≤ (bandwidthBound : ℝ) := Nat.cast_nonneg _
  have hRn : (n:ℝ) ≤ ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) := by
    have : (0:ℝ) ≤ ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) := by positivity
    linarith
  let z := problemWitness n
  let q : Bitstring n := flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hF0 : (problemClass n).F z (all_zeros_bitstring n) = 0 := by
    first
    | (rw [vc_witness_F, (onemax_eq_zero_iff _).mpr rfl]; simp)
    | (rw [vc_witness_F n, (onemax_eq_zero_iff _).mpr rfl]; simp)
    | (rw [vc_witness_F]; simp [onemax_all_zeros])
  have hFo : (⨆ y : Bitstring n, (problemClass n).F z y) = 0 :=
    le_antisymm (ciSup_le hub) (le_ciSup_of_le hbdd (all_zeros_bitstring n) (le_of_eq hF0.symm))
  have hFq : (problemClass n).F z q = -1 := by
    first
    | exact vc_witness_F_flip_zero
    | exact vc_witness_F_flip_zero n
    | exact vc_witness_F_flip_zero (n := n)
  refine ⟨z, (q, false, q, 0), ?_⟩
  have hdef : potential1_fun n z (q, false, q, 0) =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z q then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z q)
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := rfl
  rw [hdef, hFo, hFq, if_neg (by norm_num)]
  have ht0 : (0:ℝ) < (0 - -1) / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1) :=
    div_pos (by norm_num) hR
  have ht1 : (0 - -1) / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1) < (1:ℝ) :=
    (div_lt_one hR).mpr (by linarith)
  rw [min_eq_right ht1.le]
  have hp := mul_pos hη0 ht0
  have hl := mul_lt_of_lt_one_right hη0 ht1
  constructor
  · linarith
  · linarith

-- ==================== Stage 16 ====================
lemma potential1_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential1_fun n z) := by
  intro z
  haveI hcount : Countable (Bitstring n) :=
    Function.Injective.countable (f := fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  let G : Bitstring n × Bool × Bitstring n → ℝ :=
    fun t => potential1_fun n z ((t.1, t.2.1, t.2.2, 0) : Alg1State n)
  have hG : Measurable G := measurable_of_countable G
  have hproj : Measurable (fun s : (algorithm1 n).State =>
      ((s.1, s.2.1, s.2.2.1) : Bitstring n × Bool × Bitstring n)) := by
    first
    | exact measurable_fst.prod_mk ((measurable_fst.comp measurable_snd).prod_mk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    | exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    | measurable_tuple <;> measurable_proj
  have heq : potential1_fun n z = G ∘ (fun s : (algorithm1 n).State =>
      ((s.1, s.2.1, s.2.2.1) : Bitstring n × Bool × Bitstring n)) := by
    funext s
    rfl
  rw [heq]
  exact hG.comp hproj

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
-- ```lean4
-- /- STAGE 10a — DRIFT DESIGN (window-repair random search + near-indicator potential)
-- 
-- Notation: F := (problemClass n).F z, Fopt := ⨆ y, F y, L := 2k+1 (k = bandwidthBound),
-- η := 1/(4·3^L), a := (1/3)^L, R := (n+1)(k n) + n. Draw u : ℕ → [0,1]; y(u) := rand_bits_of_rand2 n
-- (1/2) u (coordinates 0..n−1), m(u) := rand_bits_of_rand2 n (1/3) (fun j => u (j+n)) (coordinates
-- n..2n−1).
-- 
-- 1. RECALL
--    g z s = if Fopt ≤ F s.1 then 0 else (1 − η) + η·min 1 ((Fopt − F(e s))/(R+1)),
--      e s = if s.2.1 then (if F s.1 ≥ F s.2.2.1 then s.1 else s.2.2.1) else s.1.
--    [LEARNED] component read: best s.2.2.1 (through e s).
--    Sampler: two SCALAR samplers rand_bits_of_rand2 (bias 1/2 on the primary block, 1/3 on the
--      shifted block), combined by the window-repair map.
-- 
-- 2. GOOD SET AND ε1
--    Good1 n z s = { u | ∀ y, F y ≤ F (algorithm1_query n (algorithm1_step n (u, s, F (algorithm1_query n s)))) }
--      (the next query is fitness-maximal).
--    ε1 n = 1 − 1/(4·3^(2k+1)).
--    WHY: for u ∈ Good1, potential1_fun_opt gives g(step) ≤ 0, hence = 0 (nonneg). For non-optimal s,
--      g s = (1−η) + η·(≥ 0) ≥ 1 − η = ε1. So g(step) = 0 ≤ g s − ε1. Uniform over ALL states: no
--      invariant, no worst case beyond "g s ≥ 1 − η off the optimum".
-- 
-- 3. pGood1
--    pGood1 n = (1/2)^n · (1 + (1/3)^(2k+1)).
--    Fix an optimum x* (exists: Bitstring n is finite). STRUCTURAL LEMMA: some i < n with i < L has
--      x*_i = false. Proof: otherwise take v := k if k < n, else v := 0; every neighbour u of v satisfies
--      |u − v| ≤ k (vc_bandwidth, vc_bandwidth'), hence u < L and u < n, so x*_u = true; then
--      vc_F_flip_redundant (x* is a cover by vc_optimality) gives F(flip x* v) = F x* + 1 > F x*,
--      contradicting optimality. (If v has no neighbours the same lemma applies vacuously.)
--    Two DISJOINT boxes inside Good1 (both sub-boxes of randBox on one draw rand (t+1)):
--      E1 = { u | y(u) = x* }            — box on I = {0..n−1}, thresholds 1/2, pattern x*.
--           On E1, windowFull(y) is false (structural lemma), so the query is y = x*. Mass 2⁻ⁿ.
--      E2 = { u | y_i(u) = (i < L ? true : x*_i) for i < n,  m_i(u) = best'_i xor x*_i for i < n, i < L }
--           where best' = the incumbent the step selects at s (a function of s only).
--           — box on I = {0..n−1} ∪ {n+i : i < min(n, L)}, thresholds 1/2 resp. 1/3.
--           On E2 the window is full, the repaired bits are best'_i xor (best'_i xor x*_i) = x*_i, and
--           the other bits are y_i = x*_i: the query is x*. Mass 2⁻ⁿ · Π_{i<min(n,L)} (1/3 or 2/3)
--           ≥ 2⁻ⁿ · (1/3)^L.
--      E1 ∩ E2 = ∅ (they disagree on the coordinate i < L where x*_i = false).
--    Hence μ(Good1) ≥ μ(E1) + μ(E2) ≥ 2⁻ⁿ (1 + (1/3)^L) = pGood1 n, at EVERY reachable state
--    (indeed every state). Worst case = every state: this is a flat bound, as for random search.
-- 
-- 4. NEGATIVE SETS
--    Can g increase from a reachable non-optimal s? NO. Worsen1 = ∅, BigWorsen1 = ∅.
--    If the next query is optimal, g' = 0 ≤ g. Otherwise g' = (1−η) + η·min 1 (gap(e s')/(R+1)); on
--    reachable states the invariant "s.2.1 = true → s.2.2.2 = F s.2.2.1" (ReachableWith feeds the true
--    fitness; proved by induction) makes the step's incumbent equal to e s, and e s' is the better of
--    the new query and that incumbent (s'.2.1 = true), so F(e s') ≥ F(e s) and gap(e s') ≤ gap(e s).
--    One-line fact for 10g: "a draw that increases g would contradict F(e s') ≥ F(e s) (elitist
--    incumbent + the bestFit invariant) when the new query is not optimal, and g' = 0 when it is."
-- 
-- 5. JUMP SET
--    Jump1 n z s = Good1 n z s;  pj1 n = pGood1 n = (1/2)^n·(1 + (1/3)^(2k+1)) ∈ (0,1) for n ≥ 1.
--    Every u ∈ Jump1 gives an optimal next query, hence g = 0 (potential1_fun_opt). The mass bound of
--    item 3 holds at EVERY state (optimal ones included) — it uses no non-optimality hypothesis.
-- 
-- 6. SPEEDUP CERTIFICATE
--    ε1 n · pGood1 n = (1 − a/4)(1 + a)·2⁻ⁿ with a = (1/3)^(2k+1) ∈ (0, 1/3].
--    δ = a/4, n0 = 1:  (1 − a/4)(1 + a) = 1 + 3a/4 − a²/4 ≥ 1 + 3a/4 − a/12 = 1 + 2a/3 > 1 + a/4.
--    So (1 + δ)·2⁻ⁿ < ε1 n · pGood1 n for EVERY n (pure algebra after cancelling 2⁻ⁿ > 0; no
--    induction). HONEST SCOPE: this is a constant-factor improvement over random search
--    (runtime bound 4·2ⁿ/((1−a/4)(1+a))), not a change in the exponential order.
-- 
-- 7. LEAN PROVABILITY CHECK
--    10e: Worsen/BigWorsen: idiom (i). Good/Jump: preimage of the (measurable, since Bitstring n is
--      countable with ⊤ σ-algebra) set of optimal points under (s,u) ↦ query(step(u, s, F(query s))),
--      measurable from algorithm1_step_meas, algorithm1_query_meas and (problemClass n).measurable z.
--    10f: potential1_fun_opt + potential1_nonneg + the "else-branch ≥ 1−η" bound; no invariant.
--    10g: worsens needs the bestFit invariant via reachableState_of_reachableWith/ReachableWith
--      induction; bigworsens follows from worsens (∅ ⊆ ∅); jumps = potential1_fun_opt.
--    10h/10i: NOT the vec lemma: the mass comes from h_rand.2.2 (the randBox formula) applied to the
--      two boxes E1, E2, plus measure_union (disjoint, measurableSet_randBox) and measure_mono
--      (E1 ∪ E2 ⊆ Good1). No `hps` side condition beyond 1/2, 1/3 ∈ [0,1].
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================
noncomputable def ε1  (n : PNat) : ℝ := 1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1))

noncomputable def pGood1  (n : PNat) : ℝ :=
  (1 / 2 : ℝ) ^ (n:ℕ) * (1 + (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1))

noncomputable def pj1 (n : PNat) : ℝ :=
  (1 / 2 : ℝ) ^ (n:ℕ) * (1 + (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1))

-- ==================== Stage 20 ====================
lemma eps1_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε1 n  := by
  unfold ε1
  have h3 : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
    first
    | exact one_le_pow₀ (by norm_num)
    | exact one_le_pow_of_one_le (by norm_num) _
    | exact one_le_pow_of_one_le' (by norm_num) _
  have : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

lemma pGood1_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood1 n  := by
  unfold pGood1
  positivity

lemma pj1_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj1 n := by
  unfold pj1
  positivity

lemma pj1_lt_one (n : PNat) (n_gt_two : 2 < n) : pj1 n < 1 := by
  unfold pj1
  have hc0 : (0:ℝ) ≤ (1 / 2 : ℝ) ^ (n:ℕ) := by positivity
  have hc : (1 / 2 : ℝ) ^ (n:ℕ) ≤ 1 / 2 := by
    have h1 : 1 ≤ (n:ℕ) := n.pos
    calc (1 / 2 : ℝ) ^ (n:ℕ) ≤ (1 / 2 : ℝ) ^ (1:ℕ) := by
          first
          | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
          | exact pow_le_pow_right_of_le_one₀ (by norm_num) (by norm_num) h1
          | exact pow_le_pow_right_of_le_one (by norm_num) (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have ha : (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) < 1 := by
    first
    | exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    | exact pow_lt_one (by norm_num) (by norm_num) (by omega)
  have ha0 : (0:ℝ) ≤ (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) := by positivity
  nlinarith

lemma drift1_beats_drift0 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε0 n * p0 n) < ε1 n * pGood1 n := by
  refine ⟨(1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) / 4, by positivity, 1, ?_⟩
  intro n _hn
  have h0 : ε0 n * p0 n = (1 / 2 : ℝ) ^ (n:ℕ) := by
    have hp : (punif_n n).toReal = ((2:ℝ) ^ (n:ℕ))⁻¹ := by
      first
      | (unfold punif_n; simp [ENNReal.toReal_inv, ENNReal.toReal_pow])
      | (unfold punif_n; norm_num [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div])
      | (simp [punif_n, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div])
      | (unfold punif_n; simp [ENNReal.toReal_div, ENNReal.toReal_pow, one_div])
    first
    | (unfold ε0 p0; simp [hp])
    | (unfold ε0 p0; simp)
    | (unfold ε0 p0; norm_num)
    | (simp [ε0, p0])
    | (unfold ε0 p0; rw [one_mul]; simp [one_div, inv_pow])
    | (unfold ε0 p0; field_simp)
  rw [h0]
  unfold ε1 pGood1
  have hη : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1))
      = (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) / 4 := by
    rw [one_div_pow, div_div, mul_comm]
  rw [hη]
  have hc : (0:ℝ) < (1 / 2 : ℝ) ^ (n:ℕ) := by positivity
  have ha0 : (0:ℝ) < (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) := by positivity
  have ha1 : (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1) ≤ 1 := by
    first
    | exact pow_le_one₀ (by norm_num) (by norm_num)
    | exact pow_le_one _ (by norm_num) (by norm_num)
  have key := mul_pos (mul_pos hc ha0) (by linarith : (0:ℝ) < 2 - (1 / 3 : ℝ) ^ (2 * bandwidthBound + 1))
  nlinarith [key]

-- ==================== Stage 21 ====================
noncomputable def Good1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ∀ y : Bitstring n, (problemClass n).F z y ≤
      (problemClass n).F z ((algorithm1 n).query
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) }

noncomputable def Worsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump1 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm1 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | ∀ y : Bitstring n, (problemClass n).F z y ≤
      (problemClass n).F z ((algorithm1 n).query
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) }

-- ==================== Stage 22 ====================
lemma ms_Good1 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good1 n z q.1} := by
  haveI hcount : Countable (Bitstring n) :=
    Function.Injective.countable (f := fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  have hF := (problemClass n).measurable z
  have hQ := (algorithm1 n).ms_query
  have hS := (algorithm1 n).ms_step
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) := by
    first
    | exact hQ.comp (hS.comp (measurable_snd.prod_mk
        (measurable_fst.prod_mk (hF.comp (hQ.comp measurable_fst)))))
    | exact hQ.comp (hS.comp (measurable_snd.prodMk
        (measurable_fst.prodMk (hF.comp (hQ.comp measurable_fst)))))
  have hOpt : MeasurableSet {x : Bitstring n | ∀ y : Bitstring n,
      (problemClass n).F z y ≤ (problemClass n).F z x} := (Set.to_countable _).measurableSet
  exact hΦ hOpt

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
  haveI hcount : Countable (Bitstring n) :=
    Function.Injective.countable (f := fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  have hF := (problemClass n).measurable z
  have hQ := (algorithm1 n).ms_query
  have hS := (algorithm1 n).ms_step
  have hΦ : Measurable (fun q : (algorithm1 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (algorithm1 n).query ((algorithm1 n).step
        (q.2, q.1, (problemClass n).F z ((algorithm1 n).query q.1)))) := by
    first
    | exact hQ.comp (hS.comp (measurable_snd.prod_mk
        (measurable_fst.prod_mk (hF.comp (hQ.comp measurable_fst)))))
    | exact hQ.comp (hS.comp (measurable_snd.prodMk
        (measurable_fst.prodMk (hF.comp (hQ.comp measurable_fst)))))
  have hOpt : MeasurableSet {x : Bitstring n | ∀ y : Bitstring n,
      (problemClass n).F z y ≤ (problemClass n).F z x} := (Set.to_countable _).measurableSet
  exact hΦ hOpt

-- ==================== Stage 23 ====================
lemma Good1_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u ∈ Good1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
          ≤ (potential1 n).g z s - ε1 n := by
  intro s _hreach hpos u hu
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  -- the next query is optimal, so the potential after the step is 0
  have h0 : potential1_fun n z
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) ≤ 0 :=
    (potential1_fun_opt n z _).mpr hu
  have h0' := potential1_nonneg n z
      ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
  -- off the optimum the potential is at least 1 − η = ε1
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hdef : potential1_fun n z s =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := rfl
  have he := hle (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1)
  have hmin : 0 ≤ min 1 (((⨆ y : Bitstring n, (problemClass n).F z y)
            - (problemClass n).F z
                (if s.2.1 then
                  (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1
                   else s.2.2.1)
                 else s.1))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) :=
    le_min zero_le_one (div_nonneg (by linarith) hR.le)
  have hge : ε1 n ≤ potential1_fun n z s := by
    rw [hg] at hpos
    rw [hdef] at hpos ⊢
    by_cases hc : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
    · rw [if_pos hc] at hpos
      exact absurd hpos (lt_irrefl 0)
    · rw [if_neg hc]
      unfold ε1
      have := mul_nonneg hη0.le hmin
      linarith
  rw [hg, hg]
  linarith

-- ==================== Stage 24 ====================
lemma Worsen1_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ Worsen1 n z s := by
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  have hstep_i : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.1 = true := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  have hstep_b : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.2.1
        = if t.2.1 then (if f ≥ t.2.2.2 then t.1 else t.2.2.1) else t.1 := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  have hstep_bf : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.2.2
        = if t.2.1 then (if f ≥ t.2.2.2 then f else t.2.2.2) else f := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  -- invariant: once initialised, the stored fitness is the true fitness of the stored best
  have hI : ∀ t, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      t.2.1 = true → t.2.2.2 = (problemClass n).F z t.2.2.1 := by
    intro t ht
    induction ht with
    | base r =>
      intro h
      exact absurd h (by show ¬ (false = true); simp)
    | @next t0 r _ ih =>
      intro _
      show (algorithm1_step n (r, t0, (problemClass n).F z t0.1)).2.2.2
        = (problemClass n).F z (algorithm1_step n (r, t0, (problemClass n).F z t0.1)).2.2.1
      rw [hstep_bf, hstep_b]
      by_cases hi : t0.2.1 = true
      · have hfb := ih hi
        rw [if_pos hi, if_pos hi]
        by_cases hc : (problemClass n).F z t0.1 ≥ t0.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc, hfb]
      · rw [if_neg hi, if_neg hi]
  let E : (algorithm1 n).State → Bitstring n := fun t =>
    if t.2.1 then
      (if (problemClass n).F z t.1 ≥ (problemClass n).F z t.2.2.1 then t.1 else t.2.2.1)
    else t.1
  have gform : ∀ t, potential1_fun n z t =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z t.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z (E t))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := fun t => rfl
  -- the step keeps the effective best, and the new effective best is no worse
  have hmono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → ∀ u,
      (problemClass n).F z (E s) ≤ (problemClass n).F z
        (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) := by
    intro s hr u
    have hbest : (problemClass n).F z
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (problemClass n).F z (E s) := by
      show (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1 = _
      rw [hstep_b]
      show _ = (problemClass n).F z (if s.2.1 then
        (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1 else s.2.2.1)
        else s.1)
      by_cases hi : s.2.1 = true
      · rw [if_pos hi, if_pos hi, hI s hr hi]
      · rw [if_neg hi, if_neg hi]
    have hE' : (problemClass n).F z
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        ≤ (problemClass n).F z
          (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) := by
      show _ ≤ (problemClass n).F z (if (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.1 then
        (if (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
            ≥ (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1
         then (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
         else (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1)
        else (algorithm1_step n (u, s, (problemClass n).F z s.1)).1)
      rw [if_pos (hstep_i _ _ _)]
      split_ifs with hc
      · exact hc
      · exact le_refl _
    linarith
  -- the potential never increases from a reachable non-optimal state
  have hfact : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hr hpos u
    have hm := hmono s hr u
    rw [hg] at hpos
    rw [hg, hg, gform s,
      gform ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))]
    rw [gform s] at hpos
    by_cases hc : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
    · rw [if_pos hc] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [if_neg hc]
      have hne := potential1_nonneg n z s
      by_cases hc' : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
      · rw [if_pos hc']
        rw [gform s, if_neg hc] at hne
        exact hne
      · rw [if_neg hc']
        have hd : ((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z
              (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))))
              / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)
            ≤ ((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z (E s))
              / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1) := by
          first
          | exact div_le_div_of_nonneg_right (by linarith) hR.le
          | exact (div_le_div_right hR).mpr (by linarith)
          | exact (div_le_div_iff_of_pos_right hR).mpr (by linarith)
        have hmin := min_le_min_left (1:ℝ) hd
        have := mul_le_mul_of_nonneg_left hmin hη0.le
        linarith
  intro s hreach hpos u hlt
  exact absurd hlt (not_lt.mpr (hfact s hreach hpos u))

lemma BigWorsen1_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      ∀ u, (potential1 n).g z s + ε1 n
             < (potential1 n).g z
                 ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) →
        u ∈ BigWorsen1 n z s := by
  have hub : ∀ y : Bitstring n, (problemClass n).F z y ≤ 0 := by
    intro y
    first
    | exact vc_F_ub
    | exact vc_F_ub n z y
    | exact vc_F_ub (x := y)
    | (rw [vc_F_eq n z y]; have h0 : (0:ℝ) ≤ (onemax y : ℝ) := by positivity
       have h1 : (0:ℝ) ≤ (uncovered n bandwidthBound z.val y : ℝ) := by positivity
       nlinarith)
  have hbdd : BddAbove (Set.range (fun y : Bitstring n => (problemClass n).F z y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hub y⟩
  have hle : ∀ x : Bitstring n,
      (problemClass n).F z x ≤ ⨆ y : Bitstring n, (problemClass n).F z y :=
    fun x => le_ciSup hbdd x
  have hR : (0:ℝ) < ((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1 := by positivity
  have hη0 : (0:ℝ) < 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) := by positivity
  have hη1 : (1:ℝ) / (4 * 3 ^ (2 * bandwidthBound + 1)) ≤ 1 / 4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1:ℝ) ≤ 3 ^ (2 * bandwidthBound + 1) := by
      first
      | exact one_le_pow₀ (by norm_num)
      | exact one_le_pow_of_one_le (by norm_num) _
      | exact one_le_pow_of_one_le' (by norm_num) _
    linarith
  have hg : ∀ t, (potential1 n).g z t = potential1_fun n z t := fun t => rfl
  have hstep_i : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.1 = true := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  have hstep_b : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.2.1
        = if t.2.1 then (if f ≥ t.2.2.2 then t.1 else t.2.2.1) else t.1 := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  have hstep_bf : ∀ (r : ℕ → Set.Icc (0:ℝ) 1) (t : Alg1State n) (f : ℝ),
      (algorithm1_step n (r, t, f)).2.2.2
        = if t.2.1 then (if f ≥ t.2.2.2 then f else t.2.2.2) else f := by
    intro r t f; obtain ⟨a, b, c, d⟩ := t; rfl
  -- invariant: once initialised, the stored fitness is the true fitness of the stored best
  have hI : ∀ t, ReachableWith ((problemClass n).F z) (algorithm1 n) t →
      t.2.1 = true → t.2.2.2 = (problemClass n).F z t.2.2.1 := by
    intro t ht
    induction ht with
    | base r =>
      intro h
      exact absurd h (by show ¬ (false = true); simp)
    | @next t0 r _ ih =>
      intro _
      show (algorithm1_step n (r, t0, (problemClass n).F z t0.1)).2.2.2
        = (problemClass n).F z (algorithm1_step n (r, t0, (problemClass n).F z t0.1)).2.2.1
      rw [hstep_bf, hstep_b]
      by_cases hi : t0.2.1 = true
      · have hfb := ih hi
        rw [if_pos hi, if_pos hi]
        by_cases hc : (problemClass n).F z t0.1 ≥ t0.2.2.2
        · rw [if_pos hc, if_pos hc]
        · rw [if_neg hc, if_neg hc, hfb]
      · rw [if_neg hi, if_neg hi]
  let E : (algorithm1 n).State → Bitstring n := fun t =>
    if t.2.1 then
      (if (problemClass n).F z t.1 ≥ (problemClass n).F z t.2.2.1 then t.1 else t.2.2.1)
    else t.1
  have gform : ∀ t, potential1_fun n z t =
      if (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z t.1 then 0
      else (1 - 1 / (4 * 3 ^ (2 * bandwidthBound + 1)))
        + 1 / (4 * 3 ^ (2 * bandwidthBound + 1)) *
          min 1 (((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z (E t))
            / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)) := fun t => rfl
  -- the step keeps the effective best, and the new effective best is no worse
  have hmono : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s → ∀ u,
      (problemClass n).F z (E s) ≤ (problemClass n).F z
        (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) := by
    intro s hr u
    have hbest : (problemClass n).F z
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        = (problemClass n).F z (E s) := by
      show (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1 = _
      rw [hstep_b]
      show _ = (problemClass n).F z (if s.2.1 then
        (if (problemClass n).F z s.1 ≥ (problemClass n).F z s.2.2.1 then s.1 else s.2.2.1)
        else s.1)
      by_cases hi : s.2.1 = true
      · rw [if_pos hi, if_pos hi, hI s hr hi]
      · rw [if_neg hi, if_neg hi]
    have hE' : (problemClass n).F z
        ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).2.2.1
        ≤ (problemClass n).F z
          (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))) := by
      show _ ≤ (problemClass n).F z (if (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.1 then
        (if (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
            ≥ (problemClass n).F z (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1
         then (algorithm1_step n (u, s, (problemClass n).F z s.1)).1
         else (algorithm1_step n (u, s, (problemClass n).F z s.1)).2.2.1)
        else (algorithm1_step n (u, s, (problemClass n).F z s.1)).1)
      rw [if_pos (hstep_i _ _ _)]
      split_ifs with hc
      · exact hc
      · exact le_refl _
    linarith
  -- the potential never increases from a reachable non-optimal state
  have hfact : ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s → ∀ u,
      (potential1 n).g z
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))
        ≤ (potential1 n).g z s := by
    intro s hr hpos u
    have hm := hmono s hr u
    rw [hg] at hpos
    rw [hg, hg, gform s,
      gform ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))]
    rw [gform s] at hpos
    by_cases hc : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z s.1
    · rw [if_pos hc] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [if_neg hc]
      have hne := potential1_nonneg n z s
      by_cases hc' : (⨆ y : Bitstring n, (problemClass n).F z y) ≤ (problemClass n).F z
          ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))).1
      · rw [if_pos hc']
        rw [gform s, if_neg hc] at hne
        exact hne
      · rw [if_neg hc']
        have hd : ((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z
              (E ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s)))))
              / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1)
            ≤ ((⨆ y : Bitstring n, (problemClass n).F z y) - (problemClass n).F z (E s))
              / (((n:ℝ) + 1) * ((bandwidthBound : ℝ) * (n:ℝ)) + (n:ℝ) + 1) := by
          first
          | exact div_le_div_of_nonneg_right (by linarith) hR.le
          | exact (div_le_div_right hR).mpr (by linarith)
          | exact (div_le_div_iff_of_pos_right hR).mpr (by linarith)
        have hmin := min_le_min_left (1:ℝ) hd
        have := mul_le_mul_of_nonneg_left hmin hη0.le
        linarith
  intro s hreach hpos u hlt
  exact absurd (lt_trans (lt_add_of_pos_right _ (eps1_pos n n_gt_two)) hlt)
    (not_lt.mpr (hfact s hreach hpos u))

lemma Jump1_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      ∀ u ∈ Jump1 n z s,
        (potential1 n).g z
            ((algorithm1 n).step (u, s, (problemClass n).F z ((algorithm1 n).query s))) = 0 := by
  intro s _ u hu
  exact le_antisymm ((potential1_fun_opt n z _).mpr hu) (potential1_nonneg n z _)

-- ==================== Stage 25 ====================
lemma Good1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      pGood1 n ≤ (μ {ω | rand (t+1) ω ∈ Good1 n z s}).toReal := by
  intro t s _ _
  obtain ⟨q, i0, b, fb⟩ := s
  haveI hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  haveI : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  obtain ⟨xs, hxs⟩ := Finite.exists_max ((problemClass n).F z)
  -- an optimum never has its whole window [0, 2k] chosen
  have hwin : ∃ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 ∧ getBit xs j = false := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 → getBit xs j = true := by
      intro j hj
      have h := hcon j hj
      cases hx : getBit xs j
      · exact absurd hx h
      · rfl
    obtain ⟨v, hvk, hvL⟩ : ∃ v : Fin n, (v:ℕ) ≤ bandwidthBound ∧
        ∀ u : Fin n, (u:ℕ) ≤ (v:ℕ) + bandwidthBound → (u:ℕ) < 2 * bandwidthBound + 1 := by
      by_cases hk : bandwidthBound < (n:ℕ)
      · exact ⟨⟨bandwidthBound, hk⟩, le_refl _, fun u hu => by simp at hu; omega⟩
      · exact ⟨⟨0, n.pos⟩, Nat.zero_le _, fun u _ => by have := u.isLt; omega⟩
    have hcov : isCover n bandwidthBound z.val xs := ((vc_optimality n z xs).mp hxs).1
    have hv : getBit xs v = true := hall v (by omega)
    have hnb : ∀ u, z.val.G.Adj u v → getBit xs u = true := by
      intro u hadj
      apply hall u
      apply hvL u
      first
      | exact vc_bandwidth' u v hadj
      | exact vc_bandwidth' (z := z) u v hadj
      | exact vc_bandwidth' n z u v hadj
      | exact vc_bandwidth' (n := n) (z := z) u v hadj
    have hflip : (problemClass n).F z (flipBit xs v) = (problemClass n).F z xs + 1 := by
      first
      | exact vc_F_flip_redundant n z xs hcov v hv hnb
      | exact vc_F_flip_redundant hcov v hv hnb
      | exact vc_F_flip_redundant (z := z) hcov v hv hnb
      | exact vc_F_flip_redundant n z hcov v hv hnb
      | exact vc_F_flip_redundant (n := n) (z := z) hcov v hv hnb
    have := hxs (flipBit xs v)
    linarith
  obtain ⟨j0, hj0L, hj0⟩ := hwin
  have h12r : ((1/2 : ENNReal)).toReal = 1/2 := by rw [ENNReal.toReal_div]; simp
  have h13r : ((1/3 : ENNReal)).toReal = 1/3 := by rw [ENNReal.toReal_div]; simp
  have hy : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (i : Fin n),
      getBit (rand_bits_of_rand2 n (1/2) u) i = decide (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by
    intro u i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, h12r]
    by_cases h : ((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2 <;> simp [h]
  have hm : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (i : Fin n),
      getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i
        = decide (((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3) := by
    intro u i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, h13r]
    by_cases h : ((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3 <;> simp [h]
  -- the incumbent the step uses, and the query map
  let B : Bitstring n := if i0 then (if (problemClass n).F z q ≥ fb then q else b) else q
  have hQ : ∀ u : ℕ → Set.Icc (0:ℝ) 1,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb))))
      = bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
            getBit (rand_bits_of_rand2 n (1/2) u) i = true) then
          (if (i:ℕ) < 2 * bandwidthBound + 1 then
            xor (getBit B i) (getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i)
           else getBit (rand_bits_of_rand2 n (1/2) u) i)
        else getBit (rand_bits_of_rand2 n (1/2) u) i) := fun u => rfl
  -- the two boxes
  let half : Set.Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  let third : Set.Icc (0:ℝ) 1 := ⟨1/3, by constructor <;> norm_num⟩
  let m0 : ℕ := min (n:ℕ) (2 * bandwidthBound + 1)
  let b1 : ℕ → Bool := fun j => if h : j < (n:ℕ) then getBit xs ⟨j, h⟩ else false
  let b2 : ℕ → Bool := fun j =>
    if h : j < (n:ℕ) then (if j < 2 * bandwidthBound + 1 then true else getBit xs ⟨j, h⟩)
    else (if h' : j - n < (n:ℕ) then xor (getBit B ⟨j - n, h'⟩) (getBit xs ⟨j - n, h'⟩) else false)
  let p1 : ℕ → Set.Icc (0:ℝ) 1 := fun _ => half
  let p2 : ℕ → Set.Icc (0:ℝ) 1 := fun j => if j < (n:ℕ) then half else third
  have hmem : ∀ (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (bb : ℕ → Bool)
      (u : ℕ → Set.Icc (0:ℝ) 1), u ∈ randBox I p bb → ∀ j ∈ I,
      (bb j = true → ((u j : Set.Icc (0:ℝ) 1) : ℝ) ≤ (p j : ℝ)) ∧
      (bb j = false → ((p j : Set.Icc (0:ℝ) 1) : ℝ) < (u j : ℝ)) := by
    intro I p bb u hu j hj
    unfold randBox at hu
    have h := Set.mem_iInter₂.mp hu j hj
    constructor
    · intro hb
      rw [hb] at h
      simp only [if_true, Set.mem_setOf_eq] at h
      exact h
    · intro hb
      rw [hb] at h
      simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq] at h
      exact h
  -- E1 forces the query to be xs
  have hE1 : ∀ u ∈ randBox (Finset.range n) p1 b1,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb)))) = xs := by
    intro u hu
    have hyx : rand_bits_of_rand2 n (1/2) u = xs := by
      apply (bitstring_ext_iff _ _).mp
      intro i
      rw [hy]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu (i:ℕ) (Finset.mem_range.mpr i.isLt)
      have hb1 : b1 (i:ℕ) = getBit xs i := by simp [b1, i.isLt]
      cases hx : getBit xs i
      · have h3 := h2 (by rw [hb1, hx])
        have h4 : ¬ (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by
          simp only [p1, half] at h3; linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb1, hx])
        have h4 : ((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2 := by
          simp only [p1, half] at h3; linarith
        exact decide_eq_true h4
    rw [hQ, hyx]
    have hwf : decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 → getBit xs i = true) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have := h j0 hj0L
      rw [hj0] at this
      exact Bool.noConfusion this
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn, hwf]
    rfl
  -- E2 forces the query to be xs
  have hE2 : ∀ u ∈ randBox (Finset.range (n + m0)) p2 b2,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb)))) = xs := by
    intro u hu
    have hyv : ∀ i : Fin n, getBit (rand_bits_of_rand2 n (1/2) u) i
        = if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i := by
      intro i
      rw [hy]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu (i:ℕ)
        (Finset.mem_range.mpr (by have := i.isLt; omega))
      have hb2 : b2 (i:ℕ) = if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i := by
        simp [b2, i.isLt]
      have hp2 : ((p2 (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) = 1/2 := by simp [p2, half, i.isLt]
      cases hx : (if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i)
      · have h3 := h2 (by rw [hb2, hx])
        rw [hp2] at h3
        have h4 : ¬ (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb2, hx])
        rw [hp2] at h3
        exact decide_eq_true h3
    have hmv : ∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
        getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i = xor (getBit B i) (getBit xs i) := by
      intro i hiL
      rw [hm]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu ((i:ℕ) + n)
        (Finset.mem_range.mpr (by
          have := i.isLt
          have : (i:ℕ) < m0 := lt_min this hiL
          omega))
      have hb2 : b2 ((i:ℕ) + n) = xor (getBit B i) (getBit xs i) := by
        simp [b2]
      have hp2 : ((p2 ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) = 1/3 := by simp [p2, third]
      cases hx : xor (getBit B i) (getBit xs i)
      · have h3 := h2 (by rw [hb2, hx])
        rw [hp2] at h3
        have h4 : ¬ (((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3) := by linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb2, hx])
        rw [hp2] at h3
        exact decide_eq_true h3
    rw [hQ]
    have hwf : decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
        getBit (rand_bits_of_rand2 n (1/2) u) i = true) = true := by
      rw [decide_eq_true_iff]
      intro i hi
      rw [hyv i, if_pos hi]
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn, hwf, if_pos rfl]
    by_cases hiL : (i:ℕ) < 2 * bandwidthBound + 1
    · rw [if_pos hiL, hmv i hiL]
      cases getBit B i <;> cases getBit xs i <;> rfl
    · rw [if_neg hiL, hyv i, if_neg hiL]
  -- the two boxes are disjoint (coordinate j0)
  have hdisj : ∀ u, u ∈ randBox (Finset.range n) p1 b1 → u ∉ randBox (Finset.range (n + m0)) p2 b2 := by
    intro u h1 h2
    obtain ⟨_, a2⟩ := hmem _ _ _ u h1 (j0:ℕ) (Finset.mem_range.mpr j0.isLt)
    obtain ⟨c1, _⟩ := hmem _ _ _ u h2 (j0:ℕ) (Finset.mem_range.mpr (by have := j0.isLt; omega))
    have hb1 : b1 (j0:ℕ) = false := by simp [b1, j0.isLt, hj0]
    have hb2 : b2 (j0:ℕ) = true := by simp [b2, j0.isLt, hj0L]
    have e1 := a2 hb1
    have e2 := c1 hb2
    simp only [p1, p2, half, j0.isLt, if_true] at e1 e2
    linarith
  -- masses
  have hmeas : ∀ (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (bb : ℕ → Bool),
      MeasurableSet {ω | rand (t+1) ω ∈ randBox I p bb} :=
    fun I p bb => (h_rand.1 (t+1)).measurable (measurableSet_randBox I p bb)
  have huniv : μ Set.univ = 1 := by
    have h := h_rand.2.2 (t+1) ∅ p1 b1
    have hset : {ω | rand (t+1) ω ∈ randBox ∅ p1 b1} = Set.univ := by
      ext ω; simp [randBox]
    rw [hset] at h
    rw [h]
    simp
  have hfinite : ∀ S : Set Ω, μ S ≠ ⊤ := by
    intro S
    exact ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  have hP1 : (∏ j ∈ Finset.range n, (if b1 j then ((p1 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p1 j : ℝ)))
      = (1/2 : ℝ) ^ (n:ℕ) := by
    rw [Finset.prod_congr rfl (g := fun _ => (1/2 : ℝ))]
    · simp
    · intro j _
      by_cases hb : b1 j = true
      · simp [hb, p1, half]
      · simp [hb, p1, half]; norm_num
  have hP2 : (1/2 : ℝ) ^ (n:ℕ) * (1/3 : ℝ) ^ m0 ≤
      ∏ j ∈ Finset.range (n + m0), (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)) := by
    rw [Finset.prod_range_add]
    have hA : (∏ j ∈ Finset.range n, (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)))
        = (1/2 : ℝ) ^ (n:ℕ) := by
      rw [Finset.prod_congr rfl (g := fun _ => (1/2 : ℝ))]
      · simp
      · intro j hj
        have hjn : j < (n:ℕ) := Finset.mem_range.mp hj
        by_cases hb : b2 j = true
        · simp [hb, p2, half, hjn]
        · simp [hb, p2, half, hjn]; norm_num
    have hBd : (1/3 : ℝ) ^ m0 ≤ ∏ j ∈ Finset.range m0,
        (if b2 (n + j) then ((p2 (n + j) : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 (n + j) : ℝ)) := by
      have hc : (1/3 : ℝ) ^ m0 = ∏ j ∈ Finset.range m0, (1/3 : ℝ) := by simp
      rw [hc]
      apply Finset.prod_le_prod
      · intro j _; norm_num
      · intro j _
        have hjn : ¬ (n:ℕ) + j < (n:ℕ) := by omega
        by_cases hb : b2 (n + j) = true
        · simp [hb, p2, third, hjn]
        · simp [hb, p2, third, hjn]; norm_num
    rw [hA]
    exact mul_le_mul_of_nonneg_left hBd (by positivity)
  have hm0 : (1/3 : ℝ) ^ (2 * bandwidthBound + 1) ≤ (1/3 : ℝ) ^ m0 := by
    have : m0 ≤ 2 * bandwidthBound + 1 := min_le_right _ _
    first
    | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    | exact pow_le_pow_right_of_le_one₀ (by norm_num) (by norm_num) this
    | exact pow_le_pow_right_of_le_one (by norm_num) (by norm_num) this
  -- assemble
  have hsub : {ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1} ∪
      {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2} ⊆ {ω | rand (t+1) ω ∈ Good1 n z (q, i0, b, fb)} := by
    intro ω hω
    rcases hω with h | h
    · show ∀ y : Bitstring n, _ ≤ _
      rw [hE1 _ h]; exact hxs
    · show ∀ y : Bitstring n, _ ≤ _
      rw [hE2 _ h]; exact hxs
  have hunion : μ ({ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1} ∪
      {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2})
      = μ {ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1}
        + μ {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2} := by
    apply measure_union _ (hmeas _ _ _)
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hdisj _ h1 h2
  have hle := measure_mono (μ := μ) hsub
  rw [hunion, h_rand.2.2 (t+1) _ _ _, h_rand.2.2 (t+1) _ _ _] at hle
  have hnn1 : 0 ≤ ∏ j ∈ Finset.range n,
      (if b1 j then ((p1 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p1 j : ℝ)) := by
    rw [hP1]; positivity
  have hnn2 : 0 ≤ ∏ j ∈ Finset.range (n + m0),
      (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)) :=
    le_trans (by positivity) hP2
  have hreal := ENNReal.toReal_mono (hfinite _) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2, hP1] at hreal
  unfold pGood1
  have hc : (0:ℝ) ≤ (1/2 : ℝ) ^ (n:ℕ) := by positivity
  have := mul_le_mul_of_nonneg_left hm0 hc
  nlinarith

lemma Worsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen1 n z s}).toReal ≤ pGood1 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen1 n z s} = ∅ := by exact rfl
  rw [h]; simp
  exact div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) zero_le_two

lemma BigWorsen1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      0 < (potential1 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen1 n z s}).toReal ≤ ε1 n * (pGood1 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen1 n z s} = ∅ := by exact rfl
  rw [h]; simp
  exact mul_nonneg (le_of_lt (eps1_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood1_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================
lemma Jump1_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm1 n) s →
      pj1 n ≤ (μ {ω | rand (t+1) ω ∈ Jump1 n z s}).toReal := by
  intro t s _
  obtain ⟨q, i0, b, fb⟩ := s
  haveI hfin : Finite (Bitstring n) :=
    Finite.of_injective (fun x : Bitstring n => fun i : Fin n => getBit x i)
      (fun x y h => (bitstring_ext_iff x y).mp (fun i => congrFun h i))
  haveI : Nonempty (Bitstring n) := ⟨all_zeros_bitstring n⟩
  obtain ⟨xs, hxs⟩ := Finite.exists_max ((problemClass n).F z)
  -- an optimum never has its whole window [0, 2k] chosen
  have hwin : ∃ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 ∧ getBit xs j = false := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ j : Fin n, (j:ℕ) < 2 * bandwidthBound + 1 → getBit xs j = true := by
      intro j hj
      have h := hcon j hj
      cases hx : getBit xs j
      · exact absurd hx h
      · rfl
    obtain ⟨v, hvk, hvL⟩ : ∃ v : Fin n, (v:ℕ) ≤ bandwidthBound ∧
        ∀ u : Fin n, (u:ℕ) ≤ (v:ℕ) + bandwidthBound → (u:ℕ) < 2 * bandwidthBound + 1 := by
      by_cases hk : bandwidthBound < (n:ℕ)
      · exact ⟨⟨bandwidthBound, hk⟩, le_refl _, fun u hu => by simp at hu; omega⟩
      · exact ⟨⟨0, n.pos⟩, Nat.zero_le _, fun u _ => by have := u.isLt; omega⟩
    have hcov : isCover n bandwidthBound z.val xs := ((vc_optimality n z xs).mp hxs).1
    have hv : getBit xs v = true := hall v (by omega)
    have hnb : ∀ u, z.val.G.Adj u v → getBit xs u = true := by
      intro u hadj
      apply hall u
      apply hvL u
      first
      | exact vc_bandwidth' u v hadj
      | exact vc_bandwidth' (z := z) u v hadj
      | exact vc_bandwidth' n z u v hadj
      | exact vc_bandwidth' (n := n) (z := z) u v hadj
    have hflip : (problemClass n).F z (flipBit xs v) = (problemClass n).F z xs + 1 := by
      first
      | exact vc_F_flip_redundant n z xs hcov v hv hnb
      | exact vc_F_flip_redundant hcov v hv hnb
      | exact vc_F_flip_redundant (z := z) hcov v hv hnb
      | exact vc_F_flip_redundant n z hcov v hv hnb
      | exact vc_F_flip_redundant (n := n) (z := z) hcov v hv hnb
    have := hxs (flipBit xs v)
    linarith
  obtain ⟨j0, hj0L, hj0⟩ := hwin
  have h12r : ((1/2 : ENNReal)).toReal = 1/2 := by rw [ENNReal.toReal_div]; simp
  have h13r : ((1/3 : ENNReal)).toReal = 1/3 := by rw [ENNReal.toReal_div]; simp
  have hy : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (i : Fin n),
      getBit (rand_bits_of_rand2 n (1/2) u) i = decide (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by
    intro u i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, h12r]
    by_cases h : ((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2 <;> simp [h]
  have hm : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (i : Fin n),
      getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i
        = decide (((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3) := by
    intro u i
    unfold rand_bits_of_rand2
    rw [getBit_ofFn, h13r]
    by_cases h : ((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3 <;> simp [h]
  -- the incumbent the step uses, and the query map
  let B : Bitstring n := if i0 then (if (problemClass n).F z q ≥ fb then q else b) else q
  have hQ : ∀ u : ℕ → Set.Icc (0:ℝ) 1,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb))))
      = bitstring_ofFn (fun i => if decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
            getBit (rand_bits_of_rand2 n (1/2) u) i = true) then
          (if (i:ℕ) < 2 * bandwidthBound + 1 then
            xor (getBit B i) (getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i)
           else getBit (rand_bits_of_rand2 n (1/2) u) i)
        else getBit (rand_bits_of_rand2 n (1/2) u) i) := fun u => rfl
  -- the two boxes
  let half : Set.Icc (0:ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  let third : Set.Icc (0:ℝ) 1 := ⟨1/3, by constructor <;> norm_num⟩
  let m0 : ℕ := min (n:ℕ) (2 * bandwidthBound + 1)
  let b1 : ℕ → Bool := fun j => if h : j < (n:ℕ) then getBit xs ⟨j, h⟩ else false
  let b2 : ℕ → Bool := fun j =>
    if h : j < (n:ℕ) then (if j < 2 * bandwidthBound + 1 then true else getBit xs ⟨j, h⟩)
    else (if h' : j - n < (n:ℕ) then xor (getBit B ⟨j - n, h'⟩) (getBit xs ⟨j - n, h'⟩) else false)
  let p1 : ℕ → Set.Icc (0:ℝ) 1 := fun _ => half
  let p2 : ℕ → Set.Icc (0:ℝ) 1 := fun j => if j < (n:ℕ) then half else third
  have hmem : ∀ (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (bb : ℕ → Bool)
      (u : ℕ → Set.Icc (0:ℝ) 1), u ∈ randBox I p bb → ∀ j ∈ I,
      (bb j = true → ((u j : Set.Icc (0:ℝ) 1) : ℝ) ≤ (p j : ℝ)) ∧
      (bb j = false → ((p j : Set.Icc (0:ℝ) 1) : ℝ) < (u j : ℝ)) := by
    intro I p bb u hu j hj
    unfold randBox at hu
    have h := Set.mem_iInter₂.mp hu j hj
    constructor
    · intro hb
      rw [hb] at h
      simp only [if_true, Set.mem_setOf_eq] at h
      exact h
    · intro hb
      rw [hb] at h
      simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq] at h
      exact h
  -- E1 forces the query to be xs
  have hE1 : ∀ u ∈ randBox (Finset.range n) p1 b1,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb)))) = xs := by
    intro u hu
    have hyx : rand_bits_of_rand2 n (1/2) u = xs := by
      apply (bitstring_ext_iff _ _).mp
      intro i
      rw [hy]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu (i:ℕ) (Finset.mem_range.mpr i.isLt)
      have hb1 : b1 (i:ℕ) = getBit xs i := by simp [b1, i.isLt]
      cases hx : getBit xs i
      · have h3 := h2 (by rw [hb1, hx])
        have h4 : ¬ (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by
          simp only [p1, half] at h3; linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb1, hx])
        have h4 : ((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2 := by
          simp only [p1, half] at h3; linarith
        exact decide_eq_true h4
    rw [hQ, hyx]
    have hwf : decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 → getBit xs i = true) = false := by
      rw [decide_eq_false_iff_not]
      intro h
      have := h j0 hj0L
      rw [hj0] at this
      exact Bool.noConfusion this
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn, hwf]
    rfl
  -- E2 forces the query to be xs
  have hE2 : ∀ u ∈ randBox (Finset.range (n + m0)) p2 b2,
      (algorithm1 n).query ((algorithm1 n).step
        (u, (q, i0, b, fb), (problemClass n).F z ((algorithm1 n).query (q, i0, b, fb)))) = xs := by
    intro u hu
    have hyv : ∀ i : Fin n, getBit (rand_bits_of_rand2 n (1/2) u) i
        = if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i := by
      intro i
      rw [hy]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu (i:ℕ)
        (Finset.mem_range.mpr (by have := i.isLt; omega))
      have hb2 : b2 (i:ℕ) = if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i := by
        simp [b2, i.isLt]
      have hp2 : ((p2 (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) = 1/2 := by simp [p2, half, i.isLt]
      cases hx : (if (i:ℕ) < 2 * bandwidthBound + 1 then true else getBit xs i)
      · have h3 := h2 (by rw [hb2, hx])
        rw [hp2] at h3
        have h4 : ¬ (((u (i:ℕ) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/2) := by linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb2, hx])
        rw [hp2] at h3
        exact decide_eq_true h3
    have hmv : ∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
        getBit (rand_bits_of_rand2 n (1/3) (fun j => u (j + n))) i = xor (getBit B i) (getBit xs i) := by
      intro i hiL
      rw [hm]
      obtain ⟨h1, h2⟩ := hmem _ _ _ u hu ((i:ℕ) + n)
        (Finset.mem_range.mpr (by
          have := i.isLt
          have : (i:ℕ) < m0 := lt_min this hiL
          omega))
      have hb2 : b2 ((i:ℕ) + n) = xor (getBit B i) (getBit xs i) := by
        simp [b2]
      have hp2 : ((p2 ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) = 1/3 := by simp [p2, third]
      cases hx : xor (getBit B i) (getBit xs i)
      · have h3 := h2 (by rw [hb2, hx])
        rw [hp2] at h3
        have h4 : ¬ (((u ((i:ℕ) + n) : Set.Icc (0:ℝ) 1) : ℝ) ≤ 1/3) := by linarith
        exact decide_eq_false h4
      · have h3 := h1 (by rw [hb2, hx])
        rw [hp2] at h3
        exact decide_eq_true h3
    rw [hQ]
    have hwf : decide (∀ i : Fin n, (i:ℕ) < 2 * bandwidthBound + 1 →
        getBit (rand_bits_of_rand2 n (1/2) u) i = true) = true := by
      rw [decide_eq_true_iff]
      intro i hi
      rw [hyv i, if_pos hi]
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_ofFn, hwf, if_pos rfl]
    by_cases hiL : (i:ℕ) < 2 * bandwidthBound + 1
    · rw [if_pos hiL, hmv i hiL]
      cases getBit B i <;> cases getBit xs i <;> rfl
    · rw [if_neg hiL, hyv i, if_neg hiL]
  -- the two boxes are disjoint (coordinate j0)
  have hdisj : ∀ u, u ∈ randBox (Finset.range n) p1 b1 → u ∉ randBox (Finset.range (n + m0)) p2 b2 := by
    intro u h1 h2
    obtain ⟨_, a2⟩ := hmem _ _ _ u h1 (j0:ℕ) (Finset.mem_range.mpr j0.isLt)
    obtain ⟨c1, _⟩ := hmem _ _ _ u h2 (j0:ℕ) (Finset.mem_range.mpr (by have := j0.isLt; omega))
    have hb1 : b1 (j0:ℕ) = false := by simp [b1, j0.isLt, hj0]
    have hb2 : b2 (j0:ℕ) = true := by simp [b2, j0.isLt, hj0L]
    have e1 := a2 hb1
    have e2 := c1 hb2
    simp only [p1, p2, half, j0.isLt, if_true] at e1 e2
    linarith
  -- masses
  have hmeas : ∀ (I : Finset ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) (bb : ℕ → Bool),
      MeasurableSet {ω | rand (t+1) ω ∈ randBox I p bb} :=
    fun I p bb => (h_rand.1 (t+1)).measurable (measurableSet_randBox I p bb)
  have huniv : μ Set.univ = 1 := by
    have h := h_rand.2.2 (t+1) ∅ p1 b1
    have hset : {ω | rand (t+1) ω ∈ randBox ∅ p1 b1} = Set.univ := by
      ext ω; simp [randBox]
    rw [hset] at h
    rw [h]
    simp
  have hfinite : ∀ S : Set Ω, μ S ≠ ⊤ := by
    intro S
    exact ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ S))
  have hP1 : (∏ j ∈ Finset.range n, (if b1 j then ((p1 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p1 j : ℝ)))
      = (1/2 : ℝ) ^ (n:ℕ) := by
    rw [Finset.prod_congr rfl (g := fun _ => (1/2 : ℝ))]
    · simp
    · intro j _
      by_cases hb : b1 j = true
      · simp [hb, p1, half]
      · simp [hb, p1, half]; norm_num
  have hP2 : (1/2 : ℝ) ^ (n:ℕ) * (1/3 : ℝ) ^ m0 ≤
      ∏ j ∈ Finset.range (n + m0), (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)) := by
    rw [Finset.prod_range_add]
    have hA : (∏ j ∈ Finset.range n, (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)))
        = (1/2 : ℝ) ^ (n:ℕ) := by
      rw [Finset.prod_congr rfl (g := fun _ => (1/2 : ℝ))]
      · simp
      · intro j hj
        have hjn : j < (n:ℕ) := Finset.mem_range.mp hj
        by_cases hb : b2 j = true
        · simp [hb, p2, half, hjn]
        · simp [hb, p2, half, hjn]; norm_num
    have hBd : (1/3 : ℝ) ^ m0 ≤ ∏ j ∈ Finset.range m0,
        (if b2 (n + j) then ((p2 (n + j) : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 (n + j) : ℝ)) := by
      have hc : (1/3 : ℝ) ^ m0 = ∏ j ∈ Finset.range m0, (1/3 : ℝ) := by simp
      rw [hc]
      apply Finset.prod_le_prod
      · intro j _; norm_num
      · intro j _
        have hjn : ¬ (n:ℕ) + j < (n:ℕ) := by omega
        by_cases hb : b2 (n + j) = true
        · simp [hb, p2, third, hjn]
        · simp [hb, p2, third, hjn]; norm_num
    rw [hA]
    exact mul_le_mul_of_nonneg_left hBd (by positivity)
  have hm0 : (1/3 : ℝ) ^ (2 * bandwidthBound + 1) ≤ (1/3 : ℝ) ^ m0 := by
    have : m0 ≤ 2 * bandwidthBound + 1 := min_le_right _ _
    first
    | exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    | exact pow_le_pow_right_of_le_one₀ (by norm_num) (by norm_num) this
    | exact pow_le_pow_right_of_le_one (by norm_num) (by norm_num) this
  -- assemble
  have hsub : {ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1} ∪
      {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2} ⊆ {ω | rand (t+1) ω ∈ Jump1 n z (q, i0, b, fb)} := by
    intro ω hω
    rcases hω with h | h
    · show ∀ y : Bitstring n, _ ≤ _
      rw [hE1 _ h]; exact hxs
    · show ∀ y : Bitstring n, _ ≤ _
      rw [hE2 _ h]; exact hxs
  have hunion : μ ({ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1} ∪
      {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2})
      = μ {ω | rand (t+1) ω ∈ randBox (Finset.range n) p1 b1}
        + μ {ω | rand (t+1) ω ∈ randBox (Finset.range (n + m0)) p2 b2} := by
    apply measure_union _ (hmeas _ _ _)
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hdisj _ h1 h2
  have hle := measure_mono (μ := μ) hsub
  rw [hunion, h_rand.2.2 (t+1) _ _ _, h_rand.2.2 (t+1) _ _ _] at hle
  have hnn1 : 0 ≤ ∏ j ∈ Finset.range n,
      (if b1 j then ((p1 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p1 j : ℝ)) := by
    rw [hP1]; positivity
  have hnn2 : 0 ≤ ∏ j ∈ Finset.range (n + m0),
      (if b2 j then ((p2 j : Set.Icc (0:ℝ) 1) : ℝ) else 1 - (p2 j : ℝ)) :=
    le_trans (by positivity) hP2
  have hreal := ENNReal.toReal_mono (hfinite _) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2, hP1] at hreal
  unfold pj1
  have hc : (0:ℝ) ≤ (1/2 : ℝ) ^ (n:ℕ) := by positivity
  have := mul_le_mul_of_nonneg_left hm0 hc
  nlinarith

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