-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- Accepted declarations of run `golden-yogurt-711` up to its last passed stage: the part of final.lean
-- from `abbrev Alg1State` onwards (everything before it is the pipeline preamble and API).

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


