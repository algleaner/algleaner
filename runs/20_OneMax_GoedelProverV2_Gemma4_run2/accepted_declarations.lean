-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- Accepted declarations of run `avid-waterfall-734` up to its last passed stage: the part of final.lean
-- from `abbrev Alg1State` onwards (everything before it is the pipeline preamble and API).

abbrev Alg1State (n : PNat) : Type := (Bitstring n) × Bool × (Bitstring n) × ℝ × (Fin n → ENNReal)

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2 n (1/2 : ENNReal) rand, false, all_zeros_bitstring n, 0, fun _ => (1/2 : ENNReal))

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n := 
  let (rand, state, fx') := p
  let (q_next, isInit, b_curr, f_curr, ps) := state
  let q_sample := rand_bits_of_rand2_vec n ps rand
  let (new_best, new_fit) := if isInit then (if fx' ≥ f_curr then (q_sample, fx') else (b_curr, f_curr)) else (q_sample, fx')
  let ps_new : Fin n → ENNReal := fun i =>
    let old_p : ℝ := (ps i).toReal
    let target_p : ℝ := if getBit q_sample i then 1 else 0
    let eta : ℝ := 1 / (n : ℝ)
    let next_p : ℝ := if fx' ≥ f_curr then old_p + eta * (target_p - old_p) else old_p + (eta / 2) * (1/2 - old_p)
    let clamped_next_p : ℝ := if next_p > (9 : ℝ)/10 then (9 : ℝ)/10 else if next_p < (1 : ℝ)/10 then (1 : ℝ)/10 else next_p
    ENNReal.ofReal clamped_next_p
  (q_sample, true, new_best, new_fit, ps_new)






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  <;>
    (try
      {
        -- Handle the sampling of the bitstring using a vector of probabilities
        refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
          (try measurable_proj) <;>
          (try
            {
              -- Prove the measurability of the probability vector and the random stream
              simp [Function.comp]
              <;>
              measurable_proj
            })
      })
  <;>
    (try
      {
        -- Handle the bit extraction from the sampled bitstring
        refine ((measurable_getBit _).comp (measurable_rand_bits_of_rand2_vec_joint n ?_ ?_)) <;>
          (try measurable_proj) <;>
          (try
            {
              simp [Function.comp]
              <;>
              measurable_proj
            })
      })
  <;>
    (try
      {
        -- Handle the arithmetic and clamping operations for the bias vector update
        refine (measurable_pi_apply _).comp ?_ <;>
          (try measurable_proj) <;>
          (try
            {
              simp [Function.comp]
              <;>
              measurable_proj
            })
      })
  <;>
    (try
      {
        -- Handle constant terms (like 1 / (n : ℝ))
        exact (measurable_const : Measurable fun x : ℕ → Set.Icc (0 : ℝ) 1 => (1 : ℝ) / (n : ℝ))
      })
  <;>
    (try
      {
        -- Handle general constancy
        exact measurable_const
      })
  <;>
    (try
      {
        -- Handle the case where the measurability of a component is straightforward
        simp_all [Function.comp]
        <;>
        measurable_proj
      })





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    have h₃ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → (∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1) := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        (try decide) <;>
        (try norm_num) <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try
          {
            intro i
            norm_num [ENNReal.coe_lt_coe]
            <;>
            simp_all [Fin.forall_fin_succ]
          })
      | next rand f hreach ih =>
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try norm_num) <;>
        (try
          {
            intros i
            simp_all [Fin.forall_fin_succ]
            <;>
            norm_num [ENNReal.coe_lt_coe] at *
            <;>
            (try
              {
                split_ifs at * <;>
                norm_num [ENNReal.coe_lt_coe] at * <;>
                (try contradiction) <;>
                (try linarith) <;>
                (try
                  {
                    simp_all [ENNReal.coe_lt_coe]
                    <;>
                    norm_num
                    <;>
                    linarith
                  })
              })
            <;>
            (try
              {
                simp_all [ENNReal.coe_lt_coe]
                <;>
                norm_num
                <;>
                linarith
              })
          })
    exact h₃ state hreach
  
  have h₃ : ∃ (rand : (ℕ → Set.Icc (0:ℝ) 1)), ∃ (f : ℝ), algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
    use rand_of_bitstring n x
    use 0
    have h₄ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n x)) = x := by
      apply rand_inverse_vec
      intro i
      have h₅ : (state.2.2.2.2 i : ENNReal) < 1 := h₂ i
      exact by
        simpa [ENNReal.coe_lt_coe] using h₅
    simp_all [algorithm1_step, algorithm1_query]
    <;>
    (try simp_all [Fin.forall_fin_succ]) <;>
    (try norm_num) <;>
    (try aesop)
    <;>
    (try
      {
        split_ifs at * <;>
        simp_all [Fin.forall_fin_succ] <;>
        norm_num at * <;>
        aesop
      })
  
  exact h₃










/- @task
Prove that the algorithm is NON-ABSORBING: for EVERY REACHABLE state and EVERY fitness f, two
different random seeds rand1, rand2 produce different next queries.

  algorithm1_non_absorbing : ∀ state, ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2,
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f))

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

lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    have h₃ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → (∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1) := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        (try decide) <;>
        (try norm_num) <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try
          {
            intro i
            norm_num [ENNReal.coe_lt_coe]
            <;>
            simp_all [Fin.forall_fin_succ]
          })
      | next rand f hreach ih =>
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try norm_num) <;>
        (try
          {
            intros i
            simp_all [Fin.forall_fin_succ]
            <;>
            norm_num [ENNReal.coe_lt_coe] at *
            <;>
            (try
              {
                split_ifs at * <;>
                norm_num [ENNReal.coe_lt_coe] at * <;>
                (try contradiction) <;>
                (try linarith) <;>
                (try
                  {
                    simp_all [ENNReal.coe_lt_coe]
                    <;>
                    norm_num
                    <;>
                    linarith
                  })
              })
            <;>
            (try
              {
                simp_all [ENNReal.coe_lt_coe]
                <;>
                norm_num
                <;>
                linarith
              })
          })
    exact h₃ state hreach
  
  have h₃ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
    intro h
    have h₄ := congr_arg (fun x => getBit x ⟨0, by
      have h₅ : (0 : ℕ) < n := by
        exact PNat.pos n
      omega⟩) h
    simp [getBit_all_zeros, getBit_all_ones] at h₄
    <;> simp_all
  
  refine' ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), _⟩
  
  have h₄ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
    have h₅ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_zeros_bitstring n))) = all_zeros_bitstring n := by
      apply rand_inverse_vec
      intro i
      have h₆ : (state.2.2.2.2 i : ENNReal) < 1 := h₂ i
      exact by
        simpa [ENNReal.coe_lt_coe] using h₆
    have h₆ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
      simp [algorithm1_step, algorithm1_query]
      <;>
      (try simp_all) <;>
      (try
        {
          split_ifs at * <;>
          simp_all [h₅]
        }) <;>
      (try
        {
          aesop
        }) <;>
      (try
        {
          norm_num at * <;>
          aesop
        }) <;>
      (try
        {
          simp_all [Fin.forall_fin_succ] <;>
          norm_num at * <;>
          aesop
        })
    exact h₆
  
  have h₅ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
    have h₆ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_ones_bitstring n))) = all_ones_bitstring n := by
      apply rand_inverse_vec
      intro i
      have h₇ : (state.2.2.2.2 i : ENNReal) < 1 := h₂ i
      exact by
        simpa [ENNReal.coe_lt_coe] using h₇
    have h₇ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
      simp [algorithm1_step, algorithm1_query]
      <;>
      (try simp_all) <;>
      (try
        {
          split_ifs at * <;>
          simp_all [h₆]
        }) <;>
      (try
        {
          aesop
        }) <;>
      (try
        {
          norm_num at * <;>
          aesop
        }) <;>
      (try
        {
          simp_all [Fin.forall_fin_succ] <;>
          norm_num at * <;>
          aesop
        })
    exact h₇
  
  intro h₆
  apply h₃
  simp_all [h₄, h₅]
  <;>
  (try simp_all [Fin.forall_fin_succ]) <;>
  (try norm_num) <;>
  (try aesop)
  <;>
  (try
    {
      split_ifs at * <;>
      simp_all [Fin.forall_fin_succ] <;>
      norm_num at * <;>
      aesop
    })



private def _non_absorbing_tc (n : PNat) (h : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state → ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) :=
  algorithm1_non_absorbing n h

/- IMPORTANT: The following solutions were previously attempted but led to failure (e.g., they were syntactically incorrect, incomplete, or caused compilation/dead-end errors). Do NOT repeat them. You MUST construct a different, valid solution. -/

/- Failed Attempt 1 -/
/- Theorems attempted:
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    have h₃ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → (∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1) := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        (try decide) <;>
        (try norm_num) <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try
          {
            intro i
            norm_num [ENNReal.coe_lt_coe]
            <;>
            simp_all [Fin.forall_fin_succ]
          })
      | next rand f hreach ih =>
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try norm_num) <;>
        (try
          {
            intros i
            simp_all [Fin.forall_fin_succ]
            <;>
            norm_num [ENNReal.coe_lt_coe] at *
            <;>
            (try
              {
                split_ifs at * <;>
                norm_num [ENNReal.coe_lt_coe] at * <;>
                (try contradiction) <;>
                (try linarith) <;>
                (try
                  {
                    simp_all [ENNReal.coe_lt_coe]
                    <;>
                    norm_num
                    <;>
                    linarith
                  })
              })
            <;>
            (try
              {
                simp_all [ENNReal.coe_lt_coe]
                <;>
                norm_num
                <;>
                linarith
              })
          })
    exact h₃ state hreach
  
  have h_main : ∃ (rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1)), algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠ algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
    use rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n)
    have h₃ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
    have h₄ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
      have h₅ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_zeros_bitstring n))) = all_zeros_bitstring n := by
        apply rand_inverse_vec
        intro i
        have h₆ : (state.2.2.2.2 i : ENNReal) < 1 := h₃ i
        exact by
          simpa [ENNReal.coe_lt_coe] using h₆
      have h₆ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
        simp [algorithm1_step, algorithm1_query] at *
        <;>
        (try simp_all) <;>
        (try
          {
            split_ifs at * <;>
            simp_all [h₅]
          }) <;>
        (try
          {
            aesop
          }) <;>
        (try
          {
            norm_num at * <;>
            aesop
          }) <;>
        (try
          {
            simp_all [Fin.forall_fin_succ] <;>
            norm_num at * <;>
            aesop
          })
      exact h₆
    have h₅ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
      have h₆ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_ones_bitstring n))) = all_ones_bitstring n := by
        apply rand_inverse_vec
        intro i
        have h₇ : (state.2.2.2.2 i : ENNReal) < 1 := h₃ i
        exact by
          simpa [ENNReal.coe_lt_coe] using h₇
      have h₇ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
        simp [algorithm1_step, algorithm1_query] at *
        <;>
        (try simp_all) <;>
        (try
          {
            split_ifs at * <;>
            simp_all [h₆]
          }) <;>
        (try
          {
            aesop
          }) <;>
        (try
          {
            norm_num at * <;>
            aesop
          }) <;>
        (try
          {
            simp_all [Fin.forall_fin_succ] <;>
            norm_num at * <;>
            aesop
          })
      exact h₇
    have h₆ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
      intro h
      have h₇ : (n : ℕ) > 0 := by
        exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
      have h₈ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
        intro h₉
        have h₁₀ := congr_arg (fun x => getBit x ⟨0, by
          have h₁₁ : (0 : ℕ) < n := by
            exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
            <;> omega
          omega
        ⟩) h₉
        simp [getBit_all_zeros, getBit_all_ones] at h₁₀
        <;> simp_all
      exact h₈ h
    intro h₇
    apply h₆
    simp_all [h₄, h₅]
    <;>
    (try simp_all [Fin.forall_fin_succ]) <;>
    (try norm_num) <;>
    (try aesop)
    <;>
    (try
      {
        split_ifs at * <;>
        simp_all [Fin.forall_fin_succ] <;>
        norm_num at * <;>
        aesop
      })
  
  obtain ⟨rand1, rand2, h_diff⟩ := h_main
  exact ⟨rand1, rand2, h_diff⟩


-/

/- Failed Attempt 2 -/
/- Theorems attempted:
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    have h₃ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → (∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1) := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        (try decide) <;>
        (try norm_num) <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try
          {
            intro i
            norm_num [ENNReal.coe_lt_coe]
            <;>
            simp_all [Fin.forall_fin_succ]
          })
      | next rand f hreach ih =>
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try norm_num) <;>
        (try
          {
            intros i
            simp_all [Fin.forall_fin_succ]
            <;>
            norm_num [ENNReal.coe_lt_coe] at *
            <;>
            (try
              {
                split_ifs at * <;>
                norm_num [ENNReal.coe_lt_coe] at * <;>
                (try contradiction) <;>
                (try linarith) <;>
                (try
                  {
                    simp_all [ENNReal.coe_lt_coe]
                    <;>
                    norm_num
                    <;>
                    linarith
                  })
              })
            <;>
            (try
              {
                simp_all [ENNReal.coe_lt_coe]
                <;>
                norm_num
                <;>
                linarith
              })
          })
    exact h₃ state hreach
  
  have h_main : ∃ (rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1)), algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠ algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
    use rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n)
    have h₃ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
    have h₄ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
      have h₅ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_zeros_bitstring n))) = all_zeros_bitstring n := by
        apply rand_inverse_vec
        intro i
        have h₆ : (state.2.2.2.2 i : ENNReal) < 1 := h₃ i
        exact by
          simpa [ENNReal.coe_lt_coe] using h₆
      have h₆ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
        simp [algorithm1_step, algorithm1_query] at *
        <;>
        (try simp_all) <;>
        (try
          {
            split_ifs at * <;>
            simp_all [h₅]
          }) <;>
        (try
          {
            aesop
          }) <;>
        (try
          {
            norm_num at * <;>
            aesop
          }) <;>
        (try
          {
            simp_all [Fin.forall_fin_succ] <;>
            norm_num at * <;>
            aesop
          })
      exact h₆
    have h₅ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
      have h₆ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_ones_bitstring n))) = all_ones_bitstring n := by
        apply rand_inverse_vec
        intro i
        have h₇ : (state.2.2.2.2 i : ENNReal) < 1 := h₃ i
        exact by
          simpa [ENNReal.coe_lt_coe] using h₇
      have h₇ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
        simp [algorithm1_step, algorithm1_query] at *
        <;>
        (try simp_all) <;>
        (try
          {
            split_ifs at * <;>
            simp_all [h₆]
          }) <;>
        (try
          {
            aesop
          }) <;>
        (try
          {
            norm_num at * <;>
            aesop
          }) <;>
        (try
          {
            simp_all [Fin.forall_fin_succ] <;>
            norm_num at * <;>
            aesop
          })
      exact h₇
    have h₆ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
      intro h
      have h₇ : (n : ℕ) > 0 := by
        exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
      have h₈ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
        intro h₉
        have h₁₀ := congr_arg (fun x => getBit x ⟨0, by
          have h₁₁ : (0 : ℕ) < n := by
            exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
            <;> omega
          omega
        ⟩) h₉
        simp [getBit_all_zeros, getBit_all_ones] at h₁₀
        <;> simp_all
      exact h₈ h
    intro h₇
    apply h₆
    simp_all [h₄, h₅]
    <;>
    (try simp_all [Fin.forall_fin_succ]) <;>
    (try norm_num) <;>
    (try aesop)
    <;>
    (try
      {
        split_ifs at * <;>
        simp_all [Fin.forall_fin_succ] <;>
        norm_num at * <;>
        aesop
      })
  
  obtain ⟨rand1, rand2, h_diff⟩ := h_main
  exact ⟨rand1, rand2, h_diff⟩


-/

/- Failed Attempt 3 -/
/- Theorems attempted:
lemma algorithm1_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠
    algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
  intro state hreach f
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    have h₃ : ∀ (state : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) state → (∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1) := by
      intro state hreach
      induction hreach with
      | base rand =>
        simp [algorithm1_init]
        <;>
        (try decide) <;>
        (try norm_num) <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try
          {
            intro i
            norm_num [ENNReal.coe_lt_coe]
            <;>
            simp_all [Fin.forall_fin_succ]
          })
      | next rand f hreach ih =>
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.forall_fin_succ]) <;>
        (try norm_num) <;>
        (try
          {
            intros i
            simp_all [Fin.forall_fin_succ]
            <;>
            norm_num [ENNReal.coe_lt_coe] at *
            <;>
            (try
              {
                split_ifs at * <;>
                norm_num [ENNReal.coe_lt_coe] at * <;>
                (try contradiction) <;>
                (try linarith) <;>
                (try
                  {
                    simp_all [ENNReal.coe_lt_coe]
                    <;>
                    norm_num
                    <;>
                    linarith
                  })
              })
            <;>
            (try
              {
                simp_all [ENNReal.coe_lt_coe]
                <;>
                norm_num
                <;>
                linarith
              })
          })
    exact h₃ state hreach
  
  -- We need to find two distinct random sequences that lead to different queries.
  -- We'll use the all zeros and all ones bitstrings as our targets.
  have h₃ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
    have h₄ : (n : ℕ) > 0 := by
      exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
    have h₅ : all_zeros_bitstring n ≠ all_ones_bitstring n := by
      intro h₆
      have h₇ := congr_arg (fun x => getBit x ⟨0, by
        have h₈ : (0 : ℕ) < n := by
          exact Nat.pos_of_ne_zero (by intro h; simp_all [PNat.ne_zero])
          <;> omega
        omega
      ⟩) h₆
      simp [getBit_all_zeros, getBit_all_ones] at h₇
      <;> simp_all
    exact h₅
  
  -- Choose two different random sequences based on all zeros and all ones bitstrings.
  refine' ⟨rand_of_bitstring n (all_zeros_bitstring n), rand_of_bitstring n (all_ones_bitstring n), _⟩
  -- Show that the queries resulting from these random sequences are different.
  have h₄ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_zeros_bitstring n), state, f)) = all_zeros_bitstring n := by
    have h₅ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_zeros_bitstring n))) = all_zeros_bitstring n := by
      apply rand_inverse_vec
      intro i
      have h₆ : (state.2.2.2.2 i : ENNReal) < 1 := h₂ i
      exact by
        simpa [ENNReal.coe_lt_coe] using h₆
    simp [algorithm1_step, algorithm1_query]
    <;>
    (try simp_all) <;>
    (try
      {
        split_ifs at * <;>
        simp_all [h₅]
      }) <;>
    (try
      {
        aesop
      }) <;>
    (try
      {
        norm_num at * <;>
        aesop
      }) <;>
    (try
      {
        simp_all [Fin.forall_fin_succ] <;>
        norm_num at * <;>
        aesop
      })
  
  have h₅ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n (all_ones_bitstring n), state, f)) = all_ones_bitstring n := by
    have h₆ : (rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n (all_ones_bitstring n))) = all_ones_bitstring n := by
      apply rand_inverse_vec
      intro i
      have h₇ : (state.2.2.2.2 i : ENNReal) < 1 := h₂ i
      exact by
        simpa [ENNReal.coe_lt_coe] using h₇
    simp [algorithm1_step, algorithm1_query]
    <;>
    (try simp_all) <;>
    (try
      {
        split_ifs at * <;>
        simp_all [h₆]
      }) <;>
    (try
      {
        aesop
      }) <;>
    (try
      {
        norm_num at * <;>
        aesop
      }) <;>
    (try
      {
        simp_all [Fin.forall_fin_succ] <;>
        norm_num at * <;>
        aesop
      })
  
  -- Since all_zeros_bitstring n ≠ all_ones_bitstring n, the queries are different.
  intro h₆
  apply h₃
  simp_all [h₄, h₅]
  <;>
  (try simp_all [Fin.forall_fin_succ]) <;>
  (try norm_num) <;>
  (try aesop)
  <;>
  (try
    {
      split_ifs at * <;>
      simp_all [Fin.forall_fin_succ] <;>
      norm_num at * <;>
      aesop
    })


-/


