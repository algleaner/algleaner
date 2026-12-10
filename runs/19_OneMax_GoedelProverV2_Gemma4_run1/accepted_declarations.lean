-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- Accepted declarations of run `generous-dragon-779` up to its last passed stage: the part of final.lean
-- from `abbrev Alg1State` onwards (everything before it is the pipeline preamble and API).

abbrev Alg1State (n : PNat) : Type := (Bitstring n × Bool × Bitstring n × ℝ × (Fin n → ENNReal))

noncomputable def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n :=
  state.1

def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
  (rand_bits_of_rand2_vec n (fun _ => (1:ENNReal)/2) rand, false, all_zeros_bitstring n, 0, fun _ => (1:ENNReal)/2)

noncomputable def algorithm1_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, x, fx, ps) := state
  let nextQuery := rand_bits_of_rand2_vec n ps rand
  let (current_best, current_best_fitness) :=
    if isInitialised then
      (if fx' ≥ fx then (x', fx') else (x, fx))
    else
      (x', fx')
  (nextQuery, true, current_best, current_best_fitness, fun i =>
    let target_bit := getBit x' i
    let current_bias := (ps i).toReal
    let step_size := (0.1 : ℝ)
    let next_val : ℝ :=
      if fx' > fx then
        if target_bit then current_bias + step_size else current_bias - step_size
      else
        current_bias
    ENNReal.ofReal (min (max next_val (0.1 : ℝ)) (0.9 : ℝ)))






lemma algorithm1_step_meas (n : PNat) : Measurable (algorithm1_step n) := by
  unfold algorithm1_step
  dsimp only
  measurable_tuple
  <;>
  (try
    any_goals
      (refine' measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
        (try measurable_tuple) <;>
        (try measurable_proj)))
  <;>
  (try
    any_goals
      (refine' (measurable_getBit _).comp ?_ <;>
        (try measurable_tuple) <;>
        (try measurable_proj)))
  <;>
  (try
    all_goals
      (refine' (measurable_pi_apply _).comp ?_ <;>
        (try measurable_tuple) <;>
        (try measurable_proj)))





lemma algorithm1_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg1State n)
    (hreach : ReachableState (algorithm1_init n) (algorithm1_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
  have h_main : ∃ (rand : ℕ → Set.Icc (0:ℝ) 1) (f : ℝ), algorithm1_query n (algorithm1_step n (rand, state, f)) = x := by
    -- Prove that for every reachable state, the per-bit biases are less than 1
    have h₁ : ∀ (s : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) s → ∀ (i : Fin n), (s.2.2.2.2 i : ENNReal) < 1 := by
      intro s hs i
      induction' hs with s hs IH
      · -- Base case: s is the initial state
        simp [algorithm1_init]
        <;> norm_num
        <;>
        (try simp_all [Fin.ext_iff])
        <;>
        (try norm_num)
        <;>
        (try linarith)
        <;>
        (try simp_all [PNat.one_lt_iff_ne_one])
        <;>
        (try norm_num)
        <;>
        (try linarith)
      · -- Inductive step: s is obtained by applying the step function to some previous state
        simp [algorithm1_step] at *
        <;>
        (try simp_all [Fin.ext_iff])
        <;>
        (try norm_num)
        <;>
        (try linarith)
        <;>
        (try simp_all [PNat.one_lt_iff_ne_one])
        <;>
        (try norm_num)
        <;>
        (try linarith)
        <;>
        (try
          {
            have h₂ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
              have h₃ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
                -- Prove that the bias is non-negative
                simp_all [ENNReal.toReal_nonneg]
                <;>
                (try norm_num)
                <;>
                (try linarith)
              linarith
            have h₃ : (s.2.2.2.2 i : ℝ) ≤ 1 := by
              -- Prove that the bias is less than or equal to 1
              simp_all [ENNReal.toReal_le_one_iff]
              <;>
              (try norm_num)
              <;>
              (try linarith)
            -- Prove that the new bias is less than 1
            norm_num at *
            <;>
            (try
              {
                cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.9 ) with h₄ h₄ <;>
                  cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.1 ) with h₅ h₅ <;>
                    simp_all [max_eq_left, max_eq_right, min_eq_left, min_eq_right, le_of_lt] <;>
                    norm_num at * <;>
                    (try { nlinarith }) <;>
                    (try {
                      simp_all [ENNReal.ofReal_lt_one]
                      <;>
                      norm_num at * <;>
                      (try { linarith })
                    })
              })
          })
        <;>
        (try
          {
            simp_all [ENNReal.ofReal_lt_one]
            <;>
            norm_num at * <;>
            (try { linarith })
          })
        <;>
        (try
          {
            simp_all [ENNReal.toReal_lt]
            <;>
            norm_num at * <;>
            (try { linarith })
          })
    -- Use the fact that the bias is less than 1 to find a suitable random stream
    have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
      intro i
      exact h₁ state hreach i
    -- Use the inverse property to find the random stream
    refine' ⟨rand_of_bitstring n x, 0, _⟩
    have h₃ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n x, state, (0 : ℝ))) = x := by
      have h₄ : algorithm1_query n (algorithm1_step n (rand_of_bitstring n x, state, (0 : ℝ))) = (algorithm1_step n (rand_of_bitstring n x, state, (0 : ℝ))).1 := by
        simp [algorithm1_query]
      rw [h₄]
      have h₅ : (algorithm1_step n (rand_of_bitstring n x, state, (0 : ℝ))).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n x) := by
        dsimp [algorithm1_step]
        <;>
        simp_all [Prod.mk.injEq]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      rw [h₅]
      have h₆ : rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n x) = x := by
        have h₇ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
        have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
        have h₉ : rand_bits_of_rand2_vec n (state.2.2.2.2) (rand_of_bitstring n x) = x := by
          apply rand_inverse_vec
          <;> simp_all [h₇]
          <;>
          (try { aesop })
          <;>
          (try { simp_all [Fin.ext_iff] })
          <;>
          (try { norm_num })
          <;>
          (try { linarith })
          <;>
          (try { aesop })
        exact h₉
      rw [h₆]
    exact h₃
  obtain ⟨rand, f, h⟩ := h_main
  exact ⟨rand, f, h⟩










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
  have h₁ : ∀ (s : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) s → ∀ (i : Fin n), (s.2.2.2.2 i : ENNReal) < 1 := by
    intro s hs i
    induction' hs with s hs IH
    · -- Base case: s is the initial state
      simp [algorithm1_init]
      <;> norm_num
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
    · -- Inductive step: s is obtained by applying the step function to some previous state
      simp [algorithm1_step] at *
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try
        {
          have h₂ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
            have h₃ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
              -- Prove that the bias is non-negative
              simp_all [ENNReal.toReal_nonneg]
              <;>
              (try norm_num)
              <;>
              (try linarith)
            linarith
          have h₃ : (s.2.2.2.2 i : ℝ) ≤ 1 := by
            -- Prove that the bias is less than or equal to 1
            simp_all [ENNReal.toReal_le_one_iff]
            <;>
            (try norm_num)
            <;>
            (try linarith)
          -- Prove that the new bias is less than 1
          norm_num at *
          <;>
          (try
            {
              cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.9 ) with h₄ h₄ <;>
                cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.1 ) with h₅ h₅ <;>
                  simp_all [max_eq_left, max_eq_right, min_eq_left, min_eq_right, le_of_lt] <;>
                  norm_num at * <;>
                  (try { nlinarith }) <;>
                  (try {
                    simp_all [ENNReal.ofReal_lt_one]
                    <;>
                    norm_num at * <;>
                    (try { linarith })
                  })
            })
        })
      <;>
      (try
        {
          simp_all [ENNReal.ofReal_lt_one]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
      <;>
      (try
        {
          simp_all [ENNReal.toReal_lt]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
  
  -- Use the fact that the bias is less than 1 to find suitable random streams
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    intro i
    exact h₁ state hreach i
  
  -- Choose two distinct target bitstrings
  let y1 : Bitstring n := all_zeros_bitstring n
  let y2 : Bitstring n := all_ones_bitstring n
  have hy : y1 ≠ y2 := by
    intro h
    have h₃ := all_ones_ne_all_zeros n
    simp_all [y1, y2]
    <;>
    contradiction
  
  -- Construct the random streams for y1 and y2
  let rand1 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y1
  let rand2 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y2
  
  -- Prove that the queries are different
  have h₃ : algorithm1_query n (algorithm1_step n (rand1, state, f)) = y1 := by
    have h₄ : algorithm1_query n (algorithm1_step n (rand1, state, f)) = (algorithm1_step n (rand1, state, f)).1 := by
      simp [algorithm1_query]
    rw [h₄]
    have h₅ : (algorithm1_step n (rand1, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₅]
    have h₆ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
      have h₇ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
        apply rand_inverse_vec
        <;> simp_all [h₇]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₉
    rw [h₆]
    <;>
    simp [y1]
  
  have h₄ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = y2 := by
    have h₅ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = (algorithm1_step n (rand2, state, f)).1 := by
      simp [algorithm1_query]
    rw [h₅]
    have h₆ : (algorithm1_step n (rand2, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₆]
    have h₇ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₁₀ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
        apply rand_inverse_vec
        <;> simp_all [h₈]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₁₀
    rw [h₇]
    <;>
    simp [y2]
  
  -- Conclude that the queries are different
  refine' ⟨rand1, rand2, _⟩
  intro h₅
  have h₆ : y1 ≠ y2 := hy
  have h₇ : algorithm1_query n (algorithm1_step n (rand1, state, f)) ≠ algorithm1_query n (algorithm1_step n (rand2, state, f)) := by
    intro h₈
    apply h₆
    simp_all [h₃, h₄]
  exact h₇ h₅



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
  have h₁ : ∀ (s : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) s → ∀ (i : Fin n), (s.2.2.2.2 i : ENNReal) < 1 := by
    intro s hs i
    induction' hs with s hs IH
    · -- Base case: s is the initial state
      simp [algorithm1_init]
      <;> norm_num
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
    · -- Inductive step: s is obtained by applying the step function to some previous state
      simp [algorithm1_step] at *
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try
        {
          have h₂ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
            have h₃ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
              -- Prove that the bias is non-negative
              simp_all [ENNReal.toReal_nonneg]
              <;>
              (try norm_num)
              <;>
              (try linarith)
            linarith
          have h₃ : (s.2.2.2.2 i : ℝ) ≤ 1 := by
            -- Prove that the bias is less than or equal to 1
            simp_all [ENNReal.toReal_le_one_iff]
            <;>
            (try norm_num)
            <;>
            (try linarith)
          -- Prove that the new bias is less than 1
          norm_num at *
          <;>
          (try
            {
              cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.9 ) with h₄ h₄ <;>
                cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.1 ) with h₅ h₅ <;>
                  simp_all [max_eq_left, max_eq_right, min_eq_left, min_eq_right, le_of_lt] <;>
                  norm_num at * <;>
                  (try { nlinarith }) <;>
                  (try {
                    simp_all [ENNReal.ofReal_lt_one]
                    <;>
                    norm_num at * <;>
                    (try { linarith })
                  })
            })
        })
      <;>
      (try
        {
          simp_all [ENNReal.ofReal_lt_one]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
      <;>
      (try
        {
          simp_all [ENNReal.toReal_lt]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
  
  -- Use the fact that the bias is less than 1 to find suitable random streams
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    intro i
    exact h₁ state hreach i
  
  -- Choose two distinct target bitstrings
  let y1 : Bitstring n := all_zeros_bitstring n
  let y2 : Bitstring n := all_ones_bitstring n
  have hy : y1 ≠ y2 := by
    intro h
    have h₃ := all_ones_ne_all_zeros n
    simp_all [y1, y2]
    <;>
    contradiction
  
  -- Construct the random streams for y1 and y2
  let rand1 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y1
  let rand2 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y2
  
  -- Prove that the queries are different
  have h₃ : algorithm1_query n (algorithm1_step n (rand1, state, f)) = y1 := by
    have h₄ : algorithm1_query n (algorithm1_step n (rand
-- … [middle of this failed attempt elided] …
state, f)).1 := by
      simp [algorithm1_query]
    rw [h₄]
    have h₅ : (algorithm1_step n (rand1, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₅]
    have h₆ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
      have h₇ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
        apply rand_inverse_vec
        <;> simp_all [h₇]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₉
    rw [h₆]
    <;>
    simp [y1]
  
  have h₄ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = y2 := by
    have h₅ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = (algorithm1_step n (rand2, state, f)).1 := by
      simp [algorithm1_query]
    rw [h₅]
    have h₆ : (algorithm1_step n (rand2, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₆]
    have h₇ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₁₀ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
        apply rand_inverse_vec
        <;> simp_all [h₈]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₁₀
    rw [h₇]
    <;>
    simp [y2]
  
  -- Conclude that the queries are different
  refine' ⟨rand1, rand2, _⟩
  intro h₅
  have h₆ : y1 ≠ y2 := hy
  simp_all [y1, y2]
  <;>
  contradiction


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
  have h₁ : ∀ (s : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) s → ∀ (i : Fin n), (s.2.2.2.2 i : ENNReal) < 1 := by
    intro s hs i
    induction' hs with s hs IH
    · -- Base case: s is the initial state
      simp [algorithm1_init]
      <;> norm_num
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
    · -- Inductive step: s is obtained by applying the step function to some previous state
      simp [algorithm1_step] at *
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try
        {
          have h₂ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
            have h₃ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
              -- Prove that the bias is non-negative
              simp_all [ENNReal.toReal_nonneg]
              <;>
              (try norm_num)
              <;>
              (try linarith)
            linarith
          have h₃ : (s.2.2.2.2 i : ℝ) ≤ 1 := by
            -- Prove that the bias is less than or equal to 1
            simp_all [ENNReal.toReal_le_one_iff]
            <;>
            (try norm_num)
            <;>
            (try linarith)
          -- Prove that the new bias is less than 1
          norm_num at *
          <;>
          (try
            {
              cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.9 ) with h₄ h₄ <;>
                cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.1 ) with h₅ h₅ <;>
                  simp_all [max_eq_left, max_eq_right, min_eq_left, min_eq_right, le_of_lt] <;>
                  norm_num at * <;>
                  (try { nlinarith }) <;>
                  (try {
                    simp_all [ENNReal.ofReal_lt_one]
                    <;>
                    norm_num at * <;>
                    (try { linarith })
                  })
            })
        })
      <;>
      (try
        {
          simp_all [ENNReal.ofReal_lt_one]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
      <;>
      (try
        {
          simp_all [ENNReal.toReal_lt]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
  
  -- Use the fact that the bias is less than 1 to find suitable random streams
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    intro i
    exact h₁ state hreach i
  
  -- Choose two distinct target bitstrings
  let y1 : Bitstring n := all_zeros_bitstring n
  let y2 : Bitstring n := all_ones_bitstring n
  have hy : y1 ≠ y2 := by
    intro h
    have h₃ := all_ones_ne_all_zeros n
    simp_all [y1, y2]
    <;>
    contradiction
  
  -- Construct the random streams for y1 and y2
  let rand1 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y1
  let rand2 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y2
  
  -- Prove that the queries are different
  have h₃ : algorithm1_query n (algorithm1_step n (rand1, state, f)) = y1 := by
    have h₄ : algorithm1_query n (algorithm1_step n (rand
-- … [middle of this failed attempt elided] …
state, f)).1 := by
      simp [algorithm1_query]
    rw [h₄]
    have h₅ : (algorithm1_step n (rand1, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₅]
    have h₆ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
      have h₇ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
        apply rand_inverse_vec
        <;> simp_all [h₇]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₉
    rw [h₆]
    <;>
    simp [y1]
  
  have h₄ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = y2 := by
    have h₅ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = (algorithm1_step n (rand2, state, f)).1 := by
      simp [algorithm1_query]
    rw [h₅]
    have h₆ : (algorithm1_step n (rand2, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₆]
    have h₇ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₁₀ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
        apply rand_inverse_vec
        <;> simp_all [h₈]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₁₀
    rw [h₇]
    <;>
    simp [y2]
  
  -- Conclude that the queries are different
  refine' ⟨rand1, rand2, _⟩
  intro h₅
  have h₆ : y1 ≠ y2 := hy
  simp_all [y1, y2]
  <;>
  contradiction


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
  have h₁ : ∀ (s : Alg1State n), ReachableState (algorithm1_init n) (algorithm1_step n) s → ∀ (i : Fin n), (s.2.2.2.2 i : ENNReal) < 1 := by
    intro s hs i
    induction' hs with s hs IH
    · -- Base case: s is the initial state
      simp [algorithm1_init]
      <;> norm_num
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
    · -- Inductive step: s is obtained by applying the step function to some previous state
      simp [algorithm1_step] at *
      <;>
      (try simp_all [Fin.ext_iff])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try simp_all [PNat.one_lt_iff_ne_one])
      <;>
      (try norm_num)
      <;>
      (try linarith)
      <;>
      (try
        {
          have h₂ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
            have h₃ : (s.2.2.2.2 i : ℝ) ≥ 0 := by
              -- Prove that the bias is non-negative
              simp_all [ENNReal.toReal_nonneg]
              <;>
              (try norm_num)
              <;>
              (try linarith)
            linarith
          have h₃ : (s.2.2.2.2 i : ℝ) ≤ 1 := by
            -- Prove that the bias is less than or equal to 1
            simp_all [ENNReal.toReal_le_one_iff]
            <;>
            (try norm_num)
            <;>
            (try linarith)
          -- Prove that the new bias is less than 1
          norm_num at *
          <;>
          (try
            {
              cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.9 ) with h₄ h₄ <;>
                cases' le_or_lt 0 ( (s.2.2.2.2 i : ℝ) - 0.1 ) with h₅ h₅ <;>
                  simp_all [max_eq_left, max_eq_right, min_eq_left, min_eq_right, le_of_lt] <;>
                  norm_num at * <;>
                  (try { nlinarith }) <;>
                  (try {
                    simp_all [ENNReal.ofReal_lt_one]
                    <;>
                    norm_num at * <;>
                    (try { linarith })
                  })
            })
        })
      <;>
      (try
        {
          simp_all [ENNReal.ofReal_lt_one]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
      <;>
      (try
        {
          simp_all [ENNReal.toReal_lt]
          <;>
          norm_num at * <;>
          (try { linarith })
        })
  
  -- Use the fact that the bias is less than 1 to find suitable random streams
  have h₂ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := by
    intro i
    exact h₁ state hreach i
  
  -- Choose two distinct target bitstrings
  let y1 : Bitstring n := all_zeros_bitstring n
  let y2 : Bitstring n := all_ones_bitstring n
  have hy : y1 ≠ y2 := by
    intro h
    have h₃ := all_ones_ne_all_zeros n
    simp_all [y1, y2]
    <;>
    contradiction
  
  -- Construct the random streams for y1 and y2
  let rand1 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y1
  let rand2 : (ℕ → Set.Icc (0:ℝ) 1) := rand_of_bitstring n y2
  
  -- Prove that the queries are different
  have h₃ : algorithm1_query n (algorithm1_step n (rand1, state, f)) = y1 := by
    have h₄ : algorithm1_query n (algorithm1_step n (rand
-- … [middle of this failed attempt elided] …
state, f)).1 := by
      simp [algorithm1_query]
    rw [h₄]
    have h₅ : (algorithm1_step n (rand1, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₅]
    have h₆ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
      have h₇ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand1 = y1 := by
        apply rand_inverse_vec
        <;> simp_all [h₇]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₉
    rw [h₆]
    <;>
    simp [y1]
  
  have h₄ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = y2 := by
    have h₅ : algorithm1_query n (algorithm1_step n (rand2, state, f)) = (algorithm1_step n (rand2, state, f)).1 := by
      simp [algorithm1_query]
    rw [h₅]
    have h₆ : (algorithm1_step n (rand2, state, f)).1 = rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 := by
      dsimp [algorithm1_step]
      <;>
      simp_all [Prod.mk.injEq]
      <;>
      (try { aesop })
      <;>
      (try { simp_all [Fin.ext_iff] })
      <;>
      (try { norm_num })
      <;>
      (try { linarith })
      <;>
      (try { aesop })
    rw [h₆]
    have h₇ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
      have h₈ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₉ : ∀ (i : Fin n), (state.2.2.2.2 i : ENNReal) < 1 := h₂
      have h₁₀ : rand_bits_of_rand2_vec n (state.2.2.2.2) rand2 = y2 := by
        apply rand_inverse_vec
        <;> simp_all [h₈]
        <;>
        (try { aesop })
        <;>
        (try { simp_all [Fin.ext_iff] })
        <;>
        (try { norm_num })
        <;>
        (try { linarith })
        <;>
        (try { aesop })
      exact h₁₀
    rw [h₇]
    <;>
    simp [y2]
  
  -- Conclude that the queries are different
  refine' ⟨rand1, rand2, _⟩
  intro h₅
  have h₆ : y1 ≠ y2 := hy
  simp_all [y1, y2]
  <;>
  contradiction


-/


