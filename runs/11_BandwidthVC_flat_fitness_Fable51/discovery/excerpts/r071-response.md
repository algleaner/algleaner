Assembly exactly as prescribed; pj is fixed by unification at pj1_pos.

```lean4
set_option maxHeartbeats 3200000 in
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) := by
  first
    | exact runtime_bbalg_of_combinatorial_natural
        fm prob_meas rand h_rand.1 h_rand.2.1
        (problemClass n) z (algorithm1 n) (potential1 n)
        (ε1 n) (pGood1 n) (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
        (Good1 n z) (Worsen1 n z) (BigWorsen1 n z) (Jump1 n z)
        (ms_Good1 n z) (ms_Worsen1 n z) (ms_BigWorsen1 n z) (ms_Jump1 n z)
        (Good1_improves n n_gt_two z) (Worsen1_worsens n n_gt_two z)
        (BigWorsen1_bigworsens n n_gt_two z) (Jump1_jumps n n_gt_two z)
        (pj1 n) (pj1_pos n n_gt_two) (pj1_lt_one n n_gt_two)
        (Good1_mass n n_gt_two z rand h_rand) (Worsen1_mass n n_gt_two z rand h_rand)
        (BigWorsen1_mass n n_gt_two z rand h_rand) (Jump1_mass n n_gt_two z rand h_rand)
    | (apply runtime_bbalg_of_combinatorial_natural
          fm prob_meas rand h_rand.1 h_rand.2.1
          (problemClass n) z (algorithm1 n) (potential1 n)
          (ε1 n) (pGood1 n) (eps1_pos n n_gt_two) (pGood1_pos n n_gt_two)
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
       apply Jump1_mass n n_gt_two z rand h_rand)

private def _runtime_tc
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (h : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (hr : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n)) :=
  algorithm1_runtime fm prob_meas n h z rand hr
```
