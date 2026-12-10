Fixes: `Finset.filter_eq_empty_iff` binds the element implicitly (`hmin (mem_univ i)`); the `adjT`
lambda needs `(u v : Fin n)` binders; `simp at h'` already closes the goal. Witness: state = init seeded with `rand_of_bitstring n (plan 0 adj0)`, so its query IS the first
probe `all-ones minus {0,1}` (hit). Step 1 with f1 = 0 records `false` (table stays all-false), with
f2 = -2n records `true` at (0,1); both advance t to 1, whose plan point is `solvePoint adj`. The seed
`rand` is again `rand_of_bitstring n (plan 0 adj0)`, so the step-1 query is the probe point, which is
OFF-plan at t = 1 in both branches (it is not all-zeros, and it is not a cover of the recorded edge),
so step 2 keeps t = 1 and draws toward `solvePoint adj` with the constant seed 1/2, which reproduces
the plan point bit by bit. `solvePoint adj0 = all_zeros` (minimality), while `solvePoint adjT`
covers the edge (0,1), so the two queries differ at bit 0 or bit 1.

```lean4
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by
  -- ---- numeric facts
  have h2 : 2 < (n:ℕ) := n_gt_two
  have hn : (2:ℝ) < ((n:ℕ):ℝ) := by exact_mod_cast h2
  have hpos : (0:ℝ) < ((n:ℕ):ℝ) + 1 := by linarith
  have h0 : 0 < 2 * ((n:ℕ) * (bandwidthBound + 1)) := by positivity
  have hA : ((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact enn_real_ratio_lt_one (lt_add_one _)
      | (refine (ENNReal.div_lt_iff (Or.inl ?_) (Or.inl ?_)).mpr ?_
         · simp
         · simp
         · rw [one_mul]
           exact ENNReal.lt_add_right (ENNReal.natCast_ne_top _) one_ne_zero)
  have hB : (1:ENNReal) / (((n:ℕ):ENNReal) + 1) < 1 := by
    first
      | exact one_div_succ_lt_one n
      | (refine (ENNReal.div_lt_iff (Or.inl ?_) (Or.inl ?_)).mpr ?_
         · simp
         · simp
         · rw [one_mul, add_comm]
           exact ENNReal.lt_add_right ENNReal.one_ne_top (Nat.cast_ne_zero.mpr n.ne_zero))
  have hlt : ∀ (y : Bitstring n) (i : Fin n), Alg1State.biasVec n y i < 1 := by
    intro y i
    simp only [Alg1State.biasVec]
    split_ifs
    · exact hA
    · exact hB
  have hHi : (((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal = ((n:ℕ):ℝ) / (((n:ℕ):ℝ) + 1) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
    simp
  have hLo : ((1:ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal = 1 / (((n:ℕ):ℝ) + 1) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top]
    simp
  have hLoHalf : ((1:ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal < (1/2:ℝ) := by
    first
      | exact one_div_succ_lt_half n n_gt_two
      | (rw [hLo]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith))
  have hHiHalf : (1/2:ℝ) ≤ (((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal := by
    rw [hHi]
    first
      | (rw [le_div_iff hpos]; linarith)
      | (rw [le_div_iff₀ hpos]; linarith)
      | (rw [div_le_div_iff (by norm_num) hpos]; linarith)
  have hc12 : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- ---- the constant-1/2 seed reproduces the plan point bit by bit
  have hbitV : ∀ (c : Set.Icc (0:ℝ) 1) (ps : Fin n → ENNReal) (i : Fin n),
      getBit (rand_bits_of_rand2_vec n ps (fun _ => c)) i
        = if (c:ℝ) ≤ (ps i).toReal then true else false := by
    intro c ps i
    first
      | simp only [rand_bits_of_rand2_vec, getBit_ofFn]
      | rfl
  have hdraw : ∀ (y : Bitstring n) (i : Fin n),
      getBit (rand_bits_of_rand2_vec n (Alg1State.biasVec n y) (fun _ => ⟨1/2, hc12⟩)) i
        = getBit y i := by
    intro y i
    rw [hbitV]
    cases hyi : getBit y i
    · have hb : Alg1State.biasVec n y i = (1:ENNReal) / (((n:ℕ):ENNReal) + 1) := by
        simp [Alg1State.biasVec, hyi]
      rw [hb]
      show (if (1/2:ℝ) ≤ ((1:ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal then true else false) = false
      rw [if_neg (not_le.mpr hLoHalf)]
    · have hb : Alg1State.biasVec n y i = ((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1) := by
        simp [Alg1State.biasVec, hyi]
      rw [hb]
      show (if (1/2:ℝ) ≤ (((n:ℕ):ENNReal) / (((n:ℕ):ENNReal) + 1)).toReal then true else false) = true
      rw [if_pos hHiHalf]
  -- ---- the specification of solvePoint
  have hspec : ∀ adj : Fin n → Fin n → Bool,
      (∀ u v : Fin n, adj u v = true →
          getBit (Alg1State.solvePoint n adj) u = true ∨ getBit (Alg1State.solvePoint n adj) v = true) ∧
      ∀ y : Bitstring n,
        (∀ u v : Fin n, adj u v = true → getBit y u = true ∨ getBit y v = true) →
          (Finset.univ.filter (fun i : Fin n => getBit (Alg1State.solvePoint n adj) i = true)).card ≤
            (Finset.univ.filter (fun i : Fin n => getBit y i = true)).card :=
    fun adj => Classical.choose_spec (Alg1State.solveSpec n adj)
  -- ---- plan facts
  have hplan1 : ∀ adj : Fin n → Fin n → Bool,
      Alg1State.plan n 1 adj = Alg1State.solvePoint n adj := by
    intro adj
    simp [Alg1State.plan]
  have hplan0 : Alg1State.plan n 0 (fun _ _ => false) = Alg1State.probePoint n 0 := by
    simp [Alg1State.plan, h0]
  have hA0 : Alg1State.probeA 0 = 0 := by simp [Alg1State.probeA]
  have hB0 : Alg1State.probeB 0 = 1 := by simp [Alg1State.probeB]
  have hy0bits : ∀ i : Fin n, getBit (Alg1State.plan n 0 (fun _ _ => false)) i
      = (if (i:ℕ) = 0 then false else if (i:ℕ) = 1 then false else true) := by
    intro i
    rw [hplan0]
    simp only [Alg1State.probePoint, getBit_ofFn, hA0, hB0]
  have hy0_0 : getBit (Alg1State.plan n 0 (fun _ _ => false)) ⟨0, n.pos⟩ = false := by
    rw [hy0bits]; simp
  have hy0_1 : getBit (Alg1State.plan n 0 (fun _ _ => false)) ⟨1, by omega⟩ = false := by
    rw [hy0bits]; simp
  have hy0_2 : getBit (Alg1State.plan n 0 (fun _ _ => false)) ⟨2, by omega⟩ = true := by
    rw [hy0bits]; simp
  -- ---- solvePoint of the empty table is all-zeros
  have hS0 : Alg1State.solvePoint n (fun _ _ => false) = all_zeros_bitstring n := by
    have hmin := (hspec (fun _ _ => false)).2 (all_zeros_bitstring n)
      (fun u v h => absurd h Bool.false_ne_true)
    have hz : (Finset.univ.filter (fun i : Fin n => getBit (all_zeros_bitstring n) i = true)).card
        = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [getBit_all_zeros]
      exact Bool.false_ne_true
    rw [hz, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hmin
    apply (bitstring_ext_iff _ _).mp
    intro i
    rw [getBit_all_zeros]
    have hi := hmin (Finset.mem_univ i)
    cases h : getBit (Alg1State.solvePoint n (fun _ _ => false)) i
    · rfl
    · exact absurd h hi
  -- ---- the table after recording the edge (0,1)
  obtain ⟨adjT, hadjT⟩ : ∃ a : Fin n → Fin n → Bool, a = fun (u v : Fin n) =>
      if (u:ℕ) = Alg1State.probeA 0 then
        (if (v:ℕ) = Alg1State.probeB 0 then true else false) else false := ⟨_, rfl⟩
  have hadjT01 : adjT ⟨0, n.pos⟩ ⟨1, by omega⟩ = true := by
    rw [hadjT]; simp [hA0, hB0]
  have hcovT := (hspec adjT).1 ⟨0, n.pos⟩ ⟨1, by omega⟩ hadjT01
  -- ---- the two fitness thresholds
  have hE1 : (if (0:ℝ) < -((n:ℕ):ℝ) then true else false) = false := by
    rw [if_neg (not_lt.mpr (by linarith : -((n:ℕ):ℝ) ≤ 0))]
  have hE2 : (if -(2 * ((n:ℕ):ℝ)) < -((n:ℕ):ℝ) then true else false) = true := by
    rw [if_pos (by linarith : -(2 * ((n:ℕ):ℝ)) < -((n:ℕ):ℝ))]
  -- ---- the init state, seeded on-plan
  have hs0 : algorithm1_init n (rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false)))
      = (Alg1State.plan n 0 (fun _ _ => false), 0, fun _ _ => false) := by
    show (rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.plan n 0 (fun _ _ => false)))
        (rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false))), 0, fun _ _ => false) = _
    rw [rand_inverse_vec n _ (hlt _)]
  -- ---- first step, f = 0: records false, table stays all-false, t becomes 1
  have hstep1a : algorithm1_step n (rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false)),
      (Alg1State.plan n 0 (fun _ _ => false), 0, fun _ _ => false), (0:ℝ))
      = (Alg1State.plan n 0 (fun _ _ => false), 1, fun _ _ => false) := by
    unfold algorithm1_step
    simp only [eq_self_iff_true, ite_true, ite_self, h0, Nat.zero_mod, Nat.zero_div, Nat.zero_add,
      hE1]
    rw [rand_inverse_vec n _ (hlt _)]
  -- ---- first step, f = -2n: records true at (0,1), t becomes 1
  have hstep1b : algorithm1_step n (rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false)),
      (Alg1State.plan n 0 (fun _ _ => false), 0, fun _ _ => false), (-(2 * ((n:ℕ):ℝ))))
      = (Alg1State.plan n 0 (fun _ _ => false), 1, adjT) := by
    unfold algorithm1_step
    simp only [eq_self_iff_true, ite_true, ite_self, h0, Nat.zero_mod, Nat.zero_div, Nat.zero_add,
      hE2]
    rw [rand_inverse_vec n _ (hlt _), hadjT]
  -- ---- second step from (probe point, 1, all-false): off-plan, so t stays 1; draw toward all-zeros
  have hstep2a : algorithm1_step n ((fun _ => ⟨1/2, hc12⟩),
      (Alg1State.plan n 0 (fun _ _ => false), 1, fun _ _ => false), (0:ℝ))
      = (rand_bits_of_rand2_vec n (Alg1State.biasVec n (all_zeros_bitstring n)) (fun _ => ⟨1/2, hc12⟩),
          1, fun _ _ => false) := by
    have hne : Alg1State.plan n 0 (fun _ _ => false) ≠ Alg1State.plan n 1 (fun _ _ => false) := by
      rw [hplan1, hS0]
      intro h
      have h' := congrArg (fun b => getBit b ⟨2, by omega⟩) h
      simp only [hy0_2, getBit_all_zeros] at h'
    unfold algorithm1_step
    simp only []
    rw [if_neg hne]
    simp only [Bool.false_eq_true, ite_false, hplan1, hS0]
  -- ---- second step from (probe point, 1, adjT): off-plan, so t stays 1; draw toward solvePoint adjT
  have hstep2b : algorithm1_step n ((fun _ => ⟨1/2, hc12⟩),
      (Alg1State.plan n 0 (fun _ _ => false), 1, adjT), (0:ℝ))
      = (rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.solvePoint n adjT))
          (fun _ => ⟨1/2, hc12⟩), 1, adjT) := by
    have hne : Alg1State.plan n 0 (fun _ _ => false) ≠ Alg1State.plan n 1 adjT := by
      rw [hplan1]
      intro h
      rcases hcovT with hc | hc
      · rw [← h, hy0_0] at hc; exact Bool.noConfusion hc
      · rw [← h, hy0_1] at hc; exact Bool.noConfusion hc
    unfold algorithm1_step
    simp only []
    rw [if_neg hne]
    simp only [Bool.false_eq_true, ite_false, hplan1]
  -- ---- assemble
  refine ⟨algorithm1_init n (rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false))),
    ReachableState.base _, rand_of_bitstring n (Alg1State.plan n 0 (fun _ _ => false)),
    (fun _ => ⟨1/2, hc12⟩), (0:ℝ), -(2 * ((n:ℕ):ℝ)), (0:ℝ), ?_⟩
  rw [hs0, hstep1a, hstep1b, hstep2a, hstep2b]
  show rand_bits_of_rand2_vec n (Alg1State.biasVec n (all_zeros_bitstring n)) (fun _ => ⟨1/2, hc12⟩)
      ≠ rand_bits_of_rand2_vec n (Alg1State.biasVec n (Alg1State.solvePoint n adjT))
          (fun _ => ⟨1/2, hc12⟩)
  apply bitstring_uneq
  rcases hcovT with hc | hc
  · refine ⟨⟨0, n.pos⟩, ?_⟩
    rw [hdraw, hdraw, getBit_all_zeros, hc]
    exact fun h => Bool.noConfusion h
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [hdraw, hdraw, getBit_all_zeros, hc]
    exact fun h => Bool.noConfusion h

private def _adaptiveness_tc (n : PNat) (h : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f)) :=
  algorithm1_adaptiveness n h
```
