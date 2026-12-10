```lean4
NOTATION. k := bandwidthBound, L := 2·n·(k+1) (plan length), s = (q, t, adj), f := F z q (the TRUE fitness,
pinned by ReachableWith), s' := algorithm1_step n (u, s, f) = (q', t', adj') with
  q'  = rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) u          (the only u-dependent part)
  t'  = if q = plan n t adj then (if t < L then t+1 else t) else t
  adj' = adj except, when q = plan n t adj ∧ t < L ∧ t even, entry (probeA (t/2), probeB (t/2)) := decide (f < -n).
P(s) := plan n t' adj' — the NEXT plan point; it depends on s (and z through f) but NOT on u.

1. RECALL.
   g z s = if (∀ y, F z y ≤ F z q) then 0
           else (2·(L - t) + (if q = plan n t adj then 0 else 1) + 1) / (2L + 2)      (ℕ numerator/denominator, cast to ℝ)
   [LEARNED] components read: t and adj (adj through plan n t adj in the indicator).
   Sampler: per-bit rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) u, with biasVec entries
   n/(n+1) on the plan point's 1-bits and 1/(n+1) on its 0-bits.

2. GOOD SET AND ε1.
   Good1 n z s := { u | (algorithm1_step n (u, s, F z s.1)).1
                        = Alg1State.plan n (algorithm1_step n (u, s, F z s.1)).2.1 (algorithm1_step n (u, s, F z s.1)).2.2 }
                = "the new state is ON-PLAN": q' = plan n t' adj' (i.e. the draw reproduces P(s)).
   ε1 n := 1 / (2L + 2) = 1 / (4·n·(k+1) + 2).
   WHY (pointwise, u ∈ Good1, s reachable and non-optimal so g z s = (2(L-t) + ind + 1)/(2L+2)):
     For u ∈ Good1 the indicator of s' is 0 (q' = plan n t' adj' by membership), so
     g z s' ≤ (2·(L - t') + 1)/(2L+2)  (g z s' is either 0 or that value).
     (a) q on-plan (ind = 0) and t < L: t' = t+1, so g z s' ≤ (2(L-t) - 2 + 1)/(2L+2) = g z s - 2/(2L+2) ≤ g z s - ε1.
     (b) q off-plan (ind = 1): t' = t, adj' = adj, so g z s' ≤ (2(L-t) + 1)/(2L+2) = g z s - 1/(2L+2) = g z s - ε1.
     (c) q on-plan and t ≥ L: IMPOSSIBLE for a reachable non-optimal s. Invariant INV(s), proved by
         induction on ReachableWith (the true fitness matters here, so NOT via the ReachableState bridge):
           INV(s): t ≤ L ∧ (∀ u v, adj u v = true → z.G.Adj u v)
                   ∧ (∀ u v, z.G.Adj u v → u < v → 2·(u·(k+1) + (v-u-1)) + 1 ≤ t → adj u v = true).
         Base: t = 0, adj ≡ false. Step: only the on-plan/even/t<L branch changes adj, at the pair
         (a,b) = (probeA (t/2), probeB (t/2)) of the probe q = all-ones minus {a,b}; q is a cover iff
         ¬ z.G.Adj a b (every other edge has an endpoint outside {a,b}; vc_isCover_iff), and
         decide (F z q < -n) = ¬isCover (vc_F_cover_ge / vc_F_not_cover_le), so the recorded bit is exactly
         z.G.Adj a b; the newly required index p = t/2 is that pair (p ↦ (p/(k+1), p%(k+1)) is a bijection
         onto pairs with j ≤ k), and if b ≥ n nothing is written and no edge has that index. At t = L
         every edge u~v (WLOG u < v, v ≤ u+k by vc_bandwidth) has index ≤ (n-1)(k+1)+k < L/2, so it is
         recorded: coverAdj adj x ↔ isCover z x for all x. Then solvePoint adj (a cover of adj of minimum
         popcount, Alg1State.solveSpec) is a minimum vertex cover, i.e. optimal by vc_optimality (with
         onemax x = ↑(popcount x), Finset.sum_boole). So an on-plan state with t ≥ L (= L) has an optimal
         query, g z s = 0, contradicting 0 < g z s.
     WORST CASE (F1): uniform — the drop is ≥ ε1 = 1/(2L+2) at EVERY reachable non-optimal state, the
     binding case being (b) (an off-plan state regaining the plan gains only half a plan step).

3. pGood1.
   pGood1 n := 1/4.
   P[u ∈ Good1 n z s] = P[rand_bits_of_rand2_vec n (biasVec n P(s)) u = P(s)]
     = ∏ᵢ (if getBit P(s) i then (n/(n+1)) else 1 - 1/(n+1)) = (n/(n+1))^n = 1/(1+1/n)^n ≥ 1/e > 1/4,
   via prob_rand_bits_vec_of_unif3_toReal and (1+1/n)^n ≤ exp(1/n)^n = e < 3 (Real.add_one_le_exp,
   Real.exp_one_lt_d9). Independent of s — F1 is automatic.

4. NEGATIVE SETS.
   Can g increase from a reachable non-optimal s? NO. t is non-decreasing; if t' = t+1 (on-plan, t < L)
   then g z s' ≤ (2(L-t)-2+1+1)/(2L+2) < (2(L-t)+1)/(2L+2) = g z s for EVERY u; if t' = t and q was
   off-plan then adj' = adj, plan unchanged, indicator was already 1, so g z s' ≤ g z s for EVERY u; the
   remaining case (on-plan, t ≥ L) has g z s = 0 by INV. Hence
   Worsen1 n z s := ∅,  BigWorsen1 n z s := ∅.
   Stage-10g one-liner: "a draw that increases g would contradict the case analysis on (q = plan n t adj,
   t < L) — t never decreases, an unchanged t keeps plan and indicator, and INV makes the on-plan t = L
   state optimal (g = 0)".

5. JUMP SET AND pj1.
   optPoint n z := Alg1State.solvePoint n (fun u v => decide (z.val.G.Adj u v))   — a FIXED optimum of z:
     coverAdj (true table) x ↔ isCover z x (vc_isCover_iff), and solveSpec gives minimum popcount, hence
     optimal by vc_optimality.
   Jump1 n z s := { u | (algorithm1_step n (u, s, F z s.1)).1 = optPoint n z }.
   pj1 n := (1/(n+1))^n   (0 < pj1 < 1 for every n ≥ 1).
   Every u ∈ Jump1 gives q' = optPoint n z, which is fitness-maximal, so g z s' = 0 exactly (the `if`).
   P[u ∈ Jump1] = ∏ᵢ (if getBit optPoint i then bias_i else 1 - bias_i) with bias_i ∈ {1/(n+1), n/(n+1)},
   so every factor ≥ 1/(n+1) and the product ≥ (1/(n+1))^n — at EVERY state s (F2), since the bias
   entries never leave {1/(n+1), n/(n+1)}; via prob_rand_bits_vec_of_unif3_toReal + Finset.prod_le_prod.

6. SPEEDUP CERTIFICATE.
   ε1 n · pGood1 n = 1/(4·(2L+2)) = 1/(16·n·(k+1) + 8).
   δ := 1, n0 := 16·(k+1) + 5. Claim: ∀ n > n0, 2·2⁻ⁿ < 1/(16n(k+1)+8), i.e. 32·n·(k+1) + 16 < 2ⁿ.
   With m := 16(k+1): base n = m+6: 32(m+6)(k+1) + 16 = 2m² + 12m + 16 ≤ 6m² < 24·2^m < 2^(m+6), using
   m² < 4·2^m (∀ m, by induction from Nat.lt_two_pow) and m ≥ 16. Step n → n+1: adds 2m ≤ 2^n
   (m < 2^m ≤ 2^n), so 32(n+1)(k+1)+16 < 2^n + 2^n = 2^(n+1). This is a polynomial-vs-exponential
   crossover; it needs Nat.le_induction with the explicit base n0+1 = m+6 and the helper m² < 4·2^m.

7. LEAN PROVABILITY.
   10e: Good1 — idiom (iii): measurableSet_eq_fun_of_countable (measurable_fst.comp (step ∘ reassoc))
        ((measurable_of_countable (fun r => plan n r.1 r.2)).comp (measurable_snd.comp (step ∘ reassoc))),
        where step ∘ reassoc = algorithm1_step_meas composed with the measurable map q ↦ (q.2, q.1, F z q.1.1)
        (F z ∘ fst measurable by measurable_of_countable on the countable state). Worsen1, BigWorsen1 —
        idiom (i): MeasurableSet.const False / MeasurableSet.empty. Jump1 — idiom (ii)/(iii):
        measurableSet_eq_fun_of_countable (same fst ∘ step ∘ reassoc) measurable_const.
   10f: needs INV above (t ≤ L, table correctness), proved directly by induction on ReachableWith (the
        ReachableState bridge is insufficient because correctness needs the pinned fitness); plus the
        Stage-2 bias facts (n/(n+1), 1/(n+1) < 1) and the elementary lemmas: probe-point cover
        characterisation, threshold ↔ cover, solvePoint optimality for a complete table, onemax = ↑popcount.
   10h: destructure s, `show` the set as {ω | rand_bits_of_rand2_vec n (biasVec n P) (rand (t+1) ω) = P},
        prob_rand_bits_vec_of_unif3_toReal with hps i := ⟨ENNReal.toReal_nonneg, le_of_lt (bias_lt_one)⟩
        (both entries are literals, no clamp needed), then the product equals (n/(n+1))^n ≥ 1/4.
   10i: same lemma with x := optPoint n z; each factor ≥ 1/(n+1) (case on getBit optPoint i and on the
        plan bit), Finset.prod_le_prod, Finset.prod_const, Finset.card_fin — uniform in s (F2).

HONESTY. Everything checks: ε1 and pGood1 are uniform over states, Worsen is genuinely empty, the jump mass
is state-independent, and the certificate is a k-dependent crossover (n0 = 16(k+1)+5). The one heavy
obligation is INV in Stage 10f (table correctness ⇒ solvePoint optimal at t = L); it is true and elementary
but long.
```
