-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

-- ==================== Stage 0 ====================

-- @design_rationale_start
-- ```lean4
-- /- design_rationale — LEVEL-SET WALK, GRADIENT-NORMALISED STEP, PER-BIT REFERENCE SAMPLER ("LSW-V0")
-- 
-- WHY THIS IS NOT A REPEAT OF THE FAILED ATTEMPTS.
-- Attempt LSW-V (per-bit sampler) had the right leaf shapes but its step term was too LARGE. At a
-- round end it formed lswBias lam' 0, i.e. the RANK of the freshly updated lam'. Every lam' j there
-- carries the whole gradient-norm sum gsq, which itself carries the rank sums of lam, so after
-- zeta-expansion the term grows like n³ copies. measurable_tuple exhausted the 1.6M-heartbeat
-- budget before the leaf passes could run. This design uses the fact that LEVEL SET 0 IS ALWAYS ∅
-- (no rank is < 0). Every restart of a walk (init, round end, first step) therefore draws with the
-- CONSTANT bias q, and no rank of lam' is ever formed inside the step. Ranks of the stored lam
-- appear only in the mid-round branches, each O(n²) and never nested. The algorithm's law is
-- unchanged: lswBias lam' 0 = fun _ => ofReal q.
-- Before that: The failed attempt (LSW-N) got its query by
-- composing a reference with a mask, xorBitstring S (rand_bits_of_rand2 n q rand), where S is a
-- bitstring_ofFn of a real-valued rank threshold, and it compared bitstrings with `x' = tgt`. That
-- shape is outside the measurability toolkit: every Stage-1c proof either left the
-- xorBitstring/bitstring_ofFn leaves open or whnf-timed out. This design CHANGES THE QUERY SHAPE:
-- the reference point is never materialised as a Bitstring. Each bit is drawn directly by the
-- supported per-bit sampler rand_bits_of_rand2_vec n ps rand. Its bias is 1 − q when the reference
-- contains the bit and q when it does not (q = 1/(n+1)²). That is exactly the law of
-- "reference XOR Bernoulli(q) mask", but every leaf is now one of the documented idioms
-- (vec-joint sampler, getBit read, pi read). The acceptance test "the query equals the level set"
-- becomes a REAL-VALUED MISMATCH COUNT compared with 0, an atomic ℝ guard, instead of a bitstring
-- equality. Completeness (O1) becomes the one-liner rand_inverse_vec with seed x itself.
-- 
-- PRE-FORM (redesign of algorithm1)
--   1's step rule, in one sentence:
--      walk the n+1 level sets S_0 ⊂ … ⊂ S_n of a fractional point lam (each queried XOR a
--      Bernoulli(1/(n+1)) mask, re-querying until the mask is zero), record consecutive fitness
--      differences as a Lovász subgradient g, and at the end of the walk move lam by the FIXED
--      step lam ← clamp(lam − η·g), η = 1/(n·B²), B = rangeBound n.
--   WHERE 1 LOSES ε·p:
--      (a) the step size at the round-end state. The fixed η is tuned to the trivial bound
--          ‖g‖² ≤ n·B², so the guaranteed round drop of Φ = ‖lam − 1_{y*}‖² is only
--          2ηL − η²‖g‖² ≥ 1/(nB²), whatever g was actually measured. The worst reachable state is a
--          round end with L_f(lam) ≈ 1 and a long g. The n in 1/(nB²) is an artefact: for
--          submodular f whose level sets all have 1 ≤ f ≤ B, the greedy vector g is a vertex of
--          the base polytope of f − f(∅), so ‖g‖₁ ≤ 2(B−1), ‖g‖∞ ≤ B−1, and
--          ‖g‖² ≤ min(n,2)(B−1)².
--      (b) the acceptance probability at EVERY mid-round state: a measurement counts only when the
--          mask is empty, which has probability (1 − 1/(n+1))ⁿ ≥ 1/e, certified as pGood1 = 1/3.
--          The noise rate 1/(n+1) is much larger than O1/O5 need, since pj never enters the bound
--          4/(εp).
--   THE CHANGE:
--      (UPDATE RULE) gradient-normalised step η(g) = 1/‖g‖², ‖g‖² = ∑ i, gacc' i * gacc' i. At a
--         non-optimal round end L(lam) ≥ 1, so ‖lam' − y‖² ≤ ‖lam − y‖² − 2L/‖g‖² + 1/‖g‖²
--         ≤ ‖lam − y‖² − 1/‖g‖². That is ≥ 1/(nB²) with the trivial bound (never worse than 1) and
--         ≥ 1/(2B²) with the base-polytope bound. Lean's 1/0 = 0 makes the degenerate case a no-op.
--      (QUERY SHAPE) per-bit reference sampler with noise rate q = 1/(n+1)². The acceptance
--         probability is (1−q)ⁿ ≥ 1 − n/(n+1)² ≥ 3/4, so pGood2 = 3/4, and the jump mass is
--         pj2 = qⁿ > 0. The reference is carried implicitly: (lam, k) for a level set,
--         tgt for the found optimum.
--   WHAT IS KEPT / REDESIGNED:
--      KEPT: the 8-tuple layout (x', isInit, lam, k, gacc, prevF, tgt, found), the rank/level-set
--        chain, the found-lock, the retry-on-noisy-measurement rule, the potential idea.
--      REDESIGNED: the query shape (XOR composition → per-bit bias vector from the implicit
--        reference), the acceptance guard (bitstring equality → real mismatch count = 0), the
--        update rule (fixed η → 1/‖g‖²), and the role of tgt (only the found optimum; level sets are
--        never stored as bitstrings).
--      ALTERNATIVES SKETCHED AND REJECTED: (i) product rounding x ~ Bernoulli(lam): gives an
--        estimate of the multilinear extension, which is non-convex for submodular f, and no
--        pointwise subgradient, so 10f would fail. (ii) Caching f(∅), f(V) to shorten rounds by 2:
--        degenerate for n ≤ 2 and adds a first-round phase; left to a successor. (iii) Polyak step
--        η = L/‖g‖² with an Lacc component: the same worst case (L ≈ 1) for more proof tax.
--   EXPECTED EFFECT on ε·p: p 1/3 → 3/4 (a uniform factor of 9/4), and a round drop
--      ≥ max(1/(nB²), 1/(2B²)), so ε·p goes from about 1/(6n³B²) to about 3/(8n²B²), a factor
--      of about 9n/8 (≥ 9/4 even without the ℓ1 lemma).
-- 
-- DESIGN-LOCK FORM
-- 
--   STATE tuple + meaning of each component:
--      abbrev Alg2State (n : PNat) : Type :=
--        (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)
--      (x', isInitialised, lam, k, gacc, prevF, tgt, found)
--        x'    : the query just issued (nextQuery)
--        isInitialised : false only in the initial state
--        lam   : [LEARNED] fractional point in [0,1]ⁿ; its level sets are the reference points
--        k     : [LEARNED] index of the level set currently being measured (0..n)
--        gacc  : [LEARNED] fitness differences along the current chain (the round's subgradient)
--        prevF : fitness of the previous accepted level set (F = −f)
--        tgt   : [LEARNED] the found optimum (all_zeros until found)
--        found : [LEARNED] true once a query returned F ≥ 0
-- 
--   query expression:
--      noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1
-- 
--   init expression:
--      noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- level set 0 is ∅: every bit is drawn with the constant noise rate q
--        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, false,
--         (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false)
-- 
--   step expression:
--      noncomputable def algorithm2_step (n : PNat)
--          (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
--        let (rand, state, fx') := p
--        let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
--        -- noise rate q = 1/(n+1)²
--        let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
--        -- rank of coordinate i in lam (descending, ties broken by index)
--        let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
--          ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
--                        else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
--        -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
--        let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
--          if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
--        let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
--          if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
--        -- number of coordinates where x differs from level set k of lam
--        let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
--          ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
--                        else (if lswRank lam i < k then (1:ℝ) else 0))
--        let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
--        if isInitialised then
--          if found then
--            (rand_bits_of_rand2_vec n (refBias tgt) rand, true, lam, k, gacc, prevF, tgt, true)
--          else if fx' ≥ 0 then
--            (rand_bits_of_rand2_vec n (refBias x') rand, true, lam, k, gacc, prevF, x', true)
--          else if lswMis x' lam k = 0 then
--            let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
--            if k < (n:ℝ) then
--              (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx',
--               tgt, false)
--            else
--              -- gradient-normalised step: η = 1/‖g‖²  (1/0 = 0 ⇒ no move in the degenerate case)
--              let gsq : ℝ := ∑ i : Fin n, gacc' i * gacc' i
--              let lswEta : ℝ := 1 / gsq
--              let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
--              -- restart the walk at level set 0 = ∅ (constant bias q; no rank of lam' is formed)
--              (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
--               (fun _ => (0 : ℝ)), 0, tgt, false)
--          else
--            (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false)
--        else
--          (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
--           (fun _ => (0 : ℝ)), 0, tgt, false)
--      Sign check: F = −f, so gacc' i = prevF − fx' = f(S_k) − f(S_{k−1}) = g_{π(k)}, and
--      lam − η·gacc' is a DESCENT step on the Lovász extension L_f.
-- 
--   P1 non-injective query — witnessing pair:
--      s₁ := (all_zeros_bitstring n, false, (fun _ => (1/2:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false)
--      s₂ := (all_zeros_bitstring n, true,  (fun _ => (1/2:ℝ)), 0, (fun _ => (0:ℝ)), 0, all_zeros_bitstring n, false)
--      s₁ ≠ s₂ (the Bool flag, C4); algorithm2_query n s₁ = algorithm2_query n s₂ = all_zeros_bitstring n.
-- 
--   P2 not-random-search:
--      nextQuery = rand_bits_of_rand2_vec n ps rand, where every entry of ps is ENNReal.ofReal q or
--      ENNReal.ofReal (1 − q), with q = 1/(n+1)² ≤ 1/4. So no entry is 1/2. At the initial state
--      ps = fun _ => ENNReal.ofReal q, i.e. rand_bits_of_rand2 n (ofReal q)
--      (rand_bits_of_rand2_vec_const). Then rand_bits_of_rand2_neq (ofReal q ≠ 1/2) gives a seed
--      on which it differs from rand_bits_of_rand2 n (1/2) rand.
-- 
--   P3 completeness1 (O1):
--      In every branch nextQuery = rand_bits_of_rand2_vec n ps rand, where
--      ps ∈ {refBias tgt, refBias x', lswBias lam (k+1), lswBias lam k, fun _ => ENNReal.ofReal q}
--      depends on (state, fx') only. Every entry is ENNReal.ofReal q or ENNReal.ofReal (1 − q).
--      Both are < 1 by ENNReal.ofReal_lt_one.mpr, because 0 < q < 1 (as 1 < (n+1)(n+1)). So
--      hps : ∀ i, ps i < 1 holds by unfolding and splitting the if (no reachability needed, CASE A).
--      Seed S := x, rand := rand_of_bitstring n x, and the chain is
--        rand_bits_of_rand2_vec n ps (rand_of_bitstring n x) = x      -- rand_inverse_vec n ps hps x
-- 
--   P4 non-absorbing:
--      For every state and f: rand₁ := rand_of_bitstring n (all_zeros_bitstring n) and
--      rand₂ := rand_of_bitstring n (all_ones_bitstring n). By rand_inverse_vec the next queries are
--      all_zeros_bitstring n and all_ones_bitstring n, which differ (all_ones_ne_all_zeros).
-- 
--   P5 adaptive:
--      `fx' ≥ 0` (optimum seen: found := true, tgt := x', and the sampler re-centres on x'),
--      `lswMis x' lam k = 0` (accept a clean measurement), and fx' enters gacc' = prevF − fx', hence
--      gsq, η = 1/gsq, and lam'. lam' fixes every level set of the next round, so it fixes the bias
--      vectors lswBias lam' (k+1) of all later draws.
-- 
--   P6 search-not-decoding:
--      lam  — a trajectory statistic: the iterate of projected, gradient-normalised descent driven
--             by fitness differences between the run's own consecutive queries. The next query is a
--             SAMPLE: each bit is drawn around lam's current level set with flip rate q.
--      k    — the position in the current chain.
--      gacc — n differences between consecutive queries of the current chain (one subgradient,
--             overwritten every round, never a table of the 2ⁿ values of f).
--      tgt / found — best-so-far lock on an optimum that was actually queried.
--      No step solves for or enumerates the optimum of a stored reconstruction. Every query is a
--      candidate solution (a noisy level set of the iterate).
-- 
--   DRIFT STORY:
--      what the potential should MEASURE: the squared distance of lam from the nearest minimiser
--         indicator 1_{y*} (normalised by n), plus a round-progress term paying ε per accepted
--         measurement. It is 0 exactly when the current query is optimal (the found-lock with a
--         clean draw). L_f(lam) is a convex combination of the level-set values, so the distance
--         falls as the queried level sets get better.
--      which STATE COMPONENT it reads: lam (distance), k (progress), found/tgt and the query
--         (optimality).
--      update statement: at a round end lam ← clamp(lam − g/‖g‖²), with g the measured
--         difference vector. Mid-round, k ← k+1 and one coordinate of gacc is filled per accepted
--         draw (mismatch count 0). A noisy draw changes only x'.
--      drift story: at a non-optimal round end every level set has f ≥ 1, so L_f(lam) ≥ 1, and the
--         step cuts ‖lam − 1_{y*}‖² by ≥ 1/‖g‖² ≥ 1/(2B²) (≥ 1/(nB²) trivially). This is
--         deterministic, not a lucky draw. Each of the n+1 measurements of a round is accepted
--         with probability ≥ 3/4. So ε·p is of order 1/(n²B²) instead of 1's 1/(n³B²), versus 2⁻ⁿ
--         for random search.
--      what could make it FAIL (READ THIS, SUCCESSOR):
--         (1) The B² dependence. The worst reachable state is a round end with L_f(lam) = 1 and
--             ‖g‖² ≈ 2(B−1)², with drop 1/(2B²). This is pseudo-polynomial, polynomial only because
--             B = n^c. Integrality is used only as "L ≥ 1".
--         (2) The round overhead: progress is paid only at the round end, spread over n+1 accepted
--             measurements, two of which (∅, V) repeat every round. The counter term in the
--             potential costs a factor of about 2n.
--         (3) The n/2 gain needs the base-polytope lemma ‖g‖₁ ≤ 2(B−1). Without it only the
--             uniform 9/4 gain from pGood2 = 3/4 is certified.
--         (4) The zero-gradient corner ‖g‖² = 0 (η = 0, lam frozen) must be shown unreachable at a
--             non-optimal round end, via L(lam) ≤ ⟨g, lam − 1_{y*}⟩ and L ≥ 1 ⇒ g ≠ 0.
--         (5) The first step after init re-issues level set 0 (the init branch ignores f); this costs
--             one query only.
-- -/
-- ```
-- @design_rationale_end

-- ==================== Stage 1 ====================

abbrev Alg2State (n : PNat) : Type :=
  (Bitstring n × Bool × (Fin n → ℝ) × ℝ × (Fin n → ℝ) × ℝ × Bitstring n × Bool)

noncomputable def algorithm2_query (n : PNat) (state : Alg2State n) : Bitstring n := state.1

noncomputable def algorithm2_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg2State n :=
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- level set 0 is ∅: every bit is drawn with the constant noise rate q
  (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, false,
   (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, false)

noncomputable def algorithm2_step (n : PNat)
    (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ) : Alg2State n :=
  let (rand, state, fx') := p
  let (x', isInitialised, lam, k, gacc, prevF, tgt, found) := state
  -- noise rate q = 1/(n+1)²
  let lswQ : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  -- rank of coordinate i in lam (descending, ties broken by index)
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  -- per-bit bias for "level set k of lam, each bit flipped w.p. q"
  let lswBias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if lswRank lam i < k then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- per-bit bias for "stored bitstring x, each bit flipped w.p. q"
  let refBias : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - lswQ) else ENNReal.ofReal lswQ
  -- number of coordinates where x differs from level set k of lam
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  let lswClamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  if isInitialised then
    if found then
      (rand_bits_of_rand2_vec n (refBias tgt) rand, true, lam, k, gacc, prevF, tgt, true)
    else if fx' ≥ 0 then
      (rand_bits_of_rand2_vec n (refBias x') rand, true, lam, k, gacc, prevF, x', true)
    else if lswMis x' lam k = 0 then
      let gacc' : Fin n → ℝ := fun i => if lswRank lam i + 1 = k then prevF - fx' else gacc i
      if k < (n:ℝ) then
        (rand_bits_of_rand2_vec n (lswBias lam (k + 1)) rand, true, lam, k + 1, gacc', fx',
         tgt, false)
      else
        -- gradient-normalised step: η = 1/‖g‖²  (1/0 = 0 ⇒ no move in the degenerate case)
        let gsq : ℝ := ∑ i : Fin n, gacc' i * gacc' i
        let lswEta : ℝ := 1 / gsq
        let lam' : Fin n → ℝ := fun i => lswClamp (lam i - lswEta * gacc' i)
        -- restart the walk at level set 0 = ∅ (constant bias q; no rank of lam' is formed)
        (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam', 0,
         (fun _ => (0 : ℝ)), 0, tgt, false)
    else
      (rand_bits_of_rand2_vec n (lswBias lam k) rand, true, lam, k, gacc, prevF, tgt, false)
  else
    (rand_bits_of_rand2_vec n (fun _ => ENNReal.ofReal lswQ) rand, true, lam, 0,
     (fun _ => (0 : ℝ)), 0, tgt, false)

-- ==================== Stage 2 ====================

lemma algorithm2_step_meas (n : PNat) : Measurable (algorithm2_step n) := by
  unfold algorithm2_step
  dsimp only
  measurable_tuple
  -- 1. the state-dependent per-bit sampler; index-split its bias lambda
  try any_goals (with_reducible refine measurable_rand_bits_of_rand2_vec_joint n ?_ ?_ <;>
    measurable_tuple)
  -- 2. the normalised step size (1/gsq is displayed as gsq⁻¹)
  try any_goals (with_reducible refine Measurable.inv ?_; measurable_tuple)
  -- cheap leaf helpers, introduced only after every measurable_tuple call
  all_goals
    have hgb : ∀ {x : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (ℕ → Set.Icc (0:ℝ) 1) × Alg2State n × ℝ → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- 3. getBit reads of stored bitstrings (tgt, x')
  try any_goals (with_reducible refine hgb ?_ _)
  -- 4. lam / gacc reads at an index
  try any_goals (with_reducible refine hpi ?_ _)
  -- 5. identity leaves left by projection composition, and their instance metavariables
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  -- 6. plain projections
  all_goals measurable_proj

-- ==================== Stage 3 ====================

lemma algorithm2_completeness1 (n : PNat) (n_gt_two : 2 < n)
    (x : Bitstring n) (state : Alg2State n)
    (hreach : ReachableState (algorithm2_init n) (algorithm2_step n) state) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm2_query n (algorithm2_step n (rand, state, f)) = x := by
  -- CASE A: every bias entry is ofReal q or ofReal (1 - q) with 0 < q < 1 (q = 1/(n+1)²)
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  refine ⟨rand_of_bitstring n x, 0, ?_⟩
  unfold algorithm2_query algorithm2_step
  dsimp only
  -- f = 0 makes the `fx' ≥ 0` branch fire whenever not found: only the two flags matter
  cases isInit <;> cases found <;>
    (simp only [↓reduceIte, Bool.false_eq_true, ge_iff_le, le_refl, if_true, if_false]
     apply rand_inverse_vec
     intro i
     try dsimp only
     (try split_ifs) <;> exact ENNReal.ofReal_lt_one.mpr (by linarith))

-- ==================== Stage 4 ====================

lemma algorithm2_non_absorbing (n : PNat) (n_gt_two : 2 < n) :
    ∀ state : Alg2State n,
    ReachableState (algorithm2_init n) (algorithm2_step n) state →
    ∀ f : ℝ,
    ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1),
    algorithm2_query n (algorithm2_step n (rand1, state, f)) ≠
    algorithm2_query n (algorithm2_step n (rand2, state, f)) := by
  intro state _hreach f
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  obtain ⟨q0, isInit, lam, k, gacc, prevF, tgt, found⟩ := state
  -- inversion (as in Stage 2), for an arbitrary fitness f: seed y drives the next query to y.
  -- Push `.1` through the if-chain, invert every sampler call, collapse `if c then y else y`.
  have key : ∀ y : Bitstring n,
      algorithm2_query n (algorithm2_step n
        (rand_of_bitstring n y, (q0, isInit, lam, k, gacc, prevF, tgt, found), f)) = y := by
    intro y
    unfold algorithm2_query algorithm2_step
    dsimp only
    simp only [apply_ite Prod.fst, rand_inverse_vec, hA, hB, hC, implies_true, ite_self]
  refine ⟨rand_of_bitstring n (all_zeros_bitstring n),
    rand_of_bitstring n (all_ones_bitstring n), ?_⟩
  rw [key, key]
  exact (all_ones_ne_all_zeros n).symm

-- ==================== Stage 5 ====================

lemma algorithm2_not_random_search (n : PNat) (n_gt_two : 2 < n) :
  ∃ rand : (ℕ → Set.Icc (0:ℝ) 1), ∃ state : Alg2State n, ∃ f : ℝ,
  ReachableState (algorithm2_init n) (algorithm2_step n) state ∧
  algorithm2_query n (algorithm2_step n (rand, state, f))
  ≠ rand_bits_of_rand2 n (1/2) rand := by
  -- the first step from init restarts the walk at level set 0 = ∅: constant bias q = 1/(n+1)²
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hne : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ≠ 1 / 2 := by
    intro h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hq0.le, show ((1:ENNReal) / 2).toReal = 1 / 2 by rw [ENNReal.toReal_div]; norm_num] at h2
    linarith
  have hle : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ≤ 1 :=
    le_of_lt (ENNReal.ofReal_lt_one.mpr hq1)
  have hhalf : (1 / 2 : ENNReal) ≤ 1 := by
    first
      | (rw [one_div]; exact my_half_le_one)
      | norm_num
  obtain ⟨rand, hrand⟩ := rand_bits_of_rand2_neq n
    (ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) (1 / 2) hne hle hhalf
  refine ⟨rand, algorithm2_init n rand, 0, ReachableState.base rand, ?_⟩
  have hq : algorithm2_query n (algorithm2_step n (rand, algorithm2_init n rand, 0))
      = rand_bits_of_rand2 n (ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rand := by
    unfold algorithm2_query algorithm2_step algorithm2_init
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, if_false]
    exact rand_bits_of_rand2_vec_const n _ rand
  rw [hq]
  exact hrand

-- ==================== Stage 6 ====================

lemma algorithm2_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg2State n,
    ReachableState (algorithm2_init n) (algorithm2_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm2_query n (algorithm2_step n (rand', algorithm2_step n (rand, state, f1), f))
      ≠ algorithm2_query n (algorithm2_step n (rand', algorithm2_step n (rand, state, f2), f))
    := by
  have hq0 : (0:ℝ) < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
    rw [div_lt_one (by positivity)]
    nlinarith
  have hqlt : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2 := by
    have hn1 : (1:ℕ) ≤ (n:ℕ) := n.pos
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have hA : ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr hq1
  have hB : ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) < 1 :=
    ENNReal.ofReal_lt_one.mpr (by linarith)
  have hC : ∀ (c : Prop) [Decidable c],
      (if c then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
       else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) < 1 := by
    intro c _
    split_ifs
    · exact hB
    · exact hA
  have hneg : ¬ ((-1:ℝ) ≥ 0) := by norm_num
  -- witnesses
  let rand0 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_ones_bitstring n)
  let rand1 : ℕ → Set.Icc (0:ℝ) 1 := rand_of_bitstring n (all_zeros_bitstring n)
  let rhalf : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, by norm_num, by norm_num⟩
  -- the reachable state: one step after init (query = all_ones, not found)
  have hs1 : algorithm2_step n (rand0, algorithm2_init n rand0, 0)
      = (all_ones_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
         all_zeros_bitstring n, false) := by
    unfold algorithm2_step algorithm2_init
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, if_false]
    rw [rand_inverse_vec n _ (fun _ => hA)]
  refine ⟨algorithm2_step n (rand0, algorithm2_init n rand0, 0),
    ReachableState.next rand0 0 (ReachableState.base rand0),
    rand1, rhalf, 0, -1, 0, ?_⟩
  rw [hs1]
  -- second step from any initialised, not-found state with fitness 0: re-centre on its query
  have hsecond : ∀ s : Alg2State n, s.2.1 = true → s.2.2.2.2.2.2.2 = false →
      algorithm2_query n (algorithm2_step n (rhalf, s, 0))
        = rand_bits_of_rand2_vec n (fun i =>
            if getBit s.1 i = true then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    rintro ⟨x, b, lam, k, g, pf, t, fd⟩ hb hfd
    simp only at hb hfd
    subst hb
    subst hfd
    unfold algorithm2_query algorithm2_step
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, if_true, if_false, ge_iff_le, le_refl]
  -- path f1 = 0: optimum "found", tgt := all_ones, second query re-centres on all_ones
  have e1 : algorithm2_query n (algorithm2_step n (rhalf, algorithm2_step n (rand1,
      (all_ones_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
       all_zeros_bitstring n, false), 0), 0))
      = rand_bits_of_rand2_vec n (fun i =>
            if getBit (all_ones_bitstring n) i = true
            then ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))
            else ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)))) rhalf := by
    unfold algorithm2_query algorithm2_step
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, if_true, if_false, ge_iff_le, le_refl]
  -- path f2 = -1: not found; whatever branch fires, the next query is the inverted seed all_zeros
  set s2 := algorithm2_step n (rand1,
      (all_ones_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
       all_zeros_bitstring n, false), -1) with hs2def
  have hs2a : s2.1 = all_zeros_bitstring n := by
    rw [hs2def]
    unfold algorithm2_step
    dsimp only
    simp only [rand1, apply_ite Prod.fst, rand_inverse_vec, hA, hB, hC, implies_true, ite_self,
      Bool.false_eq_true, ↓reduceIte, if_true, if_false, hneg]
  have hs2b : s2.2.1 = true := by
    rw [hs2def]
    unfold algorithm2_step
    dsimp only
    simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self,
      Bool.false_eq_true, ↓reduceIte, if_true, if_false, hneg]
  have hs2c : s2.2.2.2.2.2.2.2 = false := by
    rw [hs2def]
    unfold algorithm2_step
    dsimp only
    simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self,
      Bool.false_eq_true, ↓reduceIte, if_true, if_false, hneg]
  rw [e1, hsecond s2 hs2b hs2c, hs2a]
  -- the constant-1/2 seed samples bias 1-q as 1 and bias q as 0 (bit 0 differs)
  intro h
  have hbit := congrArg (fun b => getBit b ⟨0, n.pos⟩) h
  have hr1 : ENNReal.toReal (ENNReal.ofReal (1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal (by linarith)
  have hr2 : ENNReal.toReal (ENNReal.ofReal (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))))
      = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := ENNReal.toReal_ofReal hq0.le
  have hle1 : (1/2 : ℝ) ≤ 1 - 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by linarith
  have hle2 : ¬ ((1/2 : ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) := by linarith
  simp only [rand_bits_of_rand2_vec, getBit_ofFn, getBit_all_ones, getBit_all_zeros, rhalf,
    if_true, if_false, Bool.false_eq_true, ↓reduceIte, hr1, hr2, hle1, hle2] at hbit

-- ==================== Stage 7 ====================

lemma algorithm2_query_non_injective (n : PNat) (n_gt_two : 2 < n) :
  ∃ s1 s2 : Alg2State n,
  algorithm2_query n s1 = algorithm2_query n s2 ∧ s1 ≠ s2 := by
  refine ⟨(all_zeros_bitstring n, false, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false),
          (all_zeros_bitstring n, true, (fun _ => (1/2 : ℝ)), 0, (fun _ => (0 : ℝ)), 0,
            all_zeros_bitstring n, false), rfl, ?_⟩
  exact ne_of_apply_ne (fun s : Alg2State n => s.2.1) (by simp)

-- ==================== Stage 8 ====================

def Alg2State_ms    (n : PNat) : MeasurableSpace (Alg2State n) := by infer_instance

def Alg2State_ts    (n : PNat) : TopologicalSpace (Alg2State n) := by infer_instance

def Alg2State_pms   (n : PNat) : PseudoMetrizableSpace (Alg2State n) := by infer_instance

def Alg2State_borel (n : PNat) : BorelSpace (Alg2State n) := by infer_instance

def Alg2State_sct   (n : PNat) : SecondCountableTopology (Alg2State n) := by infer_instance

-- ==================== Stage 9 ====================

lemma algorithm2_init_meas (n : PNat) : Measurable (algorithm2_init n) := by
  unfold algorithm2_init
  dsimp only
  measurable_tuple
  all_goals first
    | exact measurable_rand_bits_of_rand2_vec n _
    | exact measurable_const
    | measurable_proj

-- ==================== Stage 10 ====================

lemma algorithm2_query_meas (n : PNat) : Measurable (algorithm2_query n) := by
  unfold algorithm2_query
  exact measurable_fst

-- ==================== Stage 11 ====================

noncomputable abbrev algorithm2 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State        := Alg2State n
  instMState   := Alg2State_ms n
  instTState   := Alg2State_ts n
  instPMState  := Alg2State_pms n
  instBState   := Alg2State_borel n
  instSCTState := Alg2State_sct n
  query        := algorithm2_query n
  ms_query     := algorithm2_query_meas n
  init         := algorithm2_init n
  ms_init      := algorithm2_init_meas n
  step         := algorithm2_step n
  ms_step      := algorithm2_step_meas n

theorem algorithm2_type (n : PNat) :
    ((algorithm2 n : BlackBoxAlgorithm (Bitstring n)) = algorithm2 n) ∧
    ((algorithm2 n).State = Alg2State n) ∧
    ((algorithm2 n).query = algorithm2_query n) ∧
    ((algorithm2 n).step  = algorithm2_step n) := ⟨rfl, rfl, rfl, rfl⟩

-- ==================== Stage 12 ====================

-- @design_rationale_start
-- ```lean4
-- POTENTIAL PROPOSALS for algorithm2 (LSW-V0)
-- 
-- Notation (all fixed per instance z, none read from the state except where marked):
--   F := (problemClass n).F z ;  B := (rangeBound n : ℝ) ;  q := 1/((n+1)(n+1))
--   y* := a fixed minimiser of z (Classical.choose of the instance's `∃ x, f x = 0`), and
--   χ_i := if getBit y* i then 1 else 0   (indicator of y*, a constant of z)
--   State s = (x', isInit, lam, k, gacc, prevF, tgt, found).
--   lswRank / lswMis are EXACTLY the step's own helpers:
--     rank(lam,i) = ∑ j, (if lam i < lam j then 1 else if lam j = lam i then (if j < i then 1 else 0) else 0)
--     Mis(x',lam,k) = ∑ i, (if getBit x' i then (if rank(lam,i) < k then 0 else 1)
--                            else (if rank(lam,i) < k then 1 else 0))
-- 
-- ======================================================================================
-- CANDIDATE 1 — distance-to-minimiser + round progress + "stale query" + "not yet initialised"
-- ======================================================================================
--   g z s = if F (s.1) ≥ 0 then 0
--           else if found then ε
--           else ε + a · min (n) (∑ i, (lam i − χ_i)²)
--                  + ε · ( max 0 (min (n+1) (n+1−k))          -- R: accepted measurements still owed this round
--                         + (if Mis(x',lam,k) = 0 then 0 else 1)  -- M: current query is NOT the level set S_k
--                         + (if isInit then 0 else 1) )           -- I: the initial state
--   with a = 1/(3n) and ε = ε2 = 1/(3·n²·B²·(n+2)).
--   state components read: x' (query), isInit, lam [LEARNED], k [LEARNED], found [LEARNED].
--   R1 OPT-IFF (zero set): g z s ≤ 0 exactly when F(query) ≥ 0, i.e. exactly when the query is optimal.
--      (→) If F(s.1) < 0 then either branch gives g ≥ ε > 0 (every added term is ≥ 0), so g ≤ 0
--          forces F(s.1) ≥ 0. By submod_F_ub every F y ≤ 0 ≤ F(s.1), so the query is optimal.
--      (←) If the query is optimal then F(y*) ≤ F(s.1). F(y*) = −f(y*) = 0 (y* is a zero), so
--          F(s.1) ≥ 0 and g = 0. Holds for every s of the TYPE and every n (no 2 < n used: the
--          outer `if` is on the objective only).
--   R2 BOUNDS: every term is ≥ 0, so g ≥ 0. Upper: min(n, ·)·a ≤ 1/3, and R ≤ n+1, M ≤ 1, I ≤ 1, so
--      g ≤ ε(n+4) + 1/3. For n ≥ 1 and B ≥ 1 (one_le_rangeBound), ε(n+4) = (n+4)/(3n²B²(n+2)) ≤ 5/9,
--      so g ≤ 8/9 ≤ 1. The clamps (min n, max 0/min (n+1)) make this hold for ARBITRARY lam, k.
--   R3 MEASURABILITY: term-mode arithmetic of projections (s.1, s.2.1, lam i, k, found), Finset sums,
--      atomic guards (ℝ `≥`, ℝ `=`, ℝ `<`, Bool), min/max, and the constant χ. Leaf shapes:
--      `Measurable fun s => F s.1` ((problemClass n).measurable z composed with measurable_fst),
--      getBit reads of s.1, pi reads lam i, plain projections.
--   R4 DRIFT (pointwise, at every reachable s with g > 0, i.e. query non-optimal):
--      • found = true (tgt is an optimum, by the ReachableWith invariant): draws reproducing tgt
--        (mask 0, mass (1−q)ⁿ ≥ 3/4) make the next query optimal, so g → 0 (drop ε). Other draws
--        leave g = ε. It never increases.
--      • found = false, isInit = false (the init state): the next state has I = 0 (−ε). A draw
--        matching S_0 = ∅ gives M = 0, so the drop is ≥ ε. Otherwise M may rise by ε (net ≤ 0).
--        R and lam are unchanged.
--      • found = false, isInit = true, M = 1 (retry): lam, k, R unchanged. Draws equal to S_k (mass
--        (1−q)ⁿ) give M = 0 (drop ε). All others keep g (or hit the optimum).
--      • M = 0, k < n (accept): R drops by 1 (−ε). A draw matching S_{k+1} keeps M = 0 (drop ε).
--        A mismatch raises M (+ε), net 0.
--      • M = 0, k = n (round end): lam ← clamp(lam − g/‖g‖²). Every accepted level set had F < 0,
--        so f(S_j) ≥ 1 (submod_one_le_of_ne_zero). The Lovász value is a convex combination of the
--        f(S_j), so ⟨g, lam − χ⟩ ≥ L(lam) − f(y*) ≥ 1: the greedy vector lies in the base polytope
--        of f − f(∅), by submodularity. Coordinatewise the clamp is nonexpansive towards χ ∈ {0,1}ⁿ.
--        So ∑(lam'_i − χ_i)² ≤ ∑(lam_i − χ_i)² − 1/‖g‖² ≤ ∑(lam_i − χ_i)² − 1/(nB²), using
--        |g_i| ≤ B. Hence a·ΔD ≤ −1/(3n²B²), while R rises by n and M by at most 1:
--        net ≤ −1/(3n²B²) + ε(n+1) = −ε. This holds for EVERY draw.
--      So Worsen = BigWorsen = ∅, Good has mass ≥ (1−q)ⁿ ≥ 3/4 (pGood2 = 3/4), ε2 = 1/(3n²B²(n+2)),
--      and Jump = {draw = y*} has mass ≥ qⁿ = pj2 at every state. Order: ε·p ≈ 1/(4n³B²), versus 1's
--      ε1·pGood1 = 1/(6n B²(n+2)(n+1)); ratio ≥ 3(n+1)/(2n) ≥ 3/2 for all n.
--   R5 FINE-GRAINED: on every non-optimal state g ∈ [ε, 8/9]. A concrete witness is the search point
--      x = flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩ for problemWitness n (F = −1,
--      submod_witness_intermediate) in the state (x, true, fun _ => 1/2, 0, fun _ => 0, 0,
--      all_zeros_bitstring n, true). The found branch gives g = ε ∈ (0,1).
-- 
-- ======================================================================================
-- CRITIQUE OF 1, THEN CANDIDATE 2 — drop the M and I terms
-- ======================================================================================
--   Critique of 1: the M and I terms look like bookkeeping, and they cost one factor (n+4) in the
--   normalisation. Can the potential read only the [LEARNED] lam, k plus the opt test?
--   g z s = if F(s.1) ≥ 0 then 0 else if found then ε else ε + a·min(n, ∑(lam_i − χ_i)²) + ε·R.
--   R1, R2, R3, R5: as for 1 (bound ε(n+2) + 1/3).
--   R4 FAILS: the ACCEPT decision reads the CURRENT query x' (lswMis x' lam k = 0), not the draw.
--   At a reachable state whose x' is a noisy (mismatched) draw, every u gives the retry branch.
--   lam, k and hence g are unchanged for all non-optimal draws, so the Good set has mass only
--   ≈ qⁿ (optimal hits). p_mass fails with p = 3/4. The same happens at the init state, where the
--   step ignores f. REJECTED: the potential must see the staleness of the current query (M) and
--   the pre-initialisation step (I).
-- 
-- ======================================================================================
-- CRITIQUE OF 1–2, THEN CANDIDATE 3 — Lovász VALUE instead of distance
-- ======================================================================================
--   Critique: candidate 1's drift at the round end needs the full base-polytope argument
--   (⟨g, χ⟩ ≤ f(y*) − f(∅)). A structurally different potential could read the objective gap of
--   the fractional point itself:
--   g z s = if F(s.1) ≥ 0 then 0 else if found then ε
--           else ε + a'·(L_f(lam)/B) + ε·(R + M + I),   L_f(lam) = ∑_k (λ_(k) − λ_(k+1)) f(S_k).
--   R1, R2, R3, R5 hold (L ∈ [0,B], a' ≤ 1/3). R3 is heavier: L needs the sorted values λ_(k),
--   i.e. order statistics built from rank sums, and it READS THE OBJECTIVE at n+1 level sets
--   inside g.
--   R4 FAILS: a subgradient step is NOT a descent step for L. L(lam') can exceed L(lam) (the
--   classical non-monotonicity of the subgradient method), so there is no pointwise ε-drop at
--   the round end, and worsening can happen with mass 1 at that state. REJECTED: only the
--   distance to a minimiser decreases monotonically under the step with a known lower bound.
-- 
-- RANKED SHORTLIST (emit to ledger):
--   1. CANDIDATE 1: passes R1–R5. g never increases at reachable non-optimal states
--      (Worsen = BigWorsen = ∅). Good mass (1−q)ⁿ ≥ 3/4, ε2 = 1/(3n²B²(n+2)), pj2 = qⁿ, and
--      ε2·pGood2 ≥ (3/2)(ε1·pGood1) uniformly in n.
--   (Candidates 2 and 3 fail R4 and are not shortlisted.)
-- ```
-- @design_rationale_end

-- ==================== Stage 13 ====================

noncomputable def potential2_fun (n : PNat) (z : (problemClass n).Instances)
    (state : (algorithm2 n).State) : ℝ :=
  let ystar : Bitstring n :=
    @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x => (problemClass n).F z x = 0)
  let B : ℝ := (rangeBound n : ℝ)
  let eps : ℝ := 1 / (3 * ((n:ℝ) * (n:ℝ)) * (B * B) * ((n:ℝ) + 2))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let lswRank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
                  else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let lswMis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if lswRank lam i < k then (0:ℝ) else 1)
                  else (if lswRank lam i < k then (1:ℝ) else 0))
  let dist : ℝ := ∑ i : Fin n,
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0)) *
    (state.2.2.1 i - (if getBit ystar i then (1:ℝ) else 0))
  let R : ℝ := max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - state.2.2.2.1))
  let M : ℝ := if lswMis state.1 state.2.2.1 state.2.2.2.1 = 0 then 0 else 1
  let I : ℝ := if state.2.1 then 0 else 1
  if (problemClass n).F z state.1 ≥ 0 then 0
  else if state.2.2.2.2.2.2.2 then eps
  else eps + a * min (n:ℝ) (max 0 dist) + eps * (R + M + I)

lemma potential2_nonneg (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    potential2_fun n z s ≥ 0 := by
  intro z s
  unfold potential2_fun
  dsimp only
  split_ifs <;> positivity

lemma potential2_ub (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    potential2_fun n z s ≤ 1 := by
  intro z s
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hnB : (1:ℝ) ≤ ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hn1)
      (one_le_mul_of_one_le_of_one_le hB hB)
  have hDpos : (0:ℝ) < 3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) := by
    positivity
  have hED : 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) *
      (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) = 1 :=
    one_div_mul_cancel (ne_of_gt hDpos)
  have hE0 : (0:ℝ) ≤ 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) := by
    positivity
  have hDbig : 9 * ((n:ℝ) + 4) ≤
      5 * (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) := by
    have h := mul_le_mul_of_nonneg_right hnB (by linarith : (0:ℝ) ≤ (n:ℝ) + 2)
    nlinarith
  have hE4 : 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) *
      ((n:ℝ) + 4) ≤ 5 / 9 := by
    have h := mul_nonneg hE0 (sub_nonneg.mpr hDbig)
    nlinarith
  have ha0 : (0:ℝ) ≤ 1 / (3 * (n:ℝ)) := by positivity
  have han : 1 / (3 * (n:ℝ)) * (n:ℝ) ≤ 1 / 3 := by
    apply le_of_eq
    field_simp <;> ring
  -- abstract bound on the non-found branch
  have key : ∀ (E a d t m i : ℝ), 0 ≤ E → E * ((n:ℝ) + 4) ≤ 5 / 9 → 0 ≤ a →
      a * (n:ℝ) ≤ 1 / 3 → m ≤ 1 → i ≤ 1 →
      E + a * min (n:ℝ) (max 0 d) + E * (max 0 (min ((n:ℝ) + 1) t) + m + i) ≤ 1 := by
    intro E a d t m i hE hE4' ha ha' hm hi
    have h1 : a * min (n:ℝ) (max 0 d) ≤ a * (n:ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have h2 : max 0 (min ((n:ℝ) + 1) t) ≤ (n:ℝ) + 1 :=
      max_le (by linarith) (min_le_left _ _)
    have h3 : E * (max 0 (min ((n:ℝ) + 1) t) + m + i) ≤ E * ((n:ℝ) + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hE
    nlinarith
  have hE1 : 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) ≤ 1 := by
    nlinarith
  unfold potential2_fun
  dsimp only
  split_ifs
  all_goals first
    | exact hE1
    | exact key _ _ _ _ _ _ hE0 hE4 ha0 han (by norm_num) (by norm_num)
    | norm_num

-- ==================== Stage 14 ====================

lemma potential2_fun_opt (n : PNat) :
    ∀ z : (problemClass n).Instances, ∀ s : (algorithm2 n).State,
    (potential2_fun n z s ≤ 0 ↔
      ∀ y : Bitstring n,
        (problemClass n).F z y ≤ (problemClass n).F z ((algorithm2 n).query s)) := by
  intro z s
  show potential2_fun n z s ≤ 0 ↔
    ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1
  -- optimality of the query ⇔ its objective value is ≥ 0 (the objective is ≤ 0 everywhere)
  have hopt : (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z s.1) ↔
      (problemClass n).F z s.1 ≥ 0 := by
    constructor
    · intro h
      rw [submod_optimality] at h
      have hdef : (problemClass n).F z s.1 = -(z.val s.1) := rfl
      rw [hdef, h]
      norm_num
    · intro h y
      exact le_trans (submod_F_ub n z y) h
  rw [hopt]
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hEps : (0:ℝ) < 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hn hn)) (mul_pos hBpos hBpos)) (by linarith)
  unfold potential2_fun
  dsimp only
  constructor
  · intro hg
    by_contra hneg
    rw [if_neg hneg] at hg
    split_ifs at hg
    all_goals first
      | exact absurd hg (not_le.mpr hEps)
      | exact absurd hg (not_le.mpr (add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg hEps (by positivity)) (by positivity)))
  · intro h
    rw [if_pos h]

-- ==================== Stage 15 ====================

lemma potential2_fine_grained (n : PNat) (hn : 2 ≤ n) :
    ∃ z : (problemClass n).Instances, ∃ s : (algorithm2 n).State,
    0 < potential2_fun n z s ∧ potential2_fun n z s < 1 := by
  refine ⟨problemWitness n,
    (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩, true, (fun _ => (1/2 : ℝ)), 0,
      (fun _ => (0 : ℝ)), 0, all_zeros_bitstring n, true), ?_⟩
  have hF := submod_witness_intermediate n
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by
    have : (1:ℕ) ≤ (n:ℕ) := n.pos
    exact_mod_cast this
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  have hnB : (1:ℝ) ≤ ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hn1)
      (one_le_mul_of_one_le_of_one_le hB hB)
  have hDpos : (0:ℝ) < 3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hn0 hn0)) (mul_pos hBpos hBpos)) (by linarith)
  have hD1 : (1:ℝ) < 3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) := by
    have h := mul_le_mul_of_nonneg_right hnB (by linarith : (0:ℝ) ≤ (n:ℝ) + 2)
    nlinarith
  -- the query is flipBit 0…0 at bit 0 (F = -1, not optimal); `found` gives g = ε
  have hF' : -((problemWitness n).val (flipBit (all_zeros_bitstring n) ⟨0, n.pos⟩)) = -1 := hF
  unfold potential2_fun
  dsimp only
  first
    | rw [if_neg (by rw [hF']; norm_num), if_pos rfl]
    | rw [if_neg (by rw [hF]; norm_num), if_pos rfl]
  exact ⟨div_pos one_pos hDpos, (div_lt_one hDpos).mpr hD1⟩

-- ==================== Stage 16 ====================

lemma potential2_measurable (n : PNat) :
    ∀ z : (problemClass n).Instances, Measurable (potential2_fun n z) := by
  intro z
  unfold potential2_fun
  dsimp only
  measurable_tuple
  -- cheap leaf helpers, introduced only after measurable_tuple
  all_goals
    have hzv : Measurable (fun x : Bitstring n => z.val x) := by
      have h := ((problemClass n).measurable z).neg
      have e : (fun x : Bitstring n => z.val x) = fun x => -((problemClass n).F z x) := by
        funext x
        show z.val x = -(-(z.val x))
        ring
      rw [e]
      exact h
    have hF1 : Measurable (fun s : (algorithm2 n).State => (problemClass n).F z s.1) :=
      ((problemClass n).measurable z).comp measurable_fst
    have hF2 : Measurable (fun s : (algorithm2 n).State => z.val s.1) :=
      hzv.comp measurable_fst
    have hgb : ∀ {x : (algorithm2 n).State → Bitstring n},
        Measurable x → ∀ i, Measurable (fun a => getBit (x a) i) :=
      fun hx i => (measurable_getBit i).comp hx
    have hpi : ∀ {f : (algorithm2 n).State → Fin n → ℝ},
        Measurable f → ∀ i, Measurable (fun a => f a i) :=
      fun hf i => (measurable_pi_apply i).comp hf
    skip
  -- objective reads of the query
  try any_goals (with_reducible exact hF1)
  try any_goals (with_reducible exact hF2)
  -- getBit reads of the query, lam reads at an index
  try any_goals (with_reducible refine hgb ?_ _)
  try any_goals (with_reducible refine hpi ?_ _)
  -- identity / instance / constant leftovers
  try any_goals (with_reducible exact measurable_id')
  try any_goals infer_instance
  try any_goals (with_reducible exact measurable_const)
  -- plain projections
  all_goals measurable_proj

-- ==================== Stage 17 ====================

noncomputable def potential2 (n : PNat) : Potential (problemClass n) (algorithm2 n) where
  g          := potential2_fun n
  measurable := potential2_measurable n
  nonneg     := potential2_nonneg n
  ub         := potential2_ub n
  opt        := potential2_fun_opt n

theorem potential2_type (n : PNat) (n_gt_two : 2 < n) :
    (potential2 n : Potential (problemClass n) (algorithm2 n)) = potential2 n := rfl

-- ==================== Stage 18 ====================

-- @design_rationale_start
-- ```lean4
-- DRIFT DESIGN for algorithm2 (LSW-V0) with potential2_fun
-- 
-- Notation. q := 1/((n+1)(n+1)), B := (rangeBound n : ℝ), F := (problemClass n).F z,
-- y* := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩ (fun x => F x = 0) (the SAME point
-- the potential uses), fq s := F (algorithm2_query n s) (the true fitness fed by ReachableWith),
-- u½ := (fun _ => ⟨1/2, _, _⟩ : ℕ → Set.Icc (0:ℝ) 1) (the constant-1/2 seed).
-- 
-- 1. RECALL
--    g z s = if F(s.1) ≥ 0 then 0
--            else if found then ε2
--            else ε2 + a·min n (max 0 D) + ε2·(R + M + I),
--      D = ∑ i (lam i − χ i)² (χ = indicator of y*), R = max 0 (min (n+1) (n+1−k)),
--      M = [lswMis x' lam k ≠ 0], I = [¬ isInit], a = 1/(3n), ε2 = 1/(3·n²·B²·(n+2)).
--    [LEARNED] components read: lam, k, found (with the query x' and isInit).
--    Sampler: the per-bit rand_bits_of_rand2_vec n P u. In EVERY branch every entry of P is
--    ENNReal.ofReal q or ENNReal.ofReal (1−q), and P depends on (s, fq s) only, never on u.
-- 
-- 2. GOOD SET AND ε2
--    KEY STRUCTURAL FACT (used by 10f/10h): in every branch of algorithm2_step, u enters ONLY the
--    first component (the next query), and u½ samples every bit to its "reference" value
--    (bias 1−q ≥ 1/2 gives true, bias q < 1/2 gives false). So
--      ref s := algorithm2_query n (algorithm2_step n (u½, s, fq s))
--    is the noise-free next query. Any u with the same next query yields EXACTLY the successor
--    algorithm2_step n (u½, s, fq s) (all other components are equal).
--      Good2 n z s = { u | algorithm2_query n (algorithm2_step n (u, s, fq s))
--                           = algorithm2_query n (algorithm2_step n (u½, s, fq s)) }
--      ε2 n = 1 / (3 * (n*n) * (B*B) * (n+2))
--    WHY g(step(u,s,fq s)) ≤ g s − ε2 for u ∈ Good2, at every reachable s with g s > 0 (query
--    non-optimal, so fq s < 0 and the `fx' ≥ 0` branch is not taken). The successor is the u½
--    successor s⁺. Case split on the branch, with g s⁺ = 0 whenever the reference happens to be
--    optimal (then 0 ≤ g s − ε2 because g s ≥ ε2):
--    (a) found = true: ref = tgt, which is optimal by the ReachableWith invariant "found ⇒ F tgt ≥ 0".
--        g s⁺ = 0 = g s − ε2.
--    (b) isInit = false (the init state): s⁺ has I = 0, ref = level set 0 of lam (= ∅), so M⁺ = 0.
--        lam and k (= 0) are unchanged, so g s⁺ ≤ g s − ε2(1 + M) ≤ g s − ε2.
--    (c) isInit, M = 1 (retry): ref = S_k, so M⁺ = 0 with lam, k, I unchanged: −ε2.
--    (d) isInit, M = 0, k < n (accept): k⁺ = k+1 so R⁺ = R − 1, and ref = S_{k+1} so M⁺ = 0: −ε2.
--    (e) isInit, M = 0, k = n (round end, THE WORST CASE): lam⁺ = clamp(lam − g/‖g‖²), k⁺ = 0,
--        R: 1 → n+1, and M⁺ = 0 for the u½ successor (M⁺ ≤ 1 for any u). Invariants on the
--        reachable round-end state: lam ∈ [0,1]ⁿ; every level set S_0..S_n was accepted with
--        F < 0, so f(S_j) ≥ 1 (submod_one_le_of_ne_zero); gacc' is the greedy vector
--        g_{π(j)} = f(S_j) − f(S_{j−1}). Lovász: f(∅) + ⟨g, lam⟩ is a convex combination of the
--        f(S_j), so it is ≥ 1. Submodularity gives f(∅) + ⟨g, χ⟩ ≤ f(y*) = 0 (the greedy vector
--        is in the base polytope). Hence ⟨g, lam − χ⟩ ≥ 1, and g ≠ 0. The clamp is coordinatewise
--        nonexpansive towards χ_i ∈ {0,1}, so D⁺ ≤ D − 2⟨g,lam−χ⟩/‖g‖² + 1/‖g‖² ≤ D − 1/‖g‖²
--        ≤ D − 1/(nB²), using |g_i| ≤ B. Net:
--          a·(−1/(nB²)) + ε2·n (R) + ε2·M⁺ ≤ −1/(3n²B²) + ε2(n+1) = −ε2,
--        using ε2(n+2) = 1/(3n²B²). This holds for EVERY u, not only Good ones.
--    Worst case over states: (e), with drop exactly ε2 (tight when ‖g‖² = nB²).
-- 
-- 3. pGood2
--    pGood2 n = 3/4.
--    P[u ∈ Good2 s] = P[vec P u = ref s] = ∏_i (prob that bit i takes its reference value)
--    = (1−q)ⁿ, by prob_rand_bits_vec_of_unif3_toReal at x = ref s: each factor is 1−q, whether
--    the reference bit is true (bias 1−q) or false (1 − bias q). Bernoulli (one_add_mul_le_pow
--    with −q ≥ −2): (1−q)ⁿ ≥ 1 − nq = 1 − n/(n+1)² ≥ 3/4, since 4n ≤ (n+1)². This is uniform
--    over ALL states.
-- 
-- 4. NEGATIVE SETS
--    Can g increase at a reachable non-optimal s? NO. Branch by branch (fq s < 0):
--    found: g⁺ ∈ {0, ε2} ≤ ε2 = g. Init: ε2(M⁺ − M − 1) ≤ 0. Retry: M⁺ ≤ 1 = M. Accept (k < n):
--    ε2(M⁺ − 1) ≤ 0. Round end: ≤ −ε2 for every u (2e). A successor with an optimal query has
--    g⁺ = 0 ≤ g.
--      Worsen2 n z s = ∅,  BigWorsen2 n z s = ∅.
--    One-line fact for 10g: "a draw that increases g would contradict the branchwise bound
--    g(step(u,s,fq s)) ≤ g s, which holds for ALL u because u only changes M⁺ ∈ {0,1} (or makes
--    the query optimal, g⁺ = 0)."
-- 
-- 5. JUMP SET AND pj2
--      Jump2 n z s = { u | algorithm2_query n (algorithm2_step n (u, s, fq s)) = y* }
--      pj2 n = (1 / (((n:ℝ)+1) * ((n:ℝ)+1))) ^ (n:ℕ)          (0 < pj2 < 1)
--    g⁺ = 0 because the successor's query is y*, F y* = 0, and g is 0 on the `F(s.1) ≥ 0` branch.
--    Mass at EVERY reachable s (F2, no optimality guard): the next query is vec P u with entries in
--    {q, 1−q}, so P[vec P u = y*] = ∏_i (q or 1−q) ≥ qⁿ, since q ≤ 1−q (q ≤ 1/4). Uniform over all
--    states, with no invariant needed.
-- 
-- 6. SPEEDUP CERTIFICATE
--    ε2·pGood2 = (3/4)/(3n²B²(n+2)) = 1/(4·n²·B²·(n+2)).
--    ε1·pGood1 = (1/3)/(n·B²·(2n+4)·(n+1)) = 1/(6·n·B²·(n+2)·(n+1)).
--    Ratio (ε2·pGood2)/(ε1·pGood1) = 6n(n+1)/(4n²) = 3(n+1)/(2n) > 3/2 for every n ≥ 1.
--    Take δ = 1/2 and n0 = 0 (any n): (3/2)·ε1·pGood1 < ε2·pGood2 ⇔ 3/2 < 3(n+1)/(2n) ⇔ n < n+1.
--    Symbolic argument: clear the (positive) denominators; both sides share B² and (n+2), leaving
--    (3/2)·4n² < 6n(n+1), i.e. 6n² < 6n² + 6n. No polynomial-vs-exponential crossover is involved.
-- 
-- 7. LEAN PROVABILITY CHECK
--    10e: Good2: idiom (iii), measurableSet_eq_fun_of_countable of two measurable maps
--         q ↦ algorithm2_query n (algorithm2_step n (q.2, q.1, F (algorithm2_query n q.1))) and
--         q ↦ algorithm2_query n (algorithm2_step n (u½, q.1, F (algorithm2_query n q.1)))
--         (from algorithm2_step_meas, algorithm2_query_meas, (problemClass n).measurable z).
--         Worsen2, BigWorsen2: idiom (i). Jump2: preimage of {y*} under the first map, i.e. idiom
--         (ii) with a measurable map in place of the sampler.
--    10f: needs ReachableWith invariants: lam ∈ [0,1]ⁿ; k ∈ {0,…,n}; found ⇒ F tgt ≥ 0;
--         ¬isInit ⇒ s is an init state; and the chain invariant (accepted S_0..S_{k−1} have
--         f ≥ 1, prevF = F(S_{k−1}), gacc holds g on ranks < k−1). These are proved by induction on
--         ReachableWith (the true fitness is needed, so ReachableState alone is not enough), plus
--         the Lovász/base-polytope lemma for submodular f and the clamp-nonexpansiveness lemma.
--    10h: prob_rand_bits_vec_of_unif3_toReal at x = ref s. The hps side condition
--         (ps i).toReal ∈ [0,1] comes from the entries being ofReal q / ofReal (1−q) with
--         0 < q < 1 (no reachability needed). Then Bernoulli for (1−q)ⁿ ≥ 3/4.
--    10i: prob_rand_bits_vec_of_unif3_toReal at x = y*, with each factor ≥ q, so the product is
--         ≥ qⁿ (Finset.prod_le_prod). Uniform in s, so F2 holds trivially.
-- ```
-- @design_rationale_end

-- ==================== Stage 19 ====================

noncomputable def ε2  (n : PNat) : ℝ :=
  1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))

noncomputable def pGood2  (n : PNat) : ℝ := 3 / 4

noncomputable def pj2 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)

-- ==================== Stage 20 ====================

lemma eps2_pos   (n : PNat) (n_gt_two : 2 < n) : 0 < ε2 n  := by
  unfold ε2
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  apply div_pos one_pos
  exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hn hn)) (mul_pos hB hB)) (by linarith)

lemma pGood2_pos     (n : PNat) (n_gt_two : 2 < n) : 0 < pGood2 n  := by
  unfold pGood2
  norm_num

lemma pj2_pos    (n : PNat) (n_gt_two : 2 < n) : 0 < pj2 n := by
  unfold pj2
  positivity

lemma pj2_lt_one (n : PNat) (n_gt_two : 2 < n) : pj2 n < 1 := by
  unfold pj2
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hq0 : (0:ℝ) ≤ 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := by positivity
  have hq1 : 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < (1:ℝ) := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hn0 : (n:ℕ) ≠ 0 := PNat.ne_zero n
  first
    | exact pow_lt_one₀ hq0 hq1 hn0
    | exact pow_lt_one hq0 hq1 hn0

lemma drift2_beats_drift1 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n0 : PNat, ∀ n : PNat, n0 < n →
      (1 + δ) * (ε1 n * pGood1 n) < ε2 n * pGood2 n := by
  refine ⟨1/2, by norm_num, 1, ?_⟩
  intro n _
  unfold ε1 pGood1 ε2 pGood2
  have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
  have hB : (0:ℝ) < (rangeBound n : ℝ) := by exact_mod_cast rangeBound_pos n
  have hn' : (n:ℝ) ≠ 0 := ne_of_gt hn
  have hB' : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hB
  have hn2 : (n:ℝ) + 2 ≠ 0 := by linarith
  have hn1 : (n:ℝ) + 1 ≠ 0 := by linarith
  have hn4 : 2 * (n:ℝ) + 4 ≠ 0 := by linarith
  have eL : (1 + 1/2) * (1 / ((n:ℝ) * (rangeBound n : ℝ) ^ 2 * (2 * (n:ℝ) + 4) * ((n:ℝ) + 1)) * (1 / 3))
      = 1 / (4 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) * ((n:ℝ) + 1)) := by
    field_simp
    ring
  have eR : 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) * (3 / 4)
      = 1 / (4 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) * (n:ℝ)) := by
    field_simp
    ring
  rw [eL, eR]
  have hp : (0:ℝ) < 4 * (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hn) (mul_pos hB hB)) (by linarith)
  apply one_div_lt_one_div_of_lt
  · exact mul_pos hp hn
  · nlinarith

-- ==================== Stage 21 ====================

noncomputable def Good2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm2_query n (algorithm2_step n (u, s, (problemClass n).F z (algorithm2_query n s)))
        = algorithm2_query n (algorithm2_step n
            ((fun _ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), s,
              (problemClass n).F z (algorithm2_query n s))) }

noncomputable def Worsen2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def BigWorsen2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) := ∅

noncomputable def Jump2 (n : PNat) (z : (problemClass n).Instances)
    (s : (algorithm2 n).State) : Set (ℕ → Set.Icc (0:ℝ) 1) :=
  { u | algorithm2_query n (algorithm2_step n (u, s, (problemClass n).F z (algorithm2_query n s)))
        = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
            (fun x => (problemClass n).F z x = 0) }

-- ==================== Stage 22 ====================

lemma ms_Good2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Good2 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm2_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm2_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm2_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm2_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm2_query n q.1))) measurable_fst hFq)
  have hin2 : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
        (problemClass n).F z (algorithm2_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        ((fun _ : ℕ => (⟨1/2, ⟨by norm_num, by norm_num⟩⟩ : Set.Icc (0:ℝ) 1)), q.1,
          (problemClass n).F z (algorithm2_query n q.1)))
      measurable_const
      (Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm2_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm2_query_meas n).comp ((algorithm2_step_meas n).comp hin1)
  have h2 := (algorithm2_query_meas n).comp ((algorithm2_step_meas n).comp hin2)
  simp only [Good2, Set.mem_setOf_eq]
  exact measurableSet_eq_fun_of_countable h1 h2

lemma ms_Worsen2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Worsen2 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [Worsen2]

lemma ms_BigWorsen2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ BigWorsen2 n z q.1} := by
  first
    | exact MeasurableSet.const False
    | simp [BigWorsen2]

lemma ms_Jump2 (n : PNat) (z : (problemClass n).Instances) :
    MeasurableSet {q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) | q.2 ∈ Jump2 n z q.1} := by
  have hFq : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (problemClass n).F z (algorithm2_query n q.1)) :=
    ((problemClass n).measurable z).comp ((algorithm2_query_meas n).comp measurable_fst)
  have hin1 : Measurable (fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
      (q.2, q.1, (problemClass n).F z (algorithm2_query n q.1))) :=
    Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
        (q.2, q.1, (problemClass n).F z (algorithm2_query n q.1)))
      measurable_snd
      (Measurable.prod (f := fun q : (algorithm2 n).State × (ℕ → Set.Icc (0:ℝ) 1) =>
          (q.1, (problemClass n).F z (algorithm2_query n q.1))) measurable_fst hFq)
  have h1 := (algorithm2_query_meas n).comp ((algorithm2_step_meas n).comp hin1)
  simp only [Jump2, Set.mem_setOf_eq]
  exact h1 (measurableSet_singleton _)

-- ==================== Stage 23 ====================

lemma Good2_improves (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u ∈ Good2 n z s,
        (potential2 n).g z
            ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))
          ≤ (potential2 n).g z s - ε2 n := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm2_step / potential2_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - (1 / ∑ j : Fin n, gac lam k g pf fx j * gac lam k g pf fx j)
      * gac lam k g pf fx i)
  let ε : ℝ := 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm2_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (samp (refB t) u, true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (samp (refB q) u, true, lam, k, g, pf, q, true)
        else if mis q lam k = 0 then
          (if k < (n:ℝ) then
            (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false)
          else
            (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, t, false))
        else (samp (bias lam k) u, true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential2_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * (max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - k)) + (if mis q lam k = 0 then 0 else 1)
                 + (if b then 0 else 1)) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε2 : ε2 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hn hn)) (mul_pos hBpos hBpos)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / (3 * (n:ℝ)); positivity
  have hεa : a * (1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 2) := by
    show 1 / (3 * (n:ℝ)) * (1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) * ((n:ℝ) + 2)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 2 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts (as in generation 1)
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg2State n) (f : ℝ),
      (algorithm2_step n (u, S, f)).2 = (algorithm2_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd⟩ f
    cases b
    · rw [hs_init, hs_init]
    · cases fd
      · rw [hs_walk, hs_walk]
        split_ifs <;> rfl
      · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show ((if x > 1 then 1 else if x < 0 then 0 else x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    show 0 ≤ (if x > 1 then (1:ℝ) else if x < 0 then 0 else x) ∧
      (if x > 1 then (1:ℝ) else if x < 0 then 0 else x) ≤ 1
    split_ifs <;> constructor <;> linarith
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by ≥ 1/(n B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx)
        ≤ Φ lam - 1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hgG : ∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i = G i := fun i => by rw [hgac i, hGdef i]
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gac lam ((n:ℕ):ℝ) gg pf fx j * gac lam ((n:ℕ):ℝ) gg pf fx j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gac lam ((n:ℕ):ℝ) gg pf fx j * gac lam ((n:ℕ):ℝ) gg pf fx j)
        * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm2 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm2 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm2 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm2_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        show (0:ℝ) = ((0:ℕ):ℝ)
        norm_num
      · cases fd
        · obtain ⟨m, hm, hk, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk hlow hpf hg
          subst hk'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  show (0:ℝ) = ((0:ℕ):ℝ)
                  norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT
  ------------------------------------------------------------------
  intro s hreach hpos u hu
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential2_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  show potential2_fun n z (algorithm2_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential2_fun n z (q, b, lam, k, g, pf, t, fd) - ε2 n
  -- a Good draw produces exactly the reference successor (the constant-1/2 seed's)
  have hu' : (algorithm2_step n (u, (q, b, lam, k, g, pf, t, fd), F q)).1
      = (algorithm2_step n (uh, (q, b, lam, k, g, pf, t, fd), F q)).1 := hu
  have hsucc : algorithm2_step n (u, (q, b, lam, k, g, pf, t, fd), F q)
      = algorithm2_step n (uh, (q, b, lam, k, g, pf, t, fd), F q) :=
    Prod.ext hu' (hsplit u uh _ _)
  rw [hsucc, hε2]
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hRn : ∀ k' : ℝ, 0 ≤ ε * max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - k')) :=
    fun k' => mul_nonneg hεpos.le (le_max_left _ _)
  cases b
  · -- the init state
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
    rw [hs_init, hconst lam, hpot, hpot, if_neg hFq, hmis0]
    simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
    have hM : ∀ c : ℝ, (c = 0 ∨ c = 1) → 0 ≤ c := by rintro c (rfl | rfl) <;> norm_num
    split_ifs <;> nlinarith [hX lam, hRn 0, hεpos]
  · cases fd
    · -- walk states
      obtain ⟨m, hm, hk, hlow, hpf, hg⟩ := hI2 rfl rfl
      have hk' : k = (m:ℝ) := hk
      have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
      have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
      have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
          g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
      clear hk hlow hpf hg
      subst hk'
      have hFq1 : F q ≤ -1 := hFnonopt q hFq
      have hmR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hm
      have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
      rw [hs_walk, if_neg hFq]
      by_cases hmis : mis q lam (m:ℝ) = 0
      · rw [if_pos hmis]
        have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
        by_cases hkn : (m:ℝ) < (n:ℝ)
        · -- clean observation, walk continues
          rw [if_pos hkn, hbiasref lam ((m:ℝ) + 1), hpot, hpot, if_neg hFq, hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hm1 : (m:ℝ) + 1 ≤ n := by
            have h1 : m < (n:ℕ) := by exact_mod_cast hkn
            have h2 : m + 1 ≤ (n:ℕ) := h1
            exact_mod_cast h2
          have hR1 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - (m:ℝ))) = (n:ℝ) + 1 - (m:ℝ) := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have hR2 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - ((m:ℝ) + 1))) = (n:ℝ) + 1 - ((m:ℝ) + 1) := by
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [hR1, hR2]
          split_ifs <;> nlinarith [hX lam, hεpos, mul_nonneg hεpos.le (sub_nonneg.mpr hkn.le)]
        · -- walk complete: the Lovász step
          have hmn : m = (n:ℕ) := by
            have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
            omega
          subst hmn
          rw [if_neg hkn, hconst (lamU lam ((n:ℕ):ℝ) g pf (F q)), hpot, hpot, if_neg hFq, hmis0, hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          have hΦn : Φ lam ≤ n := by
            show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
            calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                  apply Finset.sum_le_sum
                  intro i _
                  have h01 := hI0' i
                  rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
              _ = n := by simp
          have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
              = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
            intro i
            show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
            rw [hrank_nat lam i]
            by_cases hr : rk lam i + 1 = (n:ℕ)
            · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
              rw [hpf' (by omega)]
              have e1 : (n:ℕ) - 1 = rk lam i := by omega
              rw [e1, hqt, hr]
            · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
              exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
          have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
            intro j hj
            rcases Nat.lt_or_ge j (n:ℕ) with h | h
            · exact hlow' j h
            · have hjn : j = (n:ℕ) := by omega
              rw [hjn, ← hqt]
              exact hFq1
          have hL := hlov lam g pf (F q) hI0' hlowall hgacc
          have hRn1 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - ((n:ℕ):ℝ))) = 1 := by
            rw [show (n:ℝ) + 1 - ((n:ℕ):ℝ) = 1 by push_cast; ring]
            rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
          have hR0 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - 0)) = (n:ℝ) + 1 := by
            rw [sub_zero, min_self, max_eq_right (by linarith)]
          rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
          have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))))
              ≤ Φ (lamU lam ((n:ℕ):ℝ) g pf (F q)) := by
            rw [max_eq_right (hΦpos _)]
            exact min_le_right _ _
          have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
          have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
          split_ifs <;> nlinarith [hΦpos lam, hεpos, hapos, hεa, hA1, hA2, hX (lamU lam ((n:ℕ):ℝ) g pf (F q))]
      · -- noisy retry
        rw [if_neg hmis, hbiasref lam (m:ℝ), hpot, hpot, if_neg hFq, hmis0, if_neg hmis]
        simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
        split_ifs <;> nlinarith [hX lam, hRn (m:ℝ), hεpos]
    · -- found phase
      have hFt : F t = 0 := hI3' rfl
      have hFt' : F t ≥ 0 := le_of_eq hFt.symm
      rw [hs_found, hrefB t, hpot, hpot, if_pos hFt', if_neg hFq]
      simp only [eq_self_iff_true, if_true]
      linarith

-- ==================== Stage 24 ====================

lemma Worsen2_worsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u, (potential2 n).g z s
             < (potential2 n).g z
                 ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) →
        u ∈ Worsen2 n z s := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  have hnN : 1 ≤ (n:ℕ) := n.pos
  have hB : (1:ℝ) ≤ (rangeBound n : ℝ) := one_le_rangeBound n
  have hBpos : (0:ℝ) < (rangeBound n : ℝ) := by linarith
  ------------------------------------------------------------------
  -- local vocabulary (definitionally the inline lets of algorithm2_step / potential2_fun)
  ------------------------------------------------------------------
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - (1 / ∑ j : Fin n, gac lam k g pf fx j * gac lam k g pf fx j)
      * gac lam k g pf fx i)
  let ε : ℝ := 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm2_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (samp (refB t) u, true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (samp (refB q) u, true, lam, k, g, pf, q, true)
        else if mis q lam k = 0 then
          (if k < (n:ℝ) then
            (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false)
          else
            (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, t, false))
        else (samp (bias lam k) u, true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hpot : ∀ (q : Bitstring n) (b : Bool) (lam : Fin n → ℝ) (k : ℝ) (g : Fin n → ℝ) (pf : ℝ)
      (t : Bitstring n) (fd : Bool),
      potential2_fun n z (q, b, lam, k, g, pf, t, fd)
      = if F q ≥ 0 then 0
        else if fd then ε
        else ε + a * min (n:ℝ) (max 0 (Φ lam))
          + ε * (max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - k)) + (if mis q lam k = 0 then 0 else 1)
                 + (if b then 0 else 1)) := by
    intros; rfl
  ------------------------------------------------------------------
  -- numeric facts
  ------------------------------------------------------------------
  have hε2 : ε2 n = ε := rfl
  have hεpos : 0 < ε := by
    show 0 < 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos hn hn)) (mul_pos hBpos hBpos)) (by linarith)
  have hapos : 0 < a := by
    show 0 < 1 / (3 * (n:ℝ)); positivity
  have hεa : a * (1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)))) = ε * ((n:ℝ) + 2) := by
    show 1 / (3 * (n:ℝ)) * (1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))))
      = 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2)) * ((n:ℝ) + 2)
    have h1 : (n:ℝ) ≠ 0 := ne_of_gt hn
    have h2 : (rangeBound n : ℝ) ≠ 0 := ne_of_gt hBpos
    have h3 : (n:ℝ) + 2 ≠ 0 := by linarith
    field_simp
    ring
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  ------------------------------------------------------------------
  -- facts about the objective
  ------------------------------------------------------------------
  have hFval : ∀ x, F x = -(z.val x) := fun x => rfl
  have hex : ∃ x, F x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : F ystar = 0 := Classical.epsilon_spec hex
  have hY0 : z.val ystar = 0 := by
    have h := hystar
    rw [hFval] at h
    linarith
  have hFnonopt : ∀ x, ¬ F x ≥ 0 → F x ≤ -1 := by
    intro x hx
    have hno : ¬ ∀ y, (problemClass n).F z y ≤ (problemClass n).F z x := by
      intro hopt
      apply hx
      have h0 := (submod_optimality n z x).mp hopt
      rw [hFval, h0]
      norm_num
    exact submod_F_le_neg_one_of_not_optimal n z x hno
  ------------------------------------------------------------------
  -- bitstring helpers
  ------------------------------------------------------------------
  have bext : ∀ x y : Bitstring n, (∀ i, getBit x i = getBit y i) → x = y := by
    intro x y h
    first
      | exact Vector.ext h
      | exact Mathlib.Vector.ext h
      | exact List.Vector.ext h
      | exact Vector.ext (fun i hi => h ⟨i, hi⟩)
      | (unfold getBit at h; exact Vector.ext h)
      | (unfold getBit at h; exact Mathlib.Vector.ext h)
      | (unfold getBit at h; exact List.Vector.ext h)
  have hxz : ∀ T : Bitstring n, xorBitstring T (all_zeros_bitstring n) = T := by
    intro T
    apply bext
    intro i
    rw [getBit_xorBitstring, getBit_all_zeros]
    cases getBit T i <;> rfl
  have hand : ∀ x y : Bitstring n, ∀ i, getBit (andBitstring x y) i = (getBit x i && getBit y i) := by
    intro x y i
    first
      | (unfold getBit andBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.and_eq_true])
      | (unfold getBit andBitstring; simp [bitstring_ofFn])
      | (simp [getBit, andBitstring, bitstring_ofFn])
  have hor : ∀ x y : Bitstring n, ∀ i, getBit (orBitstring x y) i = (getBit x i || getBit y i) := by
    intro x y i
    first
      | (unfold getBit orBitstring; simp [bitstring_ofFn]; unfold getBit; simp [Bool.or_eq_true])
      | (unfold getBit orBitstring; simp [bitstring_ofFn])
      | (simp [getBit, orBitstring, bitstring_ofFn])
  ------------------------------------------------------------------
  -- rank facts (as in generation 1)
  ------------------------------------------------------------------
  have hrank_nat : ∀ (lam : Fin n → ℝ) (i : Fin n), rank lam i = (rk lam i : ℝ) := by
    intro lam i
    show (∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0))
      = (((Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card : ℕ) : ℝ)
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases h1 : lam i < lam j
    · simp [h1]
    · by_cases h2 : lam j = lam i
      · by_cases h3 : (j:ℕ) < (i:ℕ) <;> simp [h1, h2, h3]
      · simp [h1, h2]
  have hR1 : ∀ (lam : Fin n → ℝ) (i : Fin n), rk lam i < (n:ℕ) := by
    intro lam i
    have hsub : Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))
        ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      rcases hj with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    show (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card < (n:ℕ)
    omega
  have hR2 : ∀ (lam : Fin n → ℝ) (i j : Fin n),
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) → rk lam j < rk lam i := by
    intro lam i j hji
    have hsub : Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ)))
        ⊆ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hji with h1 | ⟨h1, h1'⟩ <;> rcases hk with h2 | ⟨h2, h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, by omega⟩
    have hj1 : j ∈ Finset.univ.filter (fun k : Fin n => lam i < lam k ∨ (lam k = lam i ∧ (k:ℕ) < (i:ℕ))) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hji
    have hj2 : j ∉ Finset.univ.filter (fun k : Fin n => lam j < lam k ∨ (lam k = lam j ∧ (k:ℕ) < (j:ℕ))) := by
      simp
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨j, hj1, hj2⟩)
  have hR3 : ∀ (lam : Fin n → ℝ) (i j : Fin n), i ≠ j →
      (lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ))) ∨
      (lam j < lam i ∨ (lam i = lam j ∧ (i:ℕ) < (j:ℕ))) := by
    intro lam i j hij
    have hv : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · left; left; exact h
    · rcases lt_or_gt_of_ne hv with h' | h'
      · right; right; exact ⟨h, h'⟩
      · left; right; exact ⟨h.symm, h'⟩
    · right; left; exact h
  have hR4 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i = rk lam j → i = j := by
    intro lam i j h
    by_contra hij
    rcases hR3 lam i j hij with h1 | h1
    · have := hR2 lam i j h1; omega
    · have := hR2 lam j i h1; omega
  have hR5 : ∀ (lam : Fin n → ℝ) (i j : Fin n), rk lam i < rk lam j → lam j ≤ lam i := by
    intro lam i j h
    by_contra h'
    push_neg at h'
    have := hR2 lam i j (Or.inl h')
    omega
  have hR6 : ∀ (lam : Fin n → ℝ) (k : ℕ), k < (n:ℕ) → ∃ i, rk lam i = k := by
    intro lam k hk
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp he ⟨k, hk⟩
    exact ⟨i, congrArg Fin.val hi⟩
  have hsel : ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n),
      (∑ j : Fin n, if rk lam j = rk lam i then w j else 0) = w i := by
    intro lam w i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg]
      intro h
      exact hji (hR4 lam j i h)
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hreidx : ∀ (lam : Fin n → ℝ) (h : ℕ → ℝ),
      ∑ i : Fin n, h (rk lam i) = ∑ k in Finset.range n, h k := by
    intro lam h
    let e : Fin n → Fin n := fun i => ⟨rk lam i, hR1 lam i⟩
    have he : Function.Injective e := fun i j hij => hR4 lam i j (congrArg Fin.val hij)
    have hbij : Function.Bijective e := ⟨he, Finite.injective_iff_surjective.mp he⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (Equiv.ofBijective e hbij) _ _ (fun i => rfl)
  have hlevbit : ∀ (lam : Fin n → ℝ) (j : ℕ) (i : Fin n),
      getBit (level lam (j:ℝ)) i = decide (rk lam i < j) := by
    intro lam j i
    show getBit (bitstring_ofFn (fun i => if rank lam i < (j:ℝ) then true else false)) i = _
    simp only [getBit_ofFn]
    rw [hrank_nat lam i]
    by_cases h : rk lam i < j
    · have h' : (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
    · have h' : ¬ (rk lam i : ℝ) < (j:ℝ) := by exact_mod_cast h
      simp [h, h']
  ------------------------------------------------------------------
  -- generic inequalities
  ------------------------------------------------------------------
  have habel : ∀ (a μ : ℕ → ℝ), (∀ j, j ≤ (n:ℕ) → 1 ≤ a j) →
      (∀ k, k < (n:ℕ) → 0 ≤ μ k ∧ μ k ≤ 1) →
      (∀ k, k + 1 < (n:ℕ) → μ (k + 1) ≤ μ k) →
      1 ≤ (∑ k in Finset.range n, (a (k + 1) - a k) * μ k) + a 0 := by
    intro a μ ha hμ hanti
    have key : ∀ m : ℕ, m + 1 ≤ (n:ℕ) →
        1 + μ m * (a (m + 1) - 1) ≤ (∑ k in Finset.range (m + 1), (a (k + 1) - a k) * μ k) + a 0 := by
      intro m
      induction m with
      | zero =>
        intro h1
        rw [Finset.sum_range_succ, Finset.sum_range_zero]
        have h0 := ha 0 (by omega)
        have hμ0 := hμ 0 (by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hμ0.2)]
      | succ m ih =>
        intro h1
        rw [Finset.sum_range_succ]
        have ih' := ih (by omega)
        have ham := ha (m + 1) (by omega)
        have hanti' := hanti m (by omega)
        have hmono := mul_le_mul_of_nonneg_right hanti' (sub_nonneg.mpr ham)
        nlinarith [ih', hmono]
    have hn0 : (n:ℕ) - 1 + 1 = (n:ℕ) := Nat.sub_add_cancel n.pos
    have hkey := key ((n:ℕ) - 1) (by omega)
    rw [hn0] at hkey
    have hμl := hμ ((n:ℕ) - 1) (by omega)
    have hal := ha (n:ℕ) le_rfl
    nlinarith [mul_nonneg hμl.1 (sub_nonneg.mpr hal)]
  have htel : ∀ (x y : ℕ → ℝ), (∀ k, k < (n:ℕ) → x k ≤ y (k + 1) - y k) →
      ∑ k in Finset.range n, x k ≤ y n - y 0 := by
    intro x y h
    rw [← Finset.sum_range_sub y (n:ℕ)]
    exact Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
  have hybit : ∀ i, ybit i = 0 ∨ ybit i = 1 := by
    intro i
    show (if getBit ystar i then (1:ℝ) else 0) = 0 ∨ (if getBit ystar i then (1:ℝ) else 0) = 1
    split_ifs <;> simp
  ------------------------------------------------------------------
  -- sampler / level-set / mismatch facts (generation 2)
  ------------------------------------------------------------------
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hlevget : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      getBit (level lam k) i = (if rank lam i < k then true else false) := by
    intro lam k i
    show getBit (bitstring_ofFn (fun i => if rank lam i < k then true else false)) i = _
    rw [getBit_ofFn]
  have hrank0 : ∀ (lam : Fin n → ℝ) (i : Fin n), ¬ rank lam i < 0 := by
    intro lam i
    rw [hrank_nat lam i]
    exact not_lt.mpr (Nat.cast_nonneg _)
  have hbiasref : ∀ (lam : Fin n → ℝ) (k : ℝ), samp (bias lam k) uh = level lam k := by
    intro lam k
    apply bext
    intro i
    rw [hbits, hlevget]
    show decide ((1/2:ℝ) ≤ (if rank lam i < k then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    by_cases h : rank lam i < k
    · rw [if_pos h, if_pos h, htq1]
      simp only [decide_eq_true_eq]
      linarith
    · rw [if_neg h, if_neg h, htq0]
      simp only [decide_eq_false_iff_not, not_le]
      linarith
  have hrefB : ∀ x : Bitstring n, samp (refB x) uh = x := by
    intro x
    apply bext
    intro i
    rw [hbits]
    show decide ((1/2:ℝ) ≤ (if getBit x i then ENNReal.ofReal (1 - q0)
      else ENNReal.ofReal q0).toReal) = _
    cases hx : getBit x i
    · simp only [Bool.false_eq_true, if_false, htq0, decide_eq_false_iff_not, not_le]
      linarith
    · simp only [if_true, htq1, decide_eq_true_eq]
      linarith
  have hconst : ∀ lam : Fin n → ℝ, samp (fun _ => ENNReal.ofReal q0) uh = level lam 0 := by
    intro lam
    apply bext
    intro i
    rw [hbits, hlevget, if_neg (hrank0 lam i)]
    show decide ((1/2:ℝ) ≤ (ENNReal.ofReal q0).toReal) = false
    rw [htq0]
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  have hmis0 : ∀ (lam : Fin n → ℝ) (k : ℝ), mis (level lam k) lam k = 0 := by
    intro lam k
    show ∑ i : Fin n, (if getBit (level lam k) i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [hlevget]
    by_cases h : rank lam i < k <;> simp [h]
  have hmiseq : ∀ (x : Bitstring n) (lam : Fin n → ℝ) (k : ℝ), mis x lam k = 0 → x = level lam k := by
    intro x lam k h
    have h2 : ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0)) = 0 := h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> norm_num)).mp h2
    apply bext
    intro i
    have hi := h3 i (Finset.mem_univ i)
    rw [hlevget]
    by_cases hr : rank lam i < k
    · rw [if_pos hr]
      rw [if_pos hr, if_pos hr] at hi
      cases hb : getBit x i
      · simp [hb] at hi
      · rfl
    · rw [if_neg hr]
      rw [if_neg hr, if_neg hr] at hi
      cases hb : getBit x i
      · rfl
      · simp [hb] at hi
  have hsplit : ∀ (u u' : ℕ → Set.Icc (0:ℝ) 1) (S : Alg2State n) (f : ℝ),
      (algorithm2_step n (u, S, f)).2 = (algorithm2_step n (u', S, f)).2 := by
    rintro u u' ⟨q, b, lam, k, g, pf, t, fd⟩ f
    cases b
    · rw [hs_init, hs_init]
    · cases fd
      · rw [hs_walk, hs_walk]
        split_ifs <;> rfl
      · rw [hs_found, hs_found]
  have hclampsq : ∀ x y : ℝ, (y = 0 ∨ y = 1) → (clamp x - y) ^ 2 ≤ (x - y) ^ 2 := by
    intro x y hy
    show ((if x > 1 then 1 else if x < 0 then 0 else x) - y) ^ 2 ≤ (x - y) ^ 2
    rcases hy with rfl | rfl <;> split_ifs <;> nlinarith
  have hclamp01 : ∀ x : ℝ, 0 ≤ clamp x ∧ clamp x ≤ 1 := by
    intro x
    show 0 ≤ (if x > 1 then (1:ℝ) else if x < 0 then 0 else x) ∧
      (if x > 1 then (1:ℝ) else if x < 0 then 0 else x) ≤ 1
    split_ifs <;> constructor <;> linarith
  have hΦsq : ∀ lam : Fin n → ℝ, Φ lam = ∑ i : Fin n, (lam i - ybit i) ^ 2 := by
    intro lam
    show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) = _
    apply Finset.sum_congr rfl
    intro i _
    ring
  ------------------------------------------------------------------
  -- THE LOVÁSZ STEP: a completed walk moves lam closer to 1_{ystar} by ≥ 1/(n B²)
  ------------------------------------------------------------------
  have hlov : ∀ (lam gg : Fin n → ℝ) (pf fx : ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) →
      (∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1) →
      (∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i
          = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))) →
      Φ (lamU lam ((n:ℕ):ℝ) gg pf fx)
        ≤ Φ lam - 1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) := by
    intro lam gg pf fx hlam hlow hgac
    obtain ⟨G, hGdef⟩ : ∃ G : Fin n → ℝ, ∀ i,
        G i = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) :=
      ⟨fun i => F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)), fun i => rfl⟩
    -- (L1)
    have hL1 : 1 ≤ (∑ i : Fin n, G i * lam i) + -F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * lam i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then lam j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * lam i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then lam j else 0)
        rw [hsel lam lam i, hGdef i]
        ring
      rw [hsum]
      apply habel (fun j => -F (level lam (j:ℝ))) (fun k => ∑ j : Fin n, if rk lam j = k then lam j else 0)
      · intro j hj
        show 1 ≤ -F (level lam (j:ℝ))
        linarith [hlow j hj]
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k hk
        show 0 ≤ (∑ j : Fin n, if rk lam j = k then lam j else 0) ∧
          (∑ j : Fin n, if rk lam j = k then lam j else 0) ≤ 1
        rw [← hi, hsel lam lam i]
        exact hlam i
      · intro k hk
        obtain ⟨i, hi⟩ := hR6 lam k (by omega)
        obtain ⟨i', hi'⟩ := hR6 lam (k + 1) hk
        show (∑ j : Fin n, if rk lam j = k + 1 then lam j else 0) ≤
          (∑ j : Fin n, if rk lam j = k then lam j else 0)
        rw [← hi', ← hi, hsel lam lam i', hsel lam lam i]
        exact hR5 lam i i' (by omega)
    -- (L2)
    have hL2 : (∑ i : Fin n, G i * ybit i) ≤ F (level lam ((0:ℕ):ℝ)) := by
      have hsum : (∑ i : Fin n, G i * ybit i)
          = ∑ k in Finset.range n, ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0) := by
        rw [← hreidx lam (fun k => ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0))]
        apply Finset.sum_congr rfl
        intro i _
        show G i * ybit i = ((-F (level lam ((rk lam i + 1 : ℕ):ℝ))) - (-F (level lam (rk lam i : ℝ))))
              * (∑ j : Fin n, if rk lam j = rk lam i then ybit j else 0)
        rw [hsel lam ybit i, hGdef i]
        ring
      rw [hsum]
      have hy : ∀ k : ℕ, k < (n:ℕ) →
          ((-F (level lam ((k + 1 : ℕ):ℝ))) - (-F (level lam (k:ℝ))))
              * (∑ j : Fin n, if rk lam j = k then ybit j else 0)
            ≤ z.val (andBitstring ystar (level lam ((k + 1 : ℕ):ℝ)))
              - z.val (andBitstring ystar (level lam (k:ℝ))) := by
        intro k hk
        obtain ⟨i0, hi0⟩ := hR6 lam k hk
        rw [← hi0, hsel lam ybit i0, hFval, hFval, neg_neg, neg_neg]
        by_cases hY : getBit ystar i0 = true
        · have hyb : ybit i0 = 1 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 1
            rw [hY]; rfl
          rw [hyb, mul_one]
          have hsm := z.property.1 (level lam (rk lam i0 : ℝ))
            (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
          have e1 : andBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          have e2 : orBitstring (level lam (rk lam i0 : ℝ))
              (andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ)))
              = level lam ((rk lam i0 + 1 : ℕ) : ℝ) := by
            apply bext
            intro i
            rw [hor, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e1, e2] at hsm
          linarith
        · have hyb : ybit i0 = 0 := by
            show (if getBit ystar i0 then (1:ℝ) else 0) = 0
            simp [hY]
          rw [hyb, mul_zero]
          have e3 : andBitstring ystar (level lam ((rk lam i0 + 1 : ℕ) : ℝ))
              = andBitstring ystar (level lam (rk lam i0 : ℝ)) := by
            apply bext
            intro i
            rw [hand, hand, hlevbit, hlevbit]
            by_cases h1 : rk lam i < rk lam i0
            · have h2 : rk lam i < rk lam i0 + 1 := by omega
              simp [h1, h2]
            · by_cases h2 : rk lam i < rk lam i0 + 1
              · have hii : i = i0 := hR4 lam i i0 (by omega)
                subst hii
                simp [h1, h2, hY]
              · simp [h1, h2]
          rw [e3]
          simp
      have htot := htel _ (fun k => z.val (andBitstring ystar (level lam (k:ℝ)))) hy
      have hend_n : andBitstring ystar (level lam ((n:ℕ):ℝ)) = ystar := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp [hR1 lam i]
      have hend_0 : andBitstring ystar (level lam ((0:ℕ):ℝ)) = level lam ((0:ℕ):ℝ) := by
        apply bext
        intro i
        rw [hand, hlevbit]
        simp
      try dsimp only at htot
      rw [hend_n, hend_0, hY0] at htot
      rw [hFval]
      linarith
    -- (L3)
    have hGB : ∀ i, G i ^ 2 ≤ (rangeBound n : ℝ) ^ 2 := by
      intro i
      rw [hGdef i]
      have a1 : F (level lam (rk lam i : ℝ)) ≤ 0 := submod_F_ub n z _
      have a2 : -(rangeBound n : ℝ) ≤ F (level lam (rk lam i : ℝ)) := submod_F_lb n z _
      have a3 : F (level lam ((rk lam i + 1 : ℕ) : ℝ)) ≤ 0 := submod_F_ub n z _
      have a4 : -(rangeBound n : ℝ) ≤ F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := submod_F_lb n z _
      have hprod := mul_nonneg
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) - (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
        (by linarith : (0:ℝ) ≤ (rangeBound n : ℝ) + (F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ))))
      nlinarith [hprod]
    have hS1 : 1 ≤ ∑ i : Fin n, G i * (lam i - ybit i) := by
      have e : ∑ i : Fin n, G i * (lam i - ybit i) = (∑ i : Fin n, G i * lam i) - ∑ i : Fin n, G i * ybit i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [e]
      linarith
    have hgG : ∀ i, gac lam ((n:ℕ):ℝ) gg pf fx i = G i := fun i => by rw [hgac i, hGdef i]
    have hS2 : ∑ i : Fin n, G i ^ 2 ≤ (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
      calc ∑ i : Fin n, G i ^ 2 ≤ ∑ i : Fin n, (rangeBound n : ℝ) ^ 2 :=
            Finset.sum_le_sum (fun i _ => hGB i)
        _ = (n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hS2pos : 0 < ∑ i : Fin n, G i ^ 2 := by
      rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (G i)) :
          (0:ℝ) ≤ ∑ i : Fin n, G i ^ 2).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (G i))).mp h.symm
        have hS0 : ∑ i : Fin n, G i * (lam i - ybit i) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := hz i (Finset.mem_univ i)
          have hG0 : G i = 0 := by
            first
              | exact pow_eq_zero_iff (two_ne_zero) |>.mp this
              | exact pow_eq_zero this
              | nlinarith [sq_nonneg (G i)]
          rw [hG0, zero_mul]
        linarith
    have hgsq : (∑ j : Fin n, gac lam ((n:ℕ):ℝ) gg pf fx j * gac lam ((n:ℕ):ℝ) gg pf fx j)
        = ∑ i : Fin n, G i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hgG i]
      ring
    have hΦU : Φ (lamU lam ((n:ℕ):ℝ) gg pf fx)
        ≤ ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2 := by
      rw [hΦsq]
      apply Finset.sum_le_sum
      intro i _
      show (clamp (lam i - (1 / ∑ j : Fin n, gac lam ((n:ℕ):ℝ) gg pf fx j * gac lam ((n:ℕ):ℝ) gg pf fx j)
        * gac lam ((n:ℕ):ℝ) gg pf fx i) - ybit i) ^ 2 ≤ _
      rw [hgsq, hgG i]
      exact hclampsq _ _ (hybit i)
    have hexp : ∑ i : Fin n, (lam i - (1 / ∑ j : Fin n, G j ^ 2) * G i - ybit i) ^ 2
        = Φ lam - 2 * (1 / ∑ j : Fin n, G j ^ 2) * (∑ i : Fin n, G i * (lam i - ybit i))
          + (1 / ∑ j : Fin n, G j ^ 2) ^ 2 * ∑ i : Fin n, G i ^ 2 := by
      rw [hΦsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    set S2 := ∑ i : Fin n, G i ^ 2 with hS2def
    have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
    have hη1 : (1 / S2) ^ 2 * S2 = 1 / S2 := by
      field_simp
      ring
    have h1 : 2 * (1 / S2) * 1 ≤ 2 * (1 / S2) * (∑ i : Fin n, G i * (lam i - ybit i)) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    have h2 : 1 / ((n:ℝ) * ((rangeBound n : ℝ) * (rangeBound n : ℝ))) ≤ 1 / S2 :=
      one_div_le_one_div_of_le hS2pos hS2
    linarith [hΦU, hexp, hη1, h1, h2]
  ------------------------------------------------------------------
  -- THE REACHABILITY INVARIANT (true fitness)
  ------------------------------------------------------------------
  have hinv : ∀ s, ReachableWith F (algorithm2 n) s →
      (∀ i, 0 ≤ s.2.2.1 i ∧ s.2.2.1 i ≤ 1)
      ∧ (s.2.1 = false → s.2.2.2.1 = 0 ∧ s.2.2.2.2.2.2.2 = false)
      ∧ (s.2.1 = true → s.2.2.2.2.2.2.2 = false →
          ∃ m : ℕ, m ≤ (n:ℕ) ∧ s.2.2.2.1 = (m:ℝ)
            ∧ (∀ j : ℕ, j < m → F (level s.2.2.1 (j:ℝ)) ≤ -1)
            ∧ (1 ≤ m → s.2.2.2.2.2.1 = F (level s.2.2.1 ((m - 1 : ℕ) : ℝ)))
            ∧ (∀ i : Fin n, ∀ r : ℕ, rank s.2.2.1 i = (r:ℝ) → r + 2 ≤ m →
                s.2.2.2.2.1 i = F (level s.2.2.1 (r:ℝ)) - F (level s.2.2.1 ((r + 1 : ℕ) : ℝ))))
      ∧ (s.2.2.2.2.2.2.2 = true → F s.2.2.2.2.2.2.1 = 0) := by
    intro s hs
    induction hs with
    | base rand =>
      refine ⟨fun i => ?_, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
      · show 0 ≤ (1/2:ℝ) ∧ (1/2:ℝ) ≤ 1
        norm_num
      · cases h
      · cases h
    | @next s0 rand hs0 ih =>
      obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s0
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      have ih0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := ih0
      have e : (algorithm2 n).step (rand, (q, b, lam, k, g, pf, t, fd),
          F ((algorithm2 n).query (q, b, lam, k, g, pf, t, fd)))
          = algorithm2_step n (rand, (q, b, lam, k, g, pf, t, fd), F q) := rfl
      rw [e]
      cases b
      · rw [hs_init]
        refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
        refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
        show (0:ℝ) = ((0:ℕ):ℝ)
        norm_num
      · cases fd
        · obtain ⟨m, hm, hk, hlow, hpf, hg⟩ := ih2 rfl rfl
          have hk' : k = (m:ℝ) := hk
          have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
          have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
          have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
              g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
          clear hk hlow hpf hg
          subst hk'
          rw [hs_walk]
          by_cases hf : F q ≥ 0
          · rw [if_pos hf]
            refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h), fun _ => ?_⟩
            show F q = 0
            exact le_antisymm (submod_F_ub n z q) hf
          · rw [if_neg hf]
            have hFq1 : F q ≤ -1 := hFnonopt q hf
            by_cases hmis : mis q lam (m:ℝ) = 0
            · rw [if_pos hmis]
              have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
              by_cases hkn : (m:ℝ) < (n:ℝ)
              · rw [if_pos hkn]
                have hmn : m < (n:ℕ) := by exact_mod_cast hkn
                refine ⟨fun i => ih0' i, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                refine ⟨m + 1, hmn, ?_, ?_, ?_, ?_⟩
                · show (m:ℝ) + 1 = ((m + 1 : ℕ) : ℝ)
                  exact (Nat.cast_succ m).symm
                · intro j hj
                  show F (level lam (j:ℝ)) ≤ -1
                  rcases Nat.lt_or_ge j m with h | h
                  · exact hlow' j h
                  · have hjm : j = m := by omega
                    rw [hjm, ← hqt]
                    exact hFq1
                · intro _
                  show F q = F (level lam ((m + 1 - 1 : ℕ) : ℝ))
                  rw [Nat.add_sub_cancel, ← hqt]
                · intro i r hr hr2
                  show (if rank lam i + 1 = (m:ℝ) then pf - F q else g i)
                    = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ))
                  have hr' : rank lam i = (r:ℝ) := hr
                  rw [hr']
                  by_cases hrm : r + 1 = m
                  · rw [if_pos (show (r:ℝ) + 1 = (m:ℝ) by exact_mod_cast hrm)]
                    rw [hpf' (by omega)]
                    have e1 : m - 1 = r := by omega
                    rw [e1, hqt, hrm]
                  · rw [if_neg (show ¬ ((r:ℝ) + 1 = (m:ℝ)) by exact_mod_cast hrm)]
                    exact hg' i r hr' (by omega)
              · rw [if_neg hkn]
                refine ⟨fun i => ?_, fun h => (by cases h), fun _ _ => ?_, fun h => (by cases h)⟩
                · exact hclamp01 _
                · refine ⟨0, Nat.zero_le _, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
                    fun h => absurd h (by norm_num), fun i r _ hr => absurd hr (by omega)⟩
                  show (0:ℝ) = ((0:ℕ):ℝ)
                  norm_num
            · rw [if_neg hmis]
              exact ⟨fun i => ih0' i, fun h => (by cases h),
                fun _ _ => ⟨m, hm, rfl, hlow', hpf', hg'⟩, fun h => (by cases h)⟩
        · rw [hs_found]
          exact ⟨fun i => ih0' i, fun h => (by cases h), fun _ h => (by cases h),
            fun _ => ih3 rfl⟩
  ------------------------------------------------------------------
  -- MAIN ARGUMENT: no draw increases the potential
  ------------------------------------------------------------------
  intro s hreach hpos u hlt
  exfalso
  obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := s
  obtain ⟨hI0, hI1, hI2, hI3⟩ := hinv _ hreach
  have hI0' : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 := hI0
  have hI1' : b = false → k = 0 ∧ fd = false := hI1
  have hI3' : fd = true → F t = 0 := hI3
  have hpos' : 0 < potential2_fun n z (q, b, lam, k, g, pf, t, fd) := hpos
  rw [hpot] at hpos'
  have hFq : ¬ F q ≥ 0 := by
    intro h
    rw [if_pos h] at hpos'
    exact lt_irrefl 0 hpos'
  have hΦpos : ∀ lam' : Fin n → ℝ, 0 ≤ Φ lam' := by
    intro lam'
    show 0 ≤ ∑ i : Fin n, (lam' i - ybit i) * (lam' i - ybit i)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hX : ∀ lam' : Fin n → ℝ, 0 ≤ a * min (n:ℝ) (max 0 (Φ lam')) :=
    fun lam' => mul_nonneg hapos.le (le_min hn.le (le_max_left _ _))
  have hRn : ∀ k' : ℝ, 0 ≤ ε * max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - k')) :=
    fun k' => mul_nonneg hεpos.le (le_max_left _ _)
  have key : potential2_fun n z (algorithm2_step n (u, (q, b, lam, k, g, pf, t, fd), F q))
      ≤ potential2_fun n z (q, b, lam, k, g, pf, t, fd) := by
    cases b
    · -- the init state
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ fd = false := hI1' rfl
      rw [hs_init, hpot, hpot, if_neg hFq]
      simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
      split_ifs <;> nlinarith only [hX lam, hRn 0, hεpos]
    · cases fd
      · -- walk states
        obtain ⟨m, hm, hk, hlow, hpf, hg⟩ := hI2 rfl rfl
        have hk' : k = (m:ℝ) := hk
        have hlow' : ∀ j : ℕ, j < m → F (level lam (j:ℝ)) ≤ -1 := hlow
        have hpf' : 1 ≤ m → pf = F (level lam ((m - 1 : ℕ) : ℝ)) := hpf
        have hg' : ∀ i : Fin n, ∀ r : ℕ, rank lam i = (r:ℝ) → r + 2 ≤ m →
            g i = F (level lam (r:ℝ)) - F (level lam ((r + 1 : ℕ) : ℝ)) := hg
        clear hk hlow hpf hg
        subst hk'
        have hFq1 : F q ≤ -1 := hFnonopt q hFq
        have hmR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hm
        have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
        rw [hs_walk, if_neg hFq]
        by_cases hmis : mis q lam (m:ℝ) = 0
        · rw [if_pos hmis]
          have hqt : q = level lam (m:ℝ) := hmiseq q lam (m:ℝ) hmis
          by_cases hkn : (m:ℝ) < (n:ℝ)
          · rw [if_pos hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hm1 : (m:ℝ) + 1 ≤ n := by
              have h1 : m < (n:ℕ) := by exact_mod_cast hkn
              have h2 : m + 1 ≤ (n:ℕ) := h1
              exact_mod_cast h2
            have hR1' : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - (m:ℝ))) = (n:ℝ) + 1 - (m:ℝ) := by
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            have hR2' : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - ((m:ℝ) + 1))) = (n:ℝ) + 1 - ((m:ℝ) + 1) := by
              rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            rw [hR1', hR2']
            split_ifs <;> nlinarith only [hX lam, hεpos,
              mul_nonneg hεpos.le (sub_nonneg.mpr (by linarith : (m:ℝ) ≤ (n:ℝ) + 1))]
          · have hmn : m = (n:ℕ) := by
              have h2 : ¬ m < (n:ℕ) := fun h => hkn (by exact_mod_cast h)
              omega
            subst hmn
            rw [if_neg hkn, hpot, hpot, if_neg hFq, hmis]
            simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
            have hΦn : Φ lam ≤ n := by
              show ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ n
              calc ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i) ≤ ∑ i : Fin n, (1:ℝ) := by
                    apply Finset.sum_le_sum
                    intro i _
                    have h01 := hI0' i
                    rcases hybit i with h | h <;> rw [h] <;> nlinarith [h01.1, h01.2]
                _ = n := by simp
            have hgacc : ∀ i, gac lam ((n:ℕ):ℝ) g pf (F q) i
                = F (level lam (rk lam i : ℝ)) - F (level lam ((rk lam i + 1 : ℕ) : ℝ)) := by
              intro i
              show (if rank lam i + 1 = ((n:ℕ):ℝ) then pf - F q else g i) = _
              rw [hrank_nat lam i]
              by_cases hr : rk lam i + 1 = (n:ℕ)
              · rw [if_pos (show (rk lam i : ℝ) + 1 = ((n:ℕ):ℝ) by exact_mod_cast hr)]
                rw [hpf' (by omega)]
                have e1 : (n:ℕ) - 1 = rk lam i := by omega
                rw [e1, hqt, hr]
              · rw [if_neg (show ¬ ((rk lam i : ℝ) + 1 = ((n:ℕ):ℝ)) by exact_mod_cast hr)]
                exact hg' i (rk lam i) (hrank_nat lam i) (by have := hR1 lam i; omega)
            have hlowall : ∀ j : ℕ, j ≤ (n:ℕ) → F (level lam (j:ℝ)) ≤ -1 := by
              intro j hj
              rcases Nat.lt_or_ge j (n:ℕ) with h | h
              · exact hlow' j h
              · have hjn : j = (n:ℕ) := by omega
                rw [hjn, ← hqt]
                exact hFq1
            have hL := hlov lam g pf (F q) hI0' hlowall hgacc
            have hRn1 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - ((n:ℕ):ℝ))) = 1 := by
              rw [show (n:ℝ) + 1 - ((n:ℕ):ℝ) = 1 by push_cast; ring]
              rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
            have hR0 : max 0 (min ((n:ℝ) + 1) ((n:ℝ) + 1 - 0)) = (n:ℝ) + 1 := by
              rw [sub_zero, min_self, max_eq_right (by linarith)]
            rw [hRn1, hR0, max_eq_right (hΦpos lam), min_eq_right hΦn]
            have hminU : min (n:ℝ) (max 0 (Φ (lamU lam ((n:ℕ):ℝ) g pf (F q))))
                ≤ Φ (lamU lam ((n:ℕ):ℝ) g pf (F q)) := by
              rw [max_eq_right (hΦpos _)]
              exact min_le_right _ _
            have hA1 := mul_le_mul_of_nonneg_left hminU hapos.le
            have hA2 := mul_le_mul_of_nonneg_left hL hapos.le
            split_ifs <;> nlinarith only [hΦpos lam, hεpos, hapos, hεa, hA1, hA2,
              hX (lamU lam ((n:ℕ):ℝ) g pf (F q))]
        · -- noisy retry
          rw [if_neg hmis, hpot, hpot, if_neg hFq, if_neg hmis]
          simp only [eq_self_iff_true, if_true, Bool.false_eq_true, if_false]
          split_ifs <;> nlinarith only [hX lam, hRn (m:ℝ), hεpos]
      · -- found phase
        rw [hs_found, hpot, hpot, if_neg hFq]
        simp only [eq_self_iff_true, if_true]
        split_ifs <;> linarith only [hεpos]
  exact absurd hlt (not_lt.mpr key)

lemma BigWorsen2_bigworsens (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      ∀ u, (potential2 n).g z s + ε2 n
             < (potential2 n).g z
                 ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) →
        u ∈ BigWorsen2 n z s := by
  intro s hreach hpos u hlt
  have h := Worsen2_worsens n n_gt_two z s hreach hpos u
    (lt_trans (lt_add_of_pos_right _ (eps2_pos n n_gt_two)) hlt)
  exact absurd h (by simp [Worsen2])

lemma Jump2_jumps (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances) :
    ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      ∀ u ∈ Jump2 n z s,
        (potential2 n).g z
            ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) = 0 := by
  have hFval : ∀ x, (problemClass n).F z x = -(z.val x) := fun x => rfl
  have hex : ∃ x, (problemClass n).F z x = 0 := by
    obtain ⟨x0, hx0⟩ := z.property.2.2.2.2
    exact ⟨x0, by rw [hFval, hx0, neg_zero]⟩
  have hystar : (problemClass n).F z (@Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
      (fun x : Bitstring n => (problemClass n).F z x = 0)) = 0 := Classical.epsilon_spec hex
  intro s hreach u hu
  have hq : (algorithm2 n).query
      ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s)))
      = @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
          (fun x : Bitstring n => (problemClass n).F z x = 0) := hu
  have hle : (potential2 n).g z
      ((algorithm2 n).step (u, s, (problemClass n).F z ((algorithm2 n).query s))) ≤ 0 := by
    apply (potential2_fun_opt n z _).mpr
    intro y
    rw [hq, hystar]
    exact submod_F_ub n z y
  exact le_antisymm hle (potential2_nonneg n z _)

-- ==================== Stage 25 ====================

lemma Good2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      pGood2 n ≤ (μ {ω | rand (t+1) ω ∈ Good2 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - (1 / ∑ j : Fin n, gac lam k g pf fx j * gac lam k g pf fx j)
      * gac lam k g pf fx i)
  let ε : ℝ := 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm2_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (samp (refB t) u, true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (samp (refB q) u, true, lam, k, g, pf, q, true)
        else if mis q lam k = 0 then
          (if k < (n:ℝ) then
            (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false)
          else
            (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, t, false))
        else (samp (bias lam k) u, true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg2State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm2_query n (algorithm2_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := S
    cases b
    · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl, fun u => by rw [hs_init]; rfl⟩
    · cases fd
      · by_cases h1 : f ≥ 0
        · exact ⟨refB q, hPref q, fun u => by rw [hs_walk, if_pos h1]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_walk, if_neg h1, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_walk, if_neg h1, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k, fun u => by rw [hs_walk, if_neg h1, if_neg h2]; rfl⟩
      · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _ _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm2_query n s))
  have hset : {ω | rand (t+1) ω ∈ Good2 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = rand_bits_of_rand2_vec n P uh} := by
    ext ω
    show algorithm2_query n (algorithm2_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm2_query n s)))
      = algorithm2_query n (algorithm2_step n (uh, s, (problemClass n).F z (algorithm2_query n s)))
      ↔ _
    rw [hq, hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) _]
  have hfac : ∀ i : Fin n, (if getBit (rand_bits_of_rand2_vec n P uh) i then (P i).toReal
      else 1 - (P i).toReal) = 1 - q0 := by
    intro i
    have hb := hbits P i
    have hb' : getBit (rand_bits_of_rand2_vec n P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := hb
    rw [hb']
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]
      have : ¬ (1/2:ℝ) ≤ q0 := by linarith
      rw [if_neg (by simp only [decide_eq_true_eq]; exact this)]
    · rw [htq1]
      have : (1/2:ℝ) ≤ 1 - q0 := by linarith
      rw [if_pos (by simp only [decide_eq_true_eq]; exact this)]
  rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  unfold pGood2
  have hbern : 1 + ((n:ℕ):ℝ) * (-q0) ≤ (1 + -q0) ^ (n:ℕ) :=
    one_add_mul_le_pow (by linarith) _
  have hnq : ((n:ℕ):ℝ) * q0 ≤ 1 / 4 := by
    have h := mul_nonneg hq0pos.le (sq_nonneg ((n:ℝ) - 1))
    have hc : ((n:ℕ):ℝ) = (n:ℝ) := rfl
    rw [hc]
    nlinarith [hq0mul]
  have e : (1:ℝ) - q0 = 1 + -q0 := by ring
  rw [e]
  nlinarith [hbern, hnq]

lemma Worsen2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      (μ {ω | rand (t+1) ω ∈ Worsen2 n z s}).toReal ≤ pGood2 n / 2 := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ Worsen2 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact div_nonneg (le_of_lt (pGood2_pos n n_gt_two)) zero_le_two

lemma BigWorsen2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      0 < (potential2 n).g z s →
      (μ {ω | rand (t+1) ω ∈ BigWorsen2 n z s}).toReal ≤ ε2 n * (pGood2 n / 4) := by
  intro t s _ _
  have h : {ω | rand (t+1) ω ∈ BigWorsen2 n z s} = ∅ := by exact rfl
  rw [h]
  have h0 : (μ (∅ : Set Ω)).toReal = 0 := by simp
  rw [h0]
  exact mul_nonneg (le_of_lt (eps2_pos n n_gt_two))
    (div_nonneg (le_of_lt (pGood2_pos n n_gt_two)) (by norm_num))

-- ==================== Stage 26 ====================

lemma Jump2_mass (n : PNat) (n_gt_two : 2 < n) (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∀ t, ∀ s, ReachableWith ((problemClass n).F z) (algorithm2 n) s →
      pj2 n ≤ (μ {ω | rand (t+1) ω ∈ Jump2 n z s}).toReal := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast n.pos
  let F : Bitstring n → ℝ := (problemClass n).F z
  let q0 : ℝ := 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))
  let samp : (Fin n → ENNReal) → (ℕ → Set.Icc (0:ℝ) 1) → Bitstring n :=
    fun P u => rand_bits_of_rand2_vec n P u
  let rank : (Fin n → ℝ) → Fin n → ℝ := fun lam i =>
    ∑ j : Fin n, (if lam i < lam j then (1:ℝ)
      else if lam j = lam i then (if (j:ℕ) < (i:ℕ) then (1:ℝ) else 0) else 0)
  let bias : (Fin n → ℝ) → ℝ → Fin n → ENNReal := fun lam k i =>
    if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let refB : Bitstring n → Fin n → ENNReal := fun x i =>
    if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0
  let mis : Bitstring n → (Fin n → ℝ) → ℝ → ℝ := fun x lam k =>
    ∑ i : Fin n, (if getBit x i then (if rank lam i < k then (0:ℝ) else 1)
                  else (if rank lam i < k then (1:ℝ) else 0))
  let level : (Fin n → ℝ) → ℝ → Bitstring n := fun lam k =>
    bitstring_ofFn (fun i => if rank lam i < k then true else false)
  let clamp : ℝ → ℝ := fun r => if r > 1 then 1 else if r < 0 then 0 else r
  let gac : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => if rank lam i + 1 = k then pf - fx else g i
  let lamU : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → ℝ → ℝ → Fin n → ℝ :=
    fun lam k g pf fx i => clamp (lam i - (1 / ∑ j : Fin n, gac lam k g pf fx j * gac lam k g pf fx j)
      * gac lam k g pf fx i)
  let ε : ℝ := 1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))
  let a : ℝ := 1 / (3 * (n:ℝ))
  let ystar : Bitstring n := @Classical.epsilon (Bitstring n) ⟨all_zeros_bitstring n⟩
    (fun x : Bitstring n => (problemClass n).F z x = 0)
  let ybit : Fin n → ℝ := fun i => if getBit ystar i then (1:ℝ) else 0
  let Φ : (Fin n → ℝ) → ℝ := fun lam => ∑ i : Fin n, (lam i - ybit i) * (lam i - ybit i)
  let rk : (Fin n → ℝ) → Fin n → ℕ := fun lam i =>
    (Finset.univ.filter (fun j : Fin n => lam i < lam j ∨ (lam j = lam i ∧ (j:ℕ) < (i:ℕ)))).card
  let uh : ℕ → Set.Icc (0:ℝ) 1 := fun _ => ⟨1/2, ⟨by norm_num, by norm_num⟩⟩
  ------------------------------------------------------------------
  -- the step and the potential, branch by branch (definitional unfolding)
  ------------------------------------------------------------------
  have hs_init : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fd : Bool) (fx : ℝ),
      algorithm2_step n (u, (q, false, lam, k, g, pf, t, fd), fx)
      = (samp (fun _ => ENNReal.ofReal q0) u, true, lam, 0, (fun _ => (0:ℝ)), 0, t, false) := by
    intros; rfl
  have hs_found : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, true), fx)
      = (samp (refB t) u, true, lam, k, g, pf, t, true) := by
    intros; rfl
  have hs_walk : ∀ (u : ℕ → Set.Icc (0:ℝ) 1) (q : Bitstring n) (lam : Fin n → ℝ) (k : ℝ)
      (g : Fin n → ℝ) (pf : ℝ) (t : Bitstring n) (fx : ℝ),
      algorithm2_step n (u, (q, true, lam, k, g, pf, t, false), fx)
      = if fx ≥ 0 then (samp (refB q) u, true, lam, k, g, pf, q, true)
        else if mis q lam k = 0 then
          (if k < (n:ℝ) then
            (samp (bias lam (k + 1)) u, true, lam, k + 1, gac lam k g pf fx, fx, t, false)
          else
            (samp (fun _ => ENNReal.ofReal q0) u, true, lamU lam k g pf fx, 0,
              (fun _ => (0:ℝ)), 0, t, false))
        else (samp (bias lam k) u, true, lam, k, g, pf, t, false) := by
    intros; rfl
  have hq0pos : 0 < q0 := by show 0 < 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)); positivity
  have hq0mul : q0 * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) * (((n:ℝ) + 1) * ((n:ℝ) + 1)) = 1
    exact one_div_mul_cancel (by positivity)
  have hq0half : q0 < 1 / 2 := by
    show 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) < 1 / 2
    have h4 : (4:ℝ) ≤ ((n:ℝ) + 1) * ((n:ℝ) + 1) := by nlinarith
    calc 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      _ < 1 / 2 := by norm_num
  have htq1 : (ENNReal.ofReal (1 - q0)).toReal = 1 - q0 := ENNReal.toReal_ofReal (by linarith)
  have htq0 : (ENNReal.ofReal q0).toReal = q0 := ENNReal.toReal_ofReal hq0pos.le
  have hbits : ∀ (P : Fin n → ENNReal) (i : Fin n),
      getBit (samp P uh) i = decide ((1/2:ℝ) ≤ (P i).toReal) := by
    intro P i
    first
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp only [rand_bits_of_rand2_vec, getBit_ofFn]
         by_cases h : (1/2:ℝ) ≤ (P i).toReal <;> simp [h, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         simp [rand_bits_of_rand2_vec, getBit_ofFn, uh])
      | (show getBit (rand_bits_of_rand2_vec n P uh) i = _
         unfold rand_bits_of_rand2_vec
         simp [getBit_ofFn, uh])
  have hPref : ∀ (x : Bitstring n) (i : Fin n),
      refB x i = ENNReal.ofReal q0 ∨ refB x i = ENNReal.ofReal (1 - q0) := by
    intro x i
    show (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if getBit x i then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hPbias : ∀ (lam : Fin n → ℝ) (k : ℝ) (i : Fin n),
      bias lam k i = ENNReal.ofReal q0 ∨ bias lam k i = ENNReal.ofReal (1 - q0) := by
    intro lam k i
    show (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _ ∨
      (if rank lam i < k then ENNReal.ofReal (1 - q0) else ENNReal.ofReal q0) = _
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  -- every next query is the per-bit sampler with a draw-independent rate vector in {q, 1-q}
  have hstruct : ∀ (S : Alg2State n) (f : ℝ), ∃ P : Fin n → ENNReal,
      (∀ i, P i = ENNReal.ofReal q0 ∨ P i = ENNReal.ofReal (1 - q0)) ∧
      ∀ u, algorithm2_query n (algorithm2_step n (u, S, f)) = rand_bits_of_rand2_vec n P u := by
    intro S f
    obtain ⟨q, b, lam, k, g, pf, t, fd⟩ := S
    cases b
    · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl, fun u => by rw [hs_init]; rfl⟩
    · cases fd
      · by_cases h1 : f ≥ 0
        · exact ⟨refB q, hPref q, fun u => by rw [hs_walk, if_pos h1]; rfl⟩
        · by_cases h2 : mis q lam k = 0
          · by_cases h3 : k < (n:ℝ)
            · exact ⟨bias lam (k + 1), hPbias lam (k + 1),
                fun u => by rw [hs_walk, if_neg h1, if_pos h2, if_pos h3]; rfl⟩
            · exact ⟨fun _ => ENNReal.ofReal q0, fun i => Or.inl rfl,
                fun u => by rw [hs_walk, if_neg h1, if_pos h2, if_neg h3]; rfl⟩
          · exact ⟨bias lam k, hPbias lam k, fun u => by rw [hs_walk, if_neg h1, if_neg h2]; rfl⟩
      · exact ⟨refB t, hPref t, fun u => by rw [hs_found]; rfl⟩
  intro t s _
  obtain ⟨P, hP, hq⟩ := hstruct s ((problemClass n).F z (algorithm2_query n s))
  have hset : {ω | rand (t+1) ω ∈ Jump2 n z s}
      = {ω | rand_bits_of_rand2_vec n P (rand (t+1) ω) = ystar} := by
    ext ω
    show algorithm2_query n (algorithm2_step n (rand (t+1) ω, s,
        (problemClass n).F z (algorithm2_query n s))) = ystar ↔ _
    rw [hq]
    try exact Iff.rfl
  have hps : ∀ i, (P i).toReal ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    rcases hP i with h | h <;> rw [h]
    · rw [htq0]; constructor <;> linarith
    · rw [htq1]; constructor <;> linarith
  rw [hset, prob_rand_bits_vec_of_unif3_toReal n P hps rand h_rand (t+1) ystar]
  unfold pj2
  rw [show (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)
      = ∏ i : Fin n, (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) by simp]
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    have hq0' : q0 = 1 / (((n:ℝ) + 1) * ((n:ℝ) + 1)) := rfl
    rw [← hq0']
    rcases hP i with h | h <;> rw [h] <;> split_ifs
    · rw [htq0]
    · rw [htq0]; linarith
    · rw [htq1]; linarith
    · rw [htq1]; linarith

-- ==================== Stage 27 ====================

theorem algorithm2_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm2 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε2 n) * (pGood2 n)) := by
  apply runtime_bbalg_of_combinatorial_natural
      fm prob_meas rand
      h_rand.1
      h_rand.2.1
      (problemClass n) z (algorithm2 n) (potential2 n)
      (ε2 n) (pGood2 n)
      (eps2_pos n n_gt_two) (pGood2_pos n n_gt_two)
      (Good2 n z) (Worsen2 n z) (BigWorsen2 n z) (Jump2 n z)
      (ms_Good2 n z) (ms_Worsen2 n z) (ms_BigWorsen2 n z) (ms_Jump2 n z)
  apply Good2_improves n n_gt_two
  apply Worsen2_worsens n n_gt_two
  apply BigWorsen2_bigworsens n n_gt_two
  apply Jump2_jumps n n_gt_two
  apply pj2_pos n n_gt_two
  apply pj2_lt_one n n_gt_two
  apply Good2_mass n n_gt_two z rand h_rand
  apply Worsen2_mass n n_gt_two z rand h_rand
  apply BigWorsen2_mass n n_gt_two z rand h_rand
  apply Jump2_mass n n_gt_two z rand h_rand