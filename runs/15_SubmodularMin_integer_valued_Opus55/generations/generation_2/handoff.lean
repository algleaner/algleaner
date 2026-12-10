-- Copyright 2023-2026 Per Kristian Lehre (AlgLeaner contributions)
-- SPDX-License-Identifier: Apache-2.0
-- Release header added 2026-12-10; provenance is recorded in NOTICE and the run documentation.
-- The recorded Lean source below is unchanged by this header.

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

-- @from_generation_2: Alg2State,algorithm2_query,algorithm2_init,algorithm2_step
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

-- @from_generation_2: ε2,pGood2,pj2
noncomputable def ε2  (n : PNat) : ℝ :=
  1 / (3 * ((n:ℝ) * (n:ℝ)) * ((rangeBound n : ℝ) * (rangeBound n : ℝ)) * ((n:ℝ) + 2))

noncomputable def pGood2  (n : PNat) : ℝ := 3 / 4

noncomputable def pj2 (n : PNat) : ℝ := (1 / (((n:ℝ) + 1) * ((n:ℝ) + 1))) ^ (n:ℕ)