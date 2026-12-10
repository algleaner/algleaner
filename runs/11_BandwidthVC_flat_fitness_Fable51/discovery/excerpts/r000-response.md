```lean4
/- DESIGN-LOCK FORM — generation 1 (algorithm1 = "PROBE-AND-SOLVE": learn the hidden graph from
   cover/non-cover fitness thresholds, then query a minimum cover of the learned graph; every query
   is a full-support per-bit-biased draw concentrated on a deterministic PLAN point).

════════════════════════════════════════════════════════════════════════════════════════════
PRELIMINARY FIELDS
════════════════════════════════════════════════════════════════════════════════════════════
0's step rule, in one sentence:
  algorithm0 draws nextQuery := rand_bits_of_rand2 n (1/2) rand, unbiased and independent of the
  state, and only keeps (bestSoFar, bestFitness) as bookkeeping that the draw never reads.

WHERE 0 LOSES ε·p (most important field):
  Everywhere, and structurally: D(state,f) is the uniform distribution at EVERY reachable state, so
  the probability that the next query is an optimum is (#optima)·2⁻ⁿ ≥ 2⁻ⁿ regardless of how much
  the run has learned — the fitness values it has seen (which reveal, for a probe x, whether x is a
  cover) are discarded. In particular 0 never exploits that on THIS class a single query
  `all-ones minus {a,b}` reveals whether {a,b} is an edge (F < -n ⇔ non-cover ⇔ edge), so with
  ≈ k·n queries the whole hidden graph is known and the optimum is COMPUTABLE, no search needed.

THE CHANGE that raises ε·p at exactly that state:
  Add a [LEARNED] adjacency table adj : Fin n → Fin n → Bool and a plan counter t : ℕ. The step
  records, from the observed fitness f of the probe `all-ones minus {a_t, b_t}`, the Bool
  `if f < -n then true else false` into adj a_t b_t, and advances t. After K := n * bandwidthBound
  probes the plan point becomes solvePoint adj := a cover of the learned graph of minimum onemax,
  which is a minimum vertex cover of z (vc_optimality). nextQuery is a full-support per-bit draw
  with bias n/(n+1) on the plan's 1-bits and 1/(n+1) on its 0-bits, so it EQUALS the plan with
  probability (n/(n+1))^n ≥ 1/4 at EVERY state. A potential counting remaining plan steps then
  drops by ≥ 1/(2K+2) with probability ≥ 1/4 at every non-optimal reachable state.

WHAT YOU KEEP FROM 0, AND WHAT YOU REDESIGN:
  KEPT: the black-box interface (query = state.1 = nextQuery), the fact that the draw IS the query
  (so P3's seed is x itself, as for 0), and the invertible sampler family (rand_bits_of_rand2_vec,
  inverted by rand_inverse_vec) — from this I inherit the SHAPE of O1 and O2 (a full-support
  invertible draw), though the bias < 1 bound is re-argued for my bias vector (clamped by
  construction: entries are exactly 1/(n+1) or n/(n+1), Stage 2 CASE A, no reachability needed).
  REDESIGNED (all three): STATE LAYOUT — drop (isInitialised, bestSoFar, bestFitness); add
  (t : ℕ, adj : Fin n → Fin n → Bool); QUERY SHAPE — per-bit biased draw around a deterministic
  plan point instead of an unbiased draw; UPDATE RULE — a fitness-THRESHOLD test `f < -n`
  recorded into a table, instead of a fitness COMPARISON with a stored best. O3 and O4 are new
  and argued below, not inherited.

EXPECTED EFFECT on ε·p (order of magnitude):
  2⁻ⁿ (0, at every state)  →  Θ(1/(k·n)) at the WORST reachable non-optimal state (ε ≈ 1/(2kn),
  p ≥ 1/4, uniform over states). Runtime 4/(ε·p) = O(k·n) queries — a fixed-parameter bound.

════════════════════════════════════════════════════════════════════════════════════════════
ALTERNATIVES CONSIDERED (a different structural element each)
════════════════════════════════════════════════════════════════════════════════════════════
 (A) Reference point + XOR: keep 0's (best, fbest), query := xorBitstring best (rand_bits_of_rand2 n
     (1/n) rand), elitist selection ((1+1)-EA shape). REJECTED at O5: worst-case p is n^{-Θ(n)}.
     Witness: k = 1 (a path 0—1—…—(n-1), n odd). best = complement of the maximal independent set
     {0, 3, 5, 7, …, n-4, n-1} is a MINIMAL cover of size (n+1)/2 + 1, not minimum; the unique
     maximum independent set is the even vertices, so the ONLY strictly improving move changes
     Θ(n) bits (all of 3→2, 5→4, …). Any fitness-gap potential needs a strict improvement of best,
     whose probability is n^{-Θ(n)} < 2⁻ⁿ there — WORSE than 0 at that state, so Stage 10c fails.
 (B) PBIL-style learned bias vector ps : Fin n → ENNReal nudged toward better samples. REJECTED:
     same local-optimum trap as (A) plus a non-empty Worsen set (the vector can regress), i.e.
     strictly harder to certify than (A) with no gain at the worst state.
 (C) PROBE-AND-SOLVE (chosen): the learned component is an INSTANCE MODEL (adj), the query is a
     noisy copy of a deterministic plan. It is the only one of the three whose one-step improvement
     probability is a CONSTANT at every reachable non-optimal state, which is exactly what F1 demands.

════════════════════════════════════════════════════════════════════════════════════════════
DESIGN-LOCK
════════════════════════════════════════════════════════════════════════════════════════════
STATE tuple + meaning of each component:
  abbrev Alg1State (n : PNat) := Bitstring n × ℕ × (Fin n → Fin n → Bool)
    -- (nextQuery, t, adj)
    -- nextQuery : the query to be evaluated next (query reads it).
    -- t   [LEARNED] : number of COMPLETED plan steps, 0 ≤ t ≤ K := n * bandwidthBound. It advances
    --                only when the evaluated query equalled the plan point; it selects which pair
    --                is probed next and when to switch to the solve phase, so D depends on it.
    -- adj [LEARNED] : learned adjacency table; adj a b is set, from the observed fitness of the probe
    --                for pair (a,b), to `if f < -n then true else false` (= "x is not a cover" =
    --                "{a,b} is an edge"). Only entries with a < b ≤ a + bandwidthBound are ever
    --                written; all others stay false. D depends on it through solvePoint.
  Auxiliary (all TERM-MODE, no tactics):
    def probeA (t : ℕ) : ℕ := t / bandwidthBound
    def probeB (t : ℕ) : ℕ := t / bandwidthBound + 1 + t % bandwidthBound
    def probePoint (n : PNat) (t : ℕ) : Bitstring n :=
      bitstring_ofFn (fun i => if (i:ℕ) = probeA t then false else if (i:ℕ) = probeB t then false else true)
      -- all-ones with vertices a_t, b_t removed (if b_t ≥ n only a_t is removed: a harmless no-op probe)
    def coverAdj (n : PNat) (adj : Fin n → Fin n → Bool) (x : Bitstring n) : Prop :=
      ∀ u v : Fin n, adj u v = true → getBit x u = true ∨ getBit x v = true
    lemma solvePoint_exists (n) (adj) : ∃ x, coverAdj n adj x ∧ ∀ y, coverAdj n adj y → onemax x ≤ onemax y
      -- (proved by tactics: Nat.find on the onemax value, witness all_ones_bitstring n; a lemma, not a definition)
    noncomputable def solvePoint (n : PNat) (adj) : Bitstring n := Classical.choose (solvePoint_exists n adj)
    noncomputable def plan (n : PNat) (t : ℕ) (adj) : Bitstring n :=
      if t < n * bandwidthBound then probePoint n t else solvePoint n adj
    def biasVec (n : PNat) (y : Bitstring n) : Fin n → ENNReal :=
      fun i => if getBit y i then (n:ENNReal) / ((n:ENNReal) + 1) else (1:ENNReal) / ((n:ENNReal) + 1)

query expression (a function of the state):
  def algorithm1_query (n : PNat) (state : Alg1State n) : Bitstring n := state.1

init expression:
  def algorithm1_init (n : PNat) (rand : ℕ → Set.Icc (0:ℝ) 1) : Alg1State n :=
    let adj0 : Fin n → Fin n → Bool := fun _ _ => false
    (rand_bits_of_rand2_vec n (biasVec n (plan n 0 adj0)) rand, 0, adj0)

step expression for nextQuery (and the selection/update rule):
  def algorithm1_step (n : PNat) (p : (ℕ → Set.Icc (0:ℝ) 1) × Alg1State n × ℝ) : Alg1State n :=
    let (rand, state, f) := p
    let (q, t, adj) := state
    let isEdge : Bool := if f < -(n:ℝ) then true else false          -- "q is NOT a cover"
    let hit : Bool := if q = plan n t adj then true else false          -- did the draw follow the plan?
    let t' : ℕ := if hit then (if t < n * bandwidthBound then t + 1 else t) else t
    let adj' : Fin n → Fin n → Bool :=
      if hit then
        (if t < n * bandwidthBound then
          (fun u v => if (u:ℕ) = probeA t then (if (v:ℕ) = probeB t then isEdge else adj u v) else adj u v)
        else adj)
      else adj
    (rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) rand, t', adj')
  -- Guards are atomic (one ℝ `<`, one Bitstring `=`, ℕ `<`, ℕ `=`), positive, no `¬`, no match.
  -- No elitist best is kept: the "selection" is the deterministic plan advance; a query that
  -- deviated from the plan (hit = false) changes nothing and the same plan point is re-drawn.
  -- Measurability plan (Stage 1c): the map (hit, isEdge, t, adj) ↦ (t', adj') is a function OUT OF
  -- the countable type Bool × Bool × ℕ × (Fin n → Fin n → Bool), closed by measurable_of_countable;
  -- hit is Measurable.ite_eq_countable, isEdge is Measurable.ite_lt, the sampler leaf is
  -- measurable_rand_bits_of_rand2_vec_joint with hf := (measurable_of_countable _).comp ….

P1 non-injective query — a concrete witnessing pair of states:
  s₁ := (all_ones_bitstring n, 0, fun _ _ => false)
  s₂ := (all_ones_bitstring n, 1, fun _ _ => false)
  algorithm1_query n s₁ = all_ones_bitstring n = algorithm1_query n s₂, and s₁ ≠ s₂ via
  `ne_of_apply_ne (fun s => s.2.1) (by norm_num : (0:ℕ) ≠ 1)`.

P2 not-random-search — why nextQuery ≠ rand_bits_of_rand2 n (1/2) rand:
  nextQuery = rand_bits_of_rand2_vec n (biasVec n y) rand with every entry of biasVec n y equal to
  1/(n+1) or n/(n+1); for 2 < n neither is 1/2 (one_div_succ_ne_half n h, and n/(n+1) = 1 - 1/(n+1)
  ≠ 1/2 likewise). A rand with (rand i : ℝ) = 2/5 for all i gives all_ones under 1/2 but false at
  every 0-bit of y under 1/(n+1) ≤ 1/4 < 2/5; at the initial state y = plan n 0 adj0 has a 0-bit
  (vertex 0) when bandwidthBound > 0, and when bandwidthBound = 0, y = all_zeros so every bit differs.

P3 completeness1 (O1):
  nextQuery as a function of rand:  rand ↦ rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) rand,
  with (t', adj') the deterministic functions of (state, f) above. The draw IS the query, so the
  seed for an arbitrary target x is S := x, i.e. rand := rand_of_bitstring n x. Chain:
    algorithm1_query n (algorithm1_step n (rand_of_bitstring n x, state, f))
      = rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) (rand_of_bitstring n x)     -- unfold; simp only []
      = x                                                                                 -- rand_inverse_vec n _ hlt x
  where hlt : ∀ i, biasVec n (plan n t' adj') i < 1 holds for EVERY state (Stage 2 CASE A, no
  reachability): each entry is (1:ENNReal)/(n+1) < 1 (one_div_succ_lt_one n) or
  (n:ENNReal)/(n+1) < 1 (enn_real_ratio_lt_one (Nat.lt_succ_self n) after casting), split by
  `split_ifs`.

P4 non-absorbing — for EVERY state and fitness f, two rands giving distinct next queries:
  rand₁ := rand_of_bitstring n (all_zeros_bitstring n), rand₂ := rand_of_bitstring n (all_ones_bitstring n).
  By the P3 chain (bias < 1 at every state) the next queries are all_zeros_bitstring n and
  all_ones_bitstring n respectively, distinct by all_ones_ne_all_zeros n. Holds at every state,
  reachable or not.

P5 adaptive — which fitness comparison changes the next state:
  `f < -(n:ℝ)` (the cover/non-cover threshold, decide (F z x < -n) ⇔ x is not a cover). Its value
  is written into adj (probeA t) (probeB t) whenever hit = true and t < K, and the next draw's bias
  vector biasVec n (plan n t' adj') reads adj' through solvePoint (and t' through probePoint).

DRIFT STORY (qualitative):
  what the potential should MEASURE:
    "how many plan steps remain before the plan point is a minimum cover, plus whether the current
    query is off-plan", normalised to [0,1] and forced to 0 exactly when the current query is
    fitness-maximal. Concretely (Stage 9a/9b will fix the form):
      g z s := if is_optimal (query s) (F z) then 0
               else (2 * (K - t) + (if q = plan n t adj then 0 else 1) + 1) / (2K + 2),   K := n * bandwidthBound.
    It is ≥ 1/(2K+2) > 0 off the optimum, ≤ 1 (reachable states have t ≤ K), and takes the
    intermediate values needed at Stage 9d (e.g. on problemWitness with k = 0: K = 0, g ∈ {0, 1/2, 1}).
  which STATE COMPONENT the potential should read (must be [LEARNED]):
    t (remaining plan steps K - t) and, through the on-plan indicator q = plan n t adj, adj.
  update statement — how the [LEARNED] components change with f each step:
    If the evaluated query q equalled plan n t adj and t < K: adj a_t b_t := (f < -n), t := t+1.
    Otherwise (off-plan draw, or solve phase) nothing changes and the same plan point is re-drawn.
    Every reachable state satisfies the invariant (proved by induction on ReachableWith, fitness pinned
    to the true F z): t ≤ K, adj a b = z.val.G.Adj a b for every recorded pair (a < b ≤ a + k with
    index a*k + (b-a-1) < t), and adj a b = false otherwise; with vc_no_edge_far this makes
    coverAdj n adj x ↔ isCover n bandwidthBound z.val x at t = K, so solvePoint adj is a minimum
    cover, hence fitness-maximal by vc_optimality.
  drift story — why the next query is more likely to improve the potential than a uniform draw:
    Good s := { u | rand_bits_of_rand2_vec n (biasVec n (plan n t' adj')) u = plan n t' adj' }, the
    draws that FOLLOW the plan. Its mass is ∏ᵢ n/(n+1) = (n/(n+1))^n ≥ 1/4 at EVERY state
    (prob_rand_bits_vec_of_unif3_toReal; (1+1/n)^n ≤ e < 3 < 4). On such a draw: if s was on-plan
    with t < K, t rises by 1 and the indicator stays 0, so g drops by 2/(2K+2); if s was off-plan,
    the indicator drops 1 → 0, so g drops by 1/(2K+2); an on-plan state with t = K is already
    optimal (g = 0). So ε ≈ 1/(2K+2), p ≈ 1/4, i.e. ε·p = Θ(1/(k·n)) versus 2⁻ⁿ for 0 — and
    g NEVER increases from a reachable non-optimal state (t is non-decreasing; when t does not move,
    adj and the plan do not move and the indicator was already 1), so Worsen s = BigWorsen s = ∅
    and the worsens/bigworsens obligations are one `absurd` each. Jump s := { u | draw = x⋆ } for a
    fixed optimum x⋆ of z (exists by finiteness; e.g. solvePoint of the true adjacency); its mass is
    ≥ (1/(n+1))^n =: pj > 0 at every state (bias entries lie in [1/(n+1), n/(n+1)]), and it lands
    on g = 0 in one step since the new query is x⋆. Expected runtime ≤ 4/(ε·p) = 16·(2K+2)
    = 32·bandwidthBound·n + 32 queries.
  what could make it FAIL — where the argument is weakest (for my successor: this is "WHERE 1 LOSES ε·p"):
    · ε is the small constant: the potential moves by only 1/(2K+2) per step because ONE pair is
      learned per query. The bottleneck is the probing phase: K = n·k queries are spent even on
      instances (e.g. the edgeless witness with large k) whose optimum is one query away, and when
      k ≥ n most probes are no-op pairs with b_t ≥ n. A successor should raise ε by learning several
      pairs per query (e.g. remove a whole independent set of pairs at once and use the onemax
      arithmetic of F to decode), or by skipping pairs the bandwidth makes impossible, or by an
      adaptive schedule that stops probing early when the learned graph already certifies optimality.
    · p = 1/4 is lost to the full-support noise (1/(n+1) per bit) that O1/jump force; a bias closer
      to 1 (e.g. 1 - 1/n²) raises p toward 1 but shrinks pj — pj does not enter 4/(ε·p), so that
      trade is free in the bound but changes the ENNReal lemmas needed.
    · The whole certificate rests on the correctness invariant of adj under ReachableWith (fitness
      pinned to the true F z) and on solvePoint's optimality via vc_optimality/vc_isCover_iff/
      vc_no_edge_far; a probe whose two removed vertices are the SAME (never happens here since
      b_t ≥ a_t + 1) or an off-by-one in probeA/probeB would silently learn the wrong graph and make
      the t = K state non-optimal with g > 0, breaking p_mass there. Stage 10a must quantify exactly
      the off-plan state and the t = K state.
-/
```
