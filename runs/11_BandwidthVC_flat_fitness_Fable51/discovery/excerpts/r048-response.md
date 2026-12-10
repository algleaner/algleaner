```lean4
Notation: state s = (q, t, adj); L := 2·n·(k+1) is the plan length (k = bandwidthBound);
tbar := min t L (natural subtraction `L - t` already gives L - tbar); OPT(q) := ∀ y, F z y ≤ F z q
(= is_optimal (query s) (F z)); ONPLAN := (q = Alg1State.plan n t adj).

════════════════════════════ CANDIDATE #1 — schedule progress + on-plan indicator ════════════════════════════
  g z s = if OPT(q) then 0 else (2·(L - t) + (if ONPLAN then 0 else 1) + 1) / (2·L + 2)
  state components read: q (the query), t [LEARNED], adj [LEARNED] (through the plan point in ONPLAN).
  R1 OPT-IFF: g z s ≤ 0 exactly when q is fitness-maximal.
     (→) if g ≤ 0 and q were not optimal, the else-branch is ≥ 1/(2L+2) > 0 — contradiction.
     (←) if q is optimal the `if` returns 0. Both directions hold for EVERY s of the type and every n
     (no reachability, no 2 < n): the zero set is literally cut out by OPT(q) on the QUERY component.
  R2 BOUNDS: 0 ≤ g since both branches are ≥ 0; g ≤ 1 since L - t ≤ L and the indicator ≤ 1 give a
     numerator ≤ 2L + 2. No fitness-range fact is needed (normalisation is by the schedule length).
  R3 MEASURABILITY STYLE: `if OPT(q) then 0 else (2*(L - t) + (if q = plan n t adj then 0 else 1) + 1)
     / (2*L + 2)` — atomic guards (a decidable Prop on q; an equality of two countable-type terms), ℕ
     arithmetic cast to ℝ. Moreover Alg1State n is Countable with MeasurableSingletonClass, so
     `measurable_of_countable` closes `Measurable (g z)` outright, whatever the leaf shapes.
  R4 DRIFT: the on-plan draws Good s := {u | draw(biasVec (plan t' adj')) u = plan t' adj'} have mass
     ∏ n/(n+1) = (n/(n+1))^n ≥ 1/4 at EVERY state. From a reachable non-optimal state: if the evaluated
     q was on-plan with t < L, t advances (numerator −2) and the draw is on-plan (indicator stays 0):
     drop 2/(2L+2); if q was off-plan, t stays, indicator 1 → 0: drop 1/(2L+2); "on-plan with t ≥ L"
     is impossible for a reachable NON-optimal state, because at t = L every window pair is recorded
     correctly (fitness pinned by ReachableWith) and solvePoint adj is then a minimum cover, i.e.
     optimal (vc_optimality). So ε ≈ 1/(2L+2) = Θ(1/(k·n)) with p ≈ 1/4 — versus 2⁻ⁿ for algorithm0.
     Never increases from a reachable non-optimal state (t non-decreasing; when t is stuck the plan is
     unchanged and the indicator was already 1): Worsen = BigWorsen = ∅. Jump s := draws producing one
     fixed optimum x⋆ of z, mass ≥ (1/(n+1))^n > 0 at every state, lands on g = 0.
  R5 FINE-GRAINED: on problemWitness (edgeless, optimum = all_zeros) the state
     (all_ones_bitstring n, 1, fun _ _ => false) has a non-optimal query (F = -n < 0) that is off-plan
     (plan 1 = solvePoint = all_zeros ≠ all_ones), so g = (2(L-1) + 1 + 1)/(2L+2) = 2L/(2L+2) ∈ (0,1)
     for every n ≥ 1 (L ≥ 2). Also (plan 0 adj0, 0, adj0) gives (2L+1)/(2L+2) once n ≥ 3.

════════════════════════════ CANDIDATE #2 — normalised fitness gap of the query ════════════════════════════
  Critique of #1: it never reads the fitness VALUE of the query, only whether it is optimal, so a lucky
  early cover is not rewarded and ε is the small constant 1/(2L+2); and it depends on solvePoint's
  optimality invariant to exclude the "on-plan at t = L" case.
  g z s = (Fmax z - F z q) / (2·n)      where Fmax z := the maximum of F z over Bitstring n
                                       (exists: finite type; = -(minimum cover size) by vc_optimality)
  state components read: q only (no [LEARNED] component — already suspicious for the gate).
  R1: (→) g ≤ 0 ⇔ Fmax ≤ F z q ⇔ q maximal; (←) same equivalence. Holds for all s, n.
  R2: vc_F_lb/vc_F_ub give F ∈ [-2n, 0] and Fmax ∈ [-n, 0] (vc_optimal_ge), so 0 ≤ gap ≤ 2n.
  R3: `(Fmax z - F z s.1) / (2*n)` — real arithmetic of a projection; measurable_of_countable anyway.
  R4: FAILS. The next query is a fresh full-support draw; an off-plan draw (probability up to 3/4) is
     typically a worse point, so g INCREASES with probability Ω(1) at every state, i.e. μ(Worsen s) is
     a constant while p ≤ 1 — the `q_mass ≤ p/2` obligation (F3) is false. The [LEARNED] components do
     not drive this g down at all: it is a different design's potential.
  R5: intermediate values exist (F = -1 on the witness at flipBit all_zeros 0 gives g = 1/(2n)) — moot.

════════════════════════════ CANDIDATE #3 — pure schedule counter ════════════════════════════
  Critique of #2: the query's fitness is not something the step controls (the step controls the PLAN
  and the draw is noisy), so any potential built on the query's fitness has non-empty Worsen with
  constant mass. Return to schedule progress but drop #1's indicator to simplify the 10f case split.
  g z s = if OPT(q) then 0 else (L - t + 1) / (L + 1)
  state components read: q, t [LEARNED].
  R1: as for #1 — zero set is exactly OPT(q) (else-branch ≥ 1/(L+1) > 0). R2: numerator ≤ L + 1. R3:
  same style as #1 (even simpler). R5: (all_ones, 1, adj0) on the witness gives L/(L+1) ∈ (0,1).
  R4: FAILS F1. At a reachable state whose query is OFF-plan (a deviated draw, probability ≤ 3/4 per
     step, so such states are reachable with positive probability), the step does not advance t
     whatever u is, so NO draw decreases g by any ε > 0: p_mass demands p ≤ μ(Good s) at that state
     and forces p = 0. The indicator in #1 is exactly the repair: it makes the return to the plan
     (probability ≥ 1/4) count as progress of one half-step.

════════════════════════════ RANKED SHORTLIST (passes R1–R5) ════════════════════════════
  1. CANDIDATE #1 — g z s = if OPT(q) then 0 else (2·(L - t) + (if q = plan n t adj then 0 else 1) + 1)
     / (2·L + 2). Only candidate passing all of R1–R5: zero set cut out on the query component; bounds
     by construction; term-mode `if`/ℕ-arithmetic (and measurable_of_countable on a countable state);
     uniform drop ≥ 1/(2L+2) with probability ≥ 1/4 at EVERY reachable non-optimal state, Worsen = ∅.
  (#2 rejected: Worsen has constant mass, F3 false. #3 rejected: no improving draw at off-plan states,
   F1 false. Neither is retained.)
```
