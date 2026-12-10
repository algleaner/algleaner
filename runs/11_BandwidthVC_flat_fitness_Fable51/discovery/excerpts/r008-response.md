DESIGN FAILURE (one sentence): the fitness f only changes the table `adj`, and the query reads `adj`
only through `solvePoint` at the END of the probe schedule (`t ≥ n·k`), so the influence of f on a
query is never visible two steps later — the last probe pair (a = n-1, b = n+k-1 ≥ n) is a no-op and
for k = 0 the step ignores f entirely — hence no witness exists and the lemma is FALSE for this
design. The fix for the next Stage 0 is structural: interleave a `solvePoint adj` query after EVERY
probe (probe at even t, solve at odd t, schedule length 2·n·(k+1)), so the bit recorded at step t is
already read by the query at step t+1. Best effort below is the bare stub, since no sub-goal of a
false statement is provable.

```lean4
lemma algorithm1_adaptiveness (n : PNat) (n_gt_two : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f))
    := by sorry

private def _adaptiveness_tc (n : PNat) (h : 2 < n) :
    ∃ state : Alg1State n,
    ReachableState (algorithm1_init n) (algorithm1_step n) state ∧
    ∃ rand rand' : (ℕ → Set.Icc (0:ℝ) 1), ∃ f1 f2 f : ℝ,
      algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f1), f))
      ≠ algorithm1_query n (algorithm1_step n (rand', algorithm1_step n (rand, state, f2), f)) :=
  algorithm1_adaptiveness n h
```
