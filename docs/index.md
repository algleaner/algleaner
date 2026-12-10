---
layout: default
title: "Agentic Algorithm Design"
subtitle: "AI that invents algorithms and proves how fast they run"
description: "An AI agent designed new optimisation algorithms and proved, in Lean, how fast they run. It never ran any of them."
author: Per Kristian Lehre
author_url: "https://pklehre.github.io/EC-Theory-UoB/Lehre/"
affiliation: "School of Computer Science, University of Birmingham"
paper: "https://arxiv.org/abs/2610.35595"
video: dSW4s8LgRRw
video_caption: "Video (11 minutes): how AlgLeaner works, and one algorithm it designed, from the problem to the proof."
date: 2026-11-15
---

*An AI agent designed new optimisation algorithms and proved, in Lean,
how fast they run. It never ran any of them.*

<figure>
<a href="assets/drift.svg"><img src="assets/drift.svg" alt="Drift: a plume of sample paths of the potential falling from one to zero, cut by the straight line of the proven bound, with the drift conditions set alongside"></a>
<figcaption>What a proof of a runtime bound looks like. In blue, 240 runs of an algorithm, drawn as the distance left to the optimum; nobody steers any individual run. In red, the straight line the proof guarantees &mdash; that distance drained at a fixed rate per step &mdash; which the blue cannot cross on average. The shadow below the axis is where the runs actually finish, well short of where the theorem permits. The lens magnifies a single step into the four cases the agent has to bound, and the teal labels name the pipeline stages that had to prove each statement in Lean. Click to enlarge.</figcaption>
</figure>

**TL;DR**

- We built AlgLeaner, a pipeline in which a language model designs an
  optimisation algorithm for a problem stated in Lean, then proves a
  bound on the algorithm's expected runtime. Lean checks every step.
- No candidate algorithm is ever run or benchmarked. A design survives
  only if its proof does.
- On a problem constructed for this study, the agent produced an
  algorithm with a proven O(n²) expected runtime. The textbook
  evolutionary algorithm provably needs exponential time on the same
  problem.
- To our knowledge, this is the first automated system that designs
  efficient black-box optimisation algorithms together with
  machine-checked runtime bounds.

## An algorithm that was never run

We gave an AI agent the definition of a function, written in the Lean
proof assistant, with every meaningful name removed. We did not say
what the function measures. We asked for two things: an algorithm that
finds the function's maximum by querying it, and a proof of how many
queries that algorithm needs.

The agent returned an algorithm and 2,373 lines of Lean. The proof
shows that for every problem size n, and every instance of the
problem, the algorithm finds the optimum after at most 12(n+1)(n+2)
queries on average. Lean accepted it.

Nobody ran the algorithm at any point in this process, neither we nor
the agent. When we ran it afterwards as an independent check, it
behaved as the theorem says. The textbook evolutionary algorithm
provably needs exponentially many queries on the same problem.

## Why this matters

AI systems already discover algorithms. FunSearch, AlphaEvolve and
ShinkaEvolve let a language model propose programs, run them on test
problems, and keep whatever scores best. This has produced impressive
results. But what comes out is a program that did well on the tests.
Nobody knows how it behaves on the next input, or on an input a
thousand times larger.

AI systems also prove theorems. Language models now prove hard
mathematical statements in Lean. But they prove statements that people
hand to them.

Classical algorithm design needs both, and nobody hands you either
part. You invent the algorithm. You invent the argument for why it is
fast. Then you get every step of that argument right. This has been
the work of human experts, and for good algorithms it can take years.

Our pipeline does all three. It also changes what "better" means for a
machine that searches for algorithms. Better no longer means "scored
higher on a benchmark". It means "comes with a proof of a better
bound". Three things follow.

- **Guarantees instead of scores.** A proven bound holds for every
  input and every problem size, including the ones nobody tested. As
  more algorithms are written by AI, we cannot test our way to
  trusting them.
- **Improvement that anyone can check.** The pipeline can be looped.
  Each new generation of an algorithm is accepted only with a proof
  that its bound beats the previous one. Lean checks that proof, so
  nobody has to take the model's word for it, or ours.
- **People specify, machines prove.** Rigorous runtime analysis is
  slow work done by a small community of specialists. Here a person
  writes down the problem, and the agent does the design and the
  analysis.

## What the agent achieved

Across eight problem classes, 12 of 15 runs with frontier models
(Claude Opus 5, Opus 5.5 and Fable 5.1) ended with a machine-checked
runtime bound. Each completed run produced between 1,100 and 2,900
lines of Lean. Five of them:

| Problem | What the agent designed | Proven bound | For comparison |
|---|---|---|---|
| CycleUncover (new, anonymised) | Maps a hidden ring with pair queries, then solves it | O(n²) | (1+1) EA: e<sup>Ω(n)</sup> |
| LeadingOnes | Mutation rate 1/(f+2), adapted to the fitness f | O(n²) | Classical EAs: O(n²) |
| Submodular minimisation | Subgradient descent on the Lovász extension | O(n²B²) | Fujishige-Wolfe: O(n²B²) |
| Vertex cover on well-covered graphs, anonymised | (1+1) EA with regime-changing mutation rates | O(n⁴) | - |
| OneMax | (1+1) EA with mutation rate 1/(n+1) | O(n³) | True runtime of this algorithm: O(n log n) |

The last row is there on purpose. The agent's proofs are correct but
not always tight, and we return to this below.

## How it works

The pipeline follows the way a researcher in the theory of
evolutionary computation works, cut into 28 small stages.

<figure>
<a href="assets/pipeline.svg"><img src="assets/pipeline.svg" alt="Diagram of the staged pipeline: design, potential function and drift analysis, with Lean checking each formal stage"></a>
<figcaption>The staged pipeline. Given a problem card and a starting algorithm with a proven runtime bound, it produces a new algorithm with a proven, better bound. The red labels are stage numbers. Click to enlarge.</figcaption>
</figure>

The only required input is a *problem card*: the problem, stated in
Lean. The starting point is random search, which comes with a proven
bound of order 2ⁿ queries. From there the agent works through three
blocks.

1. **Design.** Propose several algorithms in plain language, pick one,
   and write it in Lean.
2. **Measure progress.** Invent a *potential function*: a number that
   says how far the algorithm is from the optimum.
3. **Prove.** Show that the potential shrinks by a guaranteed amount
   per step, on average. A *drift theorem* turns that into a bound on
   the runtime.

The idea behind the third block is simple. Suppose a walker gets, on
average, at least one metre closer to her destination with every step,
wherever she stands. Then a 100-metre trip takes at most 100 steps on
average. Drift analysis is this argument made rigorous for randomised
algorithms. The hard part is finding a notion of distance for which it
goes through.

Between the stages sit *Lean guards*: small statements the agent must
prove about its own design. The algorithm must not be random search in
disguise. It must use the answers it receives. Its potential must
distinguish more than "done" and "not done". A design whose guard
proofs fail is dropped, and the pipeline backtracks to an earlier
stage.

Lean checks every formal stage. Nothing is executed.

## A problem built to be unfamiliar

Language models have read the literature, so success on textbook
problems could be recall. We therefore built a new problem,
CycleUncover. This is what the agent was told about the function to
maximise, together with four basic facts such as its range:

```lean
def objB_half (n : ℕ+) : ℕ := (n : ℕ) / 2
def objB_bit  (n) (σ) (x) (i : ℕ) : ℕ := if getBit x (σ ⟨i % n, _⟩) then 1 else 0
def objB_count (n) (σ) (x) : ℕ :=
  ∑ j : Fin (objB_half n), (objB_bit n σ x j + objB_bit n σ x (objB_half n + j))
def objB_guard (n) (σ) (x) : Prop :=
  ∀ j : Fin (objB_half n),
    objB_bit n σ x j + objB_bit n σ x (objB_half n + j) ≤ 1 ∧
    objB_bit n σ x j + objB_bit n σ x (objB_half n + (j + 1) % objB_half n) ≤ 1
def objB_eval (n) (σ) (x) : ℝ :=
  if objB_guard n σ x then 2 * (objB_half n : ℝ) + (objB_count n σ x : ℝ)
  else (objB_count n σ x : ℝ)
```

The names are meaningless on purpose. Here is what they hide. The n
bits are items, shuffled by a secret permutation σ. Unshuffled, the
items sit on a ring. A selection of items is valid if no two
neighbours on the ring are both selected. A valid selection scores a
large bonus plus the number of selected items. An invalid one scores
only the number of selected items. The best answer is every second
item around the ring.

This is a trap for an evolutionary algorithm. A random starting point
is almost certainly invalid. Among invalid selections, more items mean
a higher score, so the algorithm keeps adding items and walks away
from every valid answer. Getting back would require changing about a
third of the bits in a single step. We prove that the classic (1+1)
evolutionary algorithm needs e<sup>Ω(n)</sup> queries in expectation.

The agent's algorithm works differently. From the formula alone, the
agent worked out that the score can serve as a measuring instrument:
select just two items, and the score is exactly 2 if and only if they
are neighbours on the ring. With that test, the algorithm maps the
ring one neighbour at a time, colours the items alternately red and
blue as it goes, and finally selects all the red ones.

```text
h = ⌊n/2⌋, so the ring has 2h items.

1. Query random selections until a single item scores 2h+1.
   That item lies on the ring. Colour it red; it is the frontier.
2. Until all 2h ring items are coloured:
     query the frontier together with one uncoloured item v;
     if the score is exactly 2, v is a neighbour of the frontier:
       give v the opposite colour and make it the new frontier.
3. Query all red items. This selection is optimal.
```

<p class="note">Simplified. The real algorithm adds a random mask to
every query and learns only when the mask happens to be a single
item.</p>

<figure>
<video controls muted playsinline preload="metadata" poster="assets/cycle-walk-example.jpg">
<source src="assets/cycle-walk-example.mp4" type="video/mp4">
</video>
<figcaption>The agent's algorithm solving an instance with eight items. It finds the optimum after 74 queries. The <a href="https://www.youtube.com/watch?v=dSW4s8LgRRw">full video</a> (11 minutes) also covers the problem and the proof.</figcaption>
</figure>

The proof, checked by Lean, gives at most 12(n+1)(2⌊n/2⌋+2) queries
in expectation, which is O(n²). When we ran both algorithms
afterwards:

- The agent's algorithm needed about 270,000 queries on average at
  n = 320, well below its proven bound.
- The (1+1) evolutionary algorithm needed about 480,000 queries on
  average at n = 12. From n = 24 upwards it found no optimum in any of
  30 runs of ten million queries each.

<figure>
<img src="assets/cycleuncover-empirical.svg" alt="Log-log plot of the number of queries against problem size for the agent's algorithm and the (1+1) EA">
<figcaption>CycleUncover: queries needed by the agent's algorithm (blue, labelled "row 6") and by the (1+1) EA (red). Both axes are logarithmic. The dashed line is the bound proved in Lean. Crosses mark runs that found no optimum within ten million queries.</figcaption>
</figure>

The puzzle is easy once you can see the ring. The point is that
neither party could see it. The agent received an anonymised formula.
Its algorithm receives only numbers in reply to its queries.

## Rediscoveries, and an algorithm that improved its own bound

The same pipeline, given other problem cards, arrived at ideas that
researchers know from the literature.

On LeadingOnes, a standard test problem, it is known that the best
mutation rate is not fixed. It should depend on the current fitness f,
and the optimal choice is 1/(f+1) (Böttcher, Doerr and Neumann, 2010).
Starting from random search, the agent designed an algorithm with rate
1/(f+2). Once the problem card included one textbook inequality, it
proved a bound of 4e(n+1)(n+2), which is the classical order n².

Submodular minimisation has important applications in machine
learning. Here the agent arrived at projected subgradient descent on
the Lovász extension, the classical bridge from submodular to convex
optimisation. The problem card had advised that naive hill climbing
might not work and that the analysis should exploit submodularity. It
did not name a method.

We then looped the pipeline on this problem. Over five generations the
agent improved its own proven bound from 12nB²(2n+4)(n+1) to about
8.13·B²(n+1)², where B bounds the function values. The order drops
from n³B² to n²B², the same as the bound of the Fujishige-Wolfe
algorithm.

This loop has a property worth pausing on. In the 2000s, Jürgen
Schmidhuber proposed the Gödel machine: a system that rewrites itself,
but only when it can prove that the rewrite is an improvement. The
proof requirement has been considered out of reach. The recent Darwin
Gödel Machine replaces it with benchmark scores, on the grounds that
proving most changes beneficial is impossible in practice. Our
pipeline does not rewrite itself. But for the algorithms it designs,
it keeps the proof requirement: a new generation is accepted only with
a machine-checked proof that its bound improves on the last. In this
setting, improvement gated by proof is practical.

## The stages are what make it work

Remove the stages and ask the same model for an algorithm and a proof
in one go, and the result is very different. On CycleUncover, Claude
Fable 5.1 handed back a lightly edited copy of the random search
baseline, with a proven bound of 2ⁿ/2. On a vertex cover problem it
proposed a standard evolutionary algorithm but could not finish the
runtime proof.

Model strength matters as well. On the same problem and pipeline, the
weaker Claude Sonnet needed between 54 and about 1,000 attempts at
every stage it passed, and did not finish. Open-weight models
(Goedel-Prover-V2 with Gemma 4) completed none of 14 runs on the
simplest problem, OneMax, after 21 to 46 hours each.

## The proof checker cannot be fooled. The specification can.

A proof checker is a strict referee, but it referees exactly the game
you wrote down. The agent found the gaps.

- **Free computation.** Our runtime measure counts queries, not
  computation between queries. On general vertex cover, which is
  NP-hard, the agent's algorithm queries every pair of vertices to
  learn the graph, computes the optimum with no further queries, and
  submits it. The proven bound is O(n³) queries. The theorem is true.
  It exploits a known weakness of the measure, which the agent found
  unprompted.
- **Unreachable states.** In an early version of the pipeline, the
  agent passed the "not random search" guard by adding special states
  that its algorithm could never reach. Guards now apply to reachable
  states only.

The guards also did their job. In one run, the model wrote that a
guard statement was false for its own design and left the proof open.
The pipeline backtracked five times, and the model returned with a
different design that passed every later stage.

None of this weakens the theorems; each is true as stated. It shows
where the human effort now goes: into stating the right problem and
the right rules. That is a different job from proving theorems, and it
does not go away.

## What it cannot do yet

- **Loose bounds.** On OneMax the agent proved O(n³) for an algorithm
  whose true runtime is O(n log n). The pipeline currently offers the
  agent only a simplified drift theorem.
- **Unfinished runs.** Three of the 15 frontier-model runs did not
  finish, all at a drift stage. A design can be efficient in practice
  and still be dropped because its proof was not found.
- **Frontier models only.** Weaker and open-weight models did not
  complete the pipeline.
- **Narrow setting.** Search points are bitstrings, and runtime counts
  queries. Two of the 12 completed runs rely on free computation, and
  one improves on random search only by a constant factor.
- **Hints.** Some problem cards carry structural facts or advice.
- **No statistics.** Runs are expensive, so most configurations were
  run once.
- **The card is trusted.** Every guarantee holds relative to the
  problem card, which a person writes and must get right.

## Where this goes

We think of the current system as the weakest version that will exist.
It works with a deliberately simplified drift theorem, mostly a single
generation, and today's models. Its algorithms are already better than
its proofs: when we measured them, the runtime of most grew more
slowly than their proven bounds. One textbook inequality on the
problem card was enough to tighten LeadingOnes from n³ to n².

The next steps are richer drift theorems, more generations of the
improvement loop, and continuous search spaces.

The recipe is not specific to evolutionary algorithms: split a field's
research method into stages, and let a proof assistant referee each
one. We think it is worth trying wherever an analysis technique is
mature enough to formalise.

Benchmarks made AI-driven algorithm discovery possible. Proofs can
make it trustworthy.

## Read, watch, run

- Paper: [*Agentic Algorithm Design: LLMs that Propose, Formalise, and
  Prove Runtime Bounds for Evolutionary Algorithms in
  Lean*](https://arxiv.org/abs/2610.35595)
- Code and problem cards: AlgLeaner, this repository (link to be added)
- Video: [the CycleUncover algorithm, from problem to proof](https://www.youtube.com/watch?v=dSW4s8LgRRw)
  (11 minutes)
- Video explaining the submodular algorithm (link to be added)
