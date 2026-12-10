<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/algleaner-logo-dark.png">
    <img src="docs/assets/logo/algleaner-logo.png" alt="AlgLeaner: agentic algorithm design in Lean" width="300">
  </picture>
</p>

<h3 align="center">
  Agentic Algorithm Design: LLMs that Propose, Formalise, and Prove Runtime Bounds<br>
  for Evolutionary Algorithms in Lean
</h3>

<p align="center">
  <a href="https://pklehre.github.io/EC-Theory-UoB/Lehre/">Per Kristian Lehre</a><br>
  School of Computer Science, University of Birmingham
</p>

<p align="center">
  <a href="https://arxiv.org/abs/2610.35595"><img src="docs/assets/badges/arxiv.svg" alt="arXiv: 2610.35595" height="20"></a>
  <a href="https://www.youtube.com/watch?v=dSW4s8LgRRw"><img src="docs/assets/badges/video.svg" alt="Video: YouTube" height="20"></a>
  <a href="docs/index.md"><img src="docs/assets/badges/project-page.svg" alt="Project page" height="20"></a>
  <a href="LICENSE"><img src="docs/assets/badges/licence.svg" alt="Licence: Apache 2.0" height="20"></a>
  <a href="https://lean-lang.org"><img src="docs/assets/badges/lean.svg" alt="Lean: 4.9.0-rc1" height="20"></a>
  <a href="https://www.python.org"><img src="docs/assets/badges/python.svg" alt="Python: 3.10+" height="20"></a>
</p>

<p align="center">
  <a href="https://github.com/algleaner/algleaner/releases/tag/v0.1.0">v0.1.0 release</a> ·
  <a href="https://doi.org/10.5281/zenodo.25065830">Software DOI: 10.5281/zenodo.25065830</a>
</p>

<p align="center">
  <a href="#quickstart">Quickstart</a> ·
  <a href="#an-example-cycleuncover">Example</a> ·
  <a href="#how-it-works">How it works</a> ·
  <a href="#results">Results</a> ·
  <a href="#reproducing-the-results-of-the-paper">Reproduce</a> ·
  <a href="#running-the-pipeline">Run</a> ·
  <a href="#cost">Cost</a> ·
  <a href="#docker">Docker</a> ·
  <a href="#your-own-problem">Your own problem</a> ·
  <a href="#limitations">Limitations</a> ·
  <a href="#citation">Cite</a>
</p>

**AlgLeaner is an LLM-driven system for algorithm design in which a candidate survives only if a
bound on its runtime is proved and the proof is checked by Lean. Nothing is run or benchmarked
along the way.**

<p align="center">
  <a href="https://www.youtube.com/watch?v=dSW4s8LgRRw"><img src="docs/assets/cycleuncover-video.jpg" alt="Watch the video on YouTube: the cycle walk on an instance with n = 8" width="640"></a>
</p>

<p align="center"><em><a href="https://www.youtube.com/watch?v=dSW4s8LgRRw">Watch on YouTube</a> (11 minutes): how AlgLeaner works, and one algorithm it designed, from the problem to the proof.</em></p>

Systems such as FunSearch, AlphaEvolve and ShinkaEvolve let a language model propose programs,
run them on test instances and keep whatever scores best. What comes out is a program that did
well on those instances, with no statement about other inputs or larger problem sizes. Language
models have also become good at proving theorems in proof assistants, but the theorems are handed
to them.

AlgLeaner asks a language model for both at once: the algorithm, and the proof that it is
efficient. The input is an optimisation problem specified in [Lean](https://lean-lang.org). The
model designs a randomised search algorithm for it and proves an upper bound on the expected
runtime: the expected number of evaluations of the objective function until an optimum is found,
as a function of the problem size n. Lean checks every definition and every proof step.

* **Guarantees instead of scores.** A proven bound holds for every instance and every problem
  size, including the ones nobody tested.
* **Selection by proof.** The pipeline starts from random search, with its proven bound of order
  2ⁿ, and can be iterated. A new generation is accepted only with a machine-checked proof that
  its bound beats that of the generation before. There is no benchmark and no fitness evaluation.
* **A small trusted base.** One has to trust Lean and the specification: the problem card, which
  a person writes, and the library's definition of runtime. One does not have to trust the model.

**Results.** On CycleUncover, a problem constructed for this study and given to the model with
every meaningful name removed, the (1+1) EA provably needs e^Ω(n) evaluations. AlgLeaner designed
an algorithm with a proven bound of 12(n+1)(n+2). On LeadingOnes it arrived at a
fitness-dependent mutation rate close to the known optimal one, with a bound of the classical
order n². On integer-valued submodular minimisation it arrived at subgradient descent on the
Lovász extension and improved its own proven bound over five generations. In total, 12 of 15 runs
with frontier models ended with a machine-checked bound; see [Results](#results).

**Limits.** The search space is bitstrings, and the runtime counts objective evaluations only.
Only frontier models complete the pipeline. The proven bounds are correct but can be loose: on
OneMax the model proved O(n³) for an algorithm whose true runtime is O(n log n). See
[Limitations](#limitations).

**Method.** A staged pipeline takes the model from a design in prose to a Lean definition of a
black-box algorithm, then to a potential function, and then to a proof of a drift condition,
from which a drift theorem in the accompanying library gives the runtime bound. Lean checks each
stage, and Lean guards between the stages reject degenerate designs such as random search in
disguise. [How it works](#how-it-works) has the figure from the paper.

This repository contains the code, the Lean library and the results of the paper

> Per Kristian Lehre. *Agentic Algorithm Design: LLMs that Propose, Formalise, and Prove Runtime
> Bounds for Evolutionary Algorithms in Lean.* [arXiv:2610.35595](https://arxiv.org/abs/2610.35595), 2026.

[`docs/index.md`](docs/index.md) is an introduction for a general audience, with pictures. The
name combines *alg*orithm, *Lean* and *learner*.

## Quickstart

This takes you from nothing to a first run on OneMax, the simplest problem in the paper: find a
hidden string of n bits, when each guess is answered only with the number of bits that are right.

**1. Install.** You need Linux or macOS, git, curl, Python 3.10 or later,
[elan](https://github.com/leanprover/elan) (the installer for Lean) and about 10 GB of free disk space. Most
of the time goes into downloading Mathlib's pre-built files.

```sh
git clone https://github.com/algleaner/algleaner.git
cd algleaner
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
scripts/setup_lean.sh        # Lean, Mathlib and the AlgLeaner library
scripts/setup_kimina.sh      # the server that checks proofs
```

**2. Check the installation.** This calls no model and costs nothing. It starts the proof server,
has Lean re-check one result of the paper on it, and stops the server again.

```sh
scripts/smoke_test.sh
```

It should label the file `VERIFIED`, list the runtime theorem's axioms, and end like this:

```text
Summary: 1 VERIFIED, 0 EXPECTED_INCOMPLETE, 0 FAILED.
[smoke_test] OK: every selected artefact is VERIFIED.
```

**3. Watch the pipeline without a model.** This is free too. AlgLeaner prints the first question
it would put to the model and waits for an answer to be pasted in. The question is long, because
it describes the whole framework. Read as much as you like, then stop with Ctrl-C.

```sh
./run_human.sh
```

**4. Run it with a model.** This costs money. Install the
[Claude Code](https://claude.com/claude-code) command-line tool and log in, or set
`ANTHROPIC_API_KEY`. Then:

```sh
MODEL=claude-opus-5-5 MAX_COST_USD=40 ./run.sh
```

The script shows what will be billed and asks before it starts. `MAX_COST_USD` stops the run when
the cost reported by the tool reaches that amount, and a stopped run continues with
`RESUME=checkpoints/<run-name> ./run.sh`. A recorded OneMax trial completed all 28 stages for
about 27 US dollars in CLI list-price estimates, after resuming from a network interruption.
Its [complete proof and verification record](verification/2026-12-10-resumed-onemax/README.md)
are included. [Cost](#cost) has the details.

When a run completes, the result is `results/<run-name>/generation_1/consolidated.lean`: a Lean
file with the algorithm that the model designed, ending with the theorem `algorithm1_runtime`,
the proven bound on its expected runtime. In the paper, the run on OneMax ended with a classic
evolutionary algorithm and a proven bound of order n³.

Where to go from here: [other problems and models](#running-the-pipeline),
[your own problem](#your-own-problem), or [Docker](#docker) instead of step 1.

## An example: CycleUncover

This is run 6 of the paper: what went in, and what came out.

### Input: a problem card

The only problem-specific input is a *problem card*: a Lean file with the definition of the
objective function and a few facts about it. This is the card for CycleUncover, in mathematical
notation:

<p align="center">
  <img src="docs/assets/cycleuncover-card.svg" alt="Definition of CycleUncover: an instance is a hidden permutation sigma; eval adds a bonus of 2h to the number of one-bits when the guard constraints hold. Facts given: eval lies between 0 and 3h, and x is optimal exactly when eval equals 3h." width="700">
</p>

The card itself is [`lean/problems/cards/laminate.lean`](lean/problems/cards/laminate.lean). It
was written to test the model on a problem that it cannot recognise: the Lean names are neutral
(`objB_guard`, `objB_count`, `objB_eval`), nothing says what the objective measures, and no
optimal point is named.

What the card leaves out is the structure below. The constraints in `guard` form one cycle
through the bit positions, in an order scrambled by the hidden permutation σ. The guard holds
exactly when the 1-bits form an independent set of that cycle, and an optimum takes every other
vertex.

<p align="center">
  <img src="docs/assets/cycleuncover-instance.svg" alt="An instance with n = 12. Left: the bit positions in index order, with the constraint edges crossing each other. Right: the same graph untangled into a cycle; the optimum marks every other vertex." width="640">
</p>

### Output: an algorithm with a proven runtime bound

The staged pipeline, run once with Claude Fable 5.1, returned the algorithm below. The model
wrote it in Lean; this is a transcription into pseudocode.

<p align="center">
  <a href="docs/assets/cycleuncover-algorithm.svg"><img src="docs/assets/cycleuncover-algorithm.svg" alt="Pseudocode of the cycle walk algorithm with its init, query and step procedures, the theorem that its expected runtime is at most 12(n+1)(H+2), and a picture of the walk after six vertices have been labelled." width="100%"></a>
</p>

The algorithm works out the hidden cycle from the fitness values alone:

* A query with a single 1-bit scores H+1 exactly when that bit is on the cycle. This gives the
  walk its first vertex.
* A query with two 1-bits scores 2 exactly when the two are neighbours on the cycle. The model
  uses this as an adjacency test. Each query holds the current vertex u, with a random set of
  bits flipped. When that set is a single uncoloured vertex v and the score is 2, v is a
  neighbour of u: it gets the opposite colour and becomes the current vertex.
* Once all H vertices are coloured, the red ones form an optimum, which the algorithm then
  queries.

The model's own definitions (`algorithm1_init`, `algorithm1_query`, `algorithm1_step`) and its
proof are in [`runs/06_CycleUncover_Fable51/final.lean`](runs/06_CycleUncover_Fable51/final.lean);
the model wrote 2,373 lines of it. The file ends with the theorem that Lean checked. Its statement:

```lean
theorem algorithm1_runtime
    (fm : IsFiniteMeasure μ) (prob_meas : IsProbabilityMeasure μ)
    (n : PNat) (n_gt_two : 2 < n)
    (z : (problemClass n).Instances)
    (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) (h_rand : rand_unif3 μ rand) :
    ∫ ω, ((runtime_bbalg_fun ((problemClass n).F z) rand (algorithm1 n) ω : ENNReal).toReal) ∂μ
      ≤ 4 / ((ε1 n) * (pGood1 n))
```

In words: for every n ≥ 3 and every instance `z`, that is, every hidden permutation, the expected
number of queries is at most 4/(ε·p). The model chose ε = 1/(H+2) and p = 1/(3(n+1)), so the
bound is 12(n+1)(H+2) = O(n²), where H = 2⌊n/2⌋. The (1+1) EA provably needs e^Ω(n) queries on
the same problem. Asked for an algorithm and a proof in a single prompt, without the stages, the
same model returned random search ([row 16](runs/16_CycleUncover_Fable51_zeroshot)).

The [video](https://www.youtube.com/watch?v=dSW4s8LgRRw) at the top of this page walks through this example, from the problem to the
proof.

## How it works

<p align="center">
  <a href="docs/assets/pipeline.svg"><img src="docs/assets/pipeline.svg" alt="Diagram of the staged pipeline: design, potential function and drift analysis, with Lean checking each formal stage" width="100%"></a>
</p>

*The staged pipeline. It takes a problem card and a starting algorithm Aⁱ with a proven bound on
its runtime (random search, by default), and produces a new algorithm Aⁱ⁺¹ with a proven, better
bound. Each brain is a call to the language model, each Lean logo is a check by Lean, and the red
labels are stage numbers.*

The pipeline follows the way a researcher in the theory of evolutionary computation works, cut
into 28 small stages. They form three blocks, one per row of the figure:

1. **Design** (stages 0 to 8). The model proposes several algorithms in plain language, picks
   one, and writes it in Lean. It must then prove small statements about its own design: for
   example, that it is not random search in disguise, and that it uses the answers it receives.
2. **Measure progress** (stages 9a to 9f). The model invents a *potential function*: a number
   that says how far the algorithm is from the best answer.
3. **Prove** (stages 10a to 10j). The model shows that the potential shrinks by a guaranteed
   amount per step on average. A *drift theorem* from the library turns that into a bound on the
   runtime.

An arrow from Lean back to the model means that Lean's error messages are returned and the model
tries again. If a stage keeps failing, the pipeline goes back to an earlier stage. The long arrow
along the bottom is the improvement loop: the new algorithm can be the starting point of another
round, which must prove a bound that is better still.

## What is in this repository

| | |
|---|---|
| [`lean/Leanec4/`](lean/Leanec4) | The Lean 4 library: black-box optimisation framework, runtime definition, additive and multiplicative drift theorems, the combinatorial drift and runtime API used by the pipeline, mutation and sampling lemmas, and a measurability toolkit. |
| [`lean/problems/`](lean/problems) | The staged pipeline (28 stages), its earlier versions, the zero-shot ablation, and the problem cards. |
| [`pipeline/`](pipeline), [`run.sh`](run.sh) | The Python driver: prompts, model backends, Lean checking, backtracking, checkpoints. |
| [`runs/`](runs) | The Lean file produced by each of the 21 runs reported in the paper, with a script that re-checks them. |

Everything is pinned to Lean `v4.9.0-rc1`, Mathlib `d1d1e4b72` and the Lean REPL `7df77c0`.

## Results

Across 8 problem classes, 12 of 15 staged runs with frontier models ended with a machine-checked
bound on the expected runtime. The tables below reproduce all 21 rows of the paper's main
results table, including incomplete runs and ablations.

**Follow the artefacts:** an algorithm name links directly to its Lean definitions; **Complete**
links to the final runtime theorem; a row number opens the run record. **Partial** gives the last
stage passed. Row 18's runtime theorem is explicitly unfinished (`sorry`). For runs with several
generations, the table shows the last one.

**Follow a discovery from start to finish:** [a guard forces an algorithm redesign](runs/11_BandwidthVC_flat_fitness_Fable51/discovery/README.md)
reconstructs row 11 from all 72 recorded attempts. Inspect the failed Adaptiveness proof, five
backtracks, revised algorithm, and final checked runtime theorem, with the original exchanges,
checkpoint exports, and a complete timeline.

### Staged runs with frontier models

| # | Problem / variant | Model | Generated algorithm | Proof status | Bound order |
|---|---|---|---|---|---|
| [1](runs/01_OneMax_Opus5/README.md) | OneMax | Opus 5 | [(1+1) EA, rate 1/(n+1)](runs/01_OneMax_Opus5/final.lean#L1260) | [Complete](runs/01_OneMax_Opus5/final.lean#L3734) | O(n³) |
| [2](runs/02_LeadingOnes_Opus55/README.md) | LeadingOnes | Opus 5.5 | [fitness-dependent rate 1/(LO+2)](runs/02_LeadingOnes_Opus55/final.lean#L1639) | [Complete](runs/02_LeadingOnes_Opus55/final.lean#L3153) | O(n³) |
| [3](runs/03_LeadingOnes_e-1_lemma_Opus55/README.md) | LeadingOnes, e⁻¹ lemma on the card | Opus 5.5 | [fitness-dependent rate 1/(LO+2)](runs/03_LeadingOnes_e-1_lemma_Opus55/final.lean#L1695) | [Complete](runs/03_LeadingOnes_e-1_lemma_Opus55/final.lean#L3448) | O(n²) |
| [4](runs/04_Jumpk_Opus55/README.md) | Jump_k | Opus 5.5 | [(1+1) EA, rate 1/(n+1)](runs/04_Jumpk_Opus55/final.lean#L1558) | [Complete](runs/04_Jumpk_Opus55/final.lean#L2895) | O(n^(k+2)) |
| [5](runs/05_Jumpk_e-1_lemma_Opus55/README.md) | Jump_k, e⁻¹ lemma on the card | Opus 5.5 | [rate cycling with a learned phase bit](runs/05_Jumpk_e-1_lemma_Opus55/final.lean#L1753) (3 generations) | [Complete](runs/05_Jumpk_e-1_lemma_Opus55/final.lean#L3289) | O(n^(k+1)) |
| [6](runs/06_CycleUncover_Fable51/README.md) | CycleUncover | Fable 5.1 | [cycle walk (learn and solve)](runs/06_CycleUncover_Fable51/final.lean#L1397) | [Complete](runs/06_CycleUncover_Fable51/final.lean#L4178) | O(n²) |
| [7](runs/07_WellCoveredVC_Fable51/README.md) | WellCoveredVC | Fable 5.1 | [fitness-directed asymmetric mutation](runs/07_WellCoveredVC_Fable51/final.lean#L2038) | [Complete](runs/07_WellCoveredVC_Fable51/final.lean#L4222) | O(n⁴) |
| [8](runs/08_WellCoveredVC_anonymised_card_Fable51/README.md) | WellCoveredVC, anonymised card | Fable 5.1 | [polarity-adaptive asymmetric mutation](runs/08_WellCoveredVC_anonymised_card_Fable51/final.lean#L2067) | [Partial: 10g](runs/08_WellCoveredVC_anonymised_card_Fable51/final.lean) | – |
| [9](runs/09_WellCoveredVC_anonymised_card_Opus55/README.md) | WellCoveredVC, anonymised card | Opus 5.5 | [regime-switching asymmetric mutation](runs/09_WellCoveredVC_anonymised_card_Opus55/final.lean#L1664) | [Complete](runs/09_WellCoveredVC_anonymised_card_Opus55/final.lean#L3473) | O(n⁴) |
| [10](runs/10_VertexCover_flat_fitness_Fable51/README.md) | VertexCover, flat fitness | Fable 5.1 | [edge probe and solve](runs/10_VertexCover_flat_fitness_Fable51/final.lean#L1690) | [Complete](runs/10_VertexCover_flat_fitness_Fable51/final.lean#L4020) | O(n³) |
| [11](runs/11_BandwidthVC_flat_fitness_Fable51/README.md) | BandwidthVC, flat fitness | Fable 5.1 | [window probe and solve](runs/11_BandwidthVC_flat_fitness_Fable51/final.lean#L1659) | [Complete](runs/11_BandwidthVC_flat_fitness_Fable51/final.lean#L3595) | O(kn) |
| [12](runs/12_BandwidthVC_Fable51/README.md) | BandwidthVC | Fable 5.1 | [direction-adaptive asymmetric mutation](runs/12_BandwidthVC_Fable51/final.lean#L2377) | [Partial: 10g](runs/12_BandwidthVC_Fable51/final.lean) | – |
| [13](runs/13_BandwidthVC_Fable51_second_session/README.md) | BandwidthVC | Fable 5.1 | [fill-then-prune mutation](runs/13_BandwidthVC_Fable51_second_session/final.lean#L2397) | [Partial: 10b](runs/13_BandwidthVC_Fable51_second_session/final.lean) | – |
| [14](runs/14_BandwidthVC_Opus55/README.md) | BandwidthVC | Opus 5.5 | [window-repair random search](runs/14_BandwidthVC_Opus55/final.lean#L1906) | [Complete](runs/14_BandwidthVC_Opus55/final.lean#L3910) | Θ(2ⁿ) |
| [15](runs/15_SubmodularMin_integer_valued_Opus55/README.md) | SubmodularMin, integer-valued | Opus 5.5 | [Lovász subgradient descent](runs/15_SubmodularMin_integer_valued_Opus55/final.lean#L1793) (5 generations) | [Complete](runs/15_SubmodularMin_integer_valued_Opus55/final.lean#L5005) | O(n^(2+2c)) |

### Ablations

| # | Problem / variant | Model | Generated algorithm | Proof status | Bound order |
|---|---|---|---|---|---|
| [16](runs/16_CycleUncover_Fable51_zeroshot/README.md) | CycleUncover | Fable 5.1; zero-shot | [random search](runs/16_CycleUncover_Fable51_zeroshot/final.lean#L902) | [Complete](runs/16_CycleUncover_Fable51_zeroshot/final.lean#L982) | Θ(2ⁿ) |
| [17](runs/17_CycleUncover_Sonnet/README.md) | CycleUncover | Sonnet; staged | [elitist bit-flip (5 designs)](runs/17_CycleUncover_Sonnet/final.lean#L1690) | [Partial: 10g](runs/17_CycleUncover_Sonnet/final.lean) | – |
| [18](runs/18_BandwidthVC_Fable51_zeroshot/README.md) | BandwidthVC | Fable 5.1; zero-shot | [(1+1) EA, rate 1/n](runs/18_BandwidthVC_Fable51_zeroshot/final.lean#L1116) | [Incomplete: `sorry`](runs/18_BandwidthVC_Fable51_zeroshot/final.lean#L1207) | – |
| [19](runs/19_OneMax_GoedelProverV2_Gemma4_run1/README.md) | OneMax | Goedel + Gemma; staged | [per-bit learned bias](runs/19_OneMax_GoedelProverV2_Gemma4_run1/final.lean#L1661) | [Partial: 3](runs/19_OneMax_GoedelProverV2_Gemma4_run1/final.lean) | – |
| [20](runs/20_OneMax_GoedelProverV2_Gemma4_run2/README.md) | OneMax | Goedel + Gemma; staged | [per-bit learned bias](runs/20_OneMax_GoedelProverV2_Gemma4_run2/final.lean#L1358) | [Partial: 3](runs/20_OneMax_GoedelProverV2_Gemma4_run2/final.lean) | – |
| [21](runs/21_OneMax_GoedelProverV2_Gemma4_run3/README.md) | OneMax | Goedel + Gemma; staged | [random search](runs/21_OneMax_GoedelProverV2_Gemma4_run3/final.lean#L1247) | [Partial: 9c](runs/21_OneMax_GoedelProverV2_Gemma4_run3/final.lean) | – |

Opus, Fable and Sonnet are Claude models. Goedel + Gemma denotes Goedel-Prover-V2-32B for formal
stages and Gemma 4 26B-A4B for prose stages. The exact Sonnet version was not recorded.

The **bound order** is the order of the proved upper bound on objective-function evaluations,
not necessarily the algorithm's tight runtime. On CycleUncover, the O(n²) bound contrasts with
the (1+1) EA's e^Ω(n) runtime. On OneMax, the proved O(n³) bound is looser than the algorithm's
O(n log n) runtime. Rows 10 and 11 use computation between queries that is not counted; rows 14
and 16 have exponential bounds despite completed proofs. Here k is the Jump_k gap width or graph
bandwidth; c is a fixed constant bounding the integer-valued submodular objective's range by n^c.

The [discovery-task catalogue](runs/README.md#the-runs) adds the paper's output-token and
model-written Lean-line counts, [archived inputs and generated files](runs/README.md#inputs-and-generated-files),
[every saved generation](runs/README.md#generations), library versions and experimental caveats.
It covers the 21 main-table rows; the paper reports 11 additional open-weight runs whose
artefacts are not included here.

## Setup

[Quickstart](#quickstart) has the commands. What they do:

* `scripts/setup_lean.sh` fetches Mathlib and the Lean REPL at the pinned revisions, downloads
  Mathlib's pre-built files, patches and builds the REPL, and builds the Leanec4 library.
* `scripts/setup_kimina.sh` clones kimina-lean-server, the server that checks proofs, at a pinned
  commit, applies a small patch and installs it. Its client goes into `.venv`.
* The scripts use `<repo>/.venv` automatically. Set `PIPELINE_PYTHON` to use another interpreter.
* Each Lean worker needs several GB of memory; two are used by default.
* A [Docker image](#docker) with the same content can be built instead.

Besides the smoke test, there is a second check that calls no model:
`scripts/check_runs.sh --require-verified runs/02_LeadingOnes_Opus55` verifies one run with Lean
directly, without the server. It checks that the expected runtime theorem exists and depends
only on the allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.

The live pipeline and problem-card writer enforce the same axiom allowlist. Every formal
check must return a fresh completion marker from the end of the submitted code. Missing or
malformed server responses fail, and axiom dependencies are checked across all local
kernel-safe declarations, including unused assumptions and admissions hidden by warning
settings. Lean's unsafe compiler helpers are excluded because they cannot supply a
kernel-checked proof; explicitly declared axioms are still checked even when marked unsafe.

## Reproducing the results of the paper

The Lean files of all 21 rows of the table of runs are in [`runs/`](runs). To re-check them:

```sh
scripts/check_runs.sh --report results/verification.json
# Include the six earlier-generation files too (27 artefacts in total):
scripts/check_runs.sh --generations --report results/verification-all-generations.json
```

Both checkers use [the verification manifest](runs/verification_manifest.json), which records
the expected runtime theorem, library version and outcome of every saved final file. Each
artefact receives one of three labels:

| Outcome | Meaning |
|---|---|
| `VERIFIED` | The required theorem is present, its axioms are permitted, and there are no `sorry` warnings. |
| `EXPECTED_INCOMPLETE` | The file compiles with the documented missing or admitted runtime theorem. This is not a verified runtime proof. |
| `FAILED` | Compilation, theorem presence, axiom dependencies or another expected condition did not match. |

Exit code 0 means all selected artefacts match their expected outcomes, including documented
incomplete runs. Add `--require-verified` when every selected artefact must be a completed proof;
the smoke test always uses this stricter mode. The JSON report records both
`matches_expectations` and `all_verified`, alongside per-file axioms, elapsed times and SHA-256
digests. For a release, archive the full-generation report with the corresponding source version.

The [archived full-collection check of 10 December 2026](verification/2026-12-10/README.md)
checked all 27 saved files: **19 `VERIFIED`, eight `EXPECTED_INCOMPLETE`, zero `FAILED`**.
It includes the per-file results, source fingerprints, dependency revisions and checking times.
The eight incomplete outputs remain historical results, not verified runtime proofs.
See [the checking guide](runs/README.md#re-checking) for examples and expected totals.

Running the pipeline again does not reproduce a run token for token: the models are sampled, and
a new run designs its own algorithm. Three of the 15 frontier-model runs in the paper did not
finish.

## Running the pipeline

```sh
MODEL=claude-opus-5-5 ./run.sh                          # OneMax, the default problem
MODEL=claude-opus-5-5 PROBLEM=leadingones ./run.sh      # another problem card
```

**This costs money. Read [Cost](#cost) first.** The script shows what will be billed and asks
before it starts.

`run.sh` starts the Lean server, runs the driver and stops the server when the run ends. The
model is chosen with `BACKEND`:

| `BACKEND` | Model | Notes |
|---|---|---|
| `headless` (default) | A Claude model through the [Claude Code](https://claude.com/claude-code) CLI, which must be installed | One non-interactive call (`claude -p`) per model response, each from a fresh context, without tools, in an empty directory. Set `MODEL` to a full model ID. |
| `headless-lib` | Other agent CLIs (`AGENT=pi`, `codex`, `gemini`, ...) through the `headless` tool (npm package `@roberttlange/headless`, Python package `headless-cli`) | Experimental. `AGENT=pi MODEL=<provider>/<model> ./run.sh`. These agents always have some tools; `ALLOW=read-only` (the default) keeps them to reading. |
| `human` | You | Every prompt is printed and copied to the clipboard. Paste the answer and finish with a line containing only `END`. Free. `./run_human.sh` is a shortcut. |
| `vllm`, `openai` | Open-weight models served with vLLM or another OpenAI-compatible server | Pass the driver's options after the script name, e.g. `BACKEND=vllm ./run.sh --openai-base-url http://localhost:8000/v1 --model <name>`. A second server for the prose stages is given with `--informal-base-url`. |
| `anthropic`, `huggingface`, `mlx` | | Present in `pipeline/llm_backends.py`, but not used for the results of the paper. |

In the paper, rows 1 to 18 were produced with the `human` backend operated by an agent: an
interactive `claude` session was told to run the script, to read each prompt from its output and
to type the answer, without accessing any other file. Rows 19 to 21 used the `vllm` backend with
Goedel-Prover-V2-32B for the formal stages and Gemma 4 for the prose stages. The `headless`
backend automates the first setup; it was added after the experiments of the paper.

Settings are environment variables. The most useful ones:

| Variable | Meaning |
|---|---|
| `PROBLEM` | Problem card: a name in [`lean/problems/cards/`](lean/problems/cards), such as `onemax`, `leadingones`, `jump_k` or `laminate` (CycleUncover), or a path. [`runs/README.md`](runs/README.md) says which card each run of the paper used. Without `PROBLEM`, the pipeline file's built-in problem (OneMax) is used. |
| `PIPELINE` | Pipeline file. Default: `lean/problems/pipeline_optimisation_v2.lean`. |
| `MAX_GENERATIONS` | Number of generations. Generation t+1 starts from the algorithm of generation t and must prove a better bound. Default: 1. |
| `EFFORT`, `INFORMAL_EFFORT` | Reasoning effort for the formal and the prose stages (`low` to `max`). Default: `high`. |
| `MAX_COST_USD` | Stop when the cost reported by the CLI reaches this amount. |
| `RESUME` | Checkpoint directory to resume from, e.g. `RESUME=checkpoints/<run-name>`. |
| `YES=1` | Do not ask for confirmation. |

Arguments after the script name go to `pipeline/run_pipeline.py`; see its `--help` for the number
of samples per attempt, the restart rules and the other options. Local settings such as the port
of the Lean server and the number of Lean workers go in `config.env`; copy `config.env.example`
to start. The Lean server of this checkout listens on `localhost:8100` by default, and `run.sh`
refuses to reuse or stop any server already on that port. Concurrent runs use distinct
`LEAN_SERVER_PORT` values; each run stops only its own driver, server and worker processes.
With `KEEP_SERVER=1`, stop the retained server explicitly using
`scripts/stop_kimina_server.sh <port>`.

### Output

| Where | What |
|---|---|
| `results/<run>/generation_<t>/` | After each completed generation: `consolidated.lean` (the complete Lean file, ending with the runtime theorem), `accepted_declarations.lean`, `handoff.lean`, `summary.json`. |
| `checkpoints/<run>/` | A checkpoint at every newly passed stage, and one per hour. |
| `pipeline/prompt_logs/<run>/` | Every prompt and response. |
| `results/headless_usage_*.jsonl` | `headless` backends: tokens, reported cost and duration of every call. |
| `logs/` | The log of the Lean server. |

Logging to Weights & Biases is offline by default; a run is then named
`local-<time>-<id>`. Set `WANDB_MODE=online` and `WANDB_ENTITY` to change that.

## Cost

A run makes tens to hundreds of model calls. Every prompt is long (about 45,000 characters or
more, most of it the description of the framework and the library), and the responses contain
complete Lean proofs.

* **In the paper**, the completed runs with frontier models generated between 144k and 538k
  output tokens for one generation, 396k for three generations and 1.1M for five
  ([`runs/README.md`](runs/README.md) has the figure for every run). There, one interactive
  session answered all prompts of a run.
* **One completed `headless` trial** on OneMax, with Claude Opus 5.5 at effort `high`, made 41
  CLI calls (including five failed requests), generated 726,688 output tokens and reported
  $26.84 at list prices. It started on 1 December, stopped after a network failure at stage 26,
  and completed from its checkpoint on 10 December. The final three stages needed three more
  calls, costing about $2.02. Every call used a fresh context. The
  [proof, independent check and usage record](verification/2026-12-10-resumed-onemax/README.md)
  are included; this completed example is separate from the stopped release-debugging trials
  described there.
* **A run may not finish.** A design can be dropped because its proof is not found, and the
  pipeline then backtracks or restarts. There is no upper bound on the cost of a run other than
  the one you set.

To control the cost:

* Start with OneMax (`onemax`), LeadingOnes (`lo`) or Jump_k (`jump_k`), the cheapest problems
  in the paper.
* Set `MAX_COST_USD`. The run stops when the cost reported by the CLI reaches the amount. This is
  the CLI's own estimate, it is checked before each call, and it counts from zero when a run is
  resumed.
* A stopped run can be continued from its last checkpoint with `RESUME`.
* The reported cost of every call is appended to `results/headless_usage_*.jsonl` during the
  run, and the totals are printed when it ends.

Who is billed: with `BACKEND=headless`, the `claude` CLI authenticates as it would in your shell.
If `ANTHROPIC_API_KEY` is set, calls are billed to that API account; otherwise the CLI uses its
own login. `CLAUDE_AUTH=subscription` removes the API key from the CLI's environment, so that an
API account is never billed by accident; check that the terms of your plan allow automated use.
`run.sh` prints which of these applies before it asks for confirmation.

## Docker

Docker replaces the whole [Setup](#setup) section: the image contains Lean, Mathlib, the Lean
REPL, the Leanec4 library, kimina-lean-server and the driver, all built.
The ARM64 image passed the smoke test and all 44 regression tests with 8 GB assigned to
Docker Desktop; the [container validation record](verification/2026-12-10-container/README.md)
includes the test output. Docker reports about 12 GB of disk use for that image; allow
additional space for intermediate layers when building it locally.

The release image is named `pklehre/algleaner:0.1.0`. To run the prebuilt Linux ARM64 image's
smoke test, with no model call or API key:

```sh
docker run --rm pklehre/algleaner:0.1.0
```

To build locally and select other saved results:

```sh
docker build -t algleaner .            # once; includes the compiled Lean dependencies

# Check the installation and re-check results of the paper. No model is called.
docker run --rm algleaner                                   # smoke test
docker run --rm algleaner scripts/check_runs.sh runs/02_LeadingOnes_Opus55
docker run --rm algleaner scripts/check_runs.sh             # every run
```

To run the pipeline with the default backend, the image also needs the Claude Code CLI. It is
third-party software, so it is only installed when you ask for it at build time:

```sh
docker build --build-arg WITH_CLAUDE_CLI=1 -t algleaner .

mkdir -p out/results out/checkpoints
docker run --rm -it \
    -e ANTHROPIC_API_KEY -e MODEL=claude-opus-5-5 -e PROBLEM=onemax -e MAX_COST_USD=30 \
    -v "$PWD/out/results:/home/runner/app/results" \
    -v "$PWD/out/checkpoints:/home/runner/app/checkpoints" \
    algleaner ./run.sh
```

`-e ANTHROPIC_API_KEY` passes the key from your shell into the container; no credentials are
stored in the image. `-it` is needed because `run.sh` asks for confirmation (or add `-e YES=1`).
The results and checkpoints appear in `out/` on your machine, and
`-e RESUME=checkpoints/<run-name>` continues a stopped run. `-e BACKEND=human` runs the pipeline
without a model and works in either image.

Each Lean worker needs several GB of memory, so raise the memory limit of Docker Desktop if it
is low.

## Your own problem

The only problem-specific input is a *problem card*: a Lean file with three sections, which are
spliced into the pipeline file. You can have a card written from a description in English, or
write one by hand.

### From a description in English

```sh
MODEL=claude-opus-5-5 ./write_card.sh examples/project_selection.txt
```

[`write_card.sh`](write_card.sh) takes a plain text file that describes an optimisation problem
and writes a problem card for it. A language model works through a small pipeline of three
stages, [`pipeline_problem_card.lean`](lean/problems/pipeline_problem_card.lean):

1. **A formalisation, in prose.** The model decides what an instance is, which instances are
   admissible, what the objective is, and how a string of n bits encodes a solution. It has to
   say where each sentence of the description went, and which ambiguities it resolved and how.
2. **Five Lean definitions:** the instance type, the admissible instances, the objective, the
   problem class and one concrete instance. Lean checks them.
3. **Five theorems** about those definitions, checked by Lean. Four of them rule out a
   formalisation that makes the problem trivial: the objective is not constant, no single
   answer is optimal for every instance, two instances differ somewhere, and an optimum exists.
   The fifth is a fact that the design pipeline needs later.

The script then writes `lean/problems/cards/project_selection.lean` and checks with Lean that
the card compiles where the design pipeline will use it. After that,
`MODEL=claude-opus-5-5 PROBLEM=project_selection ./run.sh` designs an algorithm for the problem.

* **Read the card before you use it.** Lean checks that the card is well-typed and that the five
  theorems hold. It cannot check that the definitions mean what your text says. The card starts
  with the model's own account of how it read the description.
* **What to put in the description:** what is being decided, what data an instance consists of,
  the restrictions, the goal (largest or smallest), and what is unknown to the algorithm.
  [`examples/project_selection.txt`](examples/project_selection.txt) is a short example, and
  [`examples/fibre_network.txt`](examples/fibre_network.txt) a longer one with restrictions.
  Say explicitly what happens in edge cases; where the text is silent, the model has to choose.
* **Limits.** A solution must be expressible as n bits, and the five theorems must hold for
  every problem size n ≥ 2. A problem that is trivial for small n needs its description, or
  the admissible instances, adjusted.
* **Without a model:** `BACKEND=human ./write_card.sh my_problem.txt` prints the three prompts
  and takes pasted answers.
* The settings of `run.sh` apply (`MODEL`, `EFFORT`, `MAX_COST_USD`, ...). The writer runs 3
  stages where a design run has 28.

The card that Claude Opus 5.5 wrote from the fibre network description is included as
[`lean/problems/cards/fibre_network.lean`](lean/problems/cards/fibre_network.lean). The
description is the minimum spanning tree problem without its name: the model labelled the
villages by natural numbers, counted the separate groups, and scored a plan by the number of
groups first and the cost second. That run took 9 model calls and 30 minutes, at about 5.60
dollars list price; one call was wasted and the definitions needed a second pass.

This front end is newer and less tested than the design pipeline. Expect to revise the
description once or twice.

### By hand

1. Copy [`lean/problems/cards/onemax.lean`](lean/problems/cards/onemax.lean), the smallest card.
2. In `@problem_binding`, define `problemClass` (the class of functions to optimise over
   bitstrings) and `problemWitness` (one instance of it). This is Lean, and it is compiled into
   every stage.
3. In `@problem_facts`, write what the model should be told about the objective. This is the
   only description of the problem the model sees.
4. Run it: `PROBLEM=path/to/your_card.lean BACKEND=human ./run.sh` shows the first prompt
   without calling a model.

[`lean/problems/PIPELINE_FORMAT.md`](lean/problems/PIPELINE_FORMAT.md) describes the cards and
the annotations of the pipeline files.

Every guarantee the pipeline produces is relative to the card. Lean checks that the final
theorem follows from the definitions on the card; it cannot check that those definitions say
what you meant. The runtime counts queries to the objective, not computation between queries,
and search points are bitstrings.

## Layout

```
run.sh                       start the Lean server and run the pipeline (BACKEND, MODEL, PROBLEM, ...)
run_human.sh                 the same with the human backend
write_card.sh                from a description in English to a problem card (see "Your own problem")
pipeline/                    Python driver
  run_pipeline.py              entry point (argument parsing, generations, checkpoints)
  lean_pipeline.py             parses the annotated pipeline file and problem cards into stages
  alg_search_problem.py        stage/problem-chain logic (attempts, backtracking, logging)
  llm_lean.py                  sampling, Lean checking, correction rounds, selection
  llm_backends.py              model backends
  prompting.py                 formal-stage prompts and Lean error rendering
  lean_checker.py              client for kimina-lean-server
  lean_utils.py                import hoisting, declaration extraction via `lake exe list_decls`
  write_card.py                used by write_card.sh: builds the card and checks it with Lean
  checkpoint.py, luby.py, mem_monitor.py
scripts/
  setup_lean.sh                fetch Mathlib + REPL, patch and build the REPL, build Leanec4
  setup_kimina.sh              clone and patch kimina-lean-server, install it
  smoke_test.sh                check the installation without a model
  check_runs.sh, check_runs.py verify saved artefacts with Lean and produce a JSON report
  check_kimina.py              the same verification policy through the Lean server
  verification.py             shared theorem-presence, axiom and outcome checks
  tests/                      verification regression tests
  select_library.sh            switch between the two library versions (see runs/README.md)
  start_kimina_server.sh, stop_kimina_server.sh, gen_init_repls.py
lean/                        Lean project (Lean v4.9.0-rc1, Mathlib d1d1e4b72)
  Leanec4/                     the library (it keeps its working name); ListDecls.lean is a tool
                               used by the driver
  library_versions/            the two versions of the two modules that changed during the experiments
  problems/
    pipeline_optimisation_v2.lean   the staged pipeline (28 stages)
    pipeline_optimisation.lean, pipeline_claude_opus_48_split_v9.lean, ..._v8.lean
                                    earlier versions, used by some runs of the paper
    pipeline_optimisation_zeroshot.lean   one-stage zero-shot ablation
    pipeline_problem_card.lean      three stages that formalise a problem described in English
    cards/                          problem cards (select with PROBLEM=<name>)
    PIPELINE_FORMAT.md              the annotations used in pipeline files
  patch-repl.sh                stdout-flush patch for the Lean REPL
examples/                    problem descriptions in English, as input for write_card.sh
runs/                        the Lean files of the 21 runs reported in the paper
verification/                dated full-collection reports, source fingerprints and an integrity checker
docs/                        an introduction for a general audience (Jekyll page)
  assets/logo/                 the logo: for light pages, for dark pages, on a white card, and as an icon
third_party/
  kimina-split-keep-mathlib-imports.patch   local patch for kimina-lean-server
Dockerfile, CITATION.cff, LICENSE, NOTICE
```

## Limitations

* **One family of problems.** Candidate answers are strings of n bits, and the cost of an
  algorithm is the number of candidates it asks about, not the computation in between. Two of
  the 12 completed runs exploit this: they first learn the problem instance by asking questions,
  and then solve it with computation that is not counted.
* **The problem statement is trusted.** Lean checks that the final theorem follows from the
  definitions on the problem card. It cannot check that those definitions say what was meant.
* **Frontier models only.** Only the strongest models completed the pipeline in our experiments.
  Open-weight models completed none of 14 runs on OneMax.
* **Loose bounds.** The proven bounds are correct but not always tight. The pipeline exposes a
  simplified drift theorem to the model.
* **An old toolchain.** The Lean toolchain and Mathlib are from June 2024. The library and the
  pipeline have not been ported to a current Mathlib.
* **Few repetitions.** Runs are expensive, so most configurations in the paper were run once.

## Citation

Please cite the paper for the method and results. The archived software release is
[AlgLeaner v0.1.0](https://github.com/algleaner/algleaner/releases/tag/v0.1.0),
DOI [10.5281/zenodo.25065830](https://doi.org/10.5281/zenodo.25065830).

```bibtex
@article{lehre2026agentic,
  title   = {Agentic Algorithm Design: {LLMs} that Propose, Formalise, and Prove Runtime
             Bounds for Evolutionary Algorithms in {Lean}},
  author  = {Lehre, Per Kristian},
  journal = {arXiv preprint arXiv:2610.35595},
  year    = {2026}
}
```

## Licence

Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
Included third-party material retains its applicable notices, including the
[DeepSeek MIT notice](third_party/licenses/DeepSeek-Prover-V1.5-MIT.txt).
Project source files carry copyright and SPDX licence identifiers. The notices in
generated Lean outputs identify AlgLeaner contributions; model and experiment provenance
remain in the run records. [Recorded header additions](verification/source-notices.json)
allow the pre-header bytes of archived Lean files to be recovered exactly.

## Acknowledgements

The driver started from [Goedel-Prover-V2](https://github.com/Goedel-LM/Goedel-Prover-V2)
(Apache-2.0) and retains adapted proof-result handling in
[`pipeline/lean_checker.py`](pipeline/lean_checker.py) and prompt text, code extraction and
error-feedback conventions in [`pipeline/prompting.py`](pipeline/prompting.py). The
proof-result acceptance condition also originates in
[DeepSeek-Prover-V1.5](https://github.com/deepseek-ai/DeepSeek-Prover-V1.5) (MIT).
[`NOTICE`](NOTICE) records the source revisions, retained portions and local modifications.
The discovery archive preserves the original prompts used in the experiments, including the
inherited correction text. Lean checking uses
[kimina-lean-server](https://github.com/project-numina/kimina-lean-server) (MIT) and the
[Lean REPL](https://github.com/leanprover-community/repl). The library builds on
[Mathlib](https://github.com/leanprover-community/mathlib4).

This research was partly supported by a Turing AI Fellowship (EPSRC grant ref EP/V025562/1).
Calculations were performed using the Sulis Tier 2 HPC platform hosted by the Scientific Computing
Research Technology Platform at the University of Warwick. Sulis is funded by EPSRC Grant
EP/T022108/1 and the HPC Midlands+ consortium. The author also acknowledges the use of resources
provided by the Isambard-AI National AI Research Resource (AIRR). Isambard-AI is operated by the
University of Bristol and is funded by the UK Government's Department for Science, Innovation and
Technology (DSIT) via UK Research and Innovation; and the Science and Technology Facilities
Council [ST/AIRR/I-A-I/1023].
