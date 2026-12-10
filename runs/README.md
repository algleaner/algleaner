# Discovery tasks and generated artefacts

This collection links the 21 runs in Table 2 ("All runs") of the
[paper](https://arxiv.org/abs/2610.35595) to their concrete inputs and generated Lean files.
The row numbers match the paper. Each row is a run, rather than a distinct problem: several
runs investigate a different card, model, pipeline or number of generations on the same problem.

Start with an algorithm link to inspect its state, query, initialisation and update definitions,
or a **Complete** link to jump to its final runtime theorem. A row number opens that run's
record, including its original run identifier and the recorded axiom check. The full Lean files
can be re-checked locally without calling a model.

For a complete recorded discovery, see [row 11: a guard forces an algorithm redesign](11_BandwidthVC_flat_fitness_Fable51/discovery/README.md).
Its 72-attempt timeline links the prompts, responses, failed guard, five backtracks, revised
algorithm, and final proof. All saved run logs and checkpoint data are included for this example.

[Results](#the-runs) · [Inputs and generated files](#inputs-and-generated-files) ·
[Generations](#generations) · [Re-checking](#re-checking) ·
[Experiment notes](#experiment-notes) · [Library versions](#library-versions)

## The runs

The result columns reproduce the paper's main table. All runtime bounds count objective-function
evaluations; computation between queries is not counted. The order is that of the **proved upper
bound**, which need not be tight for the algorithm. In particular, a completed proof need not
establish a polynomial bound. The linked theorem states its size restrictions and other assumptions.

* **Proof status:** Complete means the run finished with a runtime theorem without `sorry`.
  Partial gives the last stage passed, not the stage at which the run failed. Row 18 contains an
  admitted runtime theorem and is labelled explicitly.
* **Gen.:** number of generations. The algorithm, bound and Lean-line count describe the last
  generation; the earlier generated files are linked [below](#generations).
* **Output tokens / Lean lines:** the figures reported in the paper, not new measurements.
  `k` and `M` in token counts mean thousand and million; n/r means not recorded. Lean lines count
  the model's contribution, excluding blank lines, comments, the pipeline API and problem card;
  they are not the total length of the linked file. Rows 19–21 count tokens across logged samples
  of the formal model.
* **Notation:** in bounds, n is the bitstring length; k is the Jump_k gap width or graph bandwidth.
  For integer-valued submodular minimisation, the card assumes values in {0, …, n^c}, minimum 0,
  and a fixed class constant c ≥ 1. LO denotes the fitness of the elitist reference point.
* **Models:** Opus, Fable and Sonnet are Claude models. Goedel + Gemma means Goedel-Prover-V2-32B
  for formal stages and Gemma 4 26B-A4B for prose stages.

### Staged runs with frontier models

Rows 1–15 use the staged pipeline; 12 complete it. See the [experiment notes](#experiment-notes)
for the interpretation of individual results and differences in how the runs were conducted.

| # | Problem / variant | Model | Gen. | Generated algorithm | Proof status | Bound order | Output tokens | Lean lines |
|---|---|---|---:|---|---|---|---:|---:|
| [1](01_OneMax_Opus5/README.md) | OneMax | Opus 5 | 1 | [(1+1) EA, rate 1/(n+1)](01_OneMax_Opus5/final.lean#L1260) | [Complete](01_OneMax_Opus5/final.lean#L3734) | O(n³) | n/r | 2,036 |
| [2](02_LeadingOnes_Opus55/README.md) | LeadingOnes | Opus 5.5 | 1 | [fitness-dependent rate 1/(LO+2)](02_LeadingOnes_Opus55/final.lean#L1639) | [Complete](02_LeadingOnes_Opus55/final.lean#L3153) | O(n³) | 160k | 1,262 |
| [3](03_LeadingOnes_e-1_lemma_Opus55/README.md) | LeadingOnes, e⁻¹ lemma on the card | Opus 5.5 | 1 | [fitness-dependent rate 1/(LO+2)](03_LeadingOnes_e-1_lemma_Opus55/final.lean#L1695) | [Complete](03_LeadingOnes_e-1_lemma_Opus55/final.lean#L3448) | O(n²) | 191k | 1,553 |
| [4](04_Jumpk_Opus55/README.md) | Jump_k | Opus 5.5 | 1 | [(1+1) EA, rate 1/(n+1)](04_Jumpk_Opus55/final.lean#L1558) | [Complete](04_Jumpk_Opus55/final.lean#L2895) | O(n^(k+2)) | 144k | 1,086 |
| [5](05_Jumpk_e-1_lemma_Opus55/README.md) | Jump_k, e⁻¹ lemma on the card | Opus 5.5 | 3 | [rate cycling with a learned phase bit](05_Jumpk_e-1_lemma_Opus55/final.lean#L1753) | [Complete](05_Jumpk_e-1_lemma_Opus55/final.lean#L3289) | O(n^(k+1)) | 396k | 1,335 |
| [6](06_CycleUncover_Fable51/README.md) | CycleUncover | Fable 5.1 | 1 | [cycle walk (learn and solve)](06_CycleUncover_Fable51/final.lean#L1397) | [Complete](06_CycleUncover_Fable51/final.lean#L4178) | O(n²) | 538k | 2,373 |
| [7](07_WellCoveredVC_Fable51/README.md) | WellCoveredVC | Fable 5.1 | 1 | [fitness-directed asymmetric mutation](07_WellCoveredVC_Fable51/final.lean#L2038) | [Complete](07_WellCoveredVC_Fable51/final.lean#L4222) | O(n⁴) | 366k | 1,756 |
| [8](08_WellCoveredVC_anonymised_card_Fable51/README.md) | WellCoveredVC, anonymised card | Fable 5.1 | 1 | [polarity-adaptive asymmetric mutation](08_WellCoveredVC_anonymised_card_Fable51/final.lean#L2067) | [Partial: 10g](08_WellCoveredVC_anonymised_card_Fable51/final.lean) | – | 275k | 1,282 |
| [9](09_WellCoveredVC_anonymised_card_Opus55/README.md) | WellCoveredVC, anonymised card | Opus 5.5 | 1 | [regime-switching asymmetric mutation](09_WellCoveredVC_anonymised_card_Opus55/final.lean#L1664) | [Complete](09_WellCoveredVC_anonymised_card_Opus55/final.lean#L3473) | O(n⁴) | 245k | 1,530 |
| [10](10_VertexCover_flat_fitness_Fable51/README.md) | VertexCover, flat fitness | Fable 5.1 | 1 | [edge probe and solve](10_VertexCover_flat_fitness_Fable51/final.lean#L1690) | [Complete](10_VertexCover_flat_fitness_Fable51/final.lean#L4020) | O(n³) | 400k | 1,889 |
| [11](11_BandwidthVC_flat_fitness_Fable51/README.md) | BandwidthVC, flat fitness | Fable 5.1 | 1 | [window probe and solve](11_BandwidthVC_flat_fitness_Fable51/final.lean#L1659) | [Complete](11_BandwidthVC_flat_fitness_Fable51/final.lean#L3595) | O(kn) | 460k | 1,658 |
| [12](12_BandwidthVC_Fable51/README.md) | BandwidthVC | Fable 5.1 | 1 | [direction-adaptive asymmetric mutation](12_BandwidthVC_Fable51/final.lean#L2377) | [Partial: 10g](12_BandwidthVC_Fable51/final.lean) | – | 402k | 1,202 |
| [13](13_BandwidthVC_Fable51_second_session/README.md) | BandwidthVC | Fable 5.1 | 1 | [fill-then-prune mutation](13_BandwidthVC_Fable51_second_session/final.lean#L2397) | [Partial: 10b](13_BandwidthVC_Fable51_second_session/final.lean) | – | 192k | 510 |
| [14](14_BandwidthVC_Opus55/README.md) | BandwidthVC | Opus 5.5 | 1 | [window-repair random search](14_BandwidthVC_Opus55/final.lean#L1906) | [Complete](14_BandwidthVC_Opus55/final.lean#L3910) | Θ(2ⁿ) | 283k | 1,784 |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | SubmodularMin, integer-valued | Opus 5.5 | 5 | [Lovász subgradient descent](15_SubmodularMin_integer_valued_Opus55/final.lean#L1793) | [Complete](15_SubmodularMin_integer_valued_Opus55/final.lean#L5005) | O(n^(2+2c)) | 1.1M | 2,901 |

### Ablations

Rows 16 and 18 remove the staging; row 17 changes to Sonnet; rows 19–21 use open-weight models.

| # | Problem / variant | Model | Gen. | Generated algorithm | Proof status | Bound order | Output tokens | Lean lines |
|---|---|---|---:|---|---|---|---:|---:|
| [16](16_CycleUncover_Fable51_zeroshot/README.md) | CycleUncover | Fable 5.1; zero-shot | 1 | [random search](16_CycleUncover_Fable51_zeroshot/final.lean#L902) | [Complete](16_CycleUncover_Fable51_zeroshot/final.lean#L982) | Θ(2ⁿ) | 41k | 404 |
| [17](17_CycleUncover_Sonnet/README.md) | CycleUncover | Sonnet; staged | 1 | [elitist bit-flip (5 designs)](17_CycleUncover_Sonnet/final.lean#L1690) | [Partial: 10g](17_CycleUncover_Sonnet/final.lean) | – | n/r | 1,146 |
| [18](18_BandwidthVC_Fable51_zeroshot/README.md) | BandwidthVC | Fable 5.1; zero-shot | 1 | [(1+1) EA, rate 1/n](18_BandwidthVC_Fable51_zeroshot/final.lean#L1116) | [Incomplete: `sorry`](18_BandwidthVC_Fable51_zeroshot/final.lean#L1207) | – | 172k | 112 |
| [19](19_OneMax_GoedelProverV2_Gemma4_run1/README.md) | OneMax | Goedel + Gemma; staged | 1 | [per-bit learned bias](19_OneMax_GoedelProverV2_Gemma4_run1/final.lean#L1661) | [Partial: 3](19_OneMax_GoedelProverV2_Gemma4_run1/final.lean) | – | 25.1M | 375 |
| [20](20_OneMax_GoedelProverV2_Gemma4_run2/README.md) | OneMax | Goedel + Gemma; staged | 1 | [per-bit learned bias](20_OneMax_GoedelProverV2_Gemma4_run2/final.lean#L1358) | [Partial: 3](20_OneMax_GoedelProverV2_Gemma4_run2/final.lean) | – | 73.1M | 316 |
| [21](21_OneMax_GoedelProverV2_Gemma4_run3/README.md) | OneMax | Goedel + Gemma; staged | 1 | [random search](21_OneMax_GoedelProverV2_Gemma4_run3/final.lean#L1247) | [Partial: 9c](21_OneMax_GoedelProverV2_Gemma4_run3/final.lean) | – | 124.3M | 725 |

## Experiment notes

* **Rows 3 and 5:** the problem card supplies the additional e⁻¹ inequality. The [card snapshots](#inputs-and-generated-files)
  preserve that change, including the earlier LeadingOnes card without the lemma in row 2.
* **Rows 3 and 9:** as reported in the paper, candidates for the last three and last five stages,
  respectively, were pre-checked directly against the Lean server.
* **Rows 10 and 11:** the algorithm learns the graph and then solves the instance with computation
  that is not charged by the query model. The bounds do not bound that additional computation.
* **Rows 14 and 16:** proof completion comes with an exponential bound. Row 14 improves the
  random-search bound by a constant factor; the zero-shot algorithm in row 16 is random search.
* **Row 15:** the integer-valued submodular card also contains design advice. Consult the archived
  card when comparing methods; the [generation table](#generations) shows the improvement in the
  proved order from O(n^(3+2c)) to O(n^(2+2c)).
* **Row 17:** the exact Sonnet model version was not recorded.
* **Row 18:** `algorithm1_runtime` is left as `sorry`; the
  [comparison theorem](18_BandwidthVC_Fable51_zeroshot/final.lean#L1221)
  `runtimeBound1_beats_random_search` is proved, but this does not supply the missing runtime proof.
* **Rows 19–21:** the formal prover used 256 samples per attempt. In row 21, an earlier
  NotRandomSearch guard admitted an unreachable witness state; the final pipeline fixes this.
  These three rows are the selected open-weight runs in the main table. The paper's appendix
  reports 14 open-weight runs in total; the other 11 are not included in this artefact collection.

These are exploratory runs with differing configurations, not repeated trials of one fixed
benchmark protocol. Re-checking a saved proof establishes its validity relative to the saved
specification; it does not replay the model's discovery process. Row 11 includes its recorded
pipeline exchanges and checkpoint data in the [discovery record](11_BandwidthVC_flat_fitness_Fable51/discovery/README.md).
The other runs' prompt logs and checkpoints, and the outer interactive agent-session transcripts,
are not included in this release.

## Inputs and generated files

**Card** and **pipeline** links below point to archived `*_as_used.lean` snapshots. Where a card
was not saved separately, **embedded in full file** points to the file containing the problem
binding and facts. **Not included** means no separate pipeline snapshot is supplied; the
[pipeline-family mapping](#pipeline-files) identifies the available version, without claiming
that it is an exact historical snapshot. The [current cards](#problem-cards) are for new runs
and may differ from a run's inputs.

Every **full file** is a standalone `final.lean` to re-check with its listed library version.
**Declarations** opens the model-written declarations when saved separately, and **potential**
jumps to the final generation's potential definition when present. An incomplete run may have
an algorithm and a potential without a finished runtime proof.

| # | Problem card as used | Pipeline as used | Generated artefacts | Library |
|---|---|---|---|---|
| [1](01_OneMax_Opus5/README.md) | [embedded in full file](01_OneMax_Opus5/final.lean) | Not included | [full file](01_OneMax_Opus5/final.lean) · [potential](01_OneMax_Opus5/final.lean#L1828) | [legacy](../lean/library_versions/legacy) |
| [2](02_LeadingOnes_Opus55/README.md) | [card](02_LeadingOnes_Opus55/problem_card_as_used.lean) | [pipeline](02_LeadingOnes_Opus55/pipeline_as_used.lean) | [full file](02_LeadingOnes_Opus55/final.lean) · [declarations](02_LeadingOnes_Opus55/accepted_declarations.lean) · [potential](02_LeadingOnes_Opus55/final.lean#L2011) | [current](../lean/library_versions/current) |
| [3](03_LeadingOnes_e-1_lemma_Opus55/README.md) | [card](03_LeadingOnes_e-1_lemma_Opus55/problem_card_as_used.lean) | [pipeline](03_LeadingOnes_e-1_lemma_Opus55/pipeline_as_used.lean) | [full file](03_LeadingOnes_e-1_lemma_Opus55/final.lean) · [declarations](03_LeadingOnes_e-1_lemma_Opus55/accepted_declarations.lean) · [potential](03_LeadingOnes_e-1_lemma_Opus55/final.lean#L2018) | [current](../lean/library_versions/current) |
| [4](04_Jumpk_Opus55/README.md) | [card](04_Jumpk_Opus55/problem_card_as_used.lean) | [pipeline](04_Jumpk_Opus55/pipeline_as_used.lean) | [full file](04_Jumpk_Opus55/final.lean) · [declarations](04_Jumpk_Opus55/accepted_declarations.lean) · [potential](04_Jumpk_Opus55/final.lean#L1921) | [current](../lean/library_versions/current) |
| [5](05_Jumpk_e-1_lemma_Opus55/README.md) | [card](05_Jumpk_e-1_lemma_Opus55/problem_card_as_used.lean) | [pipeline](05_Jumpk_e-1_lemma_Opus55/pipeline_as_used.lean) | [full file](05_Jumpk_e-1_lemma_Opus55/final.lean) · [declarations](05_Jumpk_e-1_lemma_Opus55/accepted_declarations.lean) · [potential](05_Jumpk_e-1_lemma_Opus55/final.lean#L2165) | [current](../lean/library_versions/current) |
| [6](06_CycleUncover_Fable51/README.md) | [embedded in full file](06_CycleUncover_Fable51/final.lean) | Not included | [full file](06_CycleUncover_Fable51/final.lean) · [potential](06_CycleUncover_Fable51/final.lean#L2056) | [legacy](../lean/library_versions/legacy) |
| [7](07_WellCoveredVC_Fable51/README.md) | [card](07_WellCoveredVC_Fable51/problem_card_as_used.lean) | [pipeline](07_WellCoveredVC_Fable51/pipeline_as_used.lean) | [full file](07_WellCoveredVC_Fable51/final.lean) · [potential](07_WellCoveredVC_Fable51/final.lean#L2493) | [current](../lean/library_versions/current) |
| [8](08_WellCoveredVC_anonymised_card_Fable51/README.md) | [card](08_WellCoveredVC_anonymised_card_Fable51/problem_card_as_used.lean) | [pipeline](08_WellCoveredVC_anonymised_card_Fable51/pipeline_as_used.lean) | [full file](08_WellCoveredVC_anonymised_card_Fable51/final.lean) · [declarations](08_WellCoveredVC_anonymised_card_Fable51/accepted_declarations.lean) · [potential](08_WellCoveredVC_anonymised_card_Fable51/final.lean#L2604) | [current](../lean/library_versions/current) |
| [9](09_WellCoveredVC_anonymised_card_Opus55/README.md) | [card](09_WellCoveredVC_anonymised_card_Opus55/problem_card_as_used.lean) | [pipeline](09_WellCoveredVC_anonymised_card_Opus55/pipeline_as_used.lean) | [full file](09_WellCoveredVC_anonymised_card_Opus55/final.lean) · [declarations](09_WellCoveredVC_anonymised_card_Opus55/accepted_declarations.lean) · [potential](09_WellCoveredVC_anonymised_card_Opus55/final.lean#L2042) | [current](../lean/library_versions/current) |
| [10](10_VertexCover_flat_fitness_Fable51/README.md) | [card](10_VertexCover_flat_fitness_Fable51/problem_card_as_used.lean) | Not included | [full file](10_VertexCover_flat_fitness_Fable51/final.lean) · [potential](10_VertexCover_flat_fitness_Fable51/final.lean#L2450) | [legacy](../lean/library_versions/legacy) |
| [11](11_BandwidthVC_flat_fitness_Fable51/README.md) | [card](11_BandwidthVC_flat_fitness_Fable51/problem_card_as_used.lean) | [checkpoint snapshot](11_BandwidthVC_flat_fitness_Fable51/discovery/inputs/pipeline_as_used.lean) | [full file](11_BandwidthVC_flat_fitness_Fable51/final.lean) · [potential](11_BandwidthVC_flat_fitness_Fable51/final.lean#L2336) · [discovery record](11_BandwidthVC_flat_fitness_Fable51/discovery/README.md) | [legacy](../lean/library_versions/legacy) |
| [12](12_BandwidthVC_Fable51/README.md) | [card](12_BandwidthVC_Fable51/problem_card_as_used.lean) | [pipeline](12_BandwidthVC_Fable51/pipeline_as_used.lean) | [full file](12_BandwidthVC_Fable51/final.lean) · [declarations](12_BandwidthVC_Fable51/accepted_declarations.lean) · [potential](12_BandwidthVC_Fable51/final.lean#L2780) | [current](../lean/library_versions/current) |
| [13](13_BandwidthVC_Fable51_second_session/README.md) | [card](13_BandwidthVC_Fable51_second_session/problem_card_as_used.lean) | [pipeline](13_BandwidthVC_Fable51_second_session/pipeline_as_used.lean) | [full file](13_BandwidthVC_Fable51_second_session/final.lean) · [declarations](13_BandwidthVC_Fable51_second_session/accepted_declarations.lean) · [potential](13_BandwidthVC_Fable51_second_session/final.lean#L2837) | [current](../lean/library_versions/current) |
| [14](14_BandwidthVC_Opus55/README.md) | [card](14_BandwidthVC_Opus55/problem_card_as_used.lean) | [pipeline](14_BandwidthVC_Opus55/pipeline_as_used.lean) | [full file](14_BandwidthVC_Opus55/final.lean) · [declarations](14_BandwidthVC_Opus55/accepted_declarations.lean) · [potential](14_BandwidthVC_Opus55/final.lean#L2423) | [current](../lean/library_versions/current) |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | [card](15_SubmodularMin_integer_valued_Opus55/problem_card_as_used.lean) | [pipeline](15_SubmodularMin_integer_valued_Opus55/pipeline_as_used.lean) | [full file](15_SubmodularMin_integer_valued_Opus55/final.lean) · [declarations](15_SubmodularMin_integer_valued_Opus55/accepted_declarations.lean) · [potential](15_SubmodularMin_integer_valued_Opus55/final.lean#L2225) | [current](../lean/library_versions/current) |
| [16](16_CycleUncover_Fable51_zeroshot/README.md) | [embedded in full file](16_CycleUncover_Fable51_zeroshot/final.lean) | Not included | [full file](16_CycleUncover_Fable51_zeroshot/final.lean) | [current](../lean/library_versions/current) |
| [17](17_CycleUncover_Sonnet/README.md) | [embedded in full file](17_CycleUncover_Sonnet/final.lean) | Not included | [full file](17_CycleUncover_Sonnet/final.lean) · [declarations](17_CycleUncover_Sonnet/accepted_declarations.lean) · [potential](17_CycleUncover_Sonnet/final.lean#L2097) | [current](../lean/library_versions/current) |
| [18](18_BandwidthVC_Fable51_zeroshot/README.md) | [card](18_BandwidthVC_Fable51_zeroshot/problem_card_as_used.lean) | [pipeline](18_BandwidthVC_Fable51_zeroshot/pipeline_as_used.lean) | [full file](18_BandwidthVC_Fable51_zeroshot/final.lean) · [declarations](18_BandwidthVC_Fable51_zeroshot/accepted_declarations.lean) | [current](../lean/library_versions/current) |
| [19](19_OneMax_GoedelProverV2_Gemma4_run1/README.md) | [embedded in full file](19_OneMax_GoedelProverV2_Gemma4_run1/final.lean) | Not included | [full file](19_OneMax_GoedelProverV2_Gemma4_run1/final.lean) · [declarations](19_OneMax_GoedelProverV2_Gemma4_run1/accepted_declarations.lean) | [current](../lean/library_versions/current) |
| [20](20_OneMax_GoedelProverV2_Gemma4_run2/README.md) | [embedded in full file](20_OneMax_GoedelProverV2_Gemma4_run2/final.lean) | Not included | [full file](20_OneMax_GoedelProverV2_Gemma4_run2/final.lean) · [declarations](20_OneMax_GoedelProverV2_Gemma4_run2/accepted_declarations.lean) | [current](../lean/library_versions/current) |
| [21](21_OneMax_GoedelProverV2_Gemma4_run3/README.md) | [embedded in full file](21_OneMax_GoedelProverV2_Gemma4_run3/final.lean) | Not included | [full file](21_OneMax_GoedelProverV2_Gemma4_run3/final.lean) · [declarations](21_OneMax_GoedelProverV2_Gemma4_run3/accepted_declarations.lean) · [potential](21_OneMax_GoedelProverV2_Gemma4_run3/final.lean#L1846) | [current](../lean/library_versions/current) |

## Generations

Rows 5 and 15 feed a completed design into the next generation. Each **bound order** links to
that generation's runtime theorem; **algorithm / full file** opens its state definition in the
complete proof file. The last generation is the run's top-level `final.lean`. A **handoff** is
the summary supplied to the next generation, not a standalone proof file; the last-generation
handoffs are retained too.

All three Jump_k generations have order O(n^(k+1)); the improvements are in the constants.
For submodular minimisation, generations 1–2 have order O(n^(3+2c)), and generations 3–5 have
order O(n^(2+2c)), with further constant improvements. These orders are as reported in the paper.

| Run | Generation | Bound order | Algorithm / full file | Model declarations | Handoff |
|---|---:|---|---|---|---|
| [5](05_Jumpk_e-1_lemma_Opus55/README.md) | 1 | [O(n^(k+1))](05_Jumpk_e-1_lemma_Opus55/generations/generation_1/final.lean#L3295) | [Alg1State](05_Jumpk_e-1_lemma_Opus55/generations/generation_1/final.lean#L1649) | [declarations](05_Jumpk_e-1_lemma_Opus55/generations/generation_1/accepted_declarations.lean) | [handoff](05_Jumpk_e-1_lemma_Opus55/generations/generation_1/handoff.lean) |
| [5](05_Jumpk_e-1_lemma_Opus55/README.md) | 2 | [O(n^(k+1))](05_Jumpk_e-1_lemma_Opus55/generations/generation_2/final.lean#L3537) | [Alg2State](05_Jumpk_e-1_lemma_Opus55/generations/generation_2/final.lean#L1803) | [declarations](05_Jumpk_e-1_lemma_Opus55/generations/generation_2/accepted_declarations.lean) | [handoff](05_Jumpk_e-1_lemma_Opus55/generations/generation_2/handoff.lean) |
| [5](05_Jumpk_e-1_lemma_Opus55/README.md) | 3 | [O(n^(k+1))](05_Jumpk_e-1_lemma_Opus55/final.lean#L3289) | [Alg3State](05_Jumpk_e-1_lemma_Opus55/final.lean#L1753) | [declarations](05_Jumpk_e-1_lemma_Opus55/accepted_declarations.lean) | [handoff](05_Jumpk_e-1_lemma_Opus55/generations/generation_3/handoff.lean) |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | 1 | [O(n^(3+2c))](15_SubmodularMin_integer_valued_Opus55/generations/generation_1/final.lean#L4391) | [Alg1State](15_SubmodularMin_integer_valued_Opus55/generations/generation_1/final.lean#L1644) | [declarations](15_SubmodularMin_integer_valued_Opus55/generations/generation_1/accepted_declarations.lean) | Not included |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | 2 | [O(n^(3+2c))](15_SubmodularMin_integer_valued_Opus55/generations/generation_2/final.lean#L4962) | [Alg2State](15_SubmodularMin_integer_valued_Opus55/generations/generation_2/final.lean#L1931) | [declarations](15_SubmodularMin_integer_valued_Opus55/generations/generation_2/accepted_declarations.lean) | [handoff](15_SubmodularMin_integer_valued_Opus55/generations/generation_2/handoff.lean) |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | 3 | [O(n^(2+2c))](15_SubmodularMin_integer_valued_Opus55/generations/generation_3/final.lean#L5098) | [Alg3State](15_SubmodularMin_integer_valued_Opus55/generations/generation_3/final.lean#L1900) | [declarations](15_SubmodularMin_integer_valued_Opus55/generations/generation_3/accepted_declarations.lean) | [handoff](15_SubmodularMin_integer_valued_Opus55/generations/generation_3/handoff.lean) |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | 4 | [O(n^(2+2c))](15_SubmodularMin_integer_valued_Opus55/generations/generation_4/final.lean#L5044) | [Alg4State](15_SubmodularMin_integer_valued_Opus55/generations/generation_4/final.lean#L1834) | [declarations](15_SubmodularMin_integer_valued_Opus55/generations/generation_4/accepted_declarations.lean) | [handoff](15_SubmodularMin_integer_valued_Opus55/generations/generation_4/handoff.lean) |
| [15](15_SubmodularMin_integer_valued_Opus55/README.md) | 5 | [O(n^(2+2c))](15_SubmodularMin_integer_valued_Opus55/final.lean#L5005) | [Alg5State](15_SubmodularMin_integer_valued_Opus55/final.lean#L1793) | [declarations](15_SubmodularMin_integer_valued_Opus55/accepted_declarations.lean) | [handoff](15_SubmodularMin_integer_valued_Opus55/generations/generation_5/handoff.lean) |

## Re-checking

After `scripts/setup_lean.sh`, run these commands from the root of the repository. They call
Lean locally and do not call a model:

```sh
scripts/check_runs.sh --report results/verification.json
scripts/check_runs.sh --require-verified runs/02_LeadingOnes_Opus55
scripts/check_runs.sh --generations runs/15_SubmodularMin_integer_valued_Opus55
scripts/check_runs.sh --generations --report results/verification-all-generations.json
```

[verification_manifest.json](verification_manifest.json) records the expected result for all
21 final-run files and the six earlier-generation files. The checker selects these explicit
paths, so a missing artefact or misspelled run directory cannot be silently skipped. For each
file, it compiles the saved source, probes the expected declaration in Lean's environment, and
checks its `#print axioms` output. The two zero-shot comparison theorems are also required.

| Label | Conditions |
|---|---|
| `VERIFIED` | The required runtime theorem and any additional required theorems exist, depend only on `propext`, `Classical.choice`, and `Quot.sound` (or a subset), and the file has no `sorry` warnings. |
| `EXPECTED_INCOMPLETE` | The file compiles and matches the recorded incomplete outcome: the runtime theorem is absent, or row 18 retains exactly its documented admission. It does **not** count as a verified runtime proof. |
| `FAILED` | Compilation fails, a required theorem or axiom report is missing, unapproved axioms or unexpected admissions occur, a check times out, or the observed outcome differs from the manifest. |

Row 18 must still prove `runtimeBound1_beats_random_search`; only its runtime theorem is allowed
to depend on `sorryAx`. A newly completed formerly incomplete run requires an explicit manifest
update, rather than silently changing the recorded experiment.

For the unchanged collection, the expected summaries are:

```text
# The 21 main-table final files:
Summary: 13 VERIFIED, 8 EXPECTED_INCOMPLETE, 0 FAILED.
# With --generations, including all six earlier-generation files:
Summary: 19 VERIFIED, 8 EXPECTED_INCOMPLETE, 0 FAILED.
```

These are expected totals, not a substitute for running the checks. Thirteen includes the
completed zero-shot run in row 16; twelve of the fifteen staged frontier-model runs completed.

The [full check of 10 December 2026](../verification/2026-12-10/README.md) observed these
27-file totals: **19 `VERIFIED`, eight `EXPECTED_INCOMPLETE`, zero `FAILED`**. Its archive
links every checked source file and records the source fingerprints, dependency revisions,
per-file timings, and machine-readable results.

**Exit status:** 0 means the selected results match the manifest, including expected incomplete
runs. An unexpected failure returns 1; invalid arguments or configuration return 2.
`--require-verified` also returns 1 if any selected artefact is `EXPECTED_INCOMPLETE`.
An interrupted check or failed library restoration cannot produce a successful report.

**Reports:** `--report <path>` writes one JSON document with per-file status, theorem dependencies,
source SHA-256, elapsed time, and separate `matches_expectations` and `all_verified` flags.
`--json` prints that document instead of the progress messages. A partial selection or interrupted
run must not be presented as verification of the entire collection; the report records how many
artefacts were selected and how many were checked. For a release, run the full `--generations`
command and archive its report alongside that source version.

The checker switches between the two [library versions](#library-versions) as needed and restores
the version that was active before the check. Do not run a library-switching check concurrently
with a pipeline using the same checkout. Most files check in a minute or two on a laptop. Rows 6
and 15, and the earlier generations of row 15, can take ten to twenty minutes each. The default
per-file and per-rebuild timeout is 1,800 seconds; change it with `--timeout`.

`scripts/smoke_test.sh` verifies a file through kimina-lean-server and requires `VERIFIED`.
The direct server checker uses the same manifest and outcome rules:

```sh
python3 scripts/check_kimina.py --require-verified runs/04_Jumpk_Opus55/final.lean
python3 scripts/check_kimina.py --json runs/18_BandwidthVC_Fable51_zeroshot/final.lean
# A new file outside the collection needs an explicit target theorem:
python3 scripts/check_kimina.py --theorem algorithm1_runtime path/to/new_result.lean
```

The server must already serve the appropriate library version. The server checker refuses a
selection that mixes library versions and never switches a live server's library.

The checker regression tests need only Python's standard library; the optional integration tests
also compile small examples with Lean, including admitted proofs and unapproved axioms:

```sh
python3 -m unittest discover -s scripts/tests -v
ALGLEANER_TEST_LEAN=1 python3 -m unittest discover -s scripts/tests -v
```

## Files

| file | content |
|---|---|
| [verification_manifest.json](verification_manifest.json) | Collection-wide expectations: library version, required runtime theorem, completed or incomplete outcome, and any additional required theorems for every saved final file. |
| `final.lean` | The Lean file produced by the pipeline. For a run that completed, this is the consolidated file written by the pipeline at the end of the run (pipeline preamble and API, problem card, and every accepted declaration, ending with the runtime theorem), with its `import` lines moved to the top of the file. For an incomplete staged run, it is the complete file that Lean checked when the last passed stage was accepted, taken from the pipeline's logs. The incomplete zero-shot run in row 18 also retains its admitted runtime theorem. |
| `accepted_declarations.lean` | Where available: the declarations written by the model for that generation, without the pipeline preamble, API and problem card. This is not a stand-alone Lean file. |
| `problem_card_as_used.lean` | Where available: the problem card as used in this run. Cards changed between runs; the latest versions are in `lean/problems/cards/`. The card is also contained in `final.lean`. |
| `pipeline_as_used.lean` | Where available: the pipeline file as used in this run. |
| `generations/` | Runs with several generations only: the files of the earlier generations (`final.lean` of each is the consolidated file of that generation, `handoff.lean` the summary passed to the next generation). The top-level `final.lean` is the last generation, which is the one reported in the table. |
| `README.md` | Row of the table, library version, main theorem and the result of re-checking it. |

`final.lean` is the file to check. The other files are there for reference.

## Pipeline files

The staged pipeline changed during the experiments. All versions are in `lean/problems/`.

| pipeline file | rows |
|---|---|
| [pipeline_optimisation_v2.lean](../lean/problems/pipeline_optimisation_v2.lean) (current; 28 stages) | 2 to 5, 7 to 9, 12 to 15 |
| [pipeline_optimisation.lean](../lean/problems/pipeline_optimisation.lean) (its predecessor) | 6, 10, 11, 17, 19 |
| [pipeline_claude_opus_48_split_v9.lean](../lean/problems/pipeline_claude_opus_48_split_v9.lean), [pipeline_claude_opus_48_split_v8.lean](../lean/problems/pipeline_claude_opus_48_split_v8.lean) (earlier versions) | v9: 1, 20; v8: 21 |
| [pipeline_optimisation_zeroshot.lean](../lean/problems/pipeline_optimisation_zeroshot.lean) (one stage; the zero-shot ablation) | 16, 18 |

## Problem cards

The cards are in `lean/problems/cards/`; select one with `PROBLEM=<name>`.

| card | problem | rows |
|---|---|---|
| [onemax](../lean/problems/cards/onemax.lean) | OneMax | 1, 19 to 21 |
| [lo](../lean/problems/cards/lo.lean) | LeadingOnes, with every name removed. The card now includes the e⁻¹ lemma of row 3; row 2 used it without the lemma. | 2, 3 |
| [jump_k](../lean/problems/cards/jump_k.lean) | Jump_k, with every name removed | 4 |
| [jump_k_exp](../lean/problems/cards/jump_k_exp.lean) | the same, with the e⁻¹ lemma | 5 |
| [laminate](../lean/problems/cards/laminate.lean) | CycleUncover | 6, 16, 17 |
| [well_covered_vertex_cover](../lean/problems/cards/well_covered_vertex_cover.lean) | vertex cover on well-covered graphs | 7 |
| [wcvc](../lean/problems/cards/wcvc.lean) | the same problem, with every name removed | 8, 9 |
| [vertex_cover](../lean/problems/cards/vertex_cover.lean) | vertex cover | 10 |
| [bandwidth_vertex_cover_flat_fitness](../lean/problems/cards/bandwidth_vertex_cover_flat_fitness.lean) | vertex cover on graphs of bounded bandwidth, flat fitness | 11 |
| [bandwidth_vertex_cover](../lean/problems/cards/bandwidth_vertex_cover.lean) | vertex cover on graphs of bounded bandwidth, graded fitness | 12 to 14, 18 |
| [submodular_minimisation_integer_valued](../lean/problems/cards/submodular_minimisation_integer_valued.lean) | integer-valued submodular minimisation | 15 |

The other cards in that directory (`leadingones`, `maxsat`, `submodular_minimisation`) were not
used for the runs of the paper.

## Library versions

The library changed once during the experiments. The change is in
`lean/Leanec4/CombinatorialRuntime.lean` and `lean/Leanec4/RandomSearch.lean`. The mass hypotheses
(`p_mass`, `q_mass`, `r_mass`, `jump_mass`) of the combinatorial drift theorem
`runtime_bbalg_of_combinatorial_natural`, and of the lemmas it is built from, may now assume that
the state is reachable (`ReachableWith ...`). This weakens the hypotheses, so the theorem becomes
stronger. However, runs made before the change prove the earlier, unconditional hypotheses, and
these proofs do not unify with the new statement. Such runs are checked against the earlier
version. This concerns rows 1, 6, 10 and 11: all four are complete runs made before the change.
Every other run checks against the current version.

```sh
scripts/select_library.sh legacy     # copies lean/library_versions/legacy/ into lean/Leanec4/ and rebuilds
scripts/select_library.sh current    # back to the current version
```

`lean/Leanec4/` holds the current version. `scripts/check_runs.sh` switches versions
automatically, and `run.sh` refuses to start a pipeline run while the legacy version is selected.
The other library modules are the same in both versions.

## Notes on the files

* The files were produced by the pipeline. The only changes are these: `import` lines were moved
  to the top of the file where needed; files of incomplete runs were extracted from the logs as
  described above; and cluster job numbers, file-system paths and experiment-tracking URLs were
  removed from comments. Declarations and proofs are unchanged.
* The long comment at the top of each `final.lean` and of each pipeline file is the pipeline's
  internal design log, and is not sent to the model. It mentions earlier runs by their random
  run identifiers (such as `celestial-lake-792`), which are also used in the appendix of the
  paper.
* Row 11 includes its pipeline logs and checkpoint exports in its discovery record. These are
  not included for the other runs. Outer interactive agent-session transcripts are not included.
