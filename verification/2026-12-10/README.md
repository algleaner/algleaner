# Full release verification — 10 December 2026

**All 27 saved artefacts match their recorded expectations: 19 VERIFIED, eight EXPECTED_INCOMPLETE, zero FAILED.**

The eight incomplete results are historical experimental outputs, not verified runtime proofs.
The report therefore has `matches_expectations: true` and `all_verified: false`.

[Machine-readable report](verification.json) · [Checked source hashes](source-snapshot.json) · [Dependency revisions](dependencies.json) · [Checksums](SHA256SUMS)

## Coverage

| Library | Files checked | VERIFIED | EXPECTED_INCOMPLETE | FAILED |
|---|---:|---:|---:|---:|
| Current | 23 | 15 | 8 | 0 |
| Legacy | 4 | 4 | 0 | 0 |

The collection comprises the 21 main-table final files and six earlier-generation files. A
`VERIFIED` result requires the named theorem, its permitted axiom dependencies, and no admissions.
The zero-shot comparison theorems are checked where required by the manifest.

## Observed results

Elapsed times are observations on the recorded host while other release checks were
running, not performance guarantees.

| Paper row | Generation | Library | Outcome | Seconds | Checked artefact |
|---:|---:|---|---|---:|---|
| 1 | 1 | legacy | `VERIFIED` | 168.1 | [Lean source](../../runs/01_OneMax_Opus5/final.lean) |
| 2 | 1 | current | `VERIFIED` | 57.7 | [Lean source](../../runs/02_LeadingOnes_Opus55/final.lean) |
| 3 | 1 | current | `VERIFIED` | 27.1 | [Lean source](../../runs/03_LeadingOnes_e-1_lemma_Opus55/final.lean) |
| 4 | 1 | current | `VERIFIED` | 25.2 | [Lean source](../../runs/04_Jumpk_Opus55/final.lean) |
| 5 | 1 | current | `VERIFIED` | 42.3 | [Lean source](../../runs/05_Jumpk_e-1_lemma_Opus55/generations/generation_1/final.lean) |
| 5 | 2 | current | `VERIFIED` | 70.0 | [Lean source](../../runs/05_Jumpk_e-1_lemma_Opus55/generations/generation_2/final.lean) |
| 5 | 3 | current | `VERIFIED` | 106.1 | [Lean source](../../runs/05_Jumpk_e-1_lemma_Opus55/final.lean) |
| 6 | 1 | legacy | `VERIFIED` | 805.1 | [Lean source](../../runs/06_CycleUncover_Fable51/final.lean) |
| 7 | 1 | current | `VERIFIED` | 125.0 | [Lean source](../../runs/07_WellCoveredVC_Fable51/final.lean) |
| 8 | 1 | current | `EXPECTED_INCOMPLETE` | 86.1 | [Lean source](../../runs/08_WellCoveredVC_anonymised_card_Fable51/final.lean) |
| 9 | 1 | current | `VERIFIED` | 63.4 | [Lean source](../../runs/09_WellCoveredVC_anonymised_card_Opus55/final.lean) |
| 10 | 1 | legacy | `VERIFIED` | 30.3 | [Lean source](../../runs/10_VertexCover_flat_fitness_Fable51/final.lean) |
| 11 | 1 | legacy | `VERIFIED` | 34.7 | [Lean source](../../runs/11_BandwidthVC_flat_fitness_Fable51/final.lean) |
| 12 | 1 | current | `EXPECTED_INCOMPLETE` | 154.9 | [Lean source](../../runs/12_BandwidthVC_Fable51/final.lean) |
| 13 | 1 | current | `EXPECTED_INCOMPLETE` | 29.7 | [Lean source](../../runs/13_BandwidthVC_Fable51_second_session/final.lean) |
| 14 | 1 | current | `VERIFIED` | 40.2 | [Lean source](../../runs/14_BandwidthVC_Opus55/final.lean) |
| 15 | 1 | current | `VERIFIED` | 621.9 | [Lean source](../../runs/15_SubmodularMin_integer_valued_Opus55/generations/generation_1/final.lean) |
| 15 | 2 | current | `VERIFIED` | 834.7 | [Lean source](../../runs/15_SubmodularMin_integer_valued_Opus55/generations/generation_2/final.lean) |
| 15 | 3 | current | `VERIFIED` | 1349.2 | [Lean source](../../runs/15_SubmodularMin_integer_valued_Opus55/generations/generation_3/final.lean) |
| 15 | 4 | current | `VERIFIED` | 1333.1 | [Lean source](../../runs/15_SubmodularMin_integer_valued_Opus55/generations/generation_4/final.lean) |
| 15 | 5 | current | `VERIFIED` | 1282.0 | [Lean source](../../runs/15_SubmodularMin_integer_valued_Opus55/final.lean) |
| 16 | 1 | current | `VERIFIED` | 17.3 | [Lean source](../../runs/16_CycleUncover_Fable51_zeroshot/final.lean) |
| 17 | 1 | current | `EXPECTED_INCOMPLETE` | 46.2 | [Lean source](../../runs/17_CycleUncover_Sonnet/final.lean) |
| 18 | 1 | current | `EXPECTED_INCOMPLETE` | 11.8 | [Lean source](../../runs/18_BandwidthVC_Fable51_zeroshot/final.lean) |
| 19 | 1 | current | `EXPECTED_INCOMPLETE` | 21.5 | [Lean source](../../runs/19_OneMax_GoedelProverV2_Gemma4_run1/final.lean) |
| 20 | 1 | current | `EXPECTED_INCOMPLETE` | 39.6 | [Lean source](../../runs/20_OneMax_GoedelProverV2_Gemma4_run2/final.lean) |
| 21 | 1 | current | `EXPECTED_INCOMPLETE` | 13.8 | [Lean source](../../runs/21_OneMax_GoedelProverV2_Gemma4_run3/final.lean) |

## Method and provenance

After the release copyright/licence headers were added, the unmodified release checker
ran in two independent copies of the same source snapshot,
one group for each required library. Each group used `--generations` with explicit run directories.
The legacy group switched and rebuilt its library, then restored the current library. The library
in the release checkout itself remained unchanged. The source snapshot records hashes of all
27 proof files, the verification manifest and checker, both library versions, and the Lean project
configuration. These hashes still matched the release files when the check finished.

The release files were untracked at the time of checking, so source hashes identify this candidate;
this report does not claim to identify an existing release tag or commit. Archive it with the
corresponding tagged release.

All fetched dependency revisions matched the pinned Lake manifest. The REPL checkout has the
documented local patch, archived as [repl-local.patch](repl-local.patch). These checks invoked Lean
directly and did not use the REPL server. A separate [library build check](build-cache-audit.json)
completed successfully with all 13 compiled library modules unchanged. Existing dependency build
caches were reused: this check does not establish a clean installation or Docker build. No language
model was called. Absolute report destinations in the console logs are normalized to filenames
for publication.

- Current group: [report](current.json), [invocation](current-invocation.json), [console](current-console.txt), [completion](current-completion.json).
- Legacy group: [report](legacy.json), [invocation](legacy-invocation.json), [console](legacy-console.txt), [completion](legacy-completion.json).

## Repeat or audit the check

From the repository root, to run Lean over the full collection again:

```sh
scripts/check_runs.sh --generations --report results/verification-all-generations.json
```

To check that this archived report covers all 27 files and still matches the source files, without
running Lean or a model:

```sh
python3 verification/verify_report.py verification/2026-12-10
```
