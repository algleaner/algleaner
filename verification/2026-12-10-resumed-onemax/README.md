# Completed OneMax example — 10 December 2026

**All 28 pipeline stages completed, and the exported proof passed an independent Lean check.**

[Complete Lean file](final.lean) · [Verification report](verification.json) · [Checker output](console.txt) · [Run provenance](provenance.json) · [Usage records](usage.jsonl) · [Source fingerprints](source-snapshot.json) · [Checksums](SHA256SUMS)

This is a validation example for the `headless` backend, separate from the 21 paper-table runs.
The model was Claude Opus 5.5 (`claude-opus-5-5`), at effort `high`, solving the OneMax problem
card. It generated the algorithm and proofs through the pipeline.

## What completed

The original trial, `gallant-dragon-822`, started on 1 December and stopped after a network
failure while attempting stage 26 of 28. On 10 December, its saved accepted code was rechecked
with the corrected verifier before resuming. The original checkpoint was preserved.

The resumed trial passed its three remaining stages—`DriftSetMass`, `JumpMass`, and
`RuntimeBound`—in three model calls. It ran from 17:16:53 to 17:25:43 UTC, including local proof
checks. The pipeline exited successfully and saved the complete generation.

The pipeline embedded in the checkpoint is identical to the current release pipeline with the
OneMax card applied, apart from the release copyright/licence header. This was a resumed run on
macOS arm64, separate from the clean Docker installation test.

## Independent verification

After adding the release copyright/licence header, the complete exported file was compiled
afresh with `lake env lean`. The check took 113.8 seconds on the recorded host and required:

| Required theorem | Result |
|---|---|
| `algorithm1_runtime` | `VERIFIED` |
| `algorithm1_adaptiveness` | `VERIFIED` |
| `drift1_beats_drift0` | `VERIFIED` |

Each theorem depended only on `propext`, `Classical.choice`, and `Quot.sound`. The additional
audit of all kernel-safe local declarations and every local axiom found only those same three
axioms. Lean returned no `sorry` warnings and exited successfully. A fresh end-of-code marker
confirmed that the complete file had been checked.

To repeat the runtime-theorem check from the repository root, with the current Lean library and
Python dependencies installed:

```sh
scripts/smoke_test.sh --theorem algorithm1_runtime \
  verification/2026-12-10-resumed-onemax/final.lean
```

This calls no model. Substitute `algorithm1_adaptiveness` or `drift1_beats_drift0` to check either
additional theorem with the same command. The archived report records all three and the audit
of local declarations in one independent compilation.

## Observed usage

| Phase | CLI calls | Output tokens | Reported cost, USD |
|---|---:|---:|---:|
| Original trial, 1 December | 38 | 708,466 | 24.81 |
| Resumed trial, 10 December | 3 | 18,222 | 2.02 |
| Total | 41 | 726,688 | 26.84 |

The total uses unrounded per-call costs. Five original CLI requests failed; these requests are
included in the call count. Output-token counts include reasoning tokens as reported by the CLI.
Costs are CLI list-price estimates, not a bill. The resumed run used subscription authentication.

This is one completed example, not a success-rate or cost guarantee. Separate release-debugging
trials stopped on 10 December reported about $10.88 and are excluded from this example's total.
Backtracking, unsuccessful proofs, model changes, and network failures can change the cost of
another run substantially. The nine-day pause between phases is not execution time.

## Provenance

The provenance record identifies the original checkpoint and embedded pipeline by SHA-256,
records the resumption settings and costs, and distinguishes the raw generated file from the
release copy with its added header. The source snapshot fingerprints the driver, verification
policy, and Lean library used for the completed example. The release candidate had not yet
been committed, so these fingerprints identify the checked sources.

The usage archive retains per-call timestamps, model settings, token counts, outcomes, and
reported costs. It omits local session identifiers and unrelated process metadata. Original
usage-file fingerprints are recorded in the provenance file.
