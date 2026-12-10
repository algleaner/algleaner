# Row 11: BandwidthVC, flat fitness, Claude Fable 5.1

Row 11 of the table of runs in the paper.

| | |
|---|---|
| Problem | BandwidthVC, flat fitness |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation.lean`) |
| Generations | 1 |
| Algorithm | window probing + exact solve |
| Complete | yes |
| Pipeline run identifier | `misty-dawn-741` |

Library version: **legacy** (see `../README.md`, "Library versions").

## Inspect the discovery

[A guard forces an algorithm redesign](discovery/README.md) follows this run through all 72
recorded attempts, including the Adaptiveness failure and five backtracks discussed in the
paper's appendix. It includes the original pipeline exchanges, the exact pipeline snapshot
recovered from a checkpoint, all saved checkpoint data in JSON, and a linked timeline.

The final runtime theorem and the revised Adaptiveness theorem were also re-checked for this
record; see [the verification report](discovery/verification.json).

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the legacy library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `final.lean`
- `problem_card_as_used.lean`
- `discovery/`: the complete recorded pipeline trace and its provenance
