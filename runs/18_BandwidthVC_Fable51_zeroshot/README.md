# Row 18: BandwidthVC, Claude Fable 5.1

Row 18 of the table of runs in the paper.

| | |
|---|---|
| Problem | BandwidthVC |
| Model | Claude Fable 5.1 |
| Pipeline | zero-shot ablation (`pipeline_optimisation_zeroshot.lean`) |
| Generations | 1 |
| Algorithm | (1+1) EA, rate 1/n |
| Complete | no |
| Pipeline run identifier | `helpful-smoke-778` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors, 1 `sorry` with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound, sorryAx
- `runtimeBound1_beats_random_search`: propext, Classical.choice, Quot.sound

The model left its runtime theorem `algorithm1_runtime` as a documented `sorry`; only the comparison with random search is proved (the table entry "no").

## Files

- `accepted_declarations.lean`
- `final.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
