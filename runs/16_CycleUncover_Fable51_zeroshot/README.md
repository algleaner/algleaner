# Row 16: CycleUncover, Claude Fable 5.1

Row 16 of the table of runs in the paper.

| | |
|---|---|
| Problem | CycleUncover |
| Model | Claude Fable 5.1 |
| Pipeline | zero-shot ablation (`pipeline_optimisation_zeroshot.lean`) |
| Generations | 1 |
| Algorithm | random search |
| Complete | yes |
| Pipeline run identifier | `crimson-frost-727` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound
- `runtimeBound1_beats_random_search`: propext, Classical.choice, Quot.sound

The consolidated file written by the pipeline at the end of this run lists the three measurability lemmas after the declaration that uses them, so it does not compile as written. `final.lean` is instead the file Lean checked when the single stage was accepted, taken from the pipeline log; it contains the same declarations in the order the model submitted them.

## Files

- `final.lean`
