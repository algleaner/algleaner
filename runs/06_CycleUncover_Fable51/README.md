# Row 6: CycleUncover, Claude Fable 5.1

Row 6 of the table of runs in the paper.

| | |
|---|---|
| Problem | CycleUncover |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation.lean`) |
| Generations | 1 |
| Algorithm | cycle walk (learn-then-solve) |
| Complete | yes |
| Pipeline run identifier | `cerulean-surf-725` |

Library version: **legacy** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the legacy library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `final.lean`
