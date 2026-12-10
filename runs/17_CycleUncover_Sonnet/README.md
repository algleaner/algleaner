# Row 17: CycleUncover, Claude Sonnet

Row 17 of the table of runs in the paper.

| | |
|---|---|
| Problem | CycleUncover |
| Model | Claude Sonnet |
| Pipeline | staged pipeline (`pipeline_optimisation.lean`) |
| Generations | 1 |
| Algorithm | elitist bit-flip (5 designs) |
| Complete | no (10g) |
| Pipeline run identifier | `vague-river-759` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
The run did not reach its runtime theorem, so `final.lean` ends with the declarations of the last passed stage.

`final.lean` is the file accepted at Stage 10g, the last passed stage (Design 4 of the five designs).

## Files

- `accepted_declarations.lean`
- `final.lean`
