# Row 13: BandwidthVC, Claude Fable 5.1

Row 13 of the table of runs in the paper.

| | |
|---|---|
| Problem | BandwidthVC |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 1 |
| Algorithm | fill-then-prune mutation |
| Complete | no (10b) |
| Pipeline run identifier | `wise-cosmos-780` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
The run did not reach its runtime theorem, so `final.lean` ends with the declarations of the last passed stage.

`final.lean` is the file accepted at Stage 10b, the last passed stage. At Stage 10c the model reported the speed-up certificate as false for its design and left it as `sorry`, so no later stage was accepted.

## Files

- `accepted_declarations.lean`
- `final.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
