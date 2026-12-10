# Row 8: WellCoveredVC, anonymised card, Claude Fable 5.1

Row 8 of the table of runs in the paper.

| | |
|---|---|
| Problem | WellCoveredVC, anonymised card |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 1 |
| Algorithm | polarity-adaptive asym. mutation |
| Complete | no (10g) |
| Pipeline run identifier | `still-fog-776` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
The run did not reach its runtime theorem, so `final.lean` ends with the declarations of the last passed stage.

`final.lean` is the file accepted at Stage 10g, the last passed stage.

## Files

- `accepted_declarations.lean`
- `final.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
