# Row 7: WellCoveredVC, Claude Fable 5.1

Row 7 of the table of runs in the paper.

| | |
|---|---|
| Problem | WellCoveredVC |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 1 |
| Algorithm | fitness-directed asym. mutation |
| Complete | yes |
| Pipeline run identifier | `comic-microwave-775` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `final.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
