# Row 9: WellCoveredVC, anonymised card, Claude Opus 5.5

Row 9 of the table of runs in the paper.

| | |
|---|---|
| Problem | WellCoveredVC, anonymised card |
| Model | Claude Opus 5.5 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 1 |
| Algorithm | regime-switching asym. mutation |
| Complete | yes |
| Pipeline run identifier | `happy-frost-781` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `accepted_declarations.lean`
- `final.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
