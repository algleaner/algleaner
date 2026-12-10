# Row 4: Jump_k, Claude Opus 5.5

Row 4 of the table of runs in the paper.

| | |
|---|---|
| Problem | Jump_k |
| Model | Claude Opus 5.5 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 1 |
| Algorithm | (1+1) EA, rate 1/(n+1) |
| Complete | yes |
| Pipeline run identifier | `sage-sea-788` |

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
