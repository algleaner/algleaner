# Row 10: VertexCover, flat fitness, Claude Fable 5.1

Row 10 of the table of runs in the paper.

| | |
|---|---|
| Problem | VertexCover, flat fitness |
| Model | Claude Fable 5.1 |
| Pipeline | staged pipeline (`pipeline_optimisation.lean`) |
| Generations | 1 |
| Algorithm | edge probing + exact solve |
| Complete | yes |
| Pipeline run identifier | `noble-fog-738` |

Library version: **legacy** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the legacy library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `final.lean`
- `problem_card_as_used.lean`
