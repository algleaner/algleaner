# Row 1: OneMax, Claude Opus 5

Row 1 of the table of runs in the paper.

| | |
|---|---|
| Problem | OneMax |
| Model | Claude Opus 5 |
| Pipeline | staged pipeline (`pipeline_claude_opus_48_split_v9.lean`) |
| Generations | 1 |
| Algorithm | (1+1) EA, rate 1/(n+1) |
| Complete | yes |
| Pipeline run identifier | `lucky-cosmos-717` |

Library version: **legacy** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the legacy library.
`#print axioms` reports:

- `algorithm1_runtime`: propext, Classical.choice, Quot.sound

## Files

- `final.lean`
