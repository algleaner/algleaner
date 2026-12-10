# Row 15: SubmodularMin, integer-valued, Claude Opus 5.5

Row 15 of the table of runs in the paper.

| | |
|---|---|
| Problem | SubmodularMin, integer-valued |
| Model | Claude Opus 5.5 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 5 |
| Algorithm | Lovász subgradient descent |
| Complete | yes |
| Pipeline run identifier | `breezy-sun-789` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm5_runtime`: propext, Classical.choice, Quot.sound

## Files

- `accepted_declarations.lean`
- `final.lean`
- `generations/generation_1/accepted_declarations.lean`
- `generations/generation_1/final.lean`
- `generations/generation_2/accepted_declarations.lean`
- `generations/generation_2/final.lean`
- `generations/generation_2/handoff.lean`
- `generations/generation_3/accepted_declarations.lean`
- `generations/generation_3/final.lean`
- `generations/generation_3/handoff.lean`
- `generations/generation_4/accepted_declarations.lean`
- `generations/generation_4/final.lean`
- `generations/generation_4/handoff.lean`
- `generations/generation_5/handoff.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
