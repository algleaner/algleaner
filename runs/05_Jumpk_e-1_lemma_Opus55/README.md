# Row 5: Jump_k, e^-1 lemma, Claude Opus 5.5

Row 5 of the table of runs in the paper.

| | |
|---|---|
| Problem | Jump_k, e^-1 lemma |
| Model | Claude Opus 5.5 |
| Pipeline | staged pipeline (`pipeline_optimisation_v2.lean`) |
| Generations | 3 |
| Algorithm | rate cycling with a learned phase bit |
| Complete | yes |
| Pipeline run identifier | `celestial-lake-792` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
`#print axioms` reports:

- `algorithm3_runtime`: propext, Classical.choice, Quot.sound

## Files

- `accepted_declarations.lean`
- `final.lean`
- `generations/generation_1/accepted_declarations.lean`
- `generations/generation_1/final.lean`
- `generations/generation_1/handoff.lean`
- `generations/generation_2/accepted_declarations.lean`
- `generations/generation_2/final.lean`
- `generations/generation_2/handoff.lean`
- `generations/generation_3/handoff.lean`
- `pipeline_as_used.lean`
- `problem_card_as_used.lean`
