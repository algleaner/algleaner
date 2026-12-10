# Row 20: OneMax, Goedel-Prover-V2-32B + Gemma 4

Row 20 of the table of runs in the paper.

| | |
|---|---|
| Problem | OneMax |
| Model | Goedel-Prover-V2-32B + Gemma 4 |
| Pipeline | staged pipeline (`pipeline_claude_opus_48_split_v9.lean`) |
| Generations | 1 |
| Algorithm | per-bit learned bias (PBIL-like) |
| Complete | no (3) |
| Pipeline run identifier | `avid-waterfall-734` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
The run did not reach its runtime theorem, so `final.lean` ends with the declarations of the last passed stage.

Open-weight run on the vLLM backend. `final.lean` is the compiled file of the sample accepted at Stage 3, the last passed stage; Stage 4 was never passed.

## Files

- `accepted_declarations.lean`
- `final.lean`
