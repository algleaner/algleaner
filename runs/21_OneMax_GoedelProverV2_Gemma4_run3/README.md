# Row 21: OneMax, Goedel-Prover-V2-32B + Gemma 4

Row 21 of the table of runs in the paper.

| | |
|---|---|
| Problem | OneMax |
| Model | Goedel-Prover-V2-32B + Gemma 4 |
| Pipeline | staged pipeline (`pipeline_claude_opus_48_split_v8.lean`) |
| Generations | 1 |
| Algorithm | random search (fixed biases 1/2) |
| Complete | no (9c) |
| Pipeline run identifier | `golden-yogurt-711` |

Library version: **current** (see `../README.md`, "Library versions").

## Re-check

`final.lean` checks, 0 errors with Lean `v4.9.0-rc1` against the current library.
The run did not reach its runtime theorem, so `final.lean` ends with the declarations of the last passed stage.

Open-weight run on the vLLM backend. `final.lean` is the compiled file of the sample accepted at Stage 9c on the last of the run's passes through that stage; Stage 9d was never passed.

## Files

- `accepted_declarations.lean`
- `final.lean`
