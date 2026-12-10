# A discovery record: a guard forces an algorithm redesign

This is the recorded pipeline trace for **row 11, BandwidthVC with flat fitness**, run
`misty-dawn-741`: the example discussed in the paper draft's Appendix I, **“Pipeline progress
and per-stage statistics,”** under “A guard rejecting a design.” It follows the run from its
first proposal to its final runtime theorem, including the unsuccessful attempts.

The standalone `.lean` exports include a release copyright/licence comment header added on
10 December 2026. Their recorded Lean code is unchanged. The exact headers and pre-header
hashes are recorded in [source-notices.json](../../../verification/source-notices.json);
the [source inventory](source_inventory.json) identifies this publication transformation.
Prompt logs, responses and checkpoint contents retain the recorded experiment text.

**Start here:** [the full 72-attempt timeline](timeline.md) ·
[the first failure explanation](excerpts/r008-response.md) ·
[the revised design](excerpts/r036-response.md) ·
[the final proof](../final.lean#L3595) · [fresh verification](verification.json).

## What happened

The algorithm learns a graph of known bandwidth by querying candidate edges, records the
answers in a table, and uses that table to choose a minimum vertex cover. The first design
scheduled all its probes before querying a solution. During that initial phase, the query
schedule depended on the round counter rather than the answers received.

The **Adaptiveness** guard (Stage 5) requires a reachable state in which changing a fitness
answer changes the query two steps later. At round 8, the model explained that its design did
not satisfy this requirement and returned an admitted proof (`sorry`). The pipeline rejected
the attempt. The explanation already proposed interleaving probes with queries of the solution
to the currently learned graph.

After repeated failures, the pipeline backtracked five times, successively reaching Stages
4, 3, 2, 1c, and 1. The fifth backtrack finally reopened the algorithm definition. At round 36,
the model changed the schedule: **probe on even rounds, query a solution to the current table
on odd rounds**. It also changed the probe window from distance at most k to k+1, keeping the
schedule nonempty when k=0. Following one further failed proof attempt, the new design passed
Adaptiveness at round 42. The run then completed the potential, drift, and runtime stages,
finishing at round 71.

The guard did not supply a formal disproof of the first design: the archive records a failed
proof attempt and the model's explanation. The revised design has an accepted guard proof,
which has also been checked again for this release. This trace illustrates a guard affecting
a design; it is not a controlled comparison with a pipeline without that guard.

```mermaid
flowchart LR
    A[Probe everything, then solve] --> B[Adaptiveness proof fails]
    B --> C[Five backtracks reopen the design]
    C --> D[Alternate probing and solving]
    D --> E[Guard and runtime proofs accepted]
```

## Follow the evidence

Round numbers below are **zero-based**, matching the log filenames. Add one for the round
number in the paper's progress figure. Stage labels such as 1c and 10j are the paper's labels,
not the zero-based stage indices used inside the driver.

| Round | Event | Read the original response or checked source |
|---:|---|---|
| 0 | Initial design proposal | [response](excerpts/r000-response.md) · [complete exchange](logs/r0_c0_pass.txt) |
| 2 | First algorithm definition accepted | [response](excerpts/r002-response.md) · [checked file](snapshots/r002-checked.lean) |
| 8 | Model explains the Adaptiveness failure and leaves the proof admitted | [response](excerpts/r008-response.md) · [checked file](snapshots/r008-checked.lean) |
| 10, 14, 22, 28, 35 | Backtracks to 4, 3, 2, 1c, 1, respectively | [console evidence, including line numbers](metadata/backtracks.json) · [timeline](timeline.md) |
| 36 | Interleaved algorithm definition accepted | [response](excerpts/r036-response.md) · [checked file](snapshots/r036-checked.lean) |
| 42 | Revised Adaptiveness proof accepted | [response](excerpts/r042-response.md) · [checked file](snapshots/r042-checked.lean) |
| 48 | Potential-function design | [response](excerpts/r048-response.md) |
| 58 | Drift argument design | [response](excerpts/r058-response.md) |
| 71 | Final runtime theorem accepted | [response](excerpts/r071-response.md) · [checked file](snapshots/r071-checked.lean) |

All **72 numbered attempts** are present, with **43 accepted and 29 rejected**, including
three accepted prose stages. These are attempt outcomes, not 43 independent verified algorithms.
The original design accounts for 18 rejected Adaptiveness attempts; the revised design takes
two attempts at that guard, the second successful.

## Inputs, model, and result

| Item | Evidence |
|---|---|
| Pipeline actually loaded | [checkpoint-embedded pipeline](inputs/pipeline_as_used.lean), including its problem binding and stage guards |
| Problem card | [archived flat-fitness card](inputs/problem_card_as_used.lean) |
| Launch settings | [checkpoint launch arguments](metadata/checkpoint_launch.json) · [logged configuration](metadata/config.json) |
| Historical environment | [selected environment metadata](metadata/environment.json) · [installed Python packages](metadata/requirements.txt) |
| Model attribution | Claude Fable 5.1, as reported in the paper and [run record](../README.md) |
| Interaction method | `human` backend, operated by an interactive agent; one response per attempt |
| Final algorithm and proof | [released Lean file](../final.lean) · [original consolidated output](snapshots/original_consolidated.lean) · [comparison](metadata/final_source_comparison.json) |
| Library | [legacy version](../../../lean/library_versions/legacy), Lean v4.9.0-rc1 |

The recorded `model` and `informal_model` arguments contain default open-weight model names;
they were **not the active models** under the `human` backend. The archive does not establish an
exact Claude model snapshot or CLI version. Similarly, the launch argument `luby_unit=200` is
the outer restart setting; the saved inner stage-retry unit is 3. Both values are preserved.

The runtime theorem bounds objective-function queries for n≥3 under its stated randomness
assumptions. The paper reports order O(kn). Computing a minimum cover from the learned graph
is not charged by this query model, so this is not a claim of O(kn) wall-clock computation.

## What the archive contains

| Files | Coverage |
|---|---|
| [timeline.md](timeline.md), [timeline.json](timeline.json) | Every numbered attempt, stage, outcome, correction number, timestamp, and backtrack |
| `logs/` | All 81 saved text logs: 72 numbered attempt logs and nine additional aggregate logs; prompts, responses, checked code, and recorded diagnostics |
| [checkpoints/index.json](checkpoints/index.json), `checkpoints/*.json.gz` | All 29 checkpoints converted to inspectable gzip JSON using a decoder that cannot load Python objects |
| [metadata/history.json](metadata/history.json) | All 145 history records decoded from the local W&B event file |
| `metadata/media/table/` | All 144 conversation and artefact tables referenced by the history |
| [metadata/console.log.gz](metadata/console.log.gz) | Complete saved console output, compressed |
| `excerpts/`, `snapshots/` | Reading aids extracted from the logs; they do not replace the full exchanges |
| [source_inventory.json](source_inventory.json), [SHA256SUMS](SHA256SUMS) | Source-to-export provenance, transformations, original hashes, and release-file hashes |

Checkpoint names such as `level_06` identify the first visit to a stage, not necessarily its
successful completion. Some contain a failed attempt. The nine aggregate logs are retained
but are not counted as nine additional rounds.

**Two success fields mean different things.** In all 18 admitted attempts at the original
Adaptiveness guard, the historical dashboard field is `pass=true` but `complete=false`.
Here `pass` records the absence of Lean errors; it does not exclude an admitted proof.
The timeline uses `complete`, which agrees with every numbered log's PASS/FAIL header.
Both historical values are preserved. In particular, the appendix's stage-statistics CSV
counts 19 `pass` results out of 20 Adaptiveness attempts; only **one** is a completed guard
proof. This distinction does not change the five backtracks or the final outcome.

**Scope and redactions.** This is a complete archive of the recorded pipeline attempts, not
a new run or a recording of everything in the outer interactive agent session. That session's
private context, unlogged actions, exact model snapshot, and billing record are not supplied.
Machine-specific paths, email addresses, and job numbers in comments are replaced with
placeholders. Account/host identifiers and machine telemetry are omitted. Proof text is otherwise
retained, including unsuccessful admissions. The source inventory records each transformation.

## Check the record

From this directory, with Python 3.10 or later:

```sh
python3 verify_record.py
```

This checks file hashes, round coverage, outcomes against both original log headers and the
exported history, checkpoint/table counts, backtrack destinations, and the final proof's source
hash. It does not call a model or re-run Lean.

[verification.json](verification.json) contains a new Lean check of both
`algorithm1_adaptiveness` and `algorithm1_runtime` in the released final file, using a separate
build of the legacy library. Both must depend only on the standard permitted axioms and have
no admissions. The historical failed attempts have not all been replayed.

To check the final runtime proof yourself, from the repository root:

```sh
scripts/check_runs.sh --require-verified runs/11_BandwidthVC_flat_fitness_Fable51
```

For the author rebuilding this archive from the original workspace, [reconstruct.py](reconstruct.py)
decodes the original logs, checkpoints, and local W&B file without network access or model calls.
It uses the historical W&B Python package; readers do not need it. After any intentional changes
to the record, `python3 verify_record.py --refresh-checksums` updates its checksum list.
