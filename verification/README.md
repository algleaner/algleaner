# Release verification reports

These records cover checks of the saved paper artefacts against
[`runs/verification_manifest.json`](../runs/verification_manifest.json), and a separate
completed example of the pipeline. They distinguish completed runtime proofs from documented
incomplete outputs.

The [completed OneMax example](2026-12-10-resumed-onemax/README.md) finished all 28 stages after
resuming an earlier interrupted trial. Its exported runtime theorem, adaptiveness theorem and
improvement over the baseline passed an independent check. The complete Lean file, usage records
and source fingerprints are included. This example is separate from the paper collection below.

The [container validation record](2026-12-10-container/README.md) documents a successful Linux
ARM64 build, a verified smoke-test example, and all 44 regression tests passing inside the image.

The [10 December 2026 full-collection check](2026-12-10/README.md) observed **19 `VERIFIED`,
eight `EXPECTED_INCOMPLETE`, and zero `FAILED`** across all 27 files. The archive includes
the [JSON report](2026-12-10/verification.json), source fingerprints, dependency revisions,
per-file checking times, and the checker output.

The full collection contains 27 files: the 21 main-table outputs and six earlier-generation
outputs. For the unchanged collection, the expected outcome is 19 `VERIFIED`, eight
`EXPECTED_INCOMPLETE`, and no `FAILED` results. These expected counts are not themselves
evidence that a check has completed; consult the dated report for observed results.

To repeat the check from the repository root, after installing the Lean dependencies:

```sh
scripts/check_runs.sh --generations --report results/verification-all-generations.json
```

To audit the archived report and confirm its checked sources still match this checkout,
without running Lean or a model:

```sh
python3 verification/verify_report.py verification/2026-12-10
```

This checks Lean declarations and axiom dependencies without calling a language model. The
checker selects the required library version and restores the version that was active before
the run. Use an independent checkout if another process is using the same Lean library.

`EXPECTED_INCOMPLETE` never counts as a verified runtime proof. A full historical collection
can match its expectations while `all_verified` is false. The checking guide in
[`runs/README.md`](../runs/README.md#re-checking) explains these outcomes.
