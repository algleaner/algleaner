# Container validation — 10 December 2026

**The Linux ARM64 container built successfully, verified the default example, and passed all 44 regression tests.**

[Validation record](verification.json) · [Smoke-test output](container-smoke.txt) · [Regression-test output](container-tests.txt) · [Tested source fingerprints](container-tested-sources.json) · [Checksums](SHA256SUMS)

The build installed dependencies inside the image, with host Python environments and Lean
build caches excluded by `.dockerignore`. It contains the pinned Lean toolchain and library
dependencies, the Lean REPL, kimina-lean-server, and the Python pipeline.

## Observed results

| Check | Result |
|---|---|
| Platform | `linux/arm64` |
| Container user | `runner`, without root privileges |
| Default smoke test | Jumpk paper row 4: `VERIFIED`, with only the three permitted standard axioms |
| Regression suite | 44 tests passed in 33.012 seconds |
| Docker Desktop memory allocation | 8 GB |
| Disk use reported by Docker | Approximately 12 GB, excluding additional intermediate build layers |

The tests exercise proof-result handling, real Lean examples, and cleanup of processes owned
by an invocation. The smoke test started its Lean server, verified the saved proof, and exited
successfully. No model was called during these tests.

The image ID in the validation record identifies the tested local build,
`algleaner:0.1.0-validation`, before the final documentation and proof reports were added.
The tested source fingerprints cover the runtime and installer code. The later Dockerfile
change only corrected its introductory disk-size comment.

The separately documented [completed OneMax trial](../2026-12-10-resumed-onemax/README.md)
used the native macOS environment and resumed a saved checkpoint. It provides evidence of a
completed model-assisted generation in addition to these container installation and code tests.

## Repeat the container checks

From the repository root:

```sh
docker build --no-cache -t algleaner:validation .
docker run --rm algleaner:validation
docker run --rm algleaner:validation \
  .venv/bin/python -m unittest discover -s tests -v
```

These commands build and test the host's selected platform. The platform tested for this record
was Linux ARM64. The [Docker instructions](../../README.md#docker) explain normal cached builds
and how to retain generated results.
