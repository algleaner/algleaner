# Releasing AlgLeaner

## Prepare the version

Keep `VERSION`, `CITATION.cff`, `.zenodo.json`, and the Dockerfile version label consistent.
Retain the paper as the preferred citation and describe the software archive separately.

Run the regression suite and check the saved collection in an idle checkout:

```sh
.venv/bin/python -m unittest discover -s tests -v
scripts/check_runs.sh --generations --report results/verification-all-generations.json
```

For the published paper collection, the expected outcome is 19 `VERIFIED`, eight
`EXPECTED_INCOMPLETE`, and zero `FAILED` across 27 files. Expected incomplete outputs are
historical results, not verified runtime proofs. Archive the observed results and source
fingerprints with the release. Record any additional model-assisted validation separately.

Build the container, run its default smoke test, and record the tested platform. The initial
release was tested on Linux ARM64. Keep credentials, runtime output directories, and the two
local PDF exports out of the source archive and image.

## Connect Zenodo before publishing the GitHub Release

Connect the maintainer's GitHub account to Zenodo, synchronise its repository list, and enable
`algleaner/algleaner`. Zenodo then automatically archives new published GitHub releases.
See the [repository setup guide](https://help.zenodo.org/docs/vcs/enable-repository/) and
[release archival guide](https://help.zenodo.org/docs/vcs/archive-software/vcs-upload/).

Both `.zenodo.json` and `CITATION.cff` are supplied. Zenodo uses `.zenodo.json` when both are
present, so keep its author, version, licence, description, and paper link current.
See [Zenodo's metadata rules](https://help.zenodo.org/docs/vcs/describe-software/zenodo-json/).

## Publish the checked version

Commit the checked source and create the version tag. Publish the corresponding Docker image
under `pklehre/algleaner:<version>` and retain its registry digest in the release notes. Publish
the source and tag, then create the GitHub Release. The GitHub Release triggers the connected
Zenodo integration; a local Git tag alone does not create a Zenodo record.

Wait for Zenodo to finish processing, then check the archived version, files, authorship,
licence, and link to the paper. Use that version's DOI when citing the exact software used for
an experiment. Add the DOI badge to the README on `main` and to the project website after it
exists. Keep the published tag fixed; subsequent changes belong in a later commit or version.
