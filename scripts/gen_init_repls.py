#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Emit the LEAN_SERVER_INIT_REPLS JSON that pre-warms the kimina REPL pool.

Prints a JSON object {"<import-header>": <count>} where <import-header> is the
EXACT reuse-header kimina derives from the header that real proof checks use, so
every prewarmed REPL is reused (not cold-recompiled).

IMPORTANT: the header that actually gets prepended to every proof is the PIPELINE
file's preamble imports (llm_lean.py bakes `effective_imports` = the pipeline
preamble into each snippet and calls the scheduler with imports=""). It is NOT
lean_checker.DEFAULT_IMPORTS — those are a different, legacy import set. So pass
the same --pipeline file the driver uses; the reuse-header is derived from it and
therefore tracks the pipeline automatically.

If a PROBLEM CARD is in play it must be passed too. The driver splices the card into
the pipeline source before the preamble is baked into snippets, so a card whose
`@problem_imports` section adds a module changes the real header — and a header
derived from the unspliced file would then match nothing, silently costing every
check a cold compile instead of a warm reuse.

Usage (run with the driver's venv python, from the repository root):
    export LEAN_SERVER_INIT_REPLS="$(python scripts/gen_init_repls.py "${COUNT}" "${PIPELINE}" "${PROBLEM}")"

  argv[1] = count  (REPLs to warm; defaults to 16)
  argv[2] = pipeline .lean file (optional; falls back to DEFAULT_IMPORTS if absent)
  argv[3] = problem card name or path (optional; empty string means "no card")

Robust by design: on ANY failure it prints '{}' (no prewarm — the run still works,
just cold) and exits 0, so it can never break a job.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
PIPELINE_DIR = os.path.join(REPO, "pipeline")
KIMINA_DIR = os.environ.get("KIMINA_LEAN_SERVER_DIR",
                            os.path.join(REPO, "third_party", "kimina-lean-server"))


def _extract_header_inline(code: str) -> str:
    """Header = the contiguous, de-duplicated `import` block. Mirrors
    kimina-lean-server/server/split.py::split_snippet exactly. Fallback for when
    the `server` package is not importable from this interpreter."""
    lines = code.splitlines()
    i = 0
    while i < len(lines) and not lines[i].strip().startswith("import "):
        i += 1
    if i == len(lines):
        return ""
    start = i
    while i < len(lines) and (
        lines[i].strip() == "" or lines[i].strip().startswith("import ")
    ):
        i += 1
    seen: set[str] = set()
    imports: list[str] = []
    for j in range(start, i):
        s = lines[j].strip()
        if s.startswith("import ") and s not in seen:
            seen.add(s)
            imports.append(s)
    return "\n".join(imports)


def _hoisted(code: str) -> str:
    """Apply the same import hoist the driver applies to every snippet before it is
    checked (llm_lean.py::_patch_one). Without it, a preamble that opens with a
    comment block yields an EMPTY header from kimina's splitter — no prewarm, and
    imports left in the body (see lean_utils.hoist_imports)."""
    try:
        sys.path.insert(0, PIPELINE_DIR)
        from lean_utils import hoist_imports

        return hoist_imports(code)
    except Exception:
        return code


def _header_from(code: str) -> str:
    """Prefer kimina's own splitter (guaranteed byte-for-byte match with what the
    server extracts at check time); fall back to the inline copy if unavailable."""
    # Match the import added by verification.prepare_live_check after hoisting.
    code = "import Lean\n" + _hoisted(code)
    try:
        sys.path.insert(0, KIMINA_DIR)
        from server.split import split_snippet

        return split_snippet(code).header
    except Exception:
        return _extract_header_inline(code)


def _source() -> str:
    """The code whose import block is the reuse-header. Prefer the pipeline file
    (what real checks actually use), with any problem card spliced in exactly as the
    driver does it; fall back to lean_checker.DEFAULT_IMPORTS."""
    pipeline = sys.argv[2] if len(sys.argv) > 2 else None
    problem = sys.argv[3] if len(sys.argv) > 3 else None
    if pipeline and os.path.isfile(pipeline):
        with open(pipeline, encoding="utf-8") as fh:
            code = fh.read()
        if problem:
            # On failure, keep the unspliced source rather than giving up on prewarming
            # entirely: its header is still correct for any card that adds no imports.
            try:
                sys.path.insert(0, PIPELINE_DIR)
                from lean_pipeline import apply_problem_card_file

                code, _ = apply_problem_card_file(code, problem, pipeline)
            except Exception:
                pass
        return code
    sys.path.insert(0, PIPELINE_DIR)
    from lean_checker import DEFAULT_IMPORTS

    return DEFAULT_IMPORTS


def main() -> None:
    try:
        count = int(sys.argv[1]) if len(sys.argv) > 1 else 16
        header = _header_from(_source())
        if not header.strip() or count < 1:
            print("{}")
            return
        print(json.dumps({header: count}))
    except Exception:
        print("{}")


if __name__ == "__main__":
    main()
