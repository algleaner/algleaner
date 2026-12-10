# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Check Lean files through Kimina using the same policy as check_runs.sh.

Known artefacts use runs/verification_manifest.json. Other files require an
explicit --theorem. --require-verified rejects expected incomplete results too.
The server must use the library version recorded for the requested artefacts;
this script never switches a live server's library.
"""

import argparse
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.request

from verification import (assess, expectation_for_file, finish, load_manifest,
                          make_report, prepare_check, print_result)


def check(url, path, timeout, entry):
    started = time.monotonic()
    source = None
    nonce = ""
    errors = []
    output = ""
    sorry_count = 0
    try:
        source = Path(path).read_text(encoding="utf-8")
        code, nonce = prepare_check(source, entry)
        request = urllib.request.Request(
            url.rstrip("/") + "/api/check",
            data=json.dumps({"snippets": [{"id": str(path), "code": code}], "timeout": timeout}).encode(),
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(request, timeout=timeout + 300) as response:
            data = json.loads(response.read())
        if not isinstance(data, dict):
            raise ValueError("Kimina returned a malformed response")
        results = data.get("results")
        if not isinstance(results, list) or len(results) != 1 or not isinstance(results[0], dict):
            raise ValueError("Kimina did not return exactly one result")
        result = results[0]
        if result.get("error"):
            errors.append(f"Kimina server error: {result['error']}")
        response = result.get("response")
        if not isinstance(response, dict) or not isinstance(response.get("messages"), list):
            raise ValueError("Kimina returned no valid Lean message list")
        if response.get("sorries") and not entry.get("sorry_warnings", 0):
            errors.append("Kimina reports unexpected sorry proof terms")
        messages = response["messages"]
        for message in messages:
            if not isinstance(message, dict) or not isinstance(message.get("data"), str):
                raise ValueError("Kimina returned a malformed Lean message")
            if message.get("severity") == "error":
                errors.append(message["data"])
            if message.get("severity") == "warning" and "declaration uses 'sorry'" in message["data"]:
                sorry_count += 1
        output = "\n".join(m["data"] for m in messages if m.get("severity") == "info")
    except (OSError, ValueError, KeyError, TypeError, urllib.error.URLError) as exc:
        errors.append(str(exc))
    return assess(entry, output, nonce, errors=errors, sorry_warnings=sorry_count,
                  elapsed=time.monotonic() - started, source=source)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--url", default=os.environ.get("LEAN_SERVER_API_URL", "http://localhost:8100"))
    parser.add_argument("--timeout", type=float, default=900)
    parser.add_argument("--theorem", help="required target theorem for a file outside the manifest")
    parser.add_argument("--require-verified", action="store_true")
    parser.add_argument("--json", action="store_true", help="print one complete JSON verification report")
    parser.add_argument("--report", help="also save the JSON verification report to this path")
    args = parser.parse_args(argv)
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        manifest = load_manifest()
        entries = [expectation_for_file(p, manifest, args.theorem) for p in args.files]
        libraries = {e["library"] for e in entries if "library" in e}
        if len(libraries) > 1:
            raise ValueError("one server cannot check both library versions; check each version separately")
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    results = []
    operational_errors = []
    try:
        for path, entry in zip(args.files, entries):
            result = check(args.url, path, args.timeout, entry)
            results.append(result)
            if not args.json:
                print_result(result)
    except KeyboardInterrupt:
        operational_errors.append("verification interrupted; unprocessed artefacts were not checked")
    report = make_report(results, checker="kimina", operational_errors=operational_errors,
                         require_verified=args.require_verified)
    report["selected_artifacts"] = len(entries)
    return finish(report, report_path=args.report, json_output=args.json)


if __name__ == "__main__":
    sys.exit(main())
