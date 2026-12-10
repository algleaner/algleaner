# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Re-check saved paper artefacts against runs/verification_manifest.json."""

import argparse
from pathlib import Path
import os
import re
import signal
import subprocess
import sys
import tempfile
import time

from verification import ROOT, assess, finish, load_manifest, make_report, prepare_check, print_result


def select_artifacts(manifest, directories, generations):
    selected = []
    wanted = set()
    for directory in directories:
        path = Path(directory)
        path = (ROOT / path).resolve() if not path.is_absolute() else path.resolve()
        try:
            relative = path.relative_to(ROOT).as_posix()
        except ValueError as exc:
            raise ValueError(f"run directory is outside this repository: {directory}") from exc
        if relative + "/final.lean" not in manifest:
            raise ValueError(f"run directory is not in the verification manifest: {directory}")
        wanted.add(relative)
    for entry in manifest.values():
        parts = Path(entry["path"]).parts
        run = "/".join(parts[:2])
        if wanted and run not in wanted:
            continue
        if len(parts) != 3 and not generations:
            continue
        selected.append(entry)
    if not selected:
        raise ValueError("no artefacts selected")
    return sorted(selected, key=lambda e: (e["library"] != "current", e["run"], e["generation"]))


def active_library():
    marker = ROOT / "lean/.library_version"
    version = marker.read_text().strip() if marker.exists() else "current"
    if version not in {"current", "legacy"}:
        raise ValueError(f"unknown active library version: {version}")
    return version


def run_process(command, *, cwd, timeout):
    """Timeouts and interrupts terminate only the process group we started."""
    proc = subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True)
    try:
        output, _ = proc.communicate(timeout=timeout)
    except BaseException:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        raise
    return proc.returncode, output


def switch_library(version, timeout):
    code, output = run_process([str(ROOT / "scripts/select_library.sh"), version],
                               cwd=ROOT, timeout=timeout)
    if code:
        raise RuntimeError(f"could not select {version} library:\n{output}")


def check_file(entry, timeout):
    started = time.monotonic()
    source = None
    nonce = ""
    output = ""
    errors = []
    try:
        source = (ROOT / entry["path"]).read_text(encoding="utf-8")
        code, nonce = prepare_check(source, entry)
        with tempfile.TemporaryDirectory(prefix="algleaner-check-") as directory:
            file = Path(directory) / "check.lean"
            file.write_text(code, encoding="utf-8")
            rc, output = run_process(["lake", "env", "lean", str(file)], cwd=ROOT / "lean", timeout=timeout)
            output = output.replace(str(file), entry["path"])
            if rc:
                errors.append(f"Lean exited with code {rc}")
    except subprocess.TimeoutExpired:
        errors.append(f"Lean check timed out after {timeout:g} seconds")
    except (OSError, ValueError) as exc:
        errors.append(str(exc))
    result = assess(entry, output, nonce, errors=errors,
                    sorry_warnings=len(re.findall(r"warning: declaration uses 'sorry'", output)),
                    elapsed=time.monotonic() - started, source=source)
    if result["status"] == "FAILED":
        result["diagnostics"] = output
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directories", nargs="*", help="run directories; defaults to all 21 paper rows")
    parser.add_argument("--generations", action="store_true", help="also check every earlier generation in the manifest")
    parser.add_argument("--timeout", type=float, default=1800, help="seconds per check or library rebuild (default: 1800)")
    parser.add_argument("--report", help="write a machine-readable JSON report")
    parser.add_argument("--json", action="store_true", help="print the JSON report instead of progress")
    parser.add_argument("--require-verified", action="store_true", help="return failure if any selected artefact is expected incomplete")
    args = parser.parse_args(argv)
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        entries = select_artifacts(load_manifest(), args.directories, args.generations)
        initial_library = active_library()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        parser.error(str(exc))
    results = []
    operational_errors = []
    try:
        for entry in entries:
            if active_library() != entry["library"]:
                if not args.json:
                    print(f"Selecting {entry['library']} library...", flush=True)
                switch_library(entry["library"], args.timeout)
            if not args.json:
                print(f"Checking {entry['path']}...", flush=True)
            result = check_file(entry, args.timeout)
            results.append(result)
            if not args.json:
                print_result(result)
                if result.get("diagnostics"):
                    print(result["diagnostics"], flush=True)
    except KeyboardInterrupt:
        operational_errors.append("verification interrupted; unprocessed artefacts were not checked")
    except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
        operational_errors.append(str(exc))
    finally:
        try:
            if active_library() != initial_library:
                if not args.json:
                    print(f"Restoring {initial_library} library...", flush=True)
                switch_library(initial_library, args.timeout)
        except (OSError, ValueError, RuntimeError, subprocess.TimeoutExpired) as exc:
            operational_errors.append(f"could not restore original library: {exc}")
    report = make_report(results, checker="lake", operational_errors=operational_errors,
                         require_verified=args.require_verified)
    report["selected_artifacts"] = len(entries)
    return finish(report, report_path=args.report, json_output=args.json)


if __name__ == "__main__":
    sys.exit(main())
