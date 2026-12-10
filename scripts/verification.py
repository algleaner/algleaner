# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Shared verification policy for saved artefacts and new Lean code (standard library only).

Expected incompleteness is an experimental outcome, never a verified runtime proof.
"""

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import secrets


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "runs/verification_manifest.json"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
STATUSES = ("VERIFIED", "EXPECTED_INCOMPLETE", "FAILED")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z")
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")


def prepare_live_check(source):
    """Check local proof dependencies, unused axioms and hidden admissions.

    Imported library declarations are trusted. Traverse all kernel-safe local
    declarations and every local axiom, sharing the visited set. Lean also emits
    unsafe compiler implementations (for example, `_cstage1`) that may use
    `lcProof`; these cannot be used in kernel-checked proofs and are excluded.
    An explicitly declared unsafe axiom is still rejected. A fresh marker
    proves that Lean reached the end of the submitted code. The extra import adds
    one line; the live client removes that offset from diagnostic locations.
    """
    nonce = secrets.token_hex(16)
    marker = f"ALGLEANER_LIVE_{nonce}"
    probe = f'''
run_cmd do
  let env ← Lean.getEnv
  let (_, state) := ((env.constants.map₂.forM fun name info => do
    let inspect := match info with
      | .axiomInfo _ => true
      | _ => !info.isUnsafe
    if inspect then
      Lean.Elab.Command.CollectAxioms.collect name).run env).run {{}}
  Lean.logInfo m!"{marker}:axioms:{{state.axioms.toList}}"
  Lean.logInfo "{marker}:complete"
'''
    return "import Lean\n" + source + "\n" + probe, nonce


def assess_live_output(output, nonce):
    """Return failures and the observed axiom list; absent/ambiguous probes fail."""
    if not nonce:
        return ["missing live verification marker"], None
    marker = re.escape(f"ALGLEANER_LIVE_{nonce}")
    failures = []
    if len(re.findall(r"(?m)^" + marker + r":complete\s*$", output)) != 1:
        failures.append("Lean did not return exactly one end-of-code verification marker")
    reports = re.findall(r"(?m)^" + marker + r":axioms:\s*\[([^\]]*)\]\s*$", output)
    if len(reports) != 1:
        failures.append("Lean did not return exactly one live axiom report")
        return failures, None
    axioms = sorted({name.strip() for name in reports[0].split(",") if name.strip()})
    unexpected = sorted(set(axioms) - ALLOWED_AXIOMS)
    if unexpected:
        failures.append("unapproved axioms: " + ", ".join(unexpected))
    return failures, axioms


def validate_expectation(entry):
    if entry.get("runtime_proof") not in {"proved", "absent", "admitted"}:
        raise ValueError("runtime_proof must be proved, absent, or admitted")
    names = [entry.get("runtime_theorem", ""), *entry.get("additional_theorems", [])]
    if any(not isinstance(name, str) or not NAME.fullmatch(name) for name in names):
        raise ValueError("invalid theorem name in verification expectation")
    if len(names) != len(set(names)):
        raise ValueError("duplicate theorem in verification expectation")
    sorries = entry.get("sorry_warnings", 0)
    if type(sorries) is not int or sorries < 0:
        raise ValueError("sorry_warnings must be a non-negative integer")
    if (entry["runtime_proof"] == "admitted") != (sorries > 0):
        raise ValueError("only an explicitly admitted result may have sorry warnings")


def load_manifest(path=MANIFEST):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if data.get("schema_version") != 1:
        raise ValueError("unsupported verification manifest version")
    if set(data.get("allowed_axioms", [])) != ALLOWED_AXIOMS:
        raise ValueError("manifest must allow only Lean's three standard classical axioms")
    entries = {}
    for entry in data.get("artifacts", []):
        validate_expectation(entry)
        path = Path(entry["path"])
        if (path.is_absolute() or ".." in path.parts or len(path.parts) < 3
                or path.parts[0] != "runs" or path.name != "final.lean"):
            raise ValueError(f"invalid artefact path: {path}")
        if entry.get("library") not in {"current", "legacy"}:
            raise ValueError(f"invalid library version for {path}")
        if entry["path"] in entries:
            raise ValueError(f"duplicate artefact: {path}")
        entries[entry["path"]] = entry
    if not entries:
        raise ValueError("verification manifest contains no artefacts")
    return entries


def expectation_for_file(path, manifest, theorem=None):
    resolved = Path(path).resolve()
    try:
        relative = resolved.relative_to(ROOT).as_posix()
    except ValueError:
        relative = str(resolved)
    if relative in manifest:
        if theorem:
            raise ValueError("--theorem is only for files outside the manifest")
        return manifest[relative]
    if not theorem:
        raise ValueError(f"{path} is not in the manifest; specify --theorem for an ad hoc check")
    entry = {"path": str(resolved), "runtime_theorem": theorem, "runtime_proof": "proved"}
    validate_expectation(entry)
    return entry


def prepare_check(source, entry):
    """Probe Lean's environment, independently of how declarations are formatted.

    Missing/truncated responses and comments swallowing appended probes fail closed.
    """
    nonce = secrets.token_hex(16)
    targets = [(entry["runtime_theorem"], entry["runtime_proof"])]
    targets.extend((name, "proved") for name in entry.get("additional_theorems", []))
    suffix = []
    for index, (name, expected) in enumerate(targets):
        lean_name = "Lean.Name.anonymous"
        for part in name.split("."):
            lean_name = f'(Lean.Name.str ({lean_name}) "{part}")'
        marker = f"ALGLEANER_CHECK_{nonce}_{index}"
        suffix.append(
            f'\nrun_cmd do\n'
            f'  let present := (← Lean.getEnv).contains {lean_name}\n'
            f'  Lean.logInfo (if present then "{marker}:present" else "{marker}:absent")\n'
        )
        if expected != "absent":
            suffix.append(f"\n#print axioms {name}\n")
    return source + "\n" + "\n".join(suffix), nonce


def assess(entry, output, nonce, *, errors=(), sorry_warnings=0, elapsed=0.0, source=None):
    failures = list(errors)
    reports = {}
    for match in AXIOMS.finditer(output):
        axioms = [a.strip() for a in match[2].split(",") if a.strip()]
        reports.setdefault(match[1], []).append(axioms)
    for match in NO_AXIOMS.finditer(output):
        reports.setdefault(match[1], []).append([])
    targets = [(entry["runtime_theorem"], entry["runtime_proof"])]
    targets.extend((name, "proved") for name in entry.get("additional_theorems", []))
    checks = []
    for index, (name, expected) in enumerate(targets):
        marker = f"ALGLEANER_CHECK_{nonce}_{index}:"
        present = re.findall(re.escape(marker) + r"(present|absent)\b", output)
        want = "absent" if expected == "absent" else "present"
        if present != [want]:
            failures.append(f"{name}: expected {want}; declaration probe returned {present or 'no result'}")
        ax_reports = reports.get(name, [])
        axioms = ax_reports[0] if len(ax_reports) == 1 else None
        if expected == "absent":
            if ax_reports:
                failures.append(f"{name}: unexpected axiom report for a theorem expected to be absent")
        elif axioms is None:
            failures.append(f"{name}: expected exactly one axiom report, got {len(ax_reports)}")
        else:
            allowed = ALLOWED_AXIOMS | ({"sorryAx"} if expected == "admitted" else set())
            unexpected = sorted(set(axioms) - allowed)
            if unexpected:
                failures.append(f"{name}: unapproved axioms: {', '.join(unexpected)}")
            if expected == "admitted" and "sorryAx" not in axioms:
                failures.append(f"{name}: expected an admitted proof depending on sorryAx")
        checks.append({"theorem": name, "expected": expected,
                       "presence": present[0] if len(present) == 1 else None, "axioms": axioms})
    expected_sorries = entry.get("sorry_warnings", 0)
    if sorry_warnings != expected_sorries:
        failures.append(f"expected {expected_sorries} sorry warning(s), got {sorry_warnings}")
    status = ("FAILED" if failures else "VERIFIED" if entry["runtime_proof"] == "proved"
              else "EXPECTED_INCOMPLETE")
    return {"file": entry["path"], "library": entry.get("library"), "status": status,
            "runtime_proof_expected": entry["runtime_proof"], "checks": checks,
            "sorry_warnings": sorry_warnings, "time_s": round(elapsed, 1),
            "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest() if source is not None else None,
            "reasons": failures}


def print_result(result):
    print(f"{result['status']}: {result['file']} ({result['time_s']:.1f} s)", flush=True)
    for check in result["checks"]:
        axioms = check["axioms"]
        detail = (", ".join(axioms) or "none") if axioms is not None else check["presence"] or "no result"
        print(f"  {check['theorem']}: {detail}", flush=True)
    for reason in result["reasons"]:
        print(f"  ERROR: {reason}", flush=True)


def make_report(results, *, checker, operational_errors=(), require_verified=False):
    counts = Counter(r["status"] for r in results)
    all_verified = bool(results) and counts["VERIFIED"] == len(results) and not operational_errors
    matches = bool(results) and not counts["FAILED"] and not operational_errors
    return {"schema_version": 1, "checker": checker,
            "generated_at": datetime.now(timezone.utc).isoformat(),
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "counts": {status: counts[status] for status in STATUSES},
            "matches_expectations": matches, "all_verified": all_verified,
            "require_verified": require_verified,
            "ok": all_verified if require_verified else matches,
            "operational_errors": list(operational_errors), "results": results}


def finish(report, *, report_path=None, json_output=False):
    payload = json.dumps(report, indent=2) + "\n"
    if report_path:
        destination = Path(report_path)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(payload, encoding="utf-8")
    if json_output:
        print(payload, end="")
    else:
        c = report["counts"]
        print(f"Summary: {c['VERIFIED']} VERIFIED, {c['EXPECTED_INCOMPLETE']} EXPECTED_INCOMPLETE, "
              f"{c['FAILED']} FAILED.")
        if c["EXPECTED_INCOMPLETE"]:
            print("Expected incomplete artefacts are not verified runtime proofs.")
        for error in report["operational_errors"]:
            print(f"ERROR: {error}")
        if report["require_verified"] and not report["all_verified"]:
            print("FAILED: this check requires every selected artefact to be VERIFIED.")
        if report_path:
            print(f"Report: {report_path}")
    return 0 if report["ok"] else 1
