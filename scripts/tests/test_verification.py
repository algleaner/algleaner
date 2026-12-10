# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Regression checks for compilation being mistaken for a completed proof.

Run with: python3 -m unittest discover -s scripts/tests -v
Set ALGLEANER_TEST_LEAN=1 to include the small real-Lean regression examples.
"""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_kimina
import check_runs
from verification import (ROOT, assess, expectation_for_file, load_manifest,
                          make_report, prepare_check)


NONCE = "test"
PRESENT = "ALGLEANER_CHECK_test_0:present\n"
ABSENT = "ALGLEANER_CHECK_test_0:absent\n"
STANDARD = "'algorithm1_runtime' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
SORRY = "'algorithm1_runtime' depends on axioms: [propext, Classical.choice, Quot.sound, sorryAx]\n"


def expectation(kind="proved", **extra):
    entry = {"path": "runs/example/final.lean", "run": 1, "generation": 1,
             "library": "current", "runtime_theorem": "algorithm1_runtime", "runtime_proof": kind}
    if kind == "admitted":
        entry["sorry_warnings"] = 1
    return {**entry, **extra}


class ProofPolicyTests(unittest.TestCase):
    def test_completed_proof_requires_presence_and_approved_axioms(self):
        result = assess(expectation(), PRESENT + STANDARD, NONCE)
        self.assertEqual(result["status"], "VERIFIED")

    def test_proof_using_no_axioms_is_accepted(self):
        result = assess(expectation(), PRESENT + "'algorithm1_runtime' does not depend on any axioms", NONCE)
        self.assertEqual(result["status"], "VERIFIED")

    def test_compiling_sorry_is_not_verified(self):
        result = assess(expectation(), PRESENT + SORRY, NONCE, sorry_warnings=1)
        self.assertEqual(result["status"], "FAILED")
        self.assertTrue(any("sorryAx" in reason for reason in result["reasons"]))

    def test_imported_sorry_without_a_local_warning_is_rejected(self):
        self.assertEqual(assess(expectation(), PRESENT + SORRY, NONCE)["status"], "FAILED")

    def test_custom_axiom_is_rejected(self):
        output = PRESENT + "'algorithm1_runtime' depends on axioms: [Classical.choice, convenient_assumption]"
        self.assertEqual(assess(expectation(), output, NONCE)["status"], "FAILED")

    def test_missing_theorem_is_not_a_successful_empty_check(self):
        self.assertEqual(assess(expectation(), ABSENT, NONCE)["status"], "FAILED")

    def test_missing_axiom_report_fails(self):
        self.assertEqual(assess(expectation(), PRESENT, NONCE)["status"], "FAILED")

    def test_empty_or_truncated_response_fails(self):
        for output in ["", STANDARD, PRESENT + "'algorithm1_runtime' depends on axioms: [propext"]:
            with self.subTest(output=output):
                self.assertEqual(assess(expectation(), output, NONCE)["status"], "FAILED")

    def test_duplicate_axiom_report_fails(self):
        self.assertEqual(assess(expectation(), PRESENT + STANDARD + STANDARD, NONCE)["status"], "FAILED")

    def test_expected_partial_output_is_not_a_verified_proof(self):
        result = assess(expectation("absent"), ABSENT, NONCE)
        self.assertEqual(result["status"], "EXPECTED_INCOMPLETE")
        report = make_report([result], checker="test")
        self.assertTrue(report["matches_expectations"])
        self.assertFalse(report["all_verified"])
        self.assertTrue(report["ok"])
        self.assertFalse(make_report([result], checker="test", require_verified=True)["ok"])

    def test_expected_absence_must_be_observed(self):
        for output in ["", PRESENT + STANDARD]:
            self.assertEqual(assess(expectation("absent"), output, NONCE)["status"], "FAILED")

    def test_expected_admission_requires_sorry_and_the_proved_comparison(self):
        entry = expectation("admitted", additional_theorems=["runtimeBound1_beats_random_search"])
        output = (PRESENT + SORRY + "ALGLEANER_CHECK_test_1:present\n"
                  "'runtimeBound1_beats_random_search' does not depend on any axioms")
        self.assertEqual(assess(entry, output, NONCE, sorry_warnings=1)["status"], "EXPECTED_INCOMPLETE")
        self.assertEqual(assess(entry, PRESENT + SORRY, NONCE, sorry_warnings=1)["status"], "FAILED")
        self.assertEqual(assess(entry, output.replace("Quot.sound, sorryAx", "Quot.sound"),
                                NONCE, sorry_warnings=1)["status"], "FAILED")

    def test_extra_admissions_are_not_hidden_by_one_expected_sorry(self):
        self.assertEqual(assess(expectation("admitted"), PRESENT + SORRY,
                                NONCE, sorry_warnings=2)["status"], "FAILED")

    def test_compilation_or_transport_error_overrides_good_axioms(self):
        result = assess(expectation(), PRESENT + STANDARD, NONCE, errors=["server timed out"])
        self.assertEqual(result["status"], "FAILED")

    def test_empty_report_and_failed_restoration_cannot_pass(self):
        self.assertFalse(make_report([], checker="test")["ok"])
        good = assess(expectation(), PRESENT + STANDARD, NONCE)
        self.assertFalse(make_report([good], checker="test", operational_errors=["restore failed"])["ok"])


class ManifestTests(unittest.TestCase):
    def test_every_saved_final_file_is_manifested_once(self):
        manifest = load_manifest()
        files = {p.relative_to(ROOT).as_posix() for p in (ROOT / "runs").rglob("final.lean")}
        self.assertEqual(set(manifest), files)
        self.assertEqual(len(manifest), 27)
        self.assertEqual(len(check_runs.select_artifacts(manifest, [], False)), 21)
        self.assertEqual(len(check_runs.select_artifacts(manifest, [], True)), 27)

    def test_multi_generation_selection_includes_the_final_generation_once(self):
        manifest = load_manifest()
        directory = "runs/15_SubmodularMin_integer_valued_Opus55"
        selected = check_runs.select_artifacts(manifest, [directory, directory], True)
        self.assertEqual([e["generation"] for e in selected], [1, 2, 3, 4, 5])

    def test_unknown_directory_is_not_silently_skipped(self):
        with self.assertRaises(ValueError):
            check_runs.select_artifacts(load_manifest(), ["runs/typo"], False)

    def test_unlisted_file_requires_explicit_theorem(self):
        with self.assertRaises(ValueError):
            expectation_for_file(ROOT / "new.lean", load_manifest())
        result = expectation_for_file(ROOT / "new.lean", load_manifest(), "Example.runtime")
        self.assertEqual(result["runtime_proof"], "proved")

    def test_explicit_theorem_cannot_override_a_paper_expectation(self):
        path = ROOT / "runs/18_BandwidthVC_Fable51_zeroshot/final.lean"
        with self.assertRaises(ValueError):
            expectation_for_file(path, load_manifest(), "runtimeBound1_beats_random_search")

    def test_original_library_restored_after_interrupt(self):
        entry = expectation(library="legacy")
        active = {"version": "current"}
        changes = []

        def switch(version, timeout):
            changes.append(version)
            active["version"] = version

        with patch.object(check_runs, "load_manifest", return_value={entry["path"]: entry}), \
             patch.object(check_runs, "active_library", side_effect=lambda: active["version"]), \
             patch.object(check_runs, "switch_library", side_effect=switch), \
             patch.object(check_runs, "check_file", side_effect=KeyboardInterrupt), \
             redirect_stdout(io.StringIO()) as output:
            code = check_runs.main(["--json"])
        self.assertEqual(changes, ["legacy", "current"])
        self.assertEqual(code, 1)
        self.assertFalse(json.loads(output.getvalue())["ok"])


class KiminaTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.path = Path(self.temporary.name) / "check.lean"
        self.path.write_text("import Lean\ntheorem algorithm1_runtime : True := by trivial\n")

    def tearDown(self):
        self.temporary.cleanup()

    def test_malformed_or_empty_success_response_fails(self):
        for payload in [None, [], {}, {"results": []}, {"results": [{}]},
                        {"results": [{"response": {"messages": []}}]}]:
            with self.subTest(payload=payload), patch.object(check_kimina.urllib.request, "urlopen",
                    return_value=io.BytesIO(json.dumps(payload).encode())):
                result = check_kimina.check("http://unused", self.path, 10, expectation())
                self.assertEqual(result["status"], "FAILED")

    def test_server_uses_the_same_proof_policy(self):
        def reply(request, timeout):
            code = json.loads(request.data)["snippets"][0]["code"]
            marker = re.search(r"ALGLEANER_CHECK_[a-f0-9]+_0", code)[0]
            messages = [{"severity": "info", "data": marker + ":present"},
                        {"severity": "info", "data": STANDARD.strip()}]
            return io.BytesIO(json.dumps({"results": [{"response": {"messages": messages}}]}).encode())

        with patch.object(check_kimina.urllib.request, "urlopen", side_effect=reply):
            result = check_kimina.check("http://unused", self.path, 10, expectation())
        self.assertEqual(result["status"], "VERIFIED")


@unittest.skipUnless(os.environ.get("ALGLEANER_TEST_LEAN") == "1", "set ALGLEANER_TEST_LEAN=1 for real Lean examples")
class RealLeanTests(unittest.TestCase):
    def check_source(self, source, entry):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "example.lean"
            path.write_text("import Lean\n" + source + "\n")
            return check_runs.check_file({**entry, "path": str(path)}, timeout=30)

    def test_real_kernel_proof(self):
        result = self.check_source("theorem algorithm1_runtime : True := by trivial", expectation())
        self.assertEqual(result["status"], "VERIFIED", result)

    def test_real_sorry_compiles_but_fails_verification(self):
        result = self.check_source("theorem algorithm1_runtime : True := by sorry", expectation())
        self.assertEqual(result["status"], "FAILED", result)
        self.assertIn("sorryAx", result["checks"][0]["axioms"])

    def test_real_custom_axiom_compiles_but_fails_verification(self):
        result = self.check_source("axiom assumed : True\ntheorem algorithm1_runtime : True := assumed", expectation())
        self.assertEqual(result["status"], "FAILED", result)
        self.assertIn("assumed", result["checks"][0]["axioms"])

    def test_real_missing_runtime_fails_even_when_other_theorems_compile(self):
        result = self.check_source("theorem unrelated : True := by trivial", expectation())
        self.assertEqual(result["status"], "FAILED", result)

    def test_real_partial_file_matches_only_an_incomplete_expectation(self):
        result = self.check_source("theorem unrelated : True := by trivial", expectation("absent"))
        self.assertEqual(result["status"], "EXPECTED_INCOMPLETE", result)

    def test_real_admission_is_labelled_expected_incomplete(self):
        result = self.check_source("theorem algorithm1_runtime : True := by sorry", expectation("admitted"))
        self.assertEqual(result["status"], "EXPECTED_INCOMPLETE", result)


if __name__ == "__main__":
    unittest.main()
