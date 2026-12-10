# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Fail-closed checks for the live pipeline and generated problem cards."""

from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "pipeline"), str(ROOT / "scripts")]
from verification import assess_live_output, prepare_live_check
import lean_checker
import write_card


def response(payload):
    return SimpleNamespace(error=None, response=payload)


def messages(nonce="test", axioms="propext, Classical.choice, Quot.sound"):
    return [{"severity": "info", "data": f"ALGLEANER_LIVE_{nonce}:axioms:[{axioms}]"},
            {"severity": "info", "data": f"ALGLEANER_LIVE_{nonce}:complete"}]


class LiveResponseTests(unittest.TestCase):
    def check(self, payload):
        return lean_checker._parse_compilation_result(response(payload), "theorem t : True := by trivial",
                                                     nonce="test")

    def test_valid_response_with_standard_axioms(self):
        self.assertTrue(self.check({"env": 0, "messages": messages()})["complete"])

    def test_empty_or_malformed_responses_fail_closed(self):
        for value in [None, {}, [], {"env": 0}, {"messages": messages()},
                      {"env": False, "messages": messages()},
                      {"env": 0, "messages": None}, {"env": 0, "messages": [None]},
                      {"env": 0, "messages": [{"severity": "info", "data": None}]},
                      {"env": 0, "messages": messages(), "sorries": "malformed"}]:
            with self.subTest(value=value):
                self.assertFalse(self.check(value)["complete"])

    def test_missing_duplicate_and_wrong_markers_fail(self):
        for value in [messages()[:1], messages()[1:], messages() * 2, messages("other")]:
            self.assertFalse(self.check({"env": 0, "messages": value})["complete"])

    def test_axioms_and_sorries_fail_even_without_warnings(self):
        for axioms in ["sorryAx", "customAxiom", "propext, Classical.choice, bad"]:
            self.assertFalse(self.check({"env": 0, "messages": messages(axioms=axioms)})["complete"])
        self.assertFalse(self.check({"env": 0, "messages": messages(), "sorries": [{}]})["complete"])

    def test_compile_error_overrides_success_probe(self):
        value=messages()+[{"severity": "error", "data": "type mismatch", "pos": {"line": 3, "column": 0}}]
        result=self.check({"env": 0, "messages": value})
        self.assertFalse(result["complete"])
        self.assertEqual(result["errors"][0]["pos"]["line"], 2)

    def test_scheduler_adds_fresh_probe_and_rejects_duplicate_results(self):
        def reply(**kwargs):
            snippet=kwargs["snips"][0]
            nonce=re.search(r"ALGLEANER_LIVE_([a-f0-9]+)",snippet.code)[1]
            result=SimpleNamespace(id=snippet.id,time=0.1,error=None,
                                   response={"env":0,"messages":messages(nonce)})
            return SimpleNamespace(results=[result,result])
        with patch.object(lean_checker,"KiminaClient") as client:
            client.return_value.check.side_effect=reply
            result=lean_checker.scheduler([{"name":"t","code":"theorem t : True := by trivial"}],imports="")
        self.assertFalse(result[0]["compilation_result"]["complete"])
        self.assertIn("duplicate",result[0]["compilation_result"]["system_errors"])


@unittest.skipUnless(os.environ.get("ALGLEANER_TEST_LEAN")=="1","enable real Lean checks explicitly")
class RealLiveLeanTests(unittest.TestCase):
    def evaluate(self, source):
        checked,nonce=prepare_live_check(source)
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/"check.lean"
            path.write_text(checked)
            result=subprocess.run(["lake","env","lean",str(path)],cwd=ROOT/"lean",
                                  capture_output=True,text=True,timeout=60)
        failures,axioms=assess_live_output(result.stdout,nonce)
        return result,failures,axioms

    def test_complete_theorem_and_definitions_pass(self):
        result,failures,axioms=self.evaluate("def count := 1\ntheorem t : count = 1 := rfl")
        self.assertEqual(result.returncode,0,result.stdout+result.stderr)
        self.assertEqual(failures,[])
        self.assertEqual(axioms,[])

    def test_used_and_unused_axioms_are_rejected(self):
        for source in ["axiom bad : False\ntheorem t : False := bad",
                       "axiom unused : False\ntheorem t : True := by trivial",
                       "unsafe axiom hidden : False\ntheorem t : True := by trivial"]:
            result,failures,_=self.evaluate(source)
            self.assertEqual(result.returncode,0,result.stdout)
            self.assertTrue(any("unapproved axioms" in item for item in failures))

    def test_lean_compiler_helpers_are_not_proof_axioms(self):
        # Lean generates unsafe `_cstage1` implementations for this ordinary
        # problem-card binding. They use lcProof internally; the kernel-safe
        # declarations themselves use only the standard classical axioms.
        source = ("import Leanec4.RandomSearch\nnoncomputable section\n"
                  "abbrev problemClass (n : PNat) := onemax_class n\n"
                  "def problemWitness (n : PNat) : (problemClass n).Instances :=\n"
                  "  ⟨all_zeros_bitstring n, allBitstrings_mem _⟩")
        result, failures, axioms = self.evaluate(source)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(failures, [])
        self.assertNotIn("lcProof", axioms)

    def test_unsafe_implementation_cannot_supply_a_proof(self):
        result, _, _ = self.evaluate(
            "unsafe def bad : False := lcProof\ntheorem t : False := bad")
        self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_admitted_proof_and_swallowed_probe_are_rejected(self):
        for source in ["theorem t : False := by sorry",
                       "theorem t : True := by trivial\n/-"]:
            _,failures,_=self.evaluate(source)
            self.assertTrue(failures)


class CardCheckTests(unittest.TestCase):
    def test_failed_exit_cannot_be_accepted_even_with_complete_reports(self):
        def compile_reply(command,**kwargs):
            code=Path(command[-1]).read_text()
            live=re.search(r"ALGLEANER_LIVE_([a-f0-9]+)",code)[1]
            presence=re.search(r"ALGLEANER_CHECK_([a-f0-9]+)_",code)[1]
            output="\n".join(m["data"] for m in messages(live))
            for i,name in enumerate(write_card.THMS):
                output+=f"\nALGLEANER_CHECK_{presence}_{i}:present\n'{name}' does not depend on any axioms\n"
            return SimpleNamespace(returncode=1,stdout=output,stderr="")
        with tempfile.TemporaryDirectory() as directory, patch.object(write_card.subprocess,"run",side_effect=compile_reply):
            with patch.object(write_card,"region",return_value=""), \
                 patch("lean_pipeline.apply_problem_card",return_value="-- @problem_binding_end"):
                ok,output=write_card.lean_check("", str(Path(directory)/"check.lean"))
        self.assertFalse(ok)
        self.assertIn("exited with code 1",output)


if __name__=="__main__":
    unittest.main()
