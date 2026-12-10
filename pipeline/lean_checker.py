# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0 AND MIT

# Portions adapted from Goedel-Prover-V2 (Apache-2.0),
# commit 2e9036e118464aa96a8bebaf9f5b9d091aa3585c,
# lean_compiler/repl_scheduler.py.
# Modified for AlgLeaner by Per Kristian Lehre: kimina-lean-server integration,
# batched requests, client-side concurrency limits and the AlgLeaner Lean preamble.
# The proof-result acceptance condition also originates in DeepSeek-Prover-V1.5,
# prover/lean/verifier.py: Copyright (c) 2023 DeepSeek (MIT License).
# See the repository's NOTICE, LICENSE and
# third_party/licenses/DeepSeek-Prover-V1.5-MIT.txt for attribution and licence terms.

import os
from pathlib import Path
import sys
import threading

from kimina_client import Infotree, KiminaClient, Snippet

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from verification import assess_live_output, prepare_live_check

PROOF_TIMEOUT = int(os.environ.get("PROOF_TIMEOUT", 900))

# Client-side concurrency cap: how many proof-check HTTP requests we allow in
# flight at once. The kimina-lean-server manages its own REPL pool size
# server-side (LEAN_SERVER_MAX_REPLS in its .env) — this does NOT bound that.
# The old pexpect-based pool capped in-process REPL workers at 16 because the
# head node also runs co-located vLLM servers (GPU 0-2 formal, GPU 3
# informal) sharing ~72 Grace cores with the driver; oversubscribing CPU
# silently wedged proof verification (July 2026). If the kimina server runs on the same contended node, size
# LEAN_SERVER_MAX_REPLS with the same caution; raise MAX_LEAN_WORKERS only
# once the server has dedicated, uncontended CPU.
MAX_LEAN_WORKERS = int(os.environ.get("MAX_LEAN_WORKERS", 16))

# Snippets bundled per HTTP request to /api/check. Snippets sharing an
# identical header within a batch get kimina's REPL-reuse speedup
# (`reuse=True` below) — e.g. the k samples generated for one theorem
# typically share the same imports+statement header.
KIMINA_BATCH_SIZE = int(os.environ.get("KIMINA_BATCH_SIZE", 8))

# I had to remove import Mathlib because it led to issues with later open statements, e.g., open BigOperators failed.
DEFAULT_IMPORTS = """
import Leanec4.DriftAnalysis
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Set.Basic

set_option maxHeartbeats 0

open MeasureTheory
open Nat
open scoped ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1} [Nontrivial Ω]
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}

variable {μ : MeasureTheory.Measure Ω}
variable {fm : IsFiniteMeasure μ}
variable {G : MeasureTheory.Filtration ℕ m0}


"""



_inflight_lock = threading.Lock()
_inflight = 0


def alive_worker_count():
    """Number of proof-checks currently in flight against the kimina server
    (client-side request concurrency — not the server's internal REPL count,
    which kimina manages itself)."""
    with _inflight_lock:
        return _inflight


def _parse_compilation_result(repl_response, code, default_system_error=None, *, nonce=None):
    """Convert a kimina `ReplResponse` into the legacy compilation_result shape
    that callers (llm_lean.py, alg_search_problem.py, prompting.py, ...) expect:
    pass/complete/errors/warnings/infos/sorries/system_errors, where
    errors/warnings/infos are raw REPL `messages` filtered by severity."""
    empty = {
        "sorries": [], "tactics": [], "errors": [], "warnings": [], "infos": [],
        "ast": {}, "code": code, "pass": False, "complete": False,
    }

    if repl_response is None:
        return {**empty, "system_errors": default_system_error or "no response from kimina server"}

    if repl_response.error is not None:
        return {**empty, "system_errors": repl_response.error}

    result = repl_response.response
    if not isinstance(result, dict) or not result:
        return {**empty, "system_errors": "Kimina returned no valid Lean response"}
    if "message" in result:
        # REPL-level error (malformed input, crash, ...), not a CommandResponse.
        return {**empty, "system_errors": result.get("message")}

    messages = result.get("messages", [])
    if not isinstance(messages, list) or any(
        not isinstance(m, dict) or not isinstance(m.get("data"), str)
        or m.get("severity") not in {"info", "warning", "error"} for m in messages
    ):
        return {**empty, "system_errors": "Kimina returned malformed Lean messages"}
    if not isinstance(result.get("sorries", []), list):
        return {**empty, "system_errors": "Kimina returned malformed sorry information"}
    # prepare_live_check inserts one import before the submitted source.
    messages = [dict(m) for m in messages]
    for message in messages:
        for key in ("pos", "endPos"):
            position = message.get(key)
            if isinstance(position, dict) and type(position.get("line")) is int:
                message[key] = {**position, "line": max(1, position["line"] - 1)}
    parsed = {
        "sorries": result.get("sorries") or [],
        "tactics": result.get("tactics") or [],
        "errors": [m for m in messages if m.get("severity") == "error"],
        "warnings": [m for m in messages if m.get("severity") == "warning"],
        "infos": [m for m in messages if m.get("severity") == "info"],
        "ast": result.get("infotree") or {},
        "code": code,
        "system_errors": None,
    }
    failures, axioms = assess_live_output(
        "\n".join(m["data"] for m in parsed["infos"]), nonce)
    if type(result.get("env")) is not int or result["env"] < 0:
        failures.append("Kimina returned no valid Lean environment")
    parsed["axioms"] = axioms
    parsed["verification_errors"] = failures
    parsed["errors"].extend({"severity": "error", "data": reason, "pos": None}
                            for reason in failures)
    parsed["pass"] = not parsed["errors"]
    parsed["complete"] = (
        parsed["pass"]
        and not parsed["sorries"]
        and not any(
            "declaration uses 'sorry'" in w["data"] or "failed" in w["data"]
            for w in parsed["warnings"]
        )
    )
    return parsed


def scheduler(proofs, num_workers=64, allTactics=False, ast=False, premises=False,
              tactics=False, timeout=PROOF_TIMEOUT, imports=DEFAULT_IMPORTS):
    """
    Verify a list of Lean proofs via kimina-lean-server.

    `proofs` is a list of {"name": ..., "code": ...} dicts. Returns a list of
    {"code", "compilation_result", "name", "verify_time"} dicts in the same
    order as `proofs` — a drop-in replacement for the old pexpect/
    multiprocessing-based scheduler.

    `imports`, if non-empty, is prepended as a header to each proof's code
    (kimina has no separate "REPL startup imports" concept — every check is a
    self-contained snippet; matching headers across snippets in a batch are
    what triggers kimina's REPL-reuse optimization).

    `allTactics`/`premises`/`tactics` are accepted for interface compatibility
    with the old scheduler but are not supported by kimina's /api/check (no
    current caller sets them). `ast` requests the full infotree.
    """
    if allTactics or premises or tactics:
        print("[lean_checker] Warning: allTactics/premises/tactics are not "
              "supported by the kimina-lean-server backend and will be ignored.",
              file=sys.stderr)

    actual_workers = max(1, min(num_workers, MAX_LEAN_WORKERS))
    # A batch's single HTTP call only returns once every snippet in it is
    # done, so size the HTTP-level timeout for the worst case of a full
    # batch checked serially, not just one snippet.
    http_timeout = max(600, timeout * KIMINA_BATCH_SIZE + 60)
    client = KiminaClient(http_timeout=http_timeout)

    indices_to_check = [i for i, p in enumerate(proofs) if p["code"].strip()]
    snippets = []
    nonces = {}
    for i in indices_to_check:
        code = proofs[i]["code"]
        full_code = f"{imports}\n\n{code}" if imports else code
        checked_code, nonces[i] = prepare_live_check(full_code)
        snippets.append(Snippet(id=str(i), code=checked_code))

    by_id = {}
    server_error = None
    if snippets:
        global _inflight
        with _inflight_lock:
            _inflight += actual_workers
        try:
            check_response = client.check(
                snips=snippets,
                timeout=timeout,
                reuse=True,
                infotree=Infotree.original if ast else None,
                batch_size=KIMINA_BATCH_SIZE,
                max_workers=actual_workers,
                show_progress=False,
            )
            responses = check_response.results
            ids = [r.id for r in responses]
            if len(ids) != len(set(ids)) or set(ids) != {s.id for s in snippets}:
                server_error = "Kimina returned missing, duplicate or unexpected result IDs"
            else:
                by_id = {r.id: r for r in responses}
        except Exception as e:
            server_error = f"KIMINA SERVER ERROR: {e}"
        finally:
            with _inflight_lock:
                _inflight -= actual_workers

    results = []
    for i, proof in enumerate(proofs):
        code = proof["code"]
        name = proof["name"]
        if not code.strip():
            results.append({
                "code": code,
                "compilation_result": {"pass": False, "complete": False, "system_errors": None},
                "name": name,
                "verify_time": 0.0,
            })
            continue
        repl_response = by_id.get(str(i))
        verify_time = round(repl_response.time, 2) if repl_response else 0.0
        results.append({
            "code": code,
            "compilation_result": _parse_compilation_result(
                repl_response, code, server_error, nonce=nonces[i]),
            "name": name,
            "verify_time": verify_time,
        })

    return results



if __name__ == '__main__':
    # Smoke test: needs a running kimina-lean-server (scripts/start_kimina_server.sh).
    from pprint import pprint
    sample = [{"name": "trivial", "code": "theorem t : 1 + 1 = 2 := by norm_num"},
              {"name": "sorry", "code": "theorem s : 1 + 1 = 3 := by sorry"}]
    for r in scheduler(sample, num_workers=2, imports=DEFAULT_IMPORTS):
        print(f"--- {r['name']} ---")
        pprint({k: v for k, v in r["compilation_result"].items() if k not in ("ast", "code")})
