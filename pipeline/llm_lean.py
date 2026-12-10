# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

from lean_utils import *
from lean_checker import scheduler
from llm_backends import AnthropicBackend, HuggingFaceBackend, HumanInputBackend
import re
import sys
import os
import time
import threading
from prompting import get_error_str, LeanPromptHandler

from rich.console import Console
from rich.syntax import Syntax
from rich.markdown import Markdown

console = Console(record=True, width=120)

_PROMPT_LOGS_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prompt_logs")
os.makedirs(_PROMPT_LOGS_DIR, exist_ok=True)


def _prompt_log_dir(run_name: str) -> str:
    """prompt_logs/<run>/ for generation 1, prompt_logs/<run>/gen<t>/ for later generations.

    The driver sets PROMPT_LOG_SUBDIR at the start of each generation, so the per-round
    file names (which restart at r0 in every generation) no longer overwrite the previous
    generation's logs."""
    sub = os.environ.get("PROMPT_LOG_SUBDIR", "")
    return os.path.join(_PROMPT_LOGS_DIR, run_name, sub) if sub else os.path.join(_PROMPT_LOGS_DIR, run_name)


# --- prompt-size / generation-headroom accounting -------------------------------------
# Every llm_inference() call knows how much of the context window its prompt consumes and
# how much is therefore left for the model to WRITE. A pass@k round makes k (=256) calls
# that share one prompt, so we do NOT wandb.log per call — that would log 256 identical
# points and inflate the global step axis (same reasoning as lean_utils._LD_STATS). We
# accumulate under a lock and let ProblemChain.attempt() flush aggregates into its existing
# per-attempt wandb.log via pop_token_headroom_stats().
#
# TWO DIFFERENT HEADROOMS, and the distinction is the whole point of the metric:
#   * context headroom  = max_model_len - prompt        -> how much room the model has to
#                         generate. Bounded further by the -1024 safety buffer and the
#                         --max-tokens ceiling; the granted budget is `gen_budget` below.
#   * cutoff headroom   = max_model_len*3/4 - prompt    -> the REJECTION margin. llm_inference
#                         refuses to call the backend at all once this goes negative.
# In job 6280762 the context headroom read a healthy +7959 while the cutoff headroom sat at
# -1541 and every one of 256 samples was being rejected before generating a token. Watch the
# cutoff one; `overflow_count` is the same event counted directly.
_TH_STATS_LOCK = threading.Lock()
_TH_STATS = {"count": 0, "overflow_count": 0,
             "min_headroom": None, "min_cutoff_headroom": None,
             "max_prompt_tokens": 0, "min_gen_budget": None}


def _record_prompt_headroom(prompt_tokens, max_model_len, cutoff, overflowed,
                            gen_budget=None):
    """Thread-safe: fold one llm_inference() prompt measurement into the accumulator.

    Called BEFORE the overflow early-return, so rejected samples are counted too — they are
    exactly the ones worth seeing. `gen_budget` is the max_new_tokens actually granted, and
    is None on the overflow path (no call is made, so no budget is computed).
    """
    with _TH_STATS_LOCK:
        _TH_STATS["count"] += 1
        if overflowed:
            _TH_STATS["overflow_count"] += 1
        headroom = max_model_len - prompt_tokens
        cutoff_headroom = cutoff - prompt_tokens
        for key, val in (("min_headroom", headroom),
                         ("min_cutoff_headroom", cutoff_headroom),
                         ("min_gen_budget", gen_budget)):
            if val is None:
                continue
            if _TH_STATS[key] is None or val < _TH_STATS[key]:
                _TH_STATS[key] = val
        if prompt_tokens > _TH_STATS["max_prompt_tokens"]:
            _TH_STATS["max_prompt_tokens"] = prompt_tokens


def pop_token_headroom_stats():
    """Return prompt-size/headroom aggregates since the last call, then reset.

    Aggregated as the WORST case over the attempt (min headroom / max prompt), because with
    k parallel samples one overflowing sample is the thing worth alarming on. Returns {} when
    no calls happened, so the caller logs nothing for an empty window.

    CAVEAT: the formal and informal models have different context windows (38000 vs 24576, so
    cutoffs 28500 vs 18432). If an attempt makes calls against both, these are minima across
    both and do not say WHICH model was tight — `prompt_overflow_count` stays unambiguous
    either way. Split the accumulator per role if that distinction ever matters.
    """
    with _TH_STATS_LOCK:
        if _TH_STATS["count"] == 0:
            return {}
        stats = {
            "token_headroom": _TH_STATS["min_headroom"],
            "token_headroom_to_cutoff": _TH_STATS["min_cutoff_headroom"],
            "prompt_tokens_est": _TH_STATS["max_prompt_tokens"],
            "llm_call_count": _TH_STATS["count"],
            "prompt_overflow_count": _TH_STATS["overflow_count"],
        }
        if _TH_STATS["min_gen_budget"] is not None:
            stats["gen_budget"] = _TH_STATS["min_gen_budget"]
        _TH_STATS.update({"count": 0, "overflow_count": 0,
                          "min_headroom": None, "min_cutoff_headroom": None,
                          "max_prompt_tokens": 0, "min_gen_budget": None})
        return stats

# We now place all the imports directly in the problem definition, except for code extraction.
DEFAULT_IMPORTS=""

# TODO Hard coded values. This should probably be part of the definition of the problem.
# In order for the list_decls lean code to be able to parse the file correctly,
# we need to include all import statements. 
IMPORTS_FOR_CODE_EXTRACTION="""
import Leanec4.OnePlusOne
import Leanec4.Common
import Leanec4.RandomSearch
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Tactic
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Instances.Real       -- For Real/ENNReal topology
import Mathlib.Topology.Instances.Discrete   -- For discrete topology (Nat, Bool)
import Mathlib.Topology.Constructions        -- For product topology instances
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic -- For Borel instances
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Constructions.Prod.Basic


set_option maxHeartbeats 500000


open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1} [Nontrivial Ω] 
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}

variable {μ : MeasureTheory.Measure Ω}
variable {fm : IsFiniteMeasure μ}
variable {G : MeasureTheory.Filtration ℕ m0}

"""

DEFAULT_IMPORTS_OLD = """
import Leanec4.DriftAnalysis
import Leanec4.OnePlusOne
import Leanec4.Common
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Process.Stopping

set_option maxHeartbeats 0


open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {Ω : Type u_1} [Nontrivial Ω] 
variable {f : ℕ → Ω → ℝ}
variable {m0 : MeasurableSpace Ω}

variable {μ : MeasureTheory.Measure Ω}
variable {fm : IsFiniteMeasure μ}
variable {G : MeasureTheory.Filtration ℕ m0}


"""


def _write_sample_log(result, sample_idx, total_samples, passed, stage=None):
    """Write a prompt/response/Lean-result log for one pass@k sample."""
    try:
        import wandb as _w
        run_name = getattr(_w.run, "name", None) or "norun"
    except ImportError:
        run_name = "norun"

    correction_round = result.get("correction_round", 0)
    status = "pass" if passed else "fail"
    log_dir = _prompt_log_dir(run_name)
    os.makedirs(log_dir, exist_ok=True)
    stage_prefix = f"r{stage}_" if stage is not None else ""
    if total_samples > 1:
        filename = f"{stage_prefix}c{correction_round}_s{sample_idx}_{status}.txt"
    else:
        filename = f"{stage_prefix}c{correction_round}_{status}.txt"

    system_errors = result["compilation_result"].get("system_errors") or ""
    lean_errors = get_error_str(
        result.get("code", ""),
        result["compilation_result"].get("errors", ""),
        error_thres=True,
        system_errors=system_errors,
    )

    is_prose = result.get("names_to_extract") is None

    messages = result.get("history_messages_from_prev_round_for_new_prompt", [])
    full_conversation = messages + [{"role": "assistant", "content": result.get("llm_response_text", "")}]

    lines = []
    stage_type = "PROSE" if is_prose else "FORMAL"
    lines.append(f"STATUS: {status.upper()}  type={stage_type}  sample={sample_idx}/{total_samples}  correction={correction_round}")
    lines.append("")
    lines.append("=" * 60 + " CONVERSATION")
    for msg in full_conversation:
        lines.append(f"\n--- {msg.get('role', '').upper()} ---")
        lines.append(msg.get("content", ""))
    if is_prose:
        # For prose stages the response IS the output — no Lean extraction or compilation.
        lines.append("\n" + "=" * 60 + " DESIGN PROPOSAL")
        lines.append(result.get("extracted_code") or "")
    else:
        lines.append("\n" + "=" * 60 + " EXTRACTED CODE")
        lines.append(result.get("extracted_code") or "")
        lines.append("\n" + "=" * 60 + " CODE TO LEAN")
        lines.append(result.get("code_to_lean") or "")
        lines.append("\n" + "=" * 60 + " LEAN ERRORS")
        lines.append(lean_errors)
        lines.append("\n" + "=" * 60 + " SYSTEM ERRORS")
        lines.append(system_errors if system_errors else "None")

    local_path = os.path.join(log_dir, filename)
    with open(local_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))
    print(f"[log] Sample {sample_idx} saved to prompt_logs/{run_name}/{filename}", flush=True)


def _uses_sorry(comp):
    """Whether a compilation result leans on `sorry`.

    Two channels, and BOTH matter: the REPL reports goal states in `sorries`, but a term-mode
    `sorry` can surface only as the warning "declaration uses 'sorry'". `parse_repl_response`
    (lean_checker.py) already checks both to compute `complete`; we mirror it
    rather than counting `sorries` alone, which misses the warning-only case entirely.
    """
    if comp.get("sorries"):
        return True
    return any(
        "declaration uses 'sorry'" in (w.get("data") or "")
        for w in (comp.get("warnings") or [])
    )


def _score_failure(r):
    """
    Score a failing sample's severity to select the least-bad one for retry pivot.
    Lower is better. The return value is an ORDERING KEY (a tuple), not a magnitude —
    compare it, don't do arithmetic on it.

    Ordering, most significant first:
      1. system_tier   — extraction failure / timeout / other system error rank worst.
      2. uses_sorry    — a candidate that leans on `sorry` ranks BELOW every candidate that
                         does not, however many errors the latter has.
      3. error_count, then sorry_count, then warning_count.

    WHY (2) EXISTS. The old key was `errors*100 + sorries*10 + warnings*1`, which priced a
    surrender stub (`:= by sorry`: 0 errors, 1 sorry, 1 "uses sorry" warning → 11) far below
    any genuine partial proof (1 error → 100). On run pleasant-elevator-712, 250 of 768
    failing Stage-2 samples had zero errors, and 37 of 39 retry pivots selected one of them:
    the stub won every round. It is the worst possible pivot — the model that produced it had
    explicitly given up (the stage prompt offers `sorry` as an escape hatch), and because it
    has no Lean errors the correction round's error message is empty. Errors are actionable
    feedback; an admitted goal is not.
    """
    comp = r.get("compilation_result", {})
    system_errors = comp.get("system_errors") or ""

    # 1. System/extraction errors are very bad, and are ordered among themselves.
    if "extraction_failed" in system_errors:
        system_tier = 3
    elif "TIMEOUT" in system_errors:
        system_tier = 2
    elif system_errors:
        system_tier = 1
    else:
        system_tier = 0

    errors = comp.get("errors", []) or []
    warnings = comp.get("warnings", []) or []
    sorries = comp.get("sorries", []) or []

    return (system_tier, _uses_sorry(comp), len(errors), len(sorries), len(warnings))


# Backstop for an LLM call that neither returns nor raises (observed: a tournament
# round stuck 14+ hours with zero requests reaching any backend — the hang was
# upstream of httpx's own streaming timeout, so the client-side per-chunk timeout
# in llm_backends.py never fired). as_completed()'s default timeout=None waits
# forever, so any single wedged future blocks the whole round indefinitely. 1800s
# reuses the floor already treated elsewhere as "a generous worst-case budget for
# one LLM call" (llm_backends.py's `max(max_new_tokens / 4.0 * 2, 1800.0)`) — ample
# headroom over a normal call (seconds to low minutes on GPU), but bounded instead
# of infinite.
_LLM_FUTURE_TIMEOUT = 1800  # seconds

# Threads that _parallel_llm_calls gives up on after _LLM_FUTURE_TIMEOUT keep
# running: Python cannot kill a thread, and with max_workers=k and exactly k
# tasks every future is already running (not pending), so Future.cancel() can't
# help either. Each abandoned thread holds the GIL during its pure-Python work
# and its own stuck connection, so enough of them starve every later batch of
# CPU before it can even issue its HTTP requests — this is what turned one bad
# batch into an 11-hour silent stall on Isambard (see isambard-bug.md). Track
# the running total so the process aborts instead of degrading invisibly.
_ABANDONED_THREADS = 0

# Consecutive `_run_pass_at_k` rounds (across retries too — this is a
# process-wide backstop) where zero samples yielded a lean code block. A single
# such round is ordinary model variance; several in a row means something
# upstream is broken (e.g. every sample degenerating or timing out) rather than
# the proof being merely hard, and `min(..., key=_score_failure)` would
# otherwise silently pick an empty result and let the pipeline advance as if it
# were legitimate progress. See isambard-bug.md change 4.
_ZERO_EXTRACTION_ROUNDS = 0
_MAX_ZERO_EXTRACTION_ROUNDS = 3


def _parallel_llm_calls(llm_inference_fn, messages, k):
    """Run k parallel llm_inference calls without the shutdown(wait=True) deadlock.

    The standard `with ThreadPoolExecutor(...) as ex:` pattern calls
    shutdown(wait=True) on exit.  If any future raises (network error, router
    timeout, context overflow) the list comprehension aborts, the with-block
    exits, and shutdown(wait=True) then blocks forever on threads that are
    stuck inside httpx streaming reads.

    This helper catches per-future exceptions (recording them as empty strings)
    and shuts down the executor without waiting, so the main thread always
    continues regardless of stuck threads. A future that neither raises nor
    completes within _LLM_FUTURE_TIMEOUT is abandoned the same way.
    """
    import concurrent.futures as _cf
    ex = _cf.ThreadPoolExecutor(max_workers=k)
    try:
        futs = [ex.submit(llm_inference_fn, messages, False) for _ in range(k)]
        results = {}
        try:
            for f in _cf.as_completed(futs, timeout=_LLM_FUTURE_TIMEOUT):
                try:
                    results[f] = f.result()
                except Exception as exc:
                    print(f"[pass@{k}] Sample raised {type(exc).__name__}: {exc}", flush=True)
                    results[f] = ""
        except _cf.TimeoutError:
            stuck = k - len(results)
            global _ABANDONED_THREADS
            _ABANDONED_THREADS += stuck
            print(f"[pass@{k}] {stuck}/{k} sample(s) still running after "
                  f"{_LLM_FUTURE_TIMEOUT}s — abandoning them. "
                  f"LEAKED THIS RUN: {_ABANDONED_THREADS}", flush=True)
            if _ABANDONED_THREADS >= 256:
                # A plain `raise` here does not actually end the job: the abandoned
                # threads are non-daemon (ThreadPoolExecutor default) and
                # threading._register_atexit joins every one of them at interpreter
                # shutdown, so the process just holds the allocation, wedged, until
                # the wall clock kills it (observed: 14+ hours on one node — see
                # notes/isambard-hang-aug15.md §6). os._exit(1) skips that shutdown
                # sequence entirely and actually ends the job.
                print(
                    f"[pass@{k}] FATAL: {_ABANDONED_THREADS} abandoned LLM threads are "
                    f"permanently stuck (see notes/isambard-hang-aug15.md); the process "
                    f"cannot recover. Aborting via os._exit(1) so the job actually ends "
                    f"instead of hanging at interpreter shutdown.",
                    flush=True,
                )
                import os
                os._exit(1)
        return [results.get(f, "") for f in futs]
    finally:
        ex.shutdown(wait=False)


# Stand-in max_model_len for backends with no real context window (see __init__).
# Big enough that every `... * 3/4` comparison against a prompt estimate is vacuous,
# small enough to stay an exact int through the max_new_tokens arithmetic.
_UNBOUNDED_CONTEXT = 10 ** 9


class LLMwithLean():

    def __init__(self,
                 backend=None,
                 max_model_len=32768,
                 temperature=1.0,
                 top_p=0.95,
                 repetition_penalty=1.0,
                 do_sample=True,
                 max_sampling_tokens=4096,
                 lean_cwd=None,
                 num_samples=1,
                 prose=False,
                 select_best=False,
                 sequential_informal=False,
                 lean_timeout=300,
                 ):
        # Default to Anthropic if no backend provided
        if backend is None:
            backend = AnthropicBackend()

        self.backend = backend
        self.lean_cwd = lean_cwd or default_lean_dir()
        self.max_sampling_tokens = max_sampling_tokens
        self.temperature = temperature
        self.top_p = top_p
        self.repetition_penalty = repetition_penalty
        self.do_sample = do_sample
        # The human backend has NO context window: the prompt is copied to the clipboard
        # for a person to paste wherever they like. Every length guard downstream is a proxy
        # for a *model's* max_model_len — llm_inference()'s outright rejection ("Error: The
        # generated prompt is too long"), retry()'s history reset, the sequential-prose
        # diversity check, and the truncation loop in prompting.generate_correction_prompt —
        # so with a human on the other end they discard real context and hand the operator a
        # prompt containing nothing but the error message. Treat the window as unbounded.
        # A large sentinel rather than math.inf keeps every derived quantity an ordinary
        # number (the wandb config entry, the max_new_tokens budget in llm_inference).
        # HeadlessClaudeBackend sets `unbounded_context = True` for the same reason: the
        # human-mode runs it replaces had no guards, and Claude's window dwarfs the vLLM-sized
        # max_model_len defaults (a too-long prompt surfaces as context_length_exceeded).
        if ((isinstance(backend, HumanInputBackend) or getattr(backend, "unbounded_context", False))
                and max_model_len < _UNBOUNDED_CONTEXT):
            print(f"[llm] {type(backend).__name__}: no context window — prompt-length guards disabled "
                  f"(max_model_len {max_model_len} -> unbounded)", flush=True)
            max_model_len = _UNBOUNDED_CONTEXT
        self.max_model_len = max_model_len
        self.num_samples = max(1, num_samples)
        self.prose = prose
        self.select_best = select_best
        self.sequential_informal = sequential_informal
        self.lean_timeout = lean_timeout  # hard wall-clock kill (s) per Lean proof check
        self.selection_context = None  # set by pipeline_from_lean_file from @select_prompt
        self.handler = LeanPromptHandler()

        self.config_dict_to_wandb = {
            "llm_model": repr(self.backend),
            "max_model_len": self.max_model_len,
            "max_sampling_tokens": self.max_sampling_tokens,
            "llm_temperature": self.temperature,
            "llm_top_p": self.top_p,
            "llm_repetition_penalty": self.repetition_penalty,
            "llm_do_sample": self.do_sample,
            "num_samples": self.num_samples,
            "prose": self.prose,
            "select_best": self.select_best,
            "sequential_informal": self.sequential_informal,
        }

    def wandb_config(self):
        return self.config_dict_to_wandb

    def handle(self, text, preamble=None):
        # We remove any import statements etc. produced by the LLM.
        extracted_code_without_imports = '\n'.join(
            line for line in text.split('\n')
            if not line.strip().startswith(('import', 'set_option', 'open')))
        # Use the preamble from the pipeline file when available; fall back to
        # the built-in IMPORTS_FOR_CODE_EXTRACTION for hand-written problems.
        effective_preamble = preamble if preamble else IMPORTS_FOR_CODE_EXTRACTION
        return f"{effective_preamble}\n\n{extracted_code_without_imports}"
        
    def llm_inference(self, messages, verbose=True, max_tokens=None):
        # Estimate prompt token count from chars. A chars//4 heuristic (1 token ≈ 4 chars)
        # systematically UNDERCOUNTS Lean + unicode-math prompts, where the true ratio is
        # closer to 3.2-3.5 chars/token (unicode symbols are often 1 token but several chars;
        # identifiers/keywords tokenise densely). The undercount SCALES with prompt size, so a
        # fixed additive buffer cannot cover it — a 3072 buffer still left the ~15k-token
        # packaging prompt at 14865 input + 23136 output = 38001 > 38000, and vLLM 400'd EVERY
        # sample, spuriously failing already-passable late stages and cascading backtracks that
        # blacklisted a correct proof. Use chars//3 instead: it OVER-counts (true ratio > 3),
        # so the output budget is reserved conservatively and input+output stays under the
        # window regardless of stage size. Applies to both the formal (38000) and the smaller
        # informal (24576) model, fixing the informal sequential-design overflow too.
        total_chars = sum(len(m.get("content", "")) for m in messages)
        estimated_tokens = total_chars // 3
        max_length = self.max_model_len * 3 / 4
        if verbose:
            print(f"Estimated prompt tokens: ~{estimated_tokens} (limit: {max_length})")

        if estimated_tokens > max_length:
            # Record BEFORE returning: a rejected sample is precisely the one worth seeing on
            # the dashboard, and no backend call (hence no usage-based metric) happens here.
            _record_prompt_headroom(estimated_tokens, self.max_model_len, max_length,
                                    overflowed=True)
            return f"Error: The generated prompt is too long (~{estimated_tokens} tokens), exceeding the max length of {max_length}."

        # Cap max_new_tokens so prompt + output never exceeds the context window. With the
        # conservative chars//3 estimate above, a modest 1024-token buffer for chat-template /
        # special-token overhead is sufficient.
        available = max(256, self.max_model_len - estimated_tokens - 1024)
        ceiling = max_tokens if max_tokens is not None else self.max_sampling_tokens
        effective_max_tokens = min(ceiling, available)
        _record_prompt_headroom(estimated_tokens, self.max_model_len, max_length,
                                overflowed=False, gen_budget=effective_max_tokens)
        if effective_max_tokens < self.max_sampling_tokens and verbose:
            print(
                f"[llm_inference] Capping max_new_tokens {self.max_sampling_tokens} → {effective_max_tokens} "
                f"(prompt ~{estimated_tokens} tok, context limit {self.max_model_len})",
                flush=True,
            )

        if verbose:
            print(f"[llm_inference] Starting generation (max_new_tokens={effective_max_tokens})", flush=True)
        try:
            output_from_model = self.backend.generate(
                messages,
                max_new_tokens=effective_max_tokens,
                temperature=self.temperature,
                top_p=self.top_p,
                repetition_penalty=self.repetition_penalty,
                do_sample=self.do_sample,
                verbose=verbose,
            )
        except (KeyboardInterrupt, SystemExit):
            print("\n[llm_inference] Generation interrupted by signal — re-raising", flush=True)
            raise
        except Exception as e:
            err_str = str(e)
            if "maximum context length" in err_str or "context_length_exceeded" in err_str or (
                    getattr(e, "status_code", None) == 400 and "context" in err_str.lower()):
                print(f"\n[llm_inference] Context window exceeded — treating as failed generation.", flush=True)
                return f"Error: Prompt too long — {err_str}"
            print(f"\n[llm_inference] Generation failed with exception: {type(e).__name__}: {e}", flush=True)
            raise
        if verbose:
            print(f"[llm_inference] Generation complete ({len(output_from_model)} chars)", flush=True)
        else:
            print(f"[llm_inference] Sample complete ({len(output_from_model)} chars)", flush=True)
        return output_from_model

    @staticmethod
    def _strip_lean_comments(code: str) -> str:
        """Remove Lean 4 comments (-- line and /- block -/) and collapse blank lines."""
        result = []
        i = 0
        n = len(code)
        while i < n:
            # Block comment /- ... -/ (supports nesting)
            if code[i:i+2] == "/-":
                depth = 1
                i += 2
                while i < n and depth > 0:
                    if code[i:i+2] == "/-":
                        depth += 1
                        i += 2
                    elif code[i:i+2] == "-/":
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            # Line comment -- ...
            elif code[i:i+2] == "--":
                while i < n and code[i] != "\n":
                    i += 1
            else:
                result.append(code[i])
                i += 1
        stripped = "".join(result)
        # Collapse runs of blank lines to a single blank line
        import re
        stripped = re.sub(r"\n{3,}", "\n\n", stripped)
        return stripped.strip()

    def _write_selection_log(self, passing_results, prompt, response, chosen, stage, correction_round):
        """Write a log file for a select-best invocation.

        Records each passing solution (sample id + stripped code), the full
        model justification response, and the chosen solution number.
        """
        try:
            import wandb as _w
            run_name = getattr(_w.run, "name", None) or "norun"
        except ImportError:
            run_name = "norun"

        log_dir = _prompt_log_dir(run_name)
        os.makedirs(log_dir, exist_ok=True)
        stage_prefix = f"r{stage}_" if stage is not None else ""
        filename = f"{stage_prefix}c{correction_round}_selection.txt"

        lines = []
        lines.append(f"SELECT-BEST  stage={stage}  correction={correction_round}  chosen={chosen}/{len(passing_results)}")
        lines.append("")

        is_prose = any(r.get("names_to_extract") is None for r in passing_results)
        sample_label = "Design proposal" if is_prose else "Solution"
        lines.append("=" * 60 + f" PASSING SAMPLES (type={'prose' if is_prose else 'formal'})")
        for idx, r in enumerate(passing_results):
            original_sample_idx = r.get("_sample_idx", idx)
            lines.append(f"\n--- {sample_label} {idx + 1}  (original sample index {original_sample_idx}) ---")
            content = r.get("extracted_code", "")
            # Only strip Lean comment syntax for formal (Lean) outputs; prose proposals
            # are plain text and may legitimately contain "--" or "/-...-/" sequences.
            if not is_prose:
                content = self._strip_lean_comments(content)
            lines.append(content.strip())

        lines.append("\n" + "=" * 60 + " SELECTION PROMPT")
        lines.append(prompt)

        lines.append("\n" + "=" * 60 + " MODEL RESPONSE")
        lines.append(response)

        lines.append("\n" + "=" * 60 + f" SELECTED: solution {chosen}")

        local_path = os.path.join(log_dir, filename)
        with open(local_path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        print(f"[select_best] Selection log saved to prompt_logs/{run_name}/{filename}", flush=True)

    def _write_tournament_match_log(self, result_a, result_b, prompt, response, chosen,
                                    stage, correction_round, round_num, match_num, is_prose):
        try:
            import wandb as _w
            run_name = getattr(_w.run, "name", None) or "norun"
        except ImportError:
            run_name = "norun"
        log_dir = _prompt_log_dir(run_name)
        os.makedirs(log_dir, exist_ok=True)
        stage_prefix = f"r{stage}_" if stage is not None else ""
        filename = f"{stage_prefix}c{correction_round}_tourn_r{round_num}_m{match_num}.txt"
        sample_label = "Design proposal" if is_prose else "Solution"
        lines = [
            f"TOURNAMENT  stage={stage}  correction={correction_round}  "
            f"round={round_num}  match={match_num}  chosen={chosen}",
            "",
            f"--- {sample_label} 1 (original sample index {result_a.get('_sample_idx', '?')}) ---",
            result_a.get("extracted_code", "").strip(),
            "",
            f"--- {sample_label} 2 (original sample index {result_b.get('_sample_idx', '?')}) ---",
            result_b.get("extracted_code", "").strip(),
            "",
            "=" * 60 + " SELECTION PROMPT",
            prompt,
            "=" * 60 + " MODEL RESPONSE",
            response,
            "=" * 60 + f" SELECTED: {chosen}",
        ]
        local_path = os.path.join(log_dir, filename)
        with open(local_path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        print(f"[tournament] Match log: prompt_logs/{run_name}/{filename}", flush=True)

    def _tournament_match(self, result_a, result_b, informal_prefix, prose=False,
                          stage=None, correction_round=0, round_num=0, match_num=0):
        """Run a single 2-way comparison. Returns 0 if result_a wins, 1 if result_b wins."""
        import re
        is_prose = prose
        if is_prose:
            task_hint = f"The task prompt was:\n{result_a.get('prompt', '').strip()}\n\n"
            selection_criterion = (
                self.selection_context
                or "Select the design proposal most likely to lead to a complete, formally "
                   "verified Lean 4 proof that the algorithm is asymptotically faster than "
                   "the previous algorithm."
            )
            content_a = result_a.get("extracted_code", "").strip()
            content_b = result_b.get("extracted_code", "").strip()
            prompt = (
                f"{task_hint}"
                f"Compare the following two informal design proposals.\n\n"
                f"--- Design proposal 1 ---\n{content_a}\n\n"
                f"--- Design proposal 2 ---\n{content_b}\n\n"
                f"{selection_criterion}\n\n"
                f"Briefly analyse each proposal's strengths and weaknesses — in particular "
                f"whether the claimed potential function and drift argument are likely to be "
                f"formally provable in Lean 4. "
                f"Then state which proposal is more promising. "
                f"End your response with a line of EXACTLY the form `CHOICE: 1` or `CHOICE: 2` "
                f"(the winning proposal's number) and nothing else on that line."
            )
        else:
            selection_criterion = (
                self.selection_context
                or "Select the solution most likely to lead to a complete, formally verified proof."
            )
            code_a = self._strip_lean_comments(result_a.get("extracted_code", "")).strip()
            code_b = self._strip_lean_comments(result_b.get("extracted_code", "")).strip()
            # Give the judge the ACTUAL definitions in scope (state type, algorithm
            # components, pinned obligations). Without them judges respond "the
            # structure of State is not provided" and fall back to judging prose
            # quality — observed picking a do-not-repeat candidate over viable ones.
            # formal_statement is the stage template both solutions complete; comments
            # are stripped so only the real Lean declarations remain.
            context = self._strip_lean_comments(
                result_a.get("formal_statement", "") or "").strip()
            if len(context) > 40000:
                context = context[:40000] + "\n… (truncated)"
            context_block = (
                f"These are the ACTUAL definitions and pinned obligations in scope — "
                f"the stage template that both solutions complete. Read the state type "
                f"and projections from HERE, not from guesses:\n"
                f"```lean4\n{context}\n```\n\n"
            ) if context else ""
            prompt = (
                f"{selection_criterion}\n\n"
                f"{context_block}"
                f"Both solutions below type-check correctly in Lean 4. "
                f"Judge which is higher quality (cleaner proof structure, better use of available "
                f"lemmas, more likely to support downstream stages).\n\n"
                f"--- Solution 1 ---\n{code_a}\n\n"
                f"--- Solution 2 ---\n{code_b}\n\n"
                f"Briefly justify your choice. "
                f"End your response with a line of EXACTLY the form `CHOICE: 1` or `CHOICE: 2` "
                f"(the winning solution's number) and nothing else on that line."
            )
        messages = [{"role": "user", "content": prompt}]
        print(f"[tournament] Round {round_num} match {match_num}: comparing 2 candidates.", flush=True)
        if hasattr(self.backend, "generate_integer"):
            try:
                chosen = self.backend.generate_integer(messages, min_val=1, max_val=2)
                print(f"[tournament] Constrained output: candidate {chosen}.", flush=True)
                self._write_tournament_match_log(result_a, result_b, prompt, str(chosen), chosen,
                                                 stage, correction_round, round_num, match_num, is_prose)
                return chosen - 1
            except Exception as e:
                print(f"[tournament] generate_integer failed: {e}. Falling back to text.", flush=True)
        # The judge is a verbose reasoning model. 2048 tokens routinely truncated it
        # BEFORE the answer line (observed: 31/32 Stage-1 matches truncated), and the
        # old fallback then scraped the last stray digit in the prose — e.g. the "2" in
        # "...Solution 2 uses tactic mode" — INVERTING the judge's stated choice and
        # selecting an opaque tactic-mode step that doomed the whole run. Give it room to
        # finish, and parse ONLY an explicit `CHOICE: N` marker (never a prose digit).
        try:
            response = self.llm_inference(messages, verbose=False, max_tokens=6000)
        except Exception as e:
            print(f"[tournament] LLM call failed: {e}. Defaulting to candidate 1.", flush=True)
            return 0

        chosen = self._parse_choice(response)

        # No clean marker (truncated / malformed) — do NOT scrape a stray prose digit.
        # Re-ask once with a terse, integer-only prompt that cannot overflow or ramble.
        if chosen is None:
            print("[tournament] No CHOICE marker parsed — re-asking for the integer only.", flush=True)
            followup = messages + [
                {"role": "assistant", "content": response or ""},
                {"role": "user", "content": "Reply with ONLY `CHOICE: 1` or `CHOICE: 2` — nothing else."},
            ]
            try:
                retry_resp = self.llm_inference(followup, verbose=False, max_tokens=16)
                chosen = self._parse_choice(retry_resp)
            except Exception as e:
                print(f"[tournament] Re-ask failed: {e}.", flush=True)

        if chosen is not None:
            print(f"[tournament] Parsed candidate {chosen}.", flush=True)
            self._write_tournament_match_log(result_a, result_b, prompt, response, chosen,
                                             stage, correction_round, round_num, match_num, is_prose)
            return chosen - 1
        print(f"[tournament] Could not parse winner. Defaulting to candidate 1.", flush=True)
        self._write_tournament_match_log(result_a, result_b, prompt, response or "", 1,
                                         stage, correction_round, round_num, match_num, is_prose)
        return 0

    @staticmethod
    def _parse_choice(response):
        """Extract the judge's pick from a tournament response as 1 or 2, else None.

        Only accepts an explicit `CHOICE: N` marker, or a final line that is essentially
        just the digit. Deliberately does NOT scan the whole response for the last 1/2:
        a truncated analysis ending in a phrase like 'Solution 2 uses tactic mode' would
        otherwise be misread as a vote for 2, inverting the actual decision.
        """
        import re
        if not response:
            return None
        # Primary: an explicit CHOICE: N marker (take the LAST — the model's final word).
        markers = re.findall(r"CHOICE\s*[:=]\s*([12])", response, re.IGNORECASE)
        if markers:
            return int(markers[-1])
        # Secondary: a final non-empty line that is ONLY the digit (optionally trivial
        # surrounding punctuation), capped short so 'Solution 2 ...' can't match.
        for ln in reversed([l.strip() for l in response.splitlines() if l.strip()]):
            if len(ln) <= 6 and re.fullmatch(r"[^\dA-Za-z]*([12])[^\dA-Za-z]*", ln):
                return int(re.search(r"[12]", ln).group())
            break  # only inspect the actual last non-empty line
        return None

    def _select_best_passing(self, passing_results, informal_prefix, stage=None,
                             correction_round=0, prose=False):
        """Select the best passing result via a parallel binary tournament.

        Candidates are paired and compared pairwise; all matches within a round
        run in parallel via ThreadPoolExecutor.  Odd candidates receive a bye and
        advance automatically.  ceil(log2(n)) rounds total.

        Returns the index into passing_results of the tournament winner.
        """
        import concurrent.futures

        n = len(passing_results)
        if n <= 1:
            return 0

        contestants = list(enumerate(passing_results))  # (original_index, result)
        round_num = 0

        while len(contestants) > 1:
            round_num += 1
            pairs = []
            byes = []
            for i in range(0, len(contestants), 2):
                if i + 1 < len(contestants):
                    pairs.append((contestants[i], contestants[i + 1]))
                else:
                    byes.append(contestants[i])

            print(
                f"[tournament] Round {round_num}: {len(pairs)} match(es), "
                f"{len(byes)} bye(s), {len(contestants)} contestants.",
                flush=True,
            )

            def run_match(args):
                match_idx, ((orig_a, res_a), (orig_b, res_b)) = args
                winner_side = self._tournament_match(
                    res_a, res_b, informal_prefix, prose=prose,
                    stage=stage, correction_round=correction_round,
                    round_num=round_num, match_num=match_idx,
                )
                return (orig_a, res_a) if winner_side == 0 else (orig_b, res_b)

            _tex = concurrent.futures.ThreadPoolExecutor(max_workers=len(pairs))
            try:
                _tfuts = {_tex.submit(run_match, (i, p)): i for i, p in enumerate(pairs)}
                round_winners = [None] * len(pairs)
                try:
                    for fut in concurrent.futures.as_completed(_tfuts, timeout=_LLM_FUTURE_TIMEOUT):
                        match_idx = _tfuts[fut]
                        try:
                            round_winners[match_idx] = fut.result()
                        except Exception as _te:
                            print(f"[tournament] Match {match_idx} raised {type(_te).__name__}: {_te} — defaulting to contestant 0.", flush=True)
                            round_winners[match_idx] = pairs[match_idx][0]
                except concurrent.futures.TimeoutError:
                    stuck = [i for i in range(len(pairs)) if round_winners[i] is None]
                    print(f"[tournament] {len(stuck)} match(es) still running after "
                          f"{_LLM_FUTURE_TIMEOUT}s — defaulting to contestant 0: matches {stuck}", flush=True)
                    for match_idx in stuck:
                        round_winners[match_idx] = pairs[match_idx][0]
            finally:
                _tex.shutdown(wait=False)

            contestants = round_winners + byes

        winner_orig_idx, _ = contestants[0]
        print(
            f"[tournament] Winner: original index {winner_orig_idx} "
            f"(after {round_num} round(s) over {n} candidates).",
            flush=True,
        )
        return winner_orig_idx

    def _run_pass_at_k(self, messages, lean4_code, names_to_replace, names_to_extract,
                       effective_imports, correction_round, informal_prefix, imports, stage=None,
                       do_select=True):
        """
        Run self.num_samples LLM calls in parallel, compile all valid extractions
        with Lean in parallel, and return the first passing result.  If none pass,
        return the last failing result.

        Every sample always gets a prompt-log file written, regardless of whether
        extraction or Lean compilation succeeds.
        """
        import concurrent.futures

        k = self.num_samples
        print(f"[pass@{k}] Launching {k} parallel sample(s).", flush=True)

        # ── 1. Parallel LLM calls ─────────────────────────────────────────────
        t_llm = time.perf_counter()
        # Skip the parallel pre-pass when this prose stage will be REGENERATED
        # sequentially below (sequential_informal + k>1): otherwise we generate k
        # samples here, discard them, and regenerate k more one-at-a-time — doubling
        # the cost. On a slow reasoning model the discarded parallel generate_n can
        # itself burn 1-2 hours before timing out (observed). The sequential block
        # below populates `responses`.
        _will_regen_sequentially = (
            names_to_extract is None and not names_to_replace
            and self.sequential_informal and k > 1
        )
        if _will_regen_sequentially:
            responses = []
        elif hasattr(self.backend, "generate_n") and k > 1:
            try:
                responses = self.backend.generate_n(
                    messages,
                    n=k,
                    max_new_tokens=self.max_sampling_tokens,
                    temperature=self.temperature,
                    top_p=self.top_p,
                    repetition_penalty=self.repetition_penalty,
                    do_sample=self.do_sample,
                    verbose=False,
                )
            except Exception as e:
                print(f"[pass@{k}] Native generate_n failed: {e}. Falling back to thread pool.", flush=True)
                responses = _parallel_llm_calls(self.llm_inference, messages, k)
        else:
            if k == 1:
                responses = [self.llm_inference(messages, verbose=True)]
            else:
                print(f"[pass@{k}] Streaming output suppressed — {k} samples running silently.", flush=True)
                responses = _parallel_llm_calls(self.llm_inference, messages, k)
        llm_duration = time.perf_counter() - t_llm

        # ── Prose-only stage: nothing to extract or compile ───────────────────
        # When names_to_extract is None (e.g. a design-rationale gate stage),
        # skip patching and Lean compilation entirely.  All responses are treated
        # as "passing"; if select_best is enabled we ask the model to pick the
        # most promising design from the k proposals.
        if names_to_extract is None and not names_to_replace:
            comp = {"pass": True, "complete": True, "errors": [], "warnings": [],
                    "sorries": [], "system_errors": None}

            if self.sequential_informal and k > 1:
                # Generate samples one at a time. Each call gets the original task
                # prompt augmented with a "this is output i of k, here are the
                # previous outputs, produce a different one" instruction.
                print(f"[prose@{k}] Sequential mode: generating {k} samples one at a time.", flush=True)
                responses = []
                base_content = messages[-1]["content"]
                for seq_i in range(k):
                    if seq_i == 0:
                        current_messages = messages
                    else:
                        prev_outputs_text = ""
                        for j, prev_resp in enumerate(responses):
                            prev_outputs_text += f"\n--- Previous output {j + 1} ---\n{prev_resp}\n"
                        diversity_instruction = (
                            f"\n\nThis is output {seq_i + 1} out of {k}. "
                            f"Here are the previous {seq_i} output(s):{prev_outputs_text}\n"
                            f"Produce a different output."
                        )
                        candidate_content = base_content + diversity_instruction
                        # Fix 2: if adding accumulated diversity text would overflow the
                        # context, fall back to the base prompt for this sample rather than
                        # generating an error string that poisons the candidate pool.
                        total_chars = sum(len(m.get("content", "")) for m in messages[:-1]) + len(candidate_content)
                        if total_chars // 3 > self.max_model_len * 3 / 4:
                            print(
                                f"[prose@{k}] Sample {seq_i + 1}: diversity prompt too long "
                                f"(~{total_chars // 3} tok) — falling back to base prompt.",
                                flush=True,
                            )
                            current_messages = messages
                        else:
                            current_messages = messages[:-1] + [
                                {"role": "user", "content": candidate_content}
                            ]
                    print(f"[prose@{k}] Generating sample {seq_i + 1}/{k}.", flush=True)
                    resp = self.llm_inference(current_messages, verbose=(seq_i == 0))
                    responses.append(resp)

            prose_results = []
            for i, resp in enumerate(responses):
                # Fix 1: llm_inference() returns an error string (rather than raising) when
                # the prompt overflows.  Exclude such responses from the candidate pool so
                # they cannot enter the tournament and be mistakenly selected as the design.
                if isinstance(resp, str) and resp.startswith("Error:"):
                    print(
                        f"[prose@{k}] Sample {i}: skipping error response from llm_inference: {resp[:120]}",
                        flush=True,
                    )
                    continue
                r = {
                    "code": "",
                    "compilation_result": comp,
                    "extracted_code": resp,
                    "formal_statement": lean4_code,
                    "code_to_lean": "",
                    "informal_prefix": informal_prefix,
                    "llm_response_text": resp,
                    "prompt": messages[-1]["content"],
                    "history_messages_from_prev_round_for_new_prompt": messages,
                    "correction_round": correction_round,
                    "imports": imports,
                    "names_to_replace": names_to_replace,
                    "names_to_extract": names_to_extract,
                    "_sample_idx": i,
                }
                _write_sample_log(r, sample_idx=i, total_samples=k, passed=True, stage=stage)
                prose_results.append(r)
            if self.select_best and do_select and len(prose_results) > 1:
                print(f"[prose@{k}] Selecting best of {k} design proposals.", flush=True)
                idx = self._select_best_passing(prose_results, informal_prefix,
                                                stage=stage, correction_round=correction_round,
                                                prose=True)
                result = prose_results[idx]
            elif prose_results:
                result = prose_results[0]
            else:
                # Every one of the k prose samples was an "Error:" string (e.g. each
                # candidate prompt overflowed the model context), so the candidate pool
                # is empty.  Indexing prose_results[0] here used to raise IndexError and
                # kill the whole run.  Instead, return a non-passing result and let the
                # normal retry/backtrack machinery handle it.  Classify it as an
                # extraction-style failure so retry() RESETS the conversation history and
                # sends a short, direct prompt — otherwise retry() would append the error
                # text to the history and overflow again on the next round.
                err_texts = [r for r in responses
                             if isinstance(r, str) and r.startswith("Error:")]
                detail = err_texts[0] if err_texts else "no candidate produced usable output"
                print(
                    f"[prose@{k}] All {k} samples failed ({len(err_texts)} error response(s)) — "
                    f"no design candidate; returning a failed result instead of crashing. "
                    f"First error: {detail[:160]}",
                    flush=True,
                )
                failed_comp = {
                    "pass": False, "complete": False, "errors": [],
                    "warnings": [], "sorries": [],
                    "system_errors": (
                        f"extraction_failed: all {k} prose samples errored "
                        f"({detail[:200]})"
                    ),
                }
                result = {
                    "code": "",
                    "compilation_result": failed_comp,
                    "extracted_code": "",
                    "formal_statement": lean4_code,
                    "code_to_lean": "",
                    "informal_prefix": informal_prefix,
                    "llm_response_text": "",
                    "prompt": messages[-1]["content"],
                    "history_messages_from_prev_round_for_new_prompt": messages,
                    "correction_round": correction_round,
                    "imports": imports,
                    "names_to_replace": names_to_replace,
                    "names_to_extract": names_to_extract,
                    "_sample_idx": 0,
                }
            return result, llm_duration, 0.0

        # ── 2. Extract code from each response (keep original index) ──────────
        # extracted[i] is None if extraction failed, else the cleaned code string.
        extracted_list = []
        for resp in responses:
            raw = self.handler.extract_code(resp)
            if raw is None or raw == "None":
                extracted_list.append(None)
            else:
                extracted_list.append(self.handle(raw, preamble=effective_imports))

        n_extracted = sum(1 for e in extracted_list if e is not None)
        print(f"[pass@{k}] {n_extracted}/{k} samples yielded a lean code block.", flush=True)

        global _ZERO_EXTRACTION_ROUNDS
        if n_extracted == 0:
            _ZERO_EXTRACTION_ROUNDS += 1
            print(f"[pass@{k}] WARNING: no sample produced a code block "
                  f"({_ZERO_EXTRACTION_ROUNDS}/{_MAX_ZERO_EXTRACTION_ROUNDS} "
                  f"consecutive rounds).", flush=True)
            try:
                import wandb as _w
                if _w.run is not None:
                    _w.log({"llm/zero_extraction_rounds": _ZERO_EXTRACTION_ROUNDS})
            except ImportError:
                pass
            if _ZERO_EXTRACTION_ROUNDS >= _MAX_ZERO_EXTRACTION_ROUNDS:
                raise RuntimeError(
                    f"{_ZERO_EXTRACTION_ROUNDS} consecutive rounds with 0/{k} extractions — "
                    f"this is an infrastructure failure, not a proof failure. Aborting "
                    f"instead of burning GPU hours.")
        else:
            _ZERO_EXTRACTION_ROUNDS = 0

        # ── 3. Parallel list_decls for samples with extracted code ────────────
        # Returns (idx, full_code, error_str_or_None)
        def _patch_one(i):
            try:
                # hoist_imports: the pipeline preamble opens with a comment block, and
                # kimina only recognises an import header made of the snippet's FIRST
                # lines — otherwise the imports stay in the body and every check on a
                # reused REPL dies with "invalid 'import' command" (see lean_utils).
                # Hoist before storing, so the code we send is the code get_error_str
                # annotates and kimina's line offsets stay aligned.
                full_code = hoist_imports(remove_and_insert_declarations(
                    f"{effective_imports}\n\n{lean4_code}",
                    names_to_replace, extracted_list[i], names_to_extract,
                    cwd=self.lean_cwd))
                return (i, full_code, None)
            except Exception as e:
                return (i, "", str(e))

        patch_indices = [i for i, e in enumerate(extracted_list) if e is not None]
        if len(patch_indices) > 1:
            with concurrent.futures.ThreadPoolExecutor(max_workers=min(len(patch_indices), 32)) as ex:
                patch_results = list(ex.map(_patch_one, patch_indices))
        else:
            patch_results = [_patch_one(i) for i in patch_indices]

        # Map original index -> (full_code, lean_patch_err)
        patch_map = {i: (fc, err) for i, fc, err in patch_results}

        # ── 4. Parallel Lean compilation for samples with code ────────────────
        lean_indices = [i for i, (fc, _) in patch_map.items() if fc]
        t_lean = time.perf_counter()
        if lean_indices:
            codes = [{"name": f"sample_{i}", "code": patch_map[i][0]} for i in lean_indices]
            raw_lean_results = scheduler(codes, num_workers=len(codes), imports="", timeout=self.lean_timeout)
            lean_results_by_name = {r["name"]: r for r in raw_lean_results}
        else:
            lean_results_by_name = {}
        lean_duration = time.perf_counter() - t_lean

        # ── 5. Annotate, log, and pick best result for ALL k samples ──────────
        def _make_result(resp, extracted, full_code, compilation_result):
            return {
                "code": full_code,
                "compilation_result": compilation_result,
                "extracted_code": extracted or "None",
                "formal_statement": lean4_code,
                "code_to_lean": full_code,
                "informal_prefix": informal_prefix,
                "llm_response_text": resp,
                "prompt": messages[-1]["content"],
                "history_messages_from_prev_round_for_new_prompt": messages,
                "correction_round": correction_round,
                "imports": imports,
                "names_to_replace": names_to_replace,
                "names_to_extract": names_to_extract,
            }

        _fail_compilation = {
            "pass": False, "complete": False,
            "errors": [], "warnings": [], "sorries": [],
        }

        all_results = []
        for i, resp in enumerate(responses):
            extracted = extracted_list[i]

            if extracted is None:
                # Extraction failure
                try:
                    import wandb as _w
                    if _w.run is not None:
                        _w.log({"llm/extraction_failed": 1})
                except ImportError:
                    pass
                comp = dict(_fail_compilation,
                            system_errors="extraction_failed: no lean code block found in LLM response")
                r = _make_result(resp, None, "", comp)
            elif i in patch_map:
                full_code, lean_patch_err = patch_map[i]
                if f"sample_{i}" in lean_results_by_name:
                    r = lean_results_by_name[f"sample_{i}"]
                    if lean_patch_err:
                        cur = r["compilation_result"].get("system_errors") or ""
                        r["compilation_result"]["system_errors"] = cur + lean_patch_err
                    # Annotate with our fields
                    r.update(_make_result(resp, extracted, full_code, r["compilation_result"]))
                else:
                    # list_decls produced empty code — treat as patch failure
                    err = lean_patch_err or "list_decls returned empty code"
                    comp = dict(_fail_compilation, system_errors=err)
                    r = _make_result(resp, extracted, "", comp)
            else:
                # Should not happen, but guard anyway
                comp = dict(_fail_compilation, system_errors="internal: sample missing from patch_map")
                r = _make_result(resp, extracted, "", comp)

            passed = bool(r["compilation_result"].get("complete"))
            r["_sample_idx"] = i
            _write_sample_log(r, sample_idx=i, total_samples=k, passed=passed, stage=stage)
            all_results.append((passed, r))

        passing_results = [r for passed, r in all_results if passed]
        best_result = None
        best_is_pass = False
        if passing_results:
            if self.select_best and do_select and len(passing_results) > 1 and names_to_extract:
                cr = passing_results[0].get("correction_round", 0)
                idx = self._select_best_passing(passing_results, informal_prefix,
                                                stage=stage, correction_round=cr)
                best_result = passing_results[idx]
            else:
                best_result = passing_results[0]
            best_is_pass = True
            print(f"[pass@{k}] Returning passing sample.", flush=True)
        else:
            best_result = min((r for _, r in all_results), key=_score_failure)
            best_is_pass = False
            _tier, _sorry, _errs, _sorries, _warns = _score_failure(best_result)
            _n_stubs = sum(1 for _, r in all_results
                           if _uses_sorry(r.get("compilation_result", {})))
            print(f"[pass@{k}] No sample passed Lean. Selecting least-bad failed sample: "
                  f"system_tier={_tier} uses_sorry={_sorry} errors={_errs} "
                  f"sorries={_sorries} warnings={_warns} "
                  f"({_n_stubs}/{len(all_results)} candidates were sorry-stubs).", flush=True)

        return best_result, llm_duration, lean_duration

    def inference_and_test(self,
                           informal_prefix,
                           lean4_code,
                           names_to_replace,
                           names_to_extract,
                           imports=DEFAULT_IMPORTS,
                           stage=None,
                           do_select=True):

        # Ensure both files passed to list_decls have a valid preamble.
        # FILE1 (code_to_remove_from) must carry the imports because list_decls
        # only extracts named declarations from FILE2 — FILE2's preamble is discarded.
        effective_imports = imports if imports else IMPORTS_FOR_CODE_EXTRACTION

        base_id = 'noid'
        # In the original GoedelProver V2 code, we are just picking out the first theorem
        # and removing the proof. However, in my case, I want to accumulate several theorems
        # in one prompt. I therefore attempt to not change the code here.
        #modified_lean4_code = f'{lean4_code.split(":= by")[0]}:= by sorry'
        modified_lean4_code = lean4_code

        # Prose-only stages (e.g. DesignLock, names_to_extract=None) must NOT go
        # through prover_inference: that wrapper adds "Complete the following Lean 4
        # code" + "formally prove the given theorem" instructions that cause the model
        # to ignore the actual design task and answer an unrelated theorem instead.
        if names_to_extract is None:
            messages_for_this = [{"role": "user", "content": modified_lean4_code}]
        else:
            messages_for_this, _ = self.handler.prover_inference(
                modified_lean4_code,
                split_by_first_theorem=False,
                prose=self.prose,
            )

        print("======= CURRENT PROMPT")
        print(messages_for_this[-1]["content"])

        result, _, _ = self._run_pass_at_k(
            messages=messages_for_this,
            lean4_code=lean4_code,
            names_to_replace=names_to_replace,
            names_to_extract=names_to_extract,
            effective_imports=effective_imports,
            correction_round=0,
            informal_prefix=informal_prefix,
            imports=imports,
            stage=stage,
            do_select=do_select,
        )
        return result

    def retry(self, result, stage=None):
        imports = result["imports"]
        effective_imports = imports if imports else IMPORTS_FOR_CODE_EXTRACTION
        lean4_code = result["formal_statement"]
        # See note in the function above.
        #modified_lean4_code = f'{lean4_code.split(":= by")[0]}:= by sorry'
        modified_lean4_code = lean4_code
        correction_round = 1+result.get("correction_round", 0)
        informal_prefix = result["informal_prefix"]

        system_errors = result['compilation_result'].get("system_errors") or ""
        is_extraction_failure = "extraction_failed" in system_errors

        if is_extraction_failure:
            # The previous response contained no ```lean block — often because the
            # model spent all its token budget on reasoning prose.  Reset the
            # conversation history so the prompt stays short, and replace the
            # cryptic "extraction_failed" message with a direct instruction.
            history_from_last_turn = []
            error_message = (
                "Your previous response did not contain a ```lean code block.\n"
                "Please provide ONLY a ```lean ... ``` code block as your entire "
                "response — no prose, no explanation, no preamble."
            )
            print("[retry] Extraction failure → resetting history and sending direct code-only instruction.",
                  flush=True)
        else:
            history_from_last_turn = result.get(
                "history_messages_from_prev_round_for_new_prompt", [])
            error_message = get_error_str(
                result['code'],
                result['compilation_result'].get("errors", ""),
                error_thres=True,
                system_errors=system_errors,
            )
            # A candidate with no Lean errors that still failed did so by ADMITTING a goal
            # with `sorry`. get_error_str then returns nothing, and the correction prompt
            # reads "Following is the compilation error message:" followed by empty space —
            # the model is told it was wrong and shown no reason. _score_failure now ranks
            # such candidates last, so this should be rare, but it is still reachable when
            # every sample in the round is a stub. Say what is actually wrong instead.
            if not (error_message or "").strip() and _uses_sorry(result['compilation_result']):
                error_message = (
                    "There is no compilation error: the code above type-checks. It is "
                    "incomplete — it uses `sorry`, so the goal is admitted rather than "
                    "proved. Replace EVERY `sorry` with a real proof of that goal. If a "
                    "particular sub-goal genuinely cannot be proved, prove everything else "
                    "and leave `sorry` on only that one."
                )

        # Guard: if accumulated history would overflow context, reset to a fresh prompt.
        # For llm_response_text we strip CoT prose down to just the lean code block,
        # mirroring what generate_correction_prompt does — raw CoT can be 24k tokens of
        # English prose and would otherwise fire this guard on every correction round.
        #
        # The estimate must count EXACTLY what generate_correction_prompt will send, and
        # nothing else. Two bugs made it wildly pessimistic on run pleasant-elevator-712:
        #   * it added `len(lean4_code)` on top of the history — but the history's first
        #     message ALREADY IS the stage prompt wrapping that same ~47k-char text, so the
        #     stage prompt was counted twice. (The builder only falls back to lean4_code when
        #     the history is empty, in which case there is no history to double it with.)
        #   * it divided by 3 where the builder's own estimate_tokens divides by 4, inflating
        #     the result by a further third.
        # Together they turned a ~24k-token prompt into a ~31k-token estimate against a 28.5k
        # cutoff, firing the reset on nine correction rounds that had ample room.
        raw_response = result.get("llm_response_text", "")
        _code_m = re.search(r'```lean4?\n(.*?)\n?```', raw_response, re.DOTALL)
        response_for_estimate = f"```lean4\n{_code_m.group(1)}\n```" if _code_m else raw_response
        total_chars = (
            sum(len(m.get("content", "")) for m in history_from_last_turn)
            + (len(lean4_code) if not history_from_last_turn else 0)
            + len(error_message)
            + len(response_for_estimate)
        )
        # Same 4-chars-per-token convention as LeanPromptHandler.generate_correction_prompt.
        estimated_tokens = total_chars // 4
        if estimated_tokens > self.max_model_len * 3 / 4:
            print(
                f"[retry] Correction prompt too long (~{estimated_tokens} tok, code-stripped estimate) — resetting history.",
                flush=True,
            )
            history_from_last_turn = []
            error_message = error_message[:2000]

        messages_for_this, _ = self.handler.generate_correction_prompt(
            statement=lean4_code,
            history=history_from_last_turn,
            previous_response=result.get("llm_response_text", ""),
            error_report=error_message,
            round_number=correction_round,
            max_prompt_length=(self.max_model_len * 3 / 4),
            prose=self.prose,
        )

        if messages_for_this is None:
            print("[retry] generate_correction_prompt returned None — skipping retry.", flush=True)
            return result, 0.0, 0.0

        return self._run_pass_at_k(
            messages=messages_for_this,
            lean4_code=lean4_code,
            names_to_replace=result["names_to_replace"],
            names_to_extract=result["names_to_extract"],
            effective_imports=effective_imports,
            correction_round=correction_round,
            informal_prefix=result["informal_prefix"],
            imports=imports,
            stage=stage,
        )
