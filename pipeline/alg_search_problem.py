# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0


import re
import wandb
import pprint
import time
import tempfile

from llm_lean import *
from lean_utils import *
from luby import luby_generator

from rich.console import Console
from rich.syntax import Syntax
from rich.markdown import Markdown

console = Console()


# Matches the start of a Lean theorem/lemma declaration at column 0, including any
# leading attributes/modifiers (@[...], private, noncomputable, ...).
_THM_DECL_RE = re.compile(
    r'(?m)^(?:@\[[^\]]*\]\s*)?'
    r'(?:(?:private|protected|noncomputable|scoped|local)\s+)*'
    r'(?:theorem|lemma)\b'
)


def strip_proof_bodies(theorems: str) -> str:
    """Reduce each accumulated theorem/lemma to its STATEMENT + ``:= by sorry``,
    dropping the proof script.

    Used only when building the prompt for the INFORMAL (design/planning) model.
    The accumulated proven-theorem bodies are the single largest and
    fastest-growing part of the prompt (they carry full multi-hundred-line proof
    scripts of every previously solved lemma), and on a late stage they pushed the
    informal prompt past the model's context window, producing an empty candidate
    pool and crashing the run.  The informal model only needs to KNOW which
    properties hold (their statements) plus the definitions — it does not prove
    anything, so the proof scripts are dead weight for it.

    The FORMAL model is deliberately NOT stripped: for it, the prior proofs are
    useful few-shot exemplars when producing new proofs.

    This text is fed to an LLM as context and is never compiled, so a proof that
    fails to elaborate is irrelevant; the ``:= by sorry`` is purely cosmetic.  A
    declaration whose ``:= by`` proof separator cannot be located is kept verbatim
    rather than risk truncating its statement.
    """
    if not theorems or not theorems.strip():
        return theorems
    starts = [m.start() for m in _THM_DECL_RE.finditer(theorems)]
    if not starts:
        return theorems
    # Keep any preamble (comments, blank lines) before the first declaration.
    pieces = [theorems[:starts[0]]] if starts[0] > 0 else []
    bounds = starts + [len(theorems)]
    for i in range(len(starts)):
        decl = theorems[bounds[i]:bounds[i + 1]]
        # The first top-level ``:= by`` separates the statement from the proof;
        # any nested ``:= by`` (inside `have`/`show` steps) comes later, so the
        # first match is the right cut point.
        m = re.search(r':=\s*by\b', decl)
        if m:
            pieces.append(decl[:m.start()].rstrip() + " := by sorry\n")
        else:
            pieces.append(decl if decl.endswith("\n") else decl + "\n")
    return "".join(pieces)


# --- Informal-prompt compaction knobs -------------------------------------------------
# When building the prompt for the INFORMAL (design/planning) model only, these bound the
# two sections that dominate a late-stage prose prompt after `strip_proof_bodies` has
# already handled the accumulated proofs: the model's own design-rationale write-ups, and
# the failed-attempt history. They do NOT affect the formal model's prompt.
_INFORMAL_MAX_FAILED_ATTEMPTS = 2      # keep only the most recent N failed attempts
_INFORMAL_MAX_RATIONALE_CHARS = 3000   # cap each @design_rationale block (head+tail kept)

# --- Formal-prompt failed-history knobs -----------------------------------------------
# The formal model DOES benefit from seeing full prior attempts (unlike the informal
# model, it never gets strip_proof_bodies/compact_rationale treatment) — but on a stage
# revisited many times over a long run, an uncapped `failed_solutions_history` list still
# grows without bound and can overflow the context window on its own, exactly like the
# informal-side crash `notes/compacting.md` was written to fix. Confirmed in job 6280762
# (run golden-yogurt-711): Stage 9c's failed-history block reached 31.7k chars / ~10.6k
# tokens from just 4 accumulated attempts — over a third of the whole prompt — and every
# one of 256 samples failed with a prompt-overflow error before generating a single token
# of proof (see diagnostics/stage9_stall_analysis.tex). Unlike the informal path, entries
# are NOT proof-stripped or rationale-compacted here (full detail is still valuable), just
# bounded in count and per-entry size.
_FORMAL_MAX_FAILED_ATTEMPTS = 3        # keep only the most recent N failed attempts
_FORMAL_MAX_FAILED_ATTEMPT_CHARS = 6000  # cap per ENTRY, definitions+theorems combined (head+tail kept)
# ⇒ the whole formal history block is bounded by 3 × ~6k ≈ 18k chars (~6k tokens),
#   comfortably below the ~31.7k chars (~10.6k tokens) that overflowed job 6280762.

# Marks a design-rationale block that a prose stage emitted into the accumulated
# definitions (see the `@design_rationale_start/end` writer in Problem.attempt()).
_RATIONALE_BLOCK_RE = re.compile(
    r'(?s)(--\s*@design_rationale_start\b.*?--\s*@design_rationale_end[^\n]*)'
)


_RATIONALE_ELISION_MARKER = "-- … [rationale trimmed for the informal prompt] …"


def _truncate_middle(text: str, max_chars: int,
                     marker: str = _RATIONALE_ELISION_MARKER) -> str:
    """Keep the head and tail of ``text`` with an elision marker in the middle.

    Used for design-rationale blocks: the candidate proposals appear at the top and
    the concluding ranked pick at the bottom, so preserving both ends keeps the parts
    that matter while dropping the long middle deliberations.

    ``marker`` is the Lean line comment inserted at the cut.  It MUST describe what
    was actually elided: this helper is also used on the formal path (where the text
    is a failed Lean proof, not rationale), and a marker that misdescribes the
    surrounding text is read by the model as part of the prompt.  The marker is not
    counted against ``max_chars``, so the result is at most
    ``max_chars + len(marker) + 2`` characters.
    """
    if len(text) <= max_chars:
        return text
    head = int(max_chars * 0.6)
    tail = max_chars - head
    return (text[:head].rstrip()
            + f"\n{marker}\n"
            + text[-tail:].lstrip())


def compact_rationale(text: str, keep_last: int = 1,
                      max_chars_each: int = _INFORMAL_MAX_RATIONALE_CHARS) -> str:
    """Shrink accumulated ``@design_rationale`` blocks for the informal prompt.

    Two levers: keep only the ``keep_last`` most recent rationale blocks (older
    stages' design musings are stale once their design is committed), and truncate
    each surviving block to ``max_chars_each`` (head+tail).  Text outside rationale
    blocks (definitions, comments) is left untouched.  Only used on the informal
    path — the formal model still receives the full rationale.
    """
    if not text:
        return text
    blocks = list(_RATIONALE_BLOCK_RE.finditer(text))
    if not blocks:
        return text
    drop_before = len(blocks) - keep_last if keep_last >= 0 else 0
    out = []
    cursor = 0
    for i, m in enumerate(blocks):
        out.append(text[cursor:m.start()])   # non-rationale text before this block
        if i < drop_before:
            out.append("-- [an earlier design-rationale block was dropped for the informal prompt]\n")
        else:
            out.append(_truncate_middle(m.group(1), max_chars_each))
        cursor = m.end()
    out.append(text[cursor:])
    return "".join(out)


def _keep_last(items, max_items: int):
    """Return the most recent ``max_items`` of ``items``.

    ``max_items == 0`` means keep NONE.  This needs its own branch: ``items[-0:]``
    is ``items[0:]``, i.e. the whole list — the exact opposite — so the obvious
    slice silently turns "disable the history" into "keep all of it".
    A negative ``max_items`` means unbounded (keep everything).
    """
    if max_items == 0:
        return []
    if max_items < 0:
        return list(items)
    return items[-max_items:]


def compact_failed_history(history, max_attempts: int = _INFORMAL_MAX_FAILED_ATTEMPTS):
    """Bound the failed-attempt history for the informal prompt.

    Keeps only the most recent ``max_attempts`` entries, strips proof bodies from
    their recorded theorems, and compacts any design-rationale inside their recorded
    definitions.  A single failed potential-design attempt can carry an ~11k-char
    rationale in its 'definitions', so this is the largest contributor at a
    backtracked design stage.  Returns a new list of ``{definitions, theorems}``
    dicts; the original history (used for the formal prompt and for state) is
    unchanged.
    """
    if not history:
        return history
    trimmed = _keep_last(history, max_attempts)
    out = []
    for item in trimmed:
        defs = item.get('definitions') or ""
        thms = item.get('theorems') or ""
        out.append({
            'definitions': compact_rationale(defs),
            'theorems': strip_proof_bodies(thms),
        })
    return out


def bound_failed_history_formal(history,
                                max_attempts: int = _FORMAL_MAX_FAILED_ATTEMPTS,
                                max_chars_each: int = _FORMAL_MAX_FAILED_ATTEMPT_CHARS):
    """Bound the failed-attempt history for the FORMAL prompt.

    Unlike ``compact_failed_history`` (informal path), this does NOT strip proof
    bodies or rationale — the formal model benefits from seeing full prior attempts
    as few-shot exemplars. It only bounds the two things that can otherwise grow
    without limit over a long run: the number of attempts kept (most recent
    ``max_attempts``) and the size of each entry (``_truncate_middle``, keeping head
    and tail — the failed lemma statement and the point of failure — and eliding the
    long tactic-search middle, which is typically where a runaway `<;> (try ...)`
    chain balloons an entry without adding distinguishable information).

    ``max_chars_each`` budgets the ENTRY as a whole (definitions + theorems), not
    each field separately.  That distinction is the point of the bound: with a
    per-field cap the worst case is 2x what a reader expects, and for this pipeline
    that worst case (3 attempts x 2 fields x 6000) exceeded the ~31.7k-char history
    that caused the overflow this function exists to prevent — a "bound" that
    permits the failure it is named for.  The budget is split between the two fields
    in proportion to their sizes, so an empty ``definitions`` (the common case for a
    proof stage) leaves the whole budget to ``theorems``, while a design-adjacent
    entry carrying an ~11k-char rationale in ``definitions`` is still capped.

    The resulting history block is therefore at most
    ``max_attempts * (max_chars_each + marker overhead)`` characters, regardless of
    how many times the stage has been revisited or how verbose any one attempt was.

    Returns a new list of ``{definitions, theorems}`` dicts; the original history
    (used for checkpoint state) is unchanged.
    """
    if not history:
        return history
    marker = "-- … [middle of this failed attempt elided] …"
    out = []
    for item in _keep_last(history, max_attempts):
        defs = item.get('definitions') or ""
        thms = item.get('theorems') or ""
        total = len(defs) + len(thms)
        if total <= max_chars_each:
            out.append({'definitions': defs, 'theorems': thms})
            continue
        # Split the entry budget in proportion to each field's size, so a field
        # that is empty costs nothing and a single oversized field may use it all.
        defs_budget = round(max_chars_each * len(defs) / total)
        out.append({
            'definitions': _truncate_middle(defs, defs_budget, marker),
            'theorems': _truncate_middle(thms, max_chars_each - defs_budget, marker),
        })
    return out


# Here, we want to specify abstractly a problem class.

def get_compilation_stats(data):
    """
    Extracts error and warning counts from the LLM retry result dictionary.
    
    Args:
        data (dict): The dictionary returned by llm.retry or similar functions.
        
    Returns:
        dict: A dictionary containing 'error_count' and 'warning_count'.
    """
    if not isinstance(data, dict):
        return {"error_count": 0, "warning_count": 0, "status": "Invalid Input"}

    # Safely get the nested compilation_result dictionary
    # defaulting to an empty dict if missing or None
    compilation_result = data.get('compilation_result') or {}

    # Safely get the lists, defaulting to empty lists if keys differ or values are None
    errors_list = compilation_result.get('errors') or []
    warnings_list = compilation_result.get('warnings') or []

    stats = {
        "error_count": len(errors_list),
        "warning_count": len(warnings_list),
        "pass": compilation_result.get('pass', False),
        "complete": compilation_result.get('complete', False)
    }
    
    return stats

_PROMPT_LOGS_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prompt_logs")
os.makedirs(_PROMPT_LOGS_DIR, exist_ok=True)


def log_llm_interaction_wandb(restart_id, iteration, inner_iteration, result, success,
                               problem_name=""):
    """Log the full LLM conversation and Lean compilation results to wandb and a local file."""
    system_errors = result['compilation_result'].get("system_errors", "")
    lean_errors = get_error_str(
        result['code'],
        result['compilation_result'].get("errors", ""),
        error_thres=True,
        system_errors=system_errors)

    status = "ok" if success else "fail"
    correction_round = result.get("correction_round", 0)

    # --- Build the full report text ---
    messages = result.get("history_messages_from_prev_round_for_new_prompt", [])
    full_conversation = messages + [{"role": "assistant", "content": result['llm_response_text']}]
    lines = []
    lines.append(f"STATUS: {status.upper()}")
    lines.append(f"problem={problem_name}  restart={restart_id}  iter={iteration}"
                 f"  inner={inner_iteration}  correction={correction_round}")
    lines.append("")
    lines.append("=" * 60 + " CONVERSATION")
    for msg in full_conversation:
        lines.append(f"\n--- {msg.get('role','').upper()} ---")
        lines.append(msg.get("content", ""))
    lines.append("\n" + "=" * 60 + " EXTRACTED CODE")
    lines.append(result.get("extracted_code") or "")
    lines.append("\n" + "=" * 60 + " CODE TO LEAN")
    lines.append(result.get("code_to_lean") or "")
    lines.append("\n" + "=" * 60 + " LEAN ERRORS(1)")
    lines.append(lean_errors)
    lines.append("\n" + "=" * 60 + " SYSTEM ERRORS")
    lines.append(system_errors if system_errors else "None")
    report_text = "\n".join(lines)

    # --- Local file (always written — this is the primary record) ---
    run_name = getattr(wandb.run, "name", "norun") or "norun"
    log_dir = os.path.join(_PROMPT_LOGS_DIR, run_name)
    _sub = os.environ.get("PROMPT_LOG_SUBDIR", "")  # gen<t>/ for t >= 2, set by the driver
    if _sub:
        log_dir = os.path.join(log_dir, _sub)
    os.makedirs(log_dir, exist_ok=True)
    local_filename = f"r{restart_id}_i{iteration}_c{correction_round}_{status}.txt"
    local_path = os.path.join(log_dir, local_filename)
    with open(local_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    print(f"[log] Prompt/response saved to {os.path.relpath(local_path, os.path.dirname(_PROMPT_LOGS_DIR))}", flush=True)

    # --- Wandb logging (best-effort — never crash the pipeline on wandb errors) ---
    try:
        conv_table = wandb.Table(columns=["turn", "role", "content"])
        for i, msg in enumerate(full_conversation):
            conv_table.add_data(i, msg.get("role", ""), msg.get("content", ""))
        wandb.log({
            "llm_conversation": conv_table,
            "correction_round": correction_round,
        })
        with tempfile.TemporaryDirectory() as temp_dir:
            output_file = os.path.join(temp_dir, "llm_output_report.txt")
            with open(output_file, "w", encoding="utf-8") as f:
                f.write(report_text)
            artifact = wandb.Artifact(
                name="llm_output",
                type="report",
                description=f"{status} {restart_id}/{iteration}/{inner_iteration} {problem_name}")
            artifact.add_file(output_file)
            wandb.log_artifact(artifact)
    except Exception as e:
        print(f"[wandb] Logging failed (non-fatal): {e}", flush=True)


# Keep old name as alias so nothing else breaks
def report_error_wandb(restart_id, iteration, inner_iteration, result):
    log_llm_interaction_wandb(restart_id, iteration, inner_iteration, result, success=False)


class AlgSearchProblem:

    def lean_preamble(self) -> str:
        """Return the Lean preamble (imports, opens, variables) for this problem.

        Subclasses that load their pipeline from a Lean file should override
        this to return the file-level preamble so it is used as the compilation
        context.  The default returns ``""`` which makes ``LLMwithLean`` fall
        back to its built-in ``IMPORTS_FOR_CODE_EXTRACTION``.
        """
        return ""

    def __init__(self, llm, restart_id=0):
        # Hard-coded id's to denote the different steps in the problem     
        self.step_id_alg_components = 1
        self.step_id_randomised = 2
        self.step_id_completeness = 3
        self.step_id_adaptiveness = 4
        self.step_id_alg_structure = 5
        self.step_id_potential = 6
        self.step_id_potential_props = 7
        self.step_id_finite_hitting_time = 8
        self.step_id_drift = 9

        self.iteration = 1
        self.inner_iteration = 0
        self.completion_level = 0
        self.complete = False
        self.current_definitions = self.initial_definitions()
        self.current_theorems = self.initial_theorems()
        self.llm = llm
        self.artefact = None
        self.new_definitions = None
        self.new_theorems = None

        self.current_prompt = self.create_prompt(self.iteration,
                                                 self.current_definitions, 
                                                 self.current_theorems)
        # self.names_to_extract = f"{self.expected_definitions(self.iteration)},{self.expected_theorems(self.iteration)}"
        self.result = None
        self.restart_id = restart_id

    def extract_artefact(self):
        if self.artefact:
            return self.artefact
        
        parts = []
        if self.new_definitions:
            parts.append(self.new_definitions)
        if self.new_theorems:
            parts.append(self.new_theorems)
        
        if not parts:
            return None
        return "\n\n".join(parts)

    def names_to_extract(self, t):
        edefs = self.expected_definitions(t)
        ethms = self.expected_theorems(t)
        if not edefs:
          return ethms
        elif not ethms:
          return edefs
        else:
          return f"{edefs},{ethms}"

    # TODO: This global prompt should be inferred from the sub-problems in the chain.
    def global_prompt(self, t, step_id):
        return f"""

/- Our problem is to design a black-box algorithm for the onemax_class of problems which has lower expected
   runtime than algorithm{t-1}. To prove the upper bound, we will use the additive drift theorem. As shown 
   below, we have already proved that algorithm{t-1} has drift at least ε{t-1} n with respect to a 
   potential{t-1} which is at most 1, so by the additive drift theorem, algorithm{t-1} has expected runtime 
   at most 1/(ε{t-1} n) on the onemax_class.  
   
   The design and analysis will be carried out in the following steps:

   STEP 1) DESIGN ALGORITHM: You need to design an algorithm. In order to make progress, the algorithm 
   needs to maintain state which accumulates information about previously good observed search points and 
   also information about what query to make next. This is the core of the algorithm which given randomness,
   the current state, and the response to the previous query, provides a next state. This function needs
   to incorporate information about the current query into the existing state space of the algorithm.
   To make a better algorithm, you need to analyse what makes algorithm{t-1} sub-optimal on the problem, identify
   points of improvement, and design a better algorithm.

   STEP 2) PROVE RANDOMISED: Prove that the algorithm is influenced by the random input.

   STEP 3) PROVE COMPLETENESS: Prove that for any bitstring x, there exists a sequence of random inputs
   and query responses such that the algorithm will query x in some iteration t.

   STEP 4) PROVE ADAPTIVENESS: Prove that the value of the query responses (fitness values) has an impact on the
   step function of the algorithm. This property is necessary for the algorithm to adapt to the fitness function.

   STEP 5) DESIGN ALGORITHM: Combine algorithm state space, init function, query function into a global structure
   In addition, you need to prove measurability properties of your functions.

   STEP 6) DEFINE A POTENTIAL FUNCTION: To apply the additive drift theorem, we need to construct a potential function
   that maps the state of the algorithm to a real number. The potential of the algorithm should reflect how close
   it is to the optimum. In particular, the potential is 0 if and only if the algorithm samples the optimum in the
   current state.

   STEP 7) PROVE PROPERTIES OF THE POTENTIAL: We will embed the potential function into a structure that shows
   that the potential is always within the interval 0 to 1, and that the potential function is measurable.

   STEP 8) PROVE FINITE HITTING TIME: We will prove that algorithm{t} has finite expected hitting time on the problem.
   We will do this by showing that in any iteration t of algorithm{t}, there is a non-zero probability that the
   algorithm will query the optimum in iteration t+1. It is important that the algorithm designed in STEP 1 satisfies
   this property, otherwise it will be impossible to prove STEP 8.

   STEP 9) DRIFT ANALYSIS: The final stage is to prove a lower bound on the drift of algorithm{t} with respect to
   the potential function. In particular, we want to prove that the expected drift is at least ε{t} n > ε{t-1} n > 0.
   It is important that the algorithm designed in STEP 1 has the required drift, otherwise you will not be able to
   complete STEP 9.
   
   You have currently reached STEP {step_id}.

   IMPORTANT: Use only -- line comments in your Lean 4 code. Do not use /- -/ block comments.

   IMPORTANT: Do not hedge or second-guess. Do not write "but perhaps" or "alternatively, perhaps". Make one decision and output Lean code immediately.

-/
"""

    # Name of problem
    def problem_name(self):
        return ""
    
    # These are the initial definitions we provide with the problem
    def initial_definitions(self):
        return ""

    # These are the initial theorems we provide with the problem.
    def initial_theorems(self):
        return ""

    # This creates the prompt for iteration t of the problem, given the
    # list of current_defintions and current_theorems obtained so far.
    def create_prompt(self,t, current_definitions, current_theorems):
        return ""

    # This is the name of the theorems we will replace from the prompt in iteration t.
    def names_to_replace(self,t):
        return ""

    # This is the list of definitions we expect to be constructed in iteration t.
    def expected_definitions(self,t):
        return ""

    # This is the list of the names of theorem we expect to be proven in iteration t.
    def expected_theorems(self,t):
        return ""

    # Whether to run selection among passing candidates at iteration t (default: always select).
    def do_select(self, t):
        return True

    def pp_llm_output(self):
        console.print(self.result['llm_response_text'],markup=False)

    def pp_code_to_lean(self):
        console.print(self.result['code_to_lean'],markup=False)

    def attempt(self):
        if self.complete:
            return True

        self.inner_it_start_time = time.perf_counter()
        if not self.result:
            t0 = time.perf_counter()
            self.result = self.llm.inference_and_test("",
                                                      self.current_prompt,
                                                      self.names_to_replace(self.iteration),
                                                      self.names_to_extract(self.iteration),
                                                      imports=self.lean_preamble(),
                                                      stage=self.inner_iteration,
                                                      do_select=self.do_select(self.iteration))
            self.llm_duration = time.perf_counter() - t0
            self.lean_duration = 0.0
        else:
            self.result, self.llm_duration, self.lean_duration = self.llm.retry(self.result, stage=self.inner_iteration)
        self.extracted_code = self.result["extracted_code"]
        self.inner_it_duration = time.perf_counter()-self.inner_it_start_time
        self.system_error_len = 0
        # Strictly speaking, we should not call extract declarations here. All this should be implemented in the LLMLean class.
        if not self.result['compilation_result']['complete']:
            log_llm_interaction_wandb(self.restart_id, self.iteration, self.inner_iteration, self.result, success=False,
                                      problem_name=self.problem_name())
            print("\n---------- LEAN ERRORS(2)")
            pprint.pprint(self.result['compilation_result'].get('errors',""))
            print("\n---------- SYSTEM ERRORS")
            pprint.pprint(self.result['compilation_result'].get('system_errors',""))

            if self.result['compilation_result'].get('system_errors',""):
                self.system_error_len = len(self.result['compilation_result'].get('system_errors',""))

        else:
            if self.names_to_extract(self.iteration) is None:
                # Prose-only stage (e.g. DesignLock): no Lean declarations to
                # extract.  Store the full LLM response as line comments so
                # subsequent stages receive the design rationale as context.
                # Line comments are used (not block comments) so that any /-
                # or -/ sequences inside the text cannot cause parse errors.
                rationale = self.result['llm_response_text']
                commented = "\n".join(f"-- {line}" for line in rationale.splitlines())
                self.new_definitions = f"-- @design_rationale_start\n{commented}\n-- @design_rationale_end"
                self.new_theorems = ""
            else:
                # Use the preamble-prefixed extraction built during verification
                # (handle(raw, preamble=effective_imports)), NOT a re-extraction of
                # the raw response: extract_code prepends a hardcoded `import Mathlib`
                # header that lacks Leanec4.MeasurableTuple, so list_decls hits a
                # parse-time "unknown tactic" at measurable_tuple/measurable_proj and
                # silently TRUNCATES the declaration at that point — the truncated
                # proof is then carried into every later stage's prompt as "proven".
                self.lean_code = self.result["extracted_code"]
                self.new_definitions = extract_declarations(self.lean_code,
                                                            self.expected_definitions(self.iteration),
                                                            cwd=self.llm.lean_cwd
                                                            )
                self.new_theorems = extract_declarations(self.lean_code,
                                                         self.expected_theorems(self.iteration),
                                                         cwd=self.llm.lean_cwd
                                                         )
            log_llm_interaction_wandb(self.restart_id, self.iteration, self.inner_iteration, self.result, success=True,
                                      problem_name=self.problem_name())
            self.complete = True
            # For a staged pipeline (ProblemChain), completion_level is a POSITION — it is
            # set to self.current_problem before each attempt (see ProblemChain.attempt) so it
            # DECREASES when the Luby schedule backtracks to an earlier stage. Do NOT bump it
            # here in that case: the +1 would fire on the immediate re-solve of the (easy,
            # already-passed) earlier stage and push the logged value back up before it is
            # logged below, masking the backtrack entirely (wandb then shows a monotonic
            # completion_level even though the pipeline regressed). The +1 "this problem
            # completed" counter is only meaningful for a standalone single problem.
            if not hasattr(self, "current_problem"):
                self.completion_level += 1

        log_data = {'iteration': self.iteration,
                   'restart_id': self.restart_id,
                   'completion_level': self.completion_level,
                   'inner_iteration': self.inner_iteration,
                   'llm_duration': self.llm_duration,
                   'llm_response_len': len(self.result['llm_response_text']),
                   'lean_system_error_len': self.system_error_len,
                   'history_len': len(self.result["history_messages_from_prev_round_for_new_prompt"]),
                   'lean_duration': self.lean_duration,
                   'generated_token_count': len(self.result['llm_response_text']) // 4,
                   'problem_name': self.problem_name(),
                   'inner_duration' : self.inner_it_duration} | get_compilation_stats(self.result)

        # Fold in list_decls subprocess-duration aggregates accumulated during this
        # attempt (count / total_s / mean_s / max_s / per-mode / failures). Empty dict
        # when no list_decls ran this attempt, so nothing is logged then. See
        # lean_utils.pop_list_decls_stats.
        log_data |= pop_list_decls_stats()

        # Fold in prompt-size / generation-headroom aggregates for this attempt's LLM calls:
        #   token_headroom            room left in the context window for the model to write
        #   token_headroom_to_cutoff  margin before llm_inference REJECTS the prompt outright
        #                             (negative ⇒ samples never reached the backend)
        #   prompt_tokens_est, gen_budget, llm_call_count, prompt_overflow_count
        # Worst case over the attempt's k samples. See llm_lean.pop_token_headroom_stats.
        log_data |= pop_token_headroom_stats()

        artefact = self.extract_artefact()
        if artefact:
            my_table = wandb.Table(columns=["iteration","artefact"])
            my_table.add_data(self.iteration, artefact)
            log_data["artefact"] = my_table

        try:
            wandb.log(log_data)
        except Exception as e:
            print(f"[wandb] Logging failed (non-fatal): {e}", flush=True)
        self.inner_iteration += 1
        return self.complete


"""
CombineProblems is a wrapper class that sequentially attempts to solve two problems (prob1 and prob2).
It first attempts to solve prob1. Once prob1 is successfully solved, it transitions to prob2.
Crucially, the definitions and theorems generated during the solution of prob1 are carried over
and become part of the initial context for prob2.
"""
class CombineProblems(AlgSearchProblem):
    def __init__(self, llm, prob1, prob2, restart_id=0):
        self.prob1 = prob1
        self.prob2 = prob2
        self.prob1_complete = False
        super().__init__(llm,restart_id=restart_id)
        
    # Name of problem
    def problem_name(self):
        return f"{self.prob1.problem_name()} {self.prob2.problem_name()}"
    
    # These are the initial definitions we provide with the problem
    def initial_definitions(self):
        idefs = self.prob1.initial_definitions()
        if self.prob1_complete:
          idefs += f"\n{self.prob1_new_definitions}\n{self.prob2.initial_definitions()}"
        return idefs

    # These are the initial theorems we provide with the problem.
    def initial_theorems(self):
        ithms = self.prob1.initial_theorems()
        if self.prob1_complete:
          ithms += f"\n{self.prob1_new_theorems}\n{self.prob2.initial_theorems()}"
        return ithms

    # This creates the prompt for iteration t of the problem, given the
    # list of current_defintions and current_theorems obtained so far.
    def create_prompt(self,t, current_definitions, current_theorems):
        if not self.prob1_complete:
            return self.prob1.create_prompt(t,current_definitions, current_theorems)
        else:
            return self.prob2.create_prompt(t,current_definitions, current_theorems)  

    # This is the name of the theorems we will replace from the prompt in iteration t.
    def names_to_replace(self,t):
        if not self.prob1_complete:
            return self.prob1.names_to_replace(t)
        else:
            return self.prob2.names_to_replace(t)  

    # This is the list of definitions we expect to be constructed in iteration t.
    def expected_definitions(self,t):
        if not self.prob1_complete:
            return self.prob1.expected_definitions(t)
        else:
            return self.prob2.expected_definitions(t)  

    # This is the list of the names of theorem we expect to be proven in iteration t.
    def expected_theorems(self,t):
        if not self.prob1_complete:
            return self.prob1.expected_theorems(t)
        else:
            return self.prob2.expected_theorems(t)  

    def attempt(self):
        if not self.prob1_complete:
          ret = super().attempt()

          if ret:
            # Mark problem1 complete and store new definitions and theorems.
            self.prob1_complete = True
            self.prob1_new_definitions = self.new_definitions
            self.prob1_new_theorems = self.new_theorems

            # Reset internal state so that we start from a fresh prompt for problem 2.
            self.result = None 
            self.current_theorems = self.initial_theorems()
            self.current_definitions = self.initial_definitions()
            self.new_definitions = ""
            self.new_theorems = ""
            self.current_prompt = self.create_prompt(self.iteration,
                                                  self.current_definitions, 
                                                  self.current_theorems)
            # This is now computed with a function
            # self.names_to_extract = f"{self.expected_definitions(self.iteration)},{self.expected_theorems(self.iteration)}"
            self.complete = False
          return False
          
        else:
          
          ret = super().attempt()
          if ret:
              self.complete = True
          return ret

"""
ProblemChain manages a sequence of problems that need to be solved in order.
It attempts to solve the current problem in the sequence. If successful, it advances
to the next problem, carrying over any new definitions and theorems generated.
It implements a backtracking mechanism: if the current problem cannot be solved within
a certain number of attempts (determined by a Luby sequence), it backtracks to the
previous problem to try finding a different solution that might enable solving the
subsequent problems.
"""
class ProblemChain(AlgSearchProblem):
    def __init__(self, llm, problems, restart_id=0, luby_unit=3, llm_informal=None):
        self.num_problems = len(problems)
        assert self.num_problems > 0, "No problems provided."
        self.current_problem = 0
        self.problems = problems
        self.new_sub_definitions = ["" for _ in problems]
        self.new_sub_theorems = ["" for _ in problems]
        self.failed_solutions_history = [[] for _ in problems]
        # Consecutive backtracks from each stage without solving it. Drives escalating
        # backtrack DEPTH so a reliably-passing intermediate stage cannot absorb every
        # backtrack and trap the search short of the upstream design stage (see attempt()).
        self.backtrack_counts = [0 for _ in problems]
        self.luby_unit = luby_unit
        self.llm_informal = llm_informal

        self.state_stack = []
        self.luby_gens = [luby_generator(unit=luby_unit) for _ in problems]
        self.current_limits = [next(g) for g in self.luby_gens]
        self.attempts_at_current_level = 0
        
        super().__init__(llm,restart_id=restart_id)
        
    def lean_preamble(self) -> str:
        return self.problems[self.current_problem].lean_preamble()

    # Name of problem
    def problem_name(self):
        name = ""
        for i in range(self.num_problems):
            name += f"{self.problems[i].problem_name()} "
        return name
    
    # These are the initial definitions we provide with the problem. Note that
    # a definition at level t may depend on a theorem at level t-1. Hence, we
    # are not updating initial theorems.
    def initial_definitions(self):
        # Collect the expected names (defs + thms) for each completed stage.
        # These approximate which declarations live in new_sub_definitions[i].
        # Exclude names that are *-marked in names_to_replace — those are borrowed
        # from earlier stages and not guaranteed to be in this stage's output.
        def _expected_names(i):
            edefs = self.problems[i].expected_definitions(self.iteration) or ""
            ethms = self.problems[i].expected_theorems(self.iteration) or ""
            all_names = set(n.strip().rstrip("*") for part in [edefs, ethms]
                            for n in part.split(",") if n.strip())
            replace_str = self.problems[i].names_to_replace(self.iteration) or ""
            optional = set(n.strip().rstrip("*")
                           for n in replace_str.split(",")
                           if n.strip().endswith("*"))
            return all_names - optional

        def _actually_declared_in(code, name):
            # Check whether `name` is declared (def/abbrev/lemma/theorem/…) in `code`.
            # This is used to detect when a later stage actually redefined an optional name.
            pattern = (r'(?:noncomputable\s+)?'
                       r'(?:def|abbrev|lemma|theorem|instance|structure|class)\s+'
                       + re.escape(name) + r'\b')
            return bool(re.search(pattern, code))

        stage_names = [_expected_names(i) for i in range(self.current_problem)]

        idefs = ""
        for i in range(self.current_problem):
            idefs += f"{self.problems[i].initial_definitions()}\n"
            idefs += f"{self.problems[i].initial_theorems()}\n"

            # Skip new_sub_definitions[i] if every name it defines is also declared
            # in a later stage's actual extracted output — that later stage holds the
            # authoritative (possibly revised) version.  We check the actual code
            # rather than the expected-name lists so that starred (optional) redefinitions
            # are also detected; using only expected non-optional names missed the case
            # where a later stage redefined an optional name, causing "already declared".
            names_i = stage_names[i]
            later_names = set()
            for j in range(i + 1, self.current_problem):
                later_code = (self.new_sub_definitions[j] or "") + "\n" + (self.new_sub_theorems[j] or "")
                for n in names_i:
                    if _actually_declared_in(later_code, n):
                        later_names.add(n)
            if not (names_i and names_i.issubset(later_names)):
                idefs += f"{self.new_sub_definitions[i]}\n"
                idefs += f"{self.new_sub_theorems[i]}\n"

        idefs += f"\n{self.problems[self.current_problem].initial_definitions()}\n"

        return idefs

    # These are the initial theorems we provide with the problem.
    def initial_theorems(self):
        ithms = ""
        #for i in range(self.current_problem):
        #    ithms += f"{self.problems[i].initial_theorems()}\n{self.new_sub_theorems[i]}\n"
        ithms += f"\n{self.problems[self.current_problem].initial_theorems()}\n"    
        
        return ithms
        
    # This creates the prompt for iteration t of the problem, given the
    # list of current_defintions and current_theorems obtained so far.
    def create_prompt(self,t, current_definitions, current_theorems):
        # Informal (design/planning) stages run on the smaller-context informal
        # model and do not prove anything, so compact the three sections that
        # dominate — and grow unboundedly in — a late-stage prose prompt.  Formal
        # stages get lighter treatment: current_definitions/current_theorems are
        # left untouched (full proofs are useful few-shot context), but the
        # failed-attempt history below is still bounded — see
        # bound_failed_history_formal.  See notes/compacting.md.
        informal = self.llm_informal is not None and self.names_to_extract(t) is None
        if informal:
            # 1. Accumulated proofs → bare statements.
            current_theorems = strip_proof_bodies(current_theorems)
            # 2. Accumulated design-rationale in the definitions → most-recent,
            #    length-capped (a prose stage feeds its own write-ups back here).
            current_definitions = compact_rationale(current_definitions)
        prompt = self.problems[self.current_problem].create_prompt(t,current_definitions,current_theorems)
        history = self.failed_solutions_history[self.current_problem]
        if informal:
            # 3. Failed-attempt history → last N attempts, proofs stripped and any
            #    embedded rationale compacted.  A single failed potential-design
            #    attempt can carry an ~11k-char rationale in its 'definitions'.
            history = compact_failed_history(history)
        else:
            # Formal path: keep full proof detail (still useful as few-shot
            # exemplars) but bound count + per-entry size so a stage revisited
            # many times over a long run cannot grow this section without limit
            # and overflow the context window on its own — see
            # bound_failed_history_formal and diagnostics/stage9_stall_analysis.tex.
            history = bound_failed_history_formal(history)
        if history:
            constraints = []
            constraints.append("\n/- IMPORTANT: The following solutions were previously attempted but led to failure (e.g., they were syntactically incorrect, incomplete, or caused compilation/dead-end errors). Do NOT repeat them. You MUST construct a different, valid solution. -/")
            for idx, item in enumerate(history):
                constraints.append(f"\n/- Failed Attempt {idx + 1} -/")
                if item.get('definitions'):
                    constraints.append(f"/- Definitions attempted:\n{item['definitions']}\n-/")
                if item.get('theorems'):
                    constraints.append(f"/- Theorems attempted:\n{item['theorems']}\n-/")
            prompt += "\n" + "\n".join(constraints)
        return prompt

    # This is the name of the theorems we will replace from the prompt in iteration t.
    def names_to_replace(self,t):
        return self.problems[self.current_problem].names_to_replace(t)
        
    # This is the list of definitions we expect to be constructed in iteration t.
    def expected_definitions(self,t):
        return self.problems[self.current_problem].expected_definitions(t)  

    # This is the list of the names of theorem we expect to be proven in iteration t.
    def expected_theorems(self,t):
        return self.problems[self.current_problem].expected_theorems(t)

    # Whether to run informal selection among passing candidates for the CURRENT stage.
    # Must delegate to the current sub-problem like the other per-stage getters above;
    # without this override, ProblemChain inherits AlgSearchProblem.do_select which always
    # returns True, so every stage runs the informal tournament and the per-stage `select:`
    # flag (e.g. `select: false` on proof stages like Adaptiveness) is silently ignored.
    def do_select(self, t):
        return self.problems[self.current_problem].do_select(t)

    def attempt(self):
        
        if self.attempts_at_current_level >= self.current_limits[self.current_problem]:
            if self.state_stack:
                stuck_problem = self.current_problem
                # Escalate backtrack DEPTH with repeated failure at the same stage. A
                # single-level backtrack pops to the immediate predecessor; if that stage
                # reliably re-passes (e.g. an easy measurability proof), it absorbs the
                # backtrack and sends us straight back to the same unsolvable stage — an
                # infinite oscillation that never reaches the upstream DESIGN stage whose
                # choice made this stage unsolvable. So pop `backtrack_counts[stuck]` levels:
                # 1st failure → immediate parent (unchanged behaviour), 2nd → two levels up,
                # etc., until the search reaches a stage that can actually change the design
                # (or empties the stack → stage-0 reset via the else branch next round).
                self.backtrack_counts[stuck_problem] += 1
                depth = min(self.backtrack_counts[stuck_problem], len(self.state_stack))

                # Grow this stage's Luby limit for next time.
                self.current_limits[stuck_problem] = next(self.luby_gens[stuck_problem])

                # Pop `depth` levels, recording each popped stage's solution as a dead-end
                # (so the do-not-repeat constraint steers the regeneration away from the
                # design that led here). The deepest popped state is where we resume.
                state = None
                for _ in range(depth):
                    state = self.state_stack.pop()
                    failed_idx = state['current_problem']
                    failed_def = self.new_sub_definitions[failed_idx]
                    failed_thm = self.new_sub_theorems[failed_idx]
                    if failed_def or failed_thm:
                        self.failed_solutions_history[failed_idx].append({
                            'definitions': failed_def,
                            'theorems': failed_thm
                        })

                print(f"Backtracking from problem {stuck_problem} to {state['current_problem']} "
                      f"(depth {depth}, attempt {self.backtrack_counts[stuck_problem]} at this stage)")

                self.current_problem = state['current_problem']
                self.new_sub_definitions = state['new_sub_definitions']
                self.new_sub_theorems = state['new_sub_theorems']

                self.result = None
                self.complete = False
                self.attempts_at_current_level = 0
                
                self.current_definitions = self.initial_definitions()
                self.current_theorems = self.initial_theorems()
                self.new_definitions = ""
                self.new_theorems = ""
                self.current_prompt = self.create_prompt(self.iteration,
                                                  self.current_definitions, 
                                                  self.current_theorems)
                # Now computed with a function
                #self.names_to_extract = f"{self.expected_definitions(self.iteration)},{self.expected_theorems(self.iteration)}"
                return False
            else:
                # Stage 0 infinite loop resolution:
                print(f"Reached retry limit at stage 0. Resetting state and increasing LLM temperature to force diversity.")
                current_temp = getattr(self.llm, 'temperature', 0.7)
                new_temp = min(1.5, current_temp + 0.1)
                self.llm.temperature = new_temp
                print(f"New LLM temperature: {new_temp}")
                
                self.current_problem = 0
                self.new_sub_definitions = ["" for _ in self.problems]
                self.new_sub_theorems = ["" for _ in self.problems]
                self.failed_solutions_history = [[] for _ in self.problems]
                self.backtrack_counts = [0 for _ in self.problems]
                self.state_stack = []
                self.luby_gens = [luby_generator(unit=self.luby_unit) for _ in self.problems]
                self.current_limits = [next(g) for g in self.luby_gens]
                self.attempts_at_current_level = 0
                
                self.result = None
                self.complete = False
                self.current_definitions = self.initial_definitions()
                self.current_theorems = self.initial_theorems()
                self.new_definitions = ""
                self.new_theorems = ""
                self.current_prompt = self.create_prompt(self.iteration,
                                                  self.current_definitions, 
                                                  self.current_theorems)
                return False

        self.attempts_at_current_level += 1
        self.completion_level = self.current_problem
        _saved_llm = self.llm
        if self.llm_informal is not None and self.names_to_extract(self.iteration) is None:
            self.llm = self.llm_informal
        ret = super().attempt()
        self.llm = _saved_llm

        # Check if we solved the current problem correctly, and there are more problems left.
        if ret:
            
            # Save the new definitions and theorems
            self.new_sub_definitions[self.current_problem] = self.new_definitions
            self.new_sub_theorems[self.current_problem] = self.new_theorems
            
            # This stage is solved — clear its consecutive-backtrack counter so a future
            # visit (e.g. after a deeper backtrack) starts its depth escalation fresh.
            self.backtrack_counts[self.current_problem] = 0

            # If there are still more problems to solve, reset internal state so that we start from a fresh prompt.
            if self.current_problem < self.num_problems-1:

                self.state_stack.append({
                    'current_problem': self.current_problem,
                    'new_sub_definitions': list(self.new_sub_definitions),
                    'new_sub_theorems': list(self.new_sub_theorems)
                })

                self.current_problem += 1

                # When an informal stage (e.g. DesignLock, RuntimeDesign) just
                # completed and the next stage is formal, extract the committed
                # design fields and inject them into the formal stage's prompt so
                # the model cannot silently simplify or discard them.
                prev_idx = self.current_problem - 1
                prev_p   = self.problems[prev_idx]
                curr_p   = self.problems[self.current_problem]
                if (prev_p.names_to_extract(self.iteration) is None
                        and curr_p.names_to_extract(self.iteration) is not None
                        and hasattr(curr_p, "design_lock_reminder")):
                    from lean_pipeline import build_design_lock_reminder
                    prev_rationale = self.new_sub_definitions[prev_idx]
                    if prev_rationale:
                        reminder = build_design_lock_reminder(
                            prev_rationale,
                            getattr(getattr(prev_p, "_stage", None), "name", None))
                        if reminder:
                            curr_p.design_lock_reminder = reminder
                            print(
                                f"[design-lock] Carried design from Stage {prev_idx}"
                                f" → injecting into Stage {self.current_problem} prompt.",
                                flush=True,
                            )
                        else:
                            print(
                                f"[design-lock] WARNING: Stage {prev_idx} produced no usable"
                                f" design rationale — Stage {self.current_problem} will have NO"
                                f" design attached.",
                                flush=True,
                            )

                self.result = None
                self.current_theorems = self.initial_theorems()
                self.current_definitions = self.initial_definitions()
                self.new_definitions = ""
                self.new_theorems = ""
                self.current_prompt = self.create_prompt(self.iteration,
                                                  self.current_definitions, 
                                                  self.current_theorems)
                # Now computed with a function.
                # self.names_to_extract = f"{self.expected_definitions(self.iteration)},{self.expected_theorems(self.iteration)}"
                self.complete = False
                self.attempts_at_current_level = 0
                return False
            
            else:
                self.complete = True
                return True
            
        return False

    def extract_artefact(self):
        artefacts = []
        for i in range(self.current_problem + 1):
            p = self.problems[i]
            if i == self.current_problem:
                p.new_definitions = getattr(self, 'new_definitions', "")
                p.new_theorems = getattr(self, 'new_theorems', "")
                p.extracted_code = getattr(self, 'extracted_code', "")
            else:
                p.new_definitions = self.new_sub_definitions[i]
                p.new_theorems = self.new_sub_theorems[i]
                p.extracted_code = ""
            a = p.extract_artefact()
            if a:
                artefacts.append(str(a))
        return "\n".join(artefacts)
    
    def consolidated_code(self, include_preamble: bool = True) -> str:
        """The preamble (optional) plus every stage's initial and synthesized declarations."""
        code_lines = []
        if include_preamble:
            code_lines.append(self.problems[-1].lean_preamble())
        for i in range(self.num_problems):
            code_lines.append(f"\n-- ==================== Stage {i} ====================")
            for block in (self.problems[i].initial_definitions(), self.problems[i].initial_theorems(),
                          self.new_sub_definitions[i], self.new_sub_theorems[i]):
                if block.strip():
                    code_lines.append(block.strip())
        return "\n".join(code_lines)

    def accepted_declarations(self) -> str:
        """Only what was synthesized (accepted responses), stage by stage."""
        out = []
        for i in range(self.num_problems):
            blocks = [b.strip() for b in (self.new_sub_definitions[i], self.new_sub_theorems[i]) if b.strip()]
            if blocks:
                out.append(f"-- ==================== Stage {i} ====================")
                out.extend(blocks)
        return "\n\n".join(out)

    def pp_code_to_lean(self):
        # Override to consolidate all successful stages' code, output to console,
        # and write to final_pipeline_output.lean in the workspace root.
        code_lines = []
        code_lines.append(self.problems[-1].lean_preamble())
        
        for i in range(self.num_problems):
            code_lines.append(f"\n-- ==================== Stage {i} ====================")
            # Add initial definitions / theorems of stage i
            init_defs = self.problems[i].initial_definitions()
            init_thms = self.problems[i].initial_theorems()
            if init_defs.strip():
                code_lines.append(init_defs.strip())
            if init_thms.strip():
                code_lines.append(init_thms.strip())
            
            # Add successfully synthesized definitions / theorems of stage i
            gen_defs = self.new_sub_definitions[i]
            gen_thms = self.new_sub_theorems[i]
            if gen_defs.strip():
                code_lines.append(gen_defs.strip())
            if gen_thms.strip():
                code_lines.append(gen_thms.strip())
                
        consolidated = "\n".join(code_lines)
        
        console.print("\n[bold green]=== CONSOLIDATED LEAN CODE ===[/bold green]")
        console.print(consolidated, markup=False)
        
        out_path = "final_pipeline_output.lean"
        try:
            with open(out_path, "w", encoding="utf-8") as f:
                f.write(consolidated)
            console.print(f"\n[bold green]Saved consolidated output to {out_path}[/bold green]")
        except Exception as e:
            console.print(f"\n[bold red]Failed to save consolidated output to {out_path}: {e}[/bold red]")
    

class ConstructAlgorithmComponents(AlgSearchProblem):

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)
        
    def problem_name(self):
        return "ConstructAlgorithm"

    def initial_definitions(self):
        return r"""

import Leanec4.OnePlusOne
import Leanec4.Common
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

/-
We will consider optimisation problems over the set of bitstrings of length n. The
following definitions and lemmas are available in another Lean file which is imported:

def Bitstring := Vector Bool
def emptyBitstring : Bitstring 0 := Vector.nil
def consBitstring (x : Bool) (xs : Bitstring n) : (Bitstring (Nat.succ n)) := Vector.cons x xs
lemma bitstring_zero_eq_emptyBitstring (x: Bitstring 0) : x = emptyBitstring := by ...
def bitstring_ofFn (f : Fin n → Bool) : Bitstring n := Vector.ofFn f
lemma bitstring_ofFn_congr {n : ℕ} {f g : Fin n → Bool} (h_eq : ∀ i, f i = g i) : bitstring_ofFn f = bitstring_ofFn g := by ...
def tailBitstring (xs :Bitstring n) := Vector.tail xs
def headBitstring (xs : Bitstring (succ n)) := Vector.head xs
def getBit (x : Bitstring n) (i : Fin n) : Bool := Vector.get x i
lemma getBit_ofFn (f : Fin n → Bool) (i : Fin n) : getBit (bitstring_ofFn f) i = f i := by ...
def all_ones_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => true)
def all_zeros_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => false)
lemma all_ones_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_ones_bitstring n) i = true := by ...
lemma all_zeros_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_zeros_bitstring n) i = false := by ...
instance : Fintype (Bitstring n)
lemma allBitstrings_mem (x : Bitstring n) : x ∈ allBitstrings n := by ...
instance bitstringsInstMeasurable (n : ℕ) : MeasurableSpace (Bitstring n) := by ...
instance bitstringsInstDiscreteMeasurable (n : ℕ) : DiscreteMeasurableSpace (Bitstring n) := by ...
lemma all_subsets_of_bitstring_are_measurable {n : ℕ} (s : Set (Bitstring n)) : MeasurableSet s := by ...
lemma get_bit_tail (x : Bitstring (n+1)) (i : Fin n) : getBit (tailBitstring x) i = getBit x (Fin.succ i) := by ...
lemma bitstring_ext_iff (x y : Bitstring n) : (∀ i, getBit x i = getBit y i) ↔ x = y := by ...
lemma bitstring_uneq (x y : Bitstring n) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y := by ...
instance {n : ℕ} : MetricSpace (Bitstring n) 
instance {n : ℕ} : DiscreteMeasurableSpace (Bitstring n) := by ...
instance {n : ℕ} : DiscreteTopology (Bitstring n) := by ...
instance {n : ℕ} : BorelSpace (Bitstring n) 
lemma trivial_mem {P : Fin n → Prop} {i : Fin n} (h : i ∈ Finset.univ.filter (fun j => P j) ) : P i := by ...
def xorBitstring {n : ℕ} (x y : Bitstring n) : Bitstring n  := bitstring_ofFn (fun k : Fin n => xor (getBit x k) (getBit y k))
def bitstringCompl (x : Bitstring n) : Bitstring n := bitstring_ofFn (fun i : Fin n => not (getBit x i))
lemma my_xor_self (b: Bool) : Bool.xor b b = false := by ...
lemma my_xor_symm (x y : Bool) : Bool.xor x y = Bool.xor y x := by ...
lemma my_xor_assoc (x y z : Bool) : Bool.xor (Bool.xor x y) z = Bool.xor x (Bool.xor y z) := by ...
lemma xor_complement (x : Bitstring n) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n := by ...
lemma xor_bitstring_self (x : Bitstring n) : xorBitstring x x = all_zeros_bitstring n := by ...
lemma xor_bitstring_reduce (x y z : Bitstring n) (h: xorBitstring x z = xorBitstring y z) : x = y := by ...
lemma xor_bitstring_symm (x y : Bitstring n) : xorBitstring x y = xorBitstring y x := by ...
lemma xor_bitstring_assoc (x y z : Bitstring n) : xorBitstring (xorBitstring x y) z = xorBitstring x (xorBitstring y z) := by ...
lemma xor_all_zeros (x : Bitstring n) : xorBitstring (all_zeros_bitstring n) x = x := by ...
lemma xor_all_zeros_right (x : Bitstring n) : xorBitstring x (all_zeros_bitstring n) = x := by ...
lemma xor_i_th_bit (i : Fin n)  : ∀ (x y : Bitstring n), getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i) := by ...
def flip_bit (x : Bitstring n) (i : Fin n) : Bitstring n := bitstring_ofFn (fun j : Fin n => if j = i then not (getBit x j) else getBit x j)
-/

/- Note that we frequently use the ENNReal data type. We have the following functions which are
useful for reasoning about ENNReal numbers.

CONVERSIONS
- ENNReal.ofReal : ℝ → ℝ≥0∞   -- maps negatives to 0
- ENNReal.toReal : ℝ≥0∞ → ℝ   -- maps ⊤ to 0
- ENNReal.toNNReal : ℝ≥0∞ → ℝ≥0
- ENNReal.ofReal_toReal : toReal x = r → ofReal r = x  (requires x ≠ ⊤)
- ENNReal.toReal_ofReal : 0 ≤ r → toReal (ofReal r) = r
- ENNReal.ofReal_eq_zero : ofReal r = 0 ↔ r ≤ 0
- ENNReal.ofReal_pos : 0 < ofReal r ↔ 0 < r
- ENNReal.toReal_eq_zero_iff : toReal x = 0 ↔ x = 0 ∨ x = ⊤

ARITHMETIC
- ENNReal.ofReal_add : 0 ≤ r → 0 ≤ s → ofReal (r + s) = ofReal r + ofReal s
- ENNReal.ofReal_mul : 0 ≤ r → ofReal (r * s) = ofReal r * ofReal s
- ENNReal.toReal_add : x ≠ ⊤ → y ≠ ⊤ → toReal (x + y) = toReal x + toReal y
- ENNReal.toReal_mul : toReal (x * y) = toReal x * toReal y
- ENNReal.mul_top : x ≠ 0 → x * ⊤ = ⊤
- ENNReal.top_mul : x ≠ 0 → ⊤ * x = ⊤
- ENNReal.add_top : x + ⊤ = ⊤
- ENNReal.div_add_div_same, ENNReal.div_self : x ≠ 0 → x ≠ ⊤ → x / x = 1

ORDER AND INEQUALITIES
- ENNReal.ofReal_le_ofReal : r ≤ s → ofReal r ≤ ofReal s
- ENNReal.ofReal_lt_ofReal : 0 ≤ r → r < s → ofReal r < ofReal s
- ENNReal.toReal_le_toReal : x ≠ ⊤ → y ≠ ⊤ → (toReal x ≤ toReal y ↔ x ≤ y)
- ENNReal.le_ofReal_iff_toReal_le : x ≠ ⊤ → 0 ≤ r → (x ≤ ofReal r ↔ toReal x ≤ r)
- ENNReal.lt_top_iff_ne_top : x < ⊤ ↔ x ≠ ⊤
- ENNReal.zero_le : 0 ≤ x   -- all ENNReal values are nonneg

SPECIAL VALUES
- ENNReal.top_ne_zero, ENNReal.zero_ne_top
- ENNReal.one_ne_top, ENNReal.top_ne_one
- ENNReal.ofReal_one : ofReal 1 = 1
- ENNReal.ofReal_zero : ofReal 0 = 0

FINITENESS
- ENNReal.ne_top_of_lt : x < y → y ≠ ⊤ → x ≠ ⊤
- ENNReal.add_ne_top : x ≠ ⊤ → y ≠ ⊤ → x + y ≠ ⊤
- ENNReal.mul_ne_top : x ≠ ⊤ → y ≠ ⊤ → x * y ≠ ⊤
- ENNReal.sum_lt_top_iff : (∑ i, f i) < ⊤ ↔ ∀ i, f i < ⊤

TACTIC HINTS
- Use ENNReal.coe_ne_top to discharge x ≠ ⊤ goals for NNReal coercions.
- simp [ENNReal.toReal_ofReal, ENNReal.ofReal_toReal] handles most round-trip goals.
- norm_cast bridges between ℝ≥0∞, ℝ≥0, and ℝ when coercions are involved.
- positivity discharges 0 ≤ x and 0 < x goals involving ofReal.
-/

/- Algorithms are provided with an infinite sequences of reals in the interval [0,1].
When the init and step functions of the algorithm are called, this inifinte sequence will
be generated uniformly at random. Hence, the random source can be used to implement randomisation.
We can transform such a sequence into other random objects. For example, the function call
'rand_bits_of_rand2 n p rand' creates a bitstring of length n, where each bit is true with 
probability p. You can see that algorithm0 uses this function to sample random bitstrings.

def rand_bits_of_rand2
  (n : PNat)
  (p : ENNReal)
  (rand : (ℕ → Set.Icc (0:ℝ) 1))
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if rand i ≤ p.toReal then true else false)

In another file, we have defined the following, we have the following measurability properties.

lemma rand_bits_of_rand2_stronglyMeasurable (n : PNat) (p : ENNReal) : StronglyMeasurable (rand_bits_of_rand2 n p) := by ...
lemma measurable_rand_bits_of_rand2 (n : PNat) (p : ENNReal) : Measurable (rand_bits_of_rand2 n p) := by ...
-/

/- The following definitions and theorems can be used to reason about random bits.

def mut_prob_generic
  (μ : MeasureTheory.Measure Ω)
  (𝒢 : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (rand_bits : ℕ → Ω → Bitstring n)
  (p : ℝ≥0∞)
  :=
    (Adapted 𝒢 rand_bits) ∧
    (∀ t, ∀ x : Bitstring n, (fun _ => ∏ i : Fin n, if getBit x i then p.toReal else 1 - p.toReal) =ᵐ[μ] μ[{ω | rand_bits (t + 1) ω = x}.indicator 1 | 𝒢 t])


lemma rand_bits_of_rand_is_mut_prob_generic
  (μ : MeasureTheory.Measure Ω)
  (𝒢 : MeasureTheory.Filtration ℕ m0)
  (n : ℕ+)
  (p : ℝ≥0∞) (p_le_one : p ≤ 1)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ 𝒢 rand) :
  let rand_bits := rand_bits_of_rand n p rand
  mut_prob_generic μ 𝒢 n rand_bits p


Usually, we assume that random input satisfies the following property


def rand_unif2
  (μ : MeasureTheory.Measure Ω)
  (G : MeasureTheory.Filtration ℕ m0)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1)) : Prop :=

  -- Measurability: The random sequence at time `t` is `G t`-measurable.
  (∀ t, StronglyMeasurable[G t] (rand t)) ∧

  -- Independence and Uniformity: For any finite set of indices `I`, the random variables
  -- `(rand (t+1) ω) i` for `i ∈ I` are jointly independent of `G t` and i.i.d. uniform on `[0,1]`.
  -- The probability of the joint event is the product of individual probabilities.
  (∀ t, ∀ (I : Finset ℕ), ∀ (p_map : ℕ → Set.Icc (0:ℝ) 1), ∀ (b : ℕ → Bool), (fun _ => ∏ i ∈ I, if b i then (p_map i : ℝ) else 1 - (p_map i : ℝ)) =ᵐ[μ] condexp (G t) μ ((⋂ i ∈ I, if b i then {ω | (rand (t+1) ω) i ≤ p_map i} else {ω | p_map i < (rand (t+1) ω) i}).indicator 1 )) ∧

  (ProbabilityTheory.iIndepFun (fun _ => borel (ℕ → Set.Icc (0:ℝ) 1)) rand μ)

  
-/

/- Given a bitstring, we can compute which random input creates this bitstring. -/

def rand_of_bitstring (n : ℕ) (x : Bitstring n) : (ℕ → Set.Icc (0:ℝ) 1) :=
  fun i =>
    if h : i < n then
      let idx := Fin.mk i h
      if getBit x idx then 0 else 1
    else
      0

/- The following lemma shows this property. -/
      
lemma rand_inverse (n:PNat) (x : Bitstring n) :
  x = rand_bits_of_rand2 n (1/2) (rand_of_bitstring n x)
  := by
  ext i
  simp [rand_bits_of_rand2, rand_of_bitstring, getBit_ofFn, i.is_lt]
  rw [ENNReal.toReal_inv]
  norm_num
  by_cases h : getBit x i <;> simp [h]

  dsimp[bitstring_ofFn]
  simp[get_ofFn]
  rw[h]
  norm_num
  dsimp[getBit] at h
  exact h

  dsimp[bitstring_ofFn]
  simp[get_ofFn]
  simp at h
  rw[h]
  norm_num

  dsimp[getBit] at h
  rw[h]


/- Helper to unify ENNReal division with its inverse form, which often helps norm_num. -/

lemma ennreal_inv_unify (n : ℕ) : (1 / (n : ENNReal)) = (n : ENNReal)⁻¹ := by rw [one_div]

/-

Problem classes can be defined using the following structure:

structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType : Type
  -- The set of problem instances
  Instances : Set indexType
  -- A proof that we have at least one problem instance
  nonempty : Instances.Nonempty
  -- Given a problem instance i, we can obtain an objective function F i : X → ℝ
  F : Instances → X → ℝ
  -- All the objective functions are measurable.
  measurable : ∀ i : Instances, Measurable (F i)

We now define the onemax_class problem class. For every bitstring z of length n,
we have the problem instance f_z(x) = onemax (x xor z). Hence, the function f_z 
has optimum the complement bitstring to x.

-/


abbrev onemax_class (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n
  nonempty := by
    apply Set.nonempty_of_mem
    exact allBitstrings_mem (all_ones_bitstring ↑n)

  F z x := onemax (xorBitstring x z.val)

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

/- The following lemma characterises the optimal solutions to the onemax_class.
   Informally, bitstringCompl z is the only optimal solution to the problem instance z. -/

lemma onemax_class_optimality (n : PNat) (z : (onemax_class n).Instances) (x : Bitstring n) :

  (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl z  := by

  constructor

  intro h
  have h2: n ≤ onemax (xorBitstring x z.val) := by
    calc
      n = onemax (all_ones_bitstring n) := by exact Eq.symm (onemax_all_ones n)
      _ = onemax (xorBitstring (bitstringCompl z.val) z.val) := by rw[xor_complement]
      _ ≤ onemax (xorBitstring x z.val) := by apply h
  have h3: onemax (xorBitstring x z.val) ≤ n := by apply onemax_ub
  have h4 : onemax (xorBitstring x z.val) = n := by
    exact le_antisymm h3 h2
  have h5: (xorBitstring x z.val) = all_ones_bitstring n := by
    apply (onemax_eq_n_iff n (xorBitstring x z.val)).mp
    apply h4
  have h6: all_ones_bitstring n = (xorBitstring (bitstringCompl z.val) z.val) := by
    rw[xor_complement]
  have h7 : xorBitstring x z.val = xorBitstring (bitstringCompl z.val) z.val := by
    calc
      (xorBitstring x z.val) = all_ones_bitstring n := by exact h5
      _ = (xorBitstring (bitstringCompl z.val) z.val) := by exact h6
  apply xor_bitstring_reduce
  exact h7

  intro h
  simp[h]

  rw[onemax_all_ones n]
  simp[onemax_ub]

/- The following definitions and theorems simplify proofs of measurability of functions over product spaces. -/
class MeasurableNth (n : ℕ) (α : Type*) (β : outParam Type*) [MeasurableSpace α] [MeasurableSpace β] where
  proj : α → β
  measurable : Measurable proj

-- Base case 1: Index 0 of a non-product (or end of tuple) is the element itself.
-- We give this low priority so it's only used when 'nth_fst' doesn't apply.
instance (priority := low) nth_self {α : Type*} [MeasurableSpace α] :
  MeasurableNth 0 α α where
  proj := id
  measurable := measurable_id

-- Base case 2: Index 0 of a product is the first element (head).
instance (priority := high) nth_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
  MeasurableNth 0 (α × β) α where
  proj := Prod.fst
  measurable := measurable_fst

-- Recursive step: Index (n+1) of a product is Index n of the second element (tail).
instance nth_succ {n : ℕ} {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [h : MeasurableNth n β γ] :
  MeasurableNth (n + 1) (α × β) γ where
  proj p := h.proj p.2
  measurable := Measurable.comp h.measurable measurable_snd

-- Helper: A function that summons the proof for the n-th element
def m_nth {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (n : ℕ) [h : MeasurableNth n α β] : Measurable h.proj :=
  h.measurable

-- algorithm0 defines its state space in the following way.

abbrev Alg0State (n: PNat) := (Bitstring n × Bool × Bitstring n × ℝ)

-- algorithm0 defines its step function in the following way.

def algorithm0_step (n : PNat) (p :  (ℕ → (Set.Icc (0:ℝ) 1)) × Alg0State n × ℝ ) : (Alg0State n) :=
  let (rand, state, fx') := p
    let (x', isInitialised, x, fx) := state
    let nextQuery := rand_bits_of_rand2 n (1/2) rand
    let (current_best,current_best_fitness) :=
      -- If the algorithm has not been initialised, we use the current query as the current best solution.
      if ¬ isInitialised then
        (x', fx')
      else
        if (fx' ≥ fx)  then
          (x', fx')
        else
          (x, fx)
    (nextQuery, true, current_best, current_best_fitness)

def algorithm0_query (n : PNat) (state : Alg0State n) : (Bitstring n) := state.1

        """

    def initial_theorems(self):
        return ""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_alg_components)}


 
{current_definitions}

{current_theorems}

/- 

You are an expert in theoretical computer science and design of randomised algorithms.

You should now construct algorithm{t}, a black-box optimisation algorithm
with better performance than algorithm{t-1} on the onemax class of problems,
where for any bitstring u, we define a problem instane f_u(x) := n-H(x,u),
where H(u,v) is the Hamming-distance between u and v. 

Note that the algorithm itself does not have access to the fitness function
to be optimised. Instead, the algorithm can make queries, and receives fitness
values of queries. 

Each iteration of your algorithm will be called as follows

algorithm{t}_step (rand,state,fitness) 

where 

rand is a vector of random inputs
state is the current state of the algorithm
fitness = f_u(algorithm{t}_query(state)) is the fitness of the query associated with the state.

The first goal is to define Alg{t}State which is the state space for 
the algorithm. Intuitively, the state must contain information about which
search point to query next. The state must also accumulate information 
about the responses from the oracle about the objective values of the 
queries that have been made.

The second goal is to define the function algorithm{t}_query which extracts 
the next query the algorithm wants to make.

Finally, you need to define algorithm{t}_step which is a function which takes 
the random input, the current state, and the fitness of the query of the current
state, and returns a new state.

Do not create any helper-definitions or theorems. We will use a program
that extracts the Alg{t}State, algorithm{t}_query and algorithm{t}_step definitions 
from your proof, and we will ignore any other definitions or theorems.

-/

/-

Before generating the proof, verify that algorithm{t}_step satisfies the
following properties which are necessary to outperform algorithm{t-1}.

1) randomised: The random input should influence the algorithm. When defining
algorithm{t}_step, you MUST use the rand component (the first element of the
input tuple p) to determine the next state. Do not use a constant or a hardcoded
random function. The output state must demonstrably depend on rand.

2) completeness: From any starting state, and for every target bitstring x, it MUST
be possible to reach any x after a finite number of steps.  

3) adaptiveness: The fitness values should influence the algorithm. When defining
algorithm{t}_step, you MUST use the fitness component (the third element of the input tuple p.)
The output state must demonstrably depend on rand.

The main requirement is that algorithm{t} performs better than algorithm{t-1} on the
onemax_class of functions. Do not explore multiple alternatives or second-guess your 
choice — Lean will provide feedback.

Do not repeat the Lean code provided above. You can use it as a reference, but you should not copy and paste it.

-/

abbrev Alg{t}State (n : PNat) := sorry

def algorithm{t}_step (n : PNat) (p :  (ℕ → (Set.Icc (0:ℝ) 1)) × Alg{t}State n × ℝ ) : (Alg{t}State n) := by sorry

def algorithm{t}_query (n : PNat) (state : Alg{t}State n) : (Bitstring n) := sorry

        """
    
    def names_to_replace(self,t):
        return f"Alg{t}State,algorithm{t}_query,algorithm{t}_step"

    def expected_definitions(self,t):
        return f"Alg{t}State,algorithm{t}_query,algorithm{t}_step"

    def expected_theorems(self,t):
        return None

class ConstructRandomised(AlgSearchProblem):

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)
        

    def problem_name(self):
        return "ConstructRandomness"

    def initial_definitions(self):
        return """
    
/- Randomness is the property that the algorithm is influenced by the random input. -/

        """

    def initial_theorems(self):
        return ""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_randomised)}


{current_definitions}

{current_theorems}

/- Here is a proof that algorithm0 satisfies the randomness property. -/   

lemma algorithm0_randomised (n : PNat) :
  ∃ state : Alg0State n,
  ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm0_query n (algorithm0_step n (rand1, state, f)) ≠
  algorithm0_query n (algorithm0_step n (rand2, state, f)) := by

  let state := (all_ones_bitstring n, true, all_ones_bitstring n, (0 : ℝ))
  let x := all_ones_bitstring n
  let rand1 := rand_of_bitstring n x
  let rand2 := rand_of_bitstring n (invBitstring x)
  let f := (0 : ℝ)
  use state, rand1, rand2, f
  calc
    algorithm0_query n (algorithm0_step n (rand1, _, f))
    _ = rand_bits_of_rand2 n (1/2) rand1 := by exact rfl
    _ = x := by apply Eq.symm; apply rand_inverse
    _ ≠ invBitstring x := by apply ne_invBitstring
    _ = rand_bits_of_rand2 n (1/2) rand2 := by apply rand_inverse
    _ = algorithm0_query n (algorithm0_step n (rand2, _, f)) := by exact rfl


/- 

You should now prove the randomised property for algorithm{t}.
-/

lemma algorithm{t}_randomised (n : PNat) :
  ∃ state : Alg{t}State n,
  ∃ rand1 rand2 : (ℕ → Set.Icc (0:ℝ) 1), ∃ f : ℝ,
  algorithm{t}_query n (algorithm{t}_step n (rand1, state, f)) ≠
  algorithm{t}_query n (algorithm{t}_step n (rand2, state, f)) := by sorry
 

        """
    
    def names_to_replace(self,t):
        return f"algorithm{t}_randomised"

    def expected_definitions(self,t):
        return None

    def expected_theorems(self,t):
        return f"algorithm{t}_randomised"
       


class ConstructCompleteness(AlgSearchProblem):

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)
        

    def problem_name(self):
        return "Completeness"

    def initial_definitions(self):
        return """
    
        
/- Completeness is the property that for every bitstring x, there exists
a sequence of random inputs and query values such that the algorithm will
query x in t steps. -/
        
def alg_completeness2
  (n : PNat)
  (x : Bitstring n)
  (state0 : State)
  (step : (ℕ → Set.Icc (0:ℝ) 1) × State × ℝ → State)
  (query : State → Bitstring n)
  (t : ℕ) : Prop :=
  match t with
  | 0 => query state0 = x
  | succ t =>
    ∃ rand : (ℕ → Set.Icc (0:ℝ) 1),
    ∃ f : ℝ,
    let next_state := step (rand, state0, f)
    alg_completeness2 n x next_state step query (t-1)

/- We now prove that algorithm0 satisfies the completeness property. -/
    
lemma algorithm0_completeness2 (n : PNat) (x : Bitstring n) (state0 : Alg0State n) :
  ∃ t : ℕ, alg_completeness2 n x state0 (algorithm0_step n) (algorithm0_query n) t := by
    use 1
    simp[alg_completeness2]
    use (rand_of_bitstring n x), 0
    unfold algorithm0_step
    unfold algorithm0_query
    change (rand_bits_of_rand2 n (1 / 2) (rand_of_bitstring (↑n) x) = x)
    apply Eq.symm
    apply rand_inverse n
        """

    def initial_theorems(self):
        return ""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_completeness)}

/- 
Here are the definitions and theorems we have collected so far.
-/
 
{current_definitions}

{current_theorems}

/- Prove that algorithm{t} has the completeness2 property. -/

lemma algorithm{t}_completeness2 (n : PNat) (x : Bitstring n) (state0 : Alg{t}State n) :
  ∃ t : ℕ, alg_completeness2 n x state0 (algorithm{t}_step n) (algorithm{t}_query n) t := by
    sorry

        """
    
    def names_to_replace(self,t):
        return f"algorithm{t}_completeness2"

    def expected_definitions(self,t):
        return None

    def expected_theorems(self,t):
        return f"algorithm{t}_completeness2"
    

class ConstructAdaptiveness(AlgSearchProblem):

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)
        

    def problem_name(self):
        return "ConstructProperties"

    def initial_definitions(self):
        return """
    
/- Adaptiveness is the property that the query response values influence
   the states of the algorithm. We now prove this property. -/

/- We now prove that algorithm0 satisfies this property. -/   

lemma algorithm0_adaptiveness (n : PNat) :
  ∃ state : Alg0State n, ∃ rand, ∃ f1 f2 : ℝ,
    algorithm0_step n (rand, state, f1) ≠
    algorithm0_step n (rand, state, f2) := by

  let state := (all_zeros_bitstring n, true, all_ones_bitstring n, (1 : ℝ))
  let rand := (fun _ => 0 : ℕ → Set.Icc (0:ℝ) 1)
  let f1 := (0 : ℝ)
  let f2 := (2 : ℝ)
  use state, rand, f1, f2

  have h1 : (algorithm0_step n (rand, state, f1)).2.2.2 = 1 := by
    dsimp [algorithm0_step]
    dsimp[f1]
    norm_num
    cases (instDecidableNot (p := False)) with
    | isFalse h =>
      norm_num
      exact rfl
    | isTrue h =>
      exact rfl

  have h2 : (algorithm0_step n (rand, state, f2)).2.2.2 = 2 := by

    dsimp [algorithm0_step]
    dsimp[f2]
    norm_num
    cases (instDecidableNot (p := False)) with
    | isFalse h =>
      norm_num
      exact rfl
    | isTrue h =>
      exact rfl

  have h' : (algorithm0_step n (rand, state, f1)).2.2.2 ≠ (algorithm0_step n (rand, state, f2)).2.2.2 := by
    rw[h1,h2]
    linarith

  exact ne_of_apply_ne Prod.snd fun a => h' (congrArg Prod.snd (congrArg Prod.snd a))

        """

    def initial_theorems(self):
        return ""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_adaptiveness)}


{current_definitions}

{current_theorems}

/- 

You should now prove adaptiveness for algorithm{t}.
-/

lemma algorithm{t}_adaptiveness (n : PNat) :
  ∃ state : Alg{t}State n, ∃ rand, ∃ f1 f2 : ℝ,
    algorithm{t}_step n (rand, state, f1) ≠
    algorithm{t}_step n (rand, state, f2) := by sorry


        """
    
    def names_to_replace(self,t):
        return f"algorithm{t}_adaptiveness"

    def expected_definitions(self,t):
        return None

    def expected_theorems(self,t):
        return f"algorithm{t}_adaptiveness"
       



class ConstructAlgorithmStructure(AlgSearchProblem):

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)
        

    def problem_name(self):
        return "ConstructAlgorithm"

    def initial_definitions(self):
        return """
/- algorithm0 is defined as follows. Pay particularly attention to
   how measurability is proved. -/

abbrev algorithm0 (n:ℕ+) : BlackBoxAlgorithm (Bitstring n) where

  -- The current state is either a query, or a current bitstring with its fitness and the next query.
  State := Alg0State n

  instMState := by exact Prod.instMeasurableSpace
  instTState := by exact instTopologicalSpaceProd
  instPMState := by exact pseudoMetrizableSpace_prod
  instBState := by exact Prod.borelSpace
  instSCTState := by exact instSecondCountableTopologyProd

  query state := state.1
  ms_query := by apply MeasurableNth.measurable (n := 0)

  -- In the initial iteration, we set state to a random query.
  init rand := ((rand_bits_of_rand2 n (1/2) rand), false, all_zeros_bitstring n, 0)
  ms_init := by measurability

  step := algorithm0_step n

  ms_step := by
    unfold algorithm0_step
    dsimp
    -- 1. Define Input Type for clarity
    let InputType := (ℕ → Set.Icc (0:ℝ) 1) × Alg0State n × ℝ

    -- 2. Define Accessors (Input -> Tuple Parts)
    have get_state   : Measurable (fun p : InputType => p.2.1) := m_nth 1
    have get_fitness : Measurable (fun p : InputType => p.2.2) := m_nth 2

    -- 3. Define Deep Accessors (Input -> State -> Field)
    have get_isInit : Measurable (fun p : InputType => p.2.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp get_state)

    -- BestQuery (Index 2 of State) [Logic: s.2.2.1]
    have get_bestQuery : Measurable (fun p : InputType => p.2.1.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp get_state))

    -- BestFitness (Index 3 of State) [Logic: s.2.2.2]
    have get_bestFit : Measurable (fun p : InputType => p.2.1.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp get_state))

    -- 4. The Logic Proof
    apply Measurable.prod
    · -- Next Query
      apply Measurable.comp (measurable_rand_bits_of_rand2 n (1/2)) measurable_fst

    · apply Measurable.prod
      · measurability --exact measurable_const -- True

      · -- The Tuple Construction
        apply Measurable.ite
        · -- Condition: Not Initialized
          apply MeasurableSet.compl
          exact get_isInit (measurableSet_singleton true)

        · -- True Branch (Initialize)
          exact Measurable.prod_mk (measurable_fst.comp get_state) get_fitness

        · -- False Branch (Update Logic)
          apply Measurable.ite
          · apply measurableSet_le
            · measurability --exact get_bestFit
            · measurability --exact get_fitness

          · -- Update Best
            exact Measurable.prod_mk (measurable_fst.comp get_state) get_fitness
          · -- Keep Old Best
            measurability


"""
    def initial_theorems(self):
        return ""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_alg_structure)}

/- 

You should now define algorithm{t} within the structure BlackBoxAlgorithm.
You need to re-use your definitions of the state space, the query function
and the step function. 

You should also provide an init function for the black box algorithm that
provides an initial state.

The main challenge is to prove measurability properties of the functions that 
you have defined. Take inspiration from the corresponding definitions in
algorithm{t-1}.

We will extract {self.expected_definitions(t)} and {self.expected_theorems(t)} from your
code, and all other definitions and theorems will be ignored. Therefore, make sure
that the definition of algorithm{t} is self-contained. Any other external definitions 
you make will not be visible in the definition of algorithm{t}.

In addition you should prove theorem algorithm{t}_type which is there to
verify that you have defined algorithm{t} with the right types. 

-/
 
{current_definitions}

{current_theorems}

theorem algorithm0_type (n:PNat) : 
  ((algorithm0 n : BlackBoxAlgorithm (Bitstring n)) = algorithm0 n) ∧
  ((algorithm0 n).State = Alg0State n) ∧
  ((algorithm0 n).query = algorithm0_query n) ∧
  ((algorithm0 n).step = algorithm0_step n) := by
  constructor
  exact rfl
  constructor
  exact rfl
  constructor
  exact rfl
  exact rfl

theorem algorithm{t}_type (n:PNat) : 
  ((algorithm{t} n : BlackBoxAlgorithm (Bitstring n)) = algorithm{t} n) ∧
  ((algorithm{t} n).State = Alg{t}State n) ∧
  ((algorithm{t} n).query = algorithm{t}_query n) ∧
  ((algorithm{t} n).step = algorithm{t}_step n) := by sorry
  
        """
    
    def names_to_replace(self,t):
        return f"algorithm{t}_type"

    def expected_definitions(self,t):
        return f"algorithm{t}"

    def expected_theorems(self,t):
        return f"algorithm{t}_type"
    


class ConstructPotentialStep1(AlgSearchProblem):
    

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)

    def problem_name(self):
        return "ConstructPotentialStep1"

    
    def initial_definitions(self):
        return """
/- 
We now turn to the definition of the potential function. A potential function maps
the state of the algorithm to a real number (called the potential value). The function
should have the following properties:

nonneg: The potential value is always non-negative.
ub: The potential value is less than or equal to 1.
opt: The potential value is 0 if and only if the algorithm has found the optimum.  
measurable: The potential function is a measurable function.

-/

/- As an example, here is a definition of a potential for algorithm0 applied to onemax
 and a proof of property opt.

-/

def potential0_fun (n : PNat) (z : (onemax_class n).Instances) (state : (algorithm0 n).State) : ℝ :=
  if (algorithm0 n).query state = bitstringCompl z.val then 0 else 1

lemma potential0_fun_opt :
  let A := algorithm0 n
  let P := onemax_class n
  let g := potential0_fun n
  ∀ z : P.Instances, ∀ s : A.State, (g z s ≤ 0 ↔ ∀ y : Bitstring n, P.F z y ≤ P.F z (A.query s)) := by
    dsimp[potential0_fun]
    intro z s
    rw[(onemax_class_optimality n z ((algorithm0 n).query s))]
    simp_all
    split_ifs with h
    simp
    exact h
    refine (iff_false_right h).mpr ?_
    simp


"""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""
{self.global_prompt(t,self.step_id_potential)}

/- 
Later on, we will apply the drift theorem to prove an upper bound on the expected runtime
of algorithm{t} on the onemax-class. First, we need to construct a potential function.
Informally, a potential function maps the state of an algorithm to a real number which measures
how far the algorithm is from reaching the optimum.

First, we restate our existing theorems and definitions.

-/
 
{current_definitions}

{current_theorems}


/- 
Now, define the potential function, called potential{t}_fun for algorithm{t} applied to 
the onemax_class, and prove property opt for this function. Keep in mind that the function 
also needs to satisfy properties ub, nonneg, and measurable, but we will not prove these properties yet.

-/

lemma potential{t}_fun_opt :
  let A := algorithm{t} n
  let P := onemax_class n
  let g := potential{t}_fun n
  ∀ z : P.Instances, ∀ s : A.State, (g z s ≤ 0 ↔ ∀ y : Bitstring n, P.F z y ≤ P.F z (A.query s)) := by sorry
    

      """
    def names_to_replace(self,t):
        return f"potential{t}_fun_opt"

    def expected_definitions(self,t):
        return f"potential{t}_fun"

    def expected_theorems(self,t):
        return f"potential{t}_fun_opt"
    
    
class ConstructPotential(AlgSearchProblem):
    

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)

    def problem_name(self):
        return "ConstructPotential"

    
    def initial_definitions(self):
        return """

/- As an example, here is a definition of a potential for algorithm0 applied to onemax. -/


def potential0 (n : PNat) : Potential (onemax_class n) (algorithm0 n) where

  g := potential0_fun n

  measurable z := by 
    dsimp[potential0_fun]
    apply Measurable.ite
    · refine measurableSet_eq_fun_of_countable ?hp.hf ?hp.hg
      exact measurable_fst
      exact measurable_const
    · exact measurable_const
    · exact measurable_const

  nonneg _ _ := by
    simp
    dsimp[potential0_fun]
    split_ifs
    simp
    simp

  ub _ _ := by
    dsimp[potential0_fun]
    split_ifs
    simp
    simp

  opt := potential0_fun_opt

theorem potential0_type (n : PNat) :
  (potential0 n : Potential (onemax_class n) (algorithm0 n)) = potential0 n := by
    exact rfl

"""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_potential_props)}        

/- 

You should now construct a potential function for algorithm{t} applied to the onemax_class.
Informally, the potential function measures how the algorithm is from the optimum of a given problem instance.

The potential function should be implemented with the name potential{t} and should
have type Potential (Ω := Ω) (onemax_class n) (algorithm1 n). 

The structure Potential is defined as follows:

structure Potential [MeasurableSpace X] (P : FunctionClass X) (A : BlackBoxAlgorithm X)  [MeasurableSpace A.State] where
  -- For each problem instance i, we have a potential function which maps the state of the algorithm a real number called the potential.
  g : P.Instances → A.State → ℝ
  -- For all problem instances, the potential function should be measurable.
  measurable : ∀ i : P.Instances, Measurable (g i)
  -- The potential function is always non-negative.
  nonneg : ∀ i : P.Instances, ∀ s : A.State, g i s ≥ 0
  -- The potential function is upper bounded by 1.
  ub : ∀ i : P.Instances, ∀ s : A.State, g i s ≤ 1
  -- If the value of the potential function is 0 if and only if the algorithm queries an optimal search point in the current state.
  opt : ∀ i : P.Instances, ∀ s : A.State, (g i s ≤ 0 ↔ ∀ y : X, P.F i y ≤ P.F i (A.query s))

Note that you can reuse the function potential{t}_fun which you have defined earlier, as well
as proving opt using lemma potential{t}_fun_opt  
-/

{current_definitions}

{current_theorems}


/- Now, implement a potential function for algorithm{t} and prove the trivial theorem to show that the potential has the right type.
-/

theorem potential{t}_type (n : PNat) :
  (potential{t} n : Potential (onemax_class n) (algorithm{t} n)) = potential{t} n := by
    sorry

      """
    def names_to_replace(self,t):
        return f"potential{t}_type"

    def expected_definitions(self,t):
        return f"potential{t}"

    def expected_theorems(self,t):
        return f"potential{t}_type"


class ConstructPotentialShortcut(AlgSearchProblem):
    

    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)

    def problem_name(self):
        return "ConstructPotentialShortcut"

    
    def initial_definitions(self):
        return """
        
abbrev algorithm1 (n : PNat) : BlackBoxAlgorithm (Bitstring n) where
  State := ℕ × Bitstring n
  mState := inferInstance
  tState := inferInstance
  pmState := inferInstance
  bState := inferInstance
  
  query := fun state => state.2
  ms_query := by exact measurable_snd
  
  init := fun rand => (0, all_ones_bitstring ↑n)
  ms_init := by 
    apply StronglyMeasurable.prod_mk
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
  
  step := fun rand state _ => 
    let t := state.1
    (t + 1, rand_bits_of_rand2 n (1/2) rand)
  
  ms_step := by
    have h₁ : StronglyMeasurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => (p.2.1.1 + 1 : ℕ)) := by
      have h : StronglyMeasurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => (p.2.1.1 : ℕ)) := by
        apply Measurable.stronglyMeasurable
        -- Prove that the function is measurable by composing measurable functions
        -- p.2.1.1 is the same as (p.2).1.1
        -- p.2 : (ℕ × Bitstring n) × ℝ
        -- (p.2).1 : ℕ × Bitstring n
        -- (p.2).1.1 : ℕ
        -- So we need to compose measurable functions to get p.2.1.1
        -- First, get p.2 : (ℕ × Bitstring n) × ℝ
        -- Then get (p.2).1 : ℕ × Bitstring n
        -- Then get (p.2).1.1 : ℕ
        -- This can be done using measurable_snd, measurable_fst, and measurable_fst
        have h₁ : Measurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => (p.2.1.1 : ℕ)) := by
          -- Use the composition of measurable functions to get p.2.1.1
          have h₂ : Measurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => (p.2.1.1 : ℕ)) :=
            measurable_fst.comp (measurable_fst.comp measurable_snd)
          exact h₂
        exact h₁
      have h₂ : StronglyMeasurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => (p.2.1.1 + 1 : ℕ)) := h.add_const 1
      exact h₂
    have h₂ : StronglyMeasurable (fun p : (ℕ → Set.Icc (0 : ℝ) 1) × (ℕ × Bitstring n) × ℝ => rand_bits_of_rand2 n (1 / 2) p.1) := by
      apply StronglyMeasurable.comp_measurable (rand_bits_of_rand2_stronglyMeasurable n (1 / 2))
      exact measurable_fst
    apply StronglyMeasurable.prod_mk h₁ h₂


def potential1_fun (n : PNat) (z : (onemax_class n).Instances) (s : (algorithm1 n).State) : ℝ :=
  if (s.2 : Bitstring n) = bitstringCompl z.val then 0 else 1


theorem algorithm1_type (n : PNat) : (algorithm1 n : BlackBoxAlgorithm (Bitstring n)) = algorithm1 n := by
  rfl



theorem potential1_fun_opt :
  let A := algorithm1 n
  let P := onemax_class n
  let g := potential1_fun n
  ∀ z : P.Instances, ∀ s : A.State, (g z s ≤ 0 ↔ ∀ y : Bitstring n, P.F z y ≤ P.F z (A.query s)) := by
  intro A P g z s
  have h_main : (g z s ≤ 0 ↔ ∀ y : Bitstring n, P.F z y ≤ P.F z (A.query s)) := by
    dsimp only [A, P, g, potential1_fun] at *
    have h₁ : (if (s.2 : Bitstring n) = bitstringCompl z.val then (0 : ℝ) else (1 : ℝ)) ≤ 0 ↔ (s.2 : Bitstring n) = bitstringCompl z.val := by
      constructor
      · intro h
        split_ifs at h <;> norm_num at h ⊢ <;> aesop
      · intro h
        rw [if_pos h]
        <;> norm_num
    have h₂ : ((s.2 : Bitstring n) = bitstringCompl z.val ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (s.2)) := by
      constructor
      · intro h
        have h₃ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (s.2) := by
          intro y
          have h₄ : (s.2 : Bitstring n) = bitstringCompl z.val := h
          have h₅ : (onemax_class n).F z (s.2) = (onemax_class n).F z (bitstringCompl z.val) := by
            simp [h₄]
          have h₆ : (onemax_class n).F z (bitstringCompl z.val) = n := by
            have h₇ : (onemax_class n).F z (bitstringCompl z.val) = onemax (xorBitstring (bitstringCompl z.val) z.val) := rfl
            rw [h₇]
            have h₈ : xorBitstring (bitstringCompl z.val) z.val = all_ones_bitstring n := by
              rw [xor_complement]
            rw [h₈]
            have h₉ : onemax (all_ones_bitstring n) = n := by
              rw [onemax_all_ones]
            rw [h₉]
            <;> simp [n.cast_nonneg]
          have h₇ : (onemax_class n).F z (s.2) = n := by
            rw [h₅, h₆]
          have h₈ : (onemax_class n).F z y ≤ n := by
            have h₉ : (onemax_class n).F z y = onemax (xorBitstring y z.val) := rfl
            rw [h₉]
            have h₁₀ : onemax (xorBitstring y z.val) ≤ n := by
              apply onemax_ub
            exact h₁₀
          have h₉ : (onemax_class n).F z (s.2) = n := by
            rw [h₇]
          linarith
        exact h₃
      · intro h
        have h₃ : (s.2 : Bitstring n) = bitstringCompl z.val := by
          have h₄ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (s.2) := h
          have h₅ : (s.2 : Bitstring n) = bitstringCompl z.val := by
            have h₆ : (onemax_class n).F z (s.2) = onemax (xorBitstring (s.2) z.val) := rfl
            have h₇ : (onemax_class n).F z (bitstringCompl z.val) = n := by
              have h₈ : (onemax_class n).F z (bitstringCompl z.val) = onemax (xorBitstring (bitstringCompl z.val) z.val) := rfl
              rw [h₈]
              have h₉ : xorBitstring (bitstringCompl z.val) z.val = all_ones_bitstring n := by
                rw [xor_complement]
              rw [h₉]
              have h₁₀ : onemax (all_ones_bitstring n) = n := by
                rw [onemax_all_ones]
              rw [h₁₀]
              <;> simp [n.cast_nonneg]
            have h₈ : (s.2 : Bitstring n) = bitstringCompl z.val := by
              have h₉ : ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (s.2) := h₄
              have h₁₀ : (s.2 : Bitstring n) = bitstringCompl z.val := by
                have h₁₁ := onemax_class_optimality n z (s.2)
                simp_all [h₆, h₇]
                <;>
                (try aesop) <;>
                (try norm_num) <;>
                (try linarith)
              exact h₁₀
            exact h₈
          exact h₅
        exact h₃
    have h₃ : (if (s.2 : Bitstring n) = bitstringCompl z.val then (0 : ℝ) else (1 : ℝ)) ≤ 0 ↔ ∀ (y : Bitstring n), (onemax_class n).F z y ≤ (onemax_class n).F z (s.2) := by
      rw [h₁]
      <;>
      (try simp_all) <;>
      (try aesop) <;>
      (try norm_num) <;>
      (try linarith)
    simp_all [A, P, g, algorithm1, onemax_class]
    <;>
    (try aesop) <;>
    (try norm_num) <;>
    (try linarith)
  exact h_main

  
  

"""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""
/- 

You should now construct a potential function for algorithm1 applied to the onemax_class.
Informally, the potential function measures how the algorithm is from the optimum of a given problem instance.

The potential function should be implemented with the name potential1 and should
have type Potential (Ω := Ω) (onemax_class n) (algorithm1 n). 

The structure Potential is defined as follows:

structure Potential [MeasurableSpace X] (P : FunctionClass X) (A : BlackBoxAlgorithm X)  [MeasurableSpace A.State] where
  -- For each problem instance i, we have a potential function which maps the state of the algorithm a real number called the potential.
  g : P.Instances → A.State → ℝ
  -- For all problem instances, the potential function should be measurable.
  measurable : ∀ i : P.Instances, Measurable (g i)
  -- The potential function is always non-negative.
  nonneg : ∀ i : P.Instances, ∀ s : A.State, g i s ≥ 0
  -- The potential function is upper bounded by 1.
  ub : ∀ i : P.Instances, ∀ s : A.State, g i s ≤ 1
  -- If the value of the potential function is 0 if and only if the algorithm queries an optimal search point in the current state.
  opt : ∀ i : P.Instances, ∀ s : A.State, (g i s ≤ 0 ↔ ∀ y : X, P.F i y ≤ P.F i (A.query s))

Note that you can reuse the function potential1_fun which you have defined earlier, as well
as proving opt using lemma potential1_fun_opt  

-/
 


import Leanec4.OnePlusOne
import Leanec4.Common
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Tactic
import Mathlib.Probability.Process.Stopping
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.ENNReal.Real


set_option maxHeartbeats 500000


open MeasureTheory BigOperators ENNReal TopologicalSpace MeasureTheory.Measure Vector
open ENNReal PMF Nat Finset Filter

noncomputable section
open Classical

variable {{α : Type*}} [MeasurableSpace α] [MeasurableSingletonClass α]
variable {{E : Type*}} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {{Ω : Type u_1}} [Nontrivial Ω] 
variable {{f : ℕ → Ω → ℝ}}
variable {{m0 : MeasurableSpace Ω}}

variable {{μ : MeasureTheory.Measure Ω}}
variable {{fm : IsFiniteMeasure μ}}
variable {{G : MeasureTheory.Filtration ℕ m0}}

/-
We will consider optimisation problems over the set of bitstrings of length n. The
following definitions and lemmas are available in another Lean file which is imported:

def Bitstring := Vector Bool
def emptyBitstring : Bitstring 0 := Vector.nil
def consBitstring (x : Bool) (xs : Bitstring n) : (Bitstring (Nat.succ n)) := Vector.cons x xs
lemma bitstring_zero_eq_emptyBitstring (x: Bitstring 0) : x = emptyBitstring := by ...
def bitstring_ofFn (f : Fin n → Bool) : Bitstring n := Vector.ofFn f
lemma bitstring_ofFn_congr {{n : ℕ}} {{f g : Fin n → Bool}} (h_eq : ∀ i, f i = g i) : bitstring_ofFn f = bitstring_ofFn g := by ...
def tailBitstring (xs :Bitstring n) := Vector.tail xs
def headBitstring (xs : Bitstring (succ n)) := Vector.head xs
def getBit (x : Bitstring n) (i : Fin n) : Bool := Vector.get x i
lemma getBit_ofFn (f : Fin n → Bool) (i : Fin n) : getBit (bitstring_ofFn f) i = f i := by ...
def all_ones_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => true)
def all_zeros_bitstring (n:ℕ) := bitstring_ofFn (fun (_:Fin n) => false)
lemma all_ones_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_ones_bitstring n) i = true := by ...
lemma all_zeros_bitstring_i (n : ℕ) (i : Fin n) : getBit (all_zeros_bitstring n) i = false := by ...
instance : Fintype (Bitstring n)
lemma allBitstrings_mem (x : Bitstring n) : x ∈ allBitstrings n := by ...
instance bitstringsInstMeasurable (n : ℕ) : MeasurableSpace (Bitstring n) := by ...
instance bitstringsInstDiscreteMeasurable (n : ℕ) : DiscreteMeasurableSpace (Bitstring n) := by ...
lemma all_subsets_of_bitstring_are_measurable {{n : ℕ}} (s : Set (Bitstring n)) : MeasurableSet s := by ...
lemma get_bit_tail (x : Bitstring (n+1)) (i : Fin n) : getBit (tailBitstring x) i = getBit x (Fin.succ i) := by ...
lemma bitstring_ext_iff (x y : Bitstring n) : (∀ i, getBit x i = getBit y i) ↔ x = y := by ...
lemma bitstring_uneq (x y : Bitstring n) (h : ∃ i, getBit x i ≠ getBit y i) : x ≠ y := by ...
instance {{n : ℕ}} : MetricSpace (Bitstring n) 
instance {{n : ℕ}} : DiscreteMeasurableSpace (Bitstring n) := by ...
instance {{n : ℕ}} : DiscreteTopology (Bitstring n) := by ...
instance {{n : ℕ}} : BorelSpace (Bitstring n) 
lemma trivial_mem {{P : Fin n → Prop}} {{i : Fin n}} (h : i ∈ Finset.univ.filter (fun j => P j) ) : P i := by ...
def xorBitstring {{n : ℕ}} (x y : Bitstring n) : Bitstring n  := bitstring_ofFn (fun k : Fin n => xor (getBit x k) (getBit y k))
def bitstringCompl (x : Bitstring n) : Bitstring n := bitstring_ofFn (fun i : Fin n => not (getBit x i))
lemma my_xor_self (b: Bool) : Bool.xor b b = false := by ...
lemma my_xor_symm (x y : Bool) : Bool.xor x y = Bool.xor y x := by ...
lemma my_xor_assoc (x y z : Bool) : Bool.xor (Bool.xor x y) z = Bool.xor x (Bool.xor y z) := by ...
lemma xor_complement (x : Bitstring n) : xorBitstring (bitstringCompl x) x = all_ones_bitstring n := by ...
lemma xor_bitstring_self (x : Bitstring n) : xorBitstring x x = all_zeros_bitstring n := by ...
lemma xor_bitstring_reduce (x y z : Bitstring n) (h: xorBitstring x z = xorBitstring y z) : x = y := by ...
lemma xor_bitstring_symm (x y : Bitstring n) : xorBitstring x y = xorBitstring y x := by ...
lemma xor_bitstring_assoc (x y z : Bitstring n) : xorBitstring (xorBitstring x y) z = xorBitstring x (xorBitstring y z) := by ...
lemma xor_all_zeros (x : Bitstring n) : xorBitstring (all_zeros_bitstring n) x = x := by ...
lemma xor_all_zeros_right (x : Bitstring n) : xorBitstring x (all_zeros_bitstring n) = x := by ...
lemma xor_i_th_bit (i : Fin n)  : ∀ (x y : Bitstring n), getBit (xorBitstring x y) i = xor (getBit x i) (getBit y i) := by ...

-/

/- Algorithms are provided with an infinite sequences of reals in the interval [0,1].
When the init and step functions of the algorithm are called, this inifinte sequence will
be generated uniformly at random. Hence, the random source can be used to implement randomisation.
We can transform such a sequence into other random objects. For example, the function call
'rand_bits_of_rand2 n p rand' creates a bitstring of length n, where each bit is true with 
probability p. You can see that algorithm0 uses this function to sample random bitstrings.

def rand_bits_of_rand2
  (n : PNat)
  (p : ENNReal)
  (rand : (ℕ → Set.Icc (0:ℝ) 1))
  : Bitstring n :=
  bitstring_ofFn (fun i : Fin n => if rand i ≤ p.toReal then true else false)

In another file, we have defined the following, so that we can automatically infer that
rand_bits_of_rand2 is a stronglyMeasurable function using the measurability tactic.

attribute [measurability] rand_bits_of_rand2_stronglyMeasurable

-/

/- Helper to unify ENNReal division with its inverse form, which often helps norm_num. -/

lemma ennreal_inv_unify (n : ℕ) : (1 / (n : ENNReal)) = (n : ENNReal)⁻¹ := by rw [one_div]

/-

Problem classes can be defined using the following structure:

structure FunctionClass (X : Type) [MeasurableSpace X] where
  indexType : Type
  -- The set of problem instances
  Instances : Set indexType
  -- A proof that we have at least one problem instance
  nonempty : Instances.Nonempty
  -- Given a problem instance i, we can obtain an objective function F i : X → ℝ
  F : Instances → X → ℝ
  -- All the objective functions are measurable.
  measurable : ∀ i : Instances, Measurable (F i)

We now define the onemax_class problem class. For every bitstring z of length n,
we have the problem instance f_z(x) = onemax (x xor z). Hence, the function f_z 
has optimum the complement bitstring to x.

-/


abbrev onemax_class (n : PNat) : FunctionClass (Bitstring n) where
  indexType := Bitstring n
  Instances := allBitstrings n
  nonempty := by
    apply Set.nonempty_of_mem
    exact allBitstrings_mem (all_ones_bitstring ↑n)

  F z x := onemax (xorBitstring x z.val)

  measurable := by
    intro _
    exact fun ⦃t⦄ _ => trivial

/- The following lemma characterises the optimal solutions to the onemax_class.
   Informally, bitstringCompl z is the only optimal solution to the problem instance z. -/

lemma onemax_class_optimality (n : PNat) (z : (onemax_class n).Instances) (x : Bitstring n) :

  (∀ y : Bitstring n, ((onemax_class n).F z) y ≤ ((onemax_class n).F z) x) ↔ x = bitstringCompl z  := by

  constructor

  intro h
  have h2: n ≤ onemax (xorBitstring x z.val) := by
    calc
      n = onemax (all_ones_bitstring n) := by exact Eq.symm (onemax_all_ones n)
      _ = onemax (xorBitstring (bitstringCompl z.val) z.val) := by rw[xor_complement]
      _ ≤ onemax (xorBitstring x z.val) := by apply h
  have h3: onemax (xorBitstring x z.val) ≤ n := by apply onemax_ub
  have h4 : onemax (xorBitstring x z.val) = n := by
    exact le_antisymm h3 h2
  have h5: (xorBitstring x z.val) = all_ones_bitstring n := by
    apply (onemax_eq_n_iff n (xorBitstring x z.val)).mp
    apply h4
  have h6: all_ones_bitstring n = (xorBitstring (bitstringCompl z.val) z.val) := by
    rw[xor_complement]
  have h7 : xorBitstring x z.val = xorBitstring (bitstringCompl z.val) z.val := by
    calc
      (xorBitstring x z.val) = all_ones_bitstring n := by exact h5
      _ = (xorBitstring (bitstringCompl z.val) z.val) := by exact h6
  apply xor_bitstring_reduce
  exact h7

  intro h
  simp[h]

  rw[onemax_all_ones n]
  simp[onemax_ub]


    
/-
We now define black box randomised search heuristics (algorithms).
The algorithm does not know which function to optimise, but can make queries to learn
function values of search points. Black box optimisation algorithms are formalised as structure that provides State a type which captures
the state of the algorithm. The function init produces an initial state, and the function step produces the next state from the
current state, randomness, and the function value of the queried search point for the curernt state. Finally, it has a function query
which provides a black box query from the current state.

A blackbox algorithm must implement the following structure

structure BlackBoxAlgorithm (X : Type) [MeasurableSpace X] where

  State : Type
  mState : MeasurableSpace State
  tState : TopologicalSpace State
  pmState : PseudoMetrizableSpace State
  bState : BorelSpace State

  -- Given the state of the algorithm, we can obtain the next oracle query from the algorithm. 
  query : State → X

  -- Create an initial state from a random sequence. 
  init : (ℕ → Set.Icc (0:ℝ) 1) → State

  -- Given a random sequence, the current state and the fitness of the current query, produce the next state.
  step : (ℕ → Set.Icc (0:ℝ) 1) → State → ℝ → State

  ms_query : Measurable query
  ms_init : StronglyMeasurable init
  ms_step : StronglyMeasurable (fun p : (ℕ → Set.Icc (0:ℝ) 1) × State × ℝ => step p.1 p.2.1 p.2.2)

  
We can run an algorithm to create a stochastic process over the state space of the algorithm. 
The following function is defined in a separate file.

def run_black_box_algorithm
  {{X : Type}}
  (f : X → ℝ) [MeasurableSpace X]-- Fitness function
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (bbalg : BlackBoxAlgorithm X)
  (num_steps : ℕ)
  (ω : Ω) : bbalg.State :=
  match num_steps with
  | 0 => bbalg.init (rand 0 ω)
  | t+1 =>
    let state := run_black_box_algorithm f rand bbalg t ω
    bbalg.step (rand (t+1) ω) state (f (bbalg.query state))

 -/

/- We now define a very simple black box algorithm, called algorithm0, which corresponds to 
random search. Notice that we use the measurability tactic to simplify the proof of ms_init. -/ 

abbrev algorithm0 (n:ℕ+) : BlackBoxAlgorithm (Bitstring n) where

  State := ℕ × Bitstring n
  mState := Prod.instMeasurableSpace
  tState := instTopologicalSpaceProd
  pmState := pseudoMetrizableSpace_prod
  bState := Prod.borelSpace

  query state := state.2
  ms_query := by exact measurable_snd

  init rand := (0,rand_bits_of_rand2 n (1/2) rand)

  ms_init := by measurability

  step rand state _ :=
    let t := state.1
    (t+1,rand_bits_of_rand2 n (1/2) rand)

  ms_step := by
    apply StronglyMeasurable.prod_mk
    · refine StronglyMeasurable.add_const ?_ 1
      apply Measurable.stronglyMeasurable
      exact Measurable.comp measurable_fst (Measurable.comp measurable_fst measurable_snd)
    · apply StronglyMeasurable.comp_measurable (rand_bits_of_rand2_stronglyMeasurable n (1/2)) measurable_fst
  












/- As an example, here is a definition of a potential for algorithm0 applied to onemax. -/


def potential0 (n : PNat) : Potential (onemax_class n) (algorithm0 n) where

  g := potential0_fun

  measurable z := by measurability

  nonneg _ _ := by
    simp
    dsimp[potential0_fun]
    split_ifs
    simp
    simp

  ub _ _ := by
    simp
    dsimp[potential0_fun]
    split_ifs
    simp
    simp

  opt := by potential0_fun_opt

theorem potential0_type (n : PNat) :
  (potential0 n : Potential (onemax_class n) (algorithm0 n)) = potential0 n := by
    exact rfl


/- Now, implement a potential function for algorithm1 and prove the trivial theorem to show that the potential has the right type.
-/

{current_definitions}

{current_theorems}

theorem potential1_type (n : PNat) :
  (potential1 n : Potential (onemax_class n) (algorithm1 n)) = potential1 n := by
    sorry

      """
    def names_to_replace(self,t):
        return f"potential{t}_type"

    def expected_definitions(self,t):
        return f"potential{t}"

    def expected_theorems(self,t):
        return f"potential{t}_type"



class FiniteRuntime(AlgSearchProblem):
    
    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)

    def problem_name(self):
        return "FiniteRuntime"

    def initial_definitions(self):
        return """

 /- To prove that the algorithm has finite expected runtime, we will prove that
 with non-zero probability, the algorithm can reach the optimum from any state.
 We express probability of an event using conditional expectation and the indicator 
 function. In particular, we require that  there exists a (p : ENNReal) such that 
 for all iterations t,

(fun x => p.toReal) ≤ᶠ[ae μ] condexp (G t) μ ({ω | (potential n).g z (run_black_box_algorithm (((onemax_class n).F z)) rand (algorithm n) (t + 1) ω) = 0}}.indicator 1)
-/

/- The following helper lemma can be useful to prove measurability of various sets related to your algorithm. -/


lemma measurable_set_rand_bits
  (n : ℕ+) (p : ENNReal) (p_le_one : p ≤ 1)
  (z : (onemax_class n).Instances)
  (u : Bitstring n)
  (hm : ∀t, G t ≤ m0)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  :
  let rand_bits t ω := rand_bits_of_rand2 n p (rand t ω)
  ∀ t : ℕ, MeasurableSet {ω | rand_bits (t + 1) ω = u} := by
  intro rand_bits
  intro t
  have unif_bits : mut_prob_generic μ G n rand_bits p := by
    apply rand_bits_of_rand_is_mut_prob_generic μ G n p p_le_one rand rand_h
  have : Measurable (rand_bits (t + 1)) := ((unif_bits.1 (t+1)).mono (hm (t+1))).measurable
  measurability


lemma potential_adapted [MeasurableSpace X]  [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (P : FunctionClass X)
  (z : P.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential P A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  :
  let f := P.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  Adapted G g := by
  intro f y g
  have adap : Adapted G (run_black_box_algorithm (P.F z) rand A) := by
    apply adap_bbalg fm prob_meas hm filt rand h_rand
    exact P.measurable z
  intro t
  dsimp[g]
  refine my_strongly_meas_comp_general A.State (fun ω => y t ω) ?xm (potential.g z) (potential.measurable z)
  dsimp[y]
  exact StronglyMeasurable.measurable (adap t)

lemma measurable_set_potential_0 [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (bbalg : BlackBoxAlgorithm X)
  (potential : Potential prob bbalg)
  (z : prob.Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  :
  let x t ω := (potential.g z) (run_black_box_algorithm (prob.F z) rand bbalg t ω)
  ∀ t, MeasurableSet {ω | x (t + 1) ω = 0} := by
    intro x t
    apply StronglyMeasurable.measurableSet_eq_fun ?hf ?hg
    have mh: StronglyMeasurable[(G (t + 1))] fun ω => x (t + 1) ω := by
      apply StronglyMeasurable.comp_measurable
      · apply Measurable.stronglyMeasurable
        dsimp[x]
        exact potential.measurable z
      · apply StronglyMeasurable.measurable
        apply adap_bbalg fm prob_meas hm filt rand rand_h
        exact prob.measurable z

    exact StronglyMeasurable.mono mh (hm (t + 1))
    exact stronglyMeasurable_const


/- We now show how to prove that algorithm0 finds the optimum in every iteration
   with non-zero probability.  -/       


lemma my_half_le_one : (2⁻¹ :  ENNReal) ≤ 1 := by
  exact ENNReal.inv_le_one.mpr one_le_two


lemma algorithm0_opt_prob
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)

  :
  let A := algorithm0 n
  let x t ω := ((potential0 n).g z) (run_black_box_algorithm ((onemax_class n).F z) rand A t ω)
  (∀ t : ℕ, (fun _ => (punif_n n).toReal) ≤ᵐ[μ] condexp (G t) μ ({ω | x (t + 1) ω = 0}.indicator 1))
  := by
  intro A x

  have punif_pos : @OfNat.ofNat ℝ 0 (@Zero.toOfNat0 ℝ Real.instZero) < (punif_n n).toReal := by
    dsimp[punif_n]
    simp_all
    refine pow_pos ?H ↑n
    refine toReal_pos ?H.ha₀ ?H.ha_top
    simp_all
    refine inv_ne_top.mpr ?H.ha_top.a
    exact Ne.symm (NeZero.ne' 2)

  intro t
  let rand_bits t ω := rand_bits_of_rand2 n 2⁻¹ (rand t ω)
  have unif_bits : mut_prob_generic μ G n rand_bits 2⁻¹ := by
    apply rand_bits_of_rand_is_mut_prob_generic μ G n 2⁻¹ ?p_le_one rand rand_h
    exact my_half_le_one

  let opt := bitstringCompl z.val
  let e := { ω : Ω | x (t+1) ω = 0 }
  let e' := { ω : Ω | rand_bits (t+1) ω = opt }

  have is_subset : e' ⊆ e := by
    dsimp[e,e']
    intro ω hω
    dsimp[rand_bits] at hω
    dsimp[x,run_black_box_algorithm,potential0]
    --simp[hω]
    dsimp[potential0_fun]
    dsimp[opt] at hω
    --simp
    apply if_pos
    dsimp[algorithm0_step]
    simp[hω]


  calc

    (fun _ => (punif_n n).toReal)

    _ =ᵐ[μ] (fun _ => ∏ _ : Fin n, 2⁻¹) := by
      dsimp[punif_n]
      apply my_ae_eq_of_eq
      intro _
      simp[rewrite_exponents]

    _ =ᵐ[μ] (fun _ => ∏ i : Fin n, if getBit opt i then (2⁻¹ : ENNReal).toReal else 1 - (2⁻¹ : ENNReal).toReal) := by
      refine my_ae_eq_of_eq ?h3
      intro _
      refine Eq.symm (prod_congr rfl ?h3.a)
      intro i _
      simp_all
      split_ifs
      exact rw_inv_two
      rw[rw_inv_two]
      norm_num

    _ =ᵐ[μ] condexp (G t) μ ({ω | rand_bits (t + 1) ω = opt}.indicator 1) := by
      apply unif_bits.2

    _ ≤ᵐ[μ] condexp (G t) μ ({ω | x (t + 1) ω = 0}.indicator 1) := by

      apply  my_condexp_ineq

      apply Integrable.indicator
      apply integrable_const
      apply measurable_set_rand_bits n ((2⁻¹ : ENNReal)) my_half_le_one z opt hm rand rand_h

      apply Integrable.indicator
      apply integrable_const
      apply measurable_set_potential_0 fm hm filt prob_meas (onemax_class n) (algorithm0 n) (potential0 n) z rand rand_h

      apply my_ind_subset_ineq
      exact is_subset



"""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_finite_hitting_time)}        

{current_definitions}

{current_theorems}

/- Now, prove the following theorem, which states that for every iteration t, there 
is a non-zero probability that in the next iteration, the algorithm reaches a potential 0, i.e.,
finds the optimum. 

Note that condexp is the conditional expectation of a random variable:

noncomputable irreducible_def condexp (m : MeasurableSpace α) {{m0 : MeasurableSpace α}}
    (μ : Measure α) (f : α → F') : α → F' :=
  if hm : m ≤ m0 then
    if h : SigmaFinite (μ.trim hm) ∧ Integrable f μ then
      if StronglyMeasurable[m] f then f
      else (@aestronglyMeasurable'_condexpL1 _ _ _ _ _ m m0 μ hm h.1 _).mk
        (@condexpL1 _ _ _ _ _ _ _ hm μ h.1 f)
    else 0
  else 0

 -/

lemma algorithm{t}_opt_prob
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : PNat)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (rand_h : rand_unif2 μ G rand)
  (z : (onemax_class n).Instances) :
    ∃ p : ENNReal, 0 < p.toReal ∧ p.toReal < 1 ∧
    ∀ (t : ℕ),
        (fun x => p.toReal)
        ≤ᶠ[ae μ]
        condexp (G t) μ ({{ω | (potential{t} n).g z (run_black_box_algorithm (((onemax_class n).F z)) rand (algorithm{t} n) (t + 1) ω) = 0}}.indicator 1) := by sorry

      """

    def names_to_replace(self,t):
        return f"algorithm{t}_opt_prob"

    def expected_definitions(self,t):
        return f""

    def expected_theorems(self,t):
        return f"algorithm{t}_opt_prob"


class DriftProblem(AlgSearchProblem):
    
    def __init__(self, llm, restart_id=0):
        super().__init__(llm, restart_id=restart_id)

    def problem_name(self):
        return "DriftProblem"

    def initial_definitions(self):
        return """

/- We will now analyse the drift of the algorithm. We will prove that 
for all problem instances, and in any state, the algorithm has a positive
drift with respect to the potential. First, we show how this can be proved
for algorithm0.

In a separate file, we have defined

def punif_n (n : PNat) : ENNReal := 2⁻¹ ^ (n : ℕ)

-/


lemma punif_n_lt_one' (n : PNat) : (punif_n n).toReal < 1 := by
    dsimp [punif_n]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    refine pow_lt_one (by norm_num) (by norm_num) (PNat.ne_zero n)

def ε0 (n : PNat) := ENNReal.toReal (punif_n n)

lemma eps0_lt_one (n : ℕ+) : ε0 n < 1 := by
  dsimp [ε0]
  exact punif_n_lt_one' n

lemma eps_pos (n : ℕ+) : 0 < ε0 n := by
  dsimp[ε0]
  refine toReal_pos_iff.mpr ?_
  constructor
  exact punif_n_pos n
  refine Ne.lt_top' ?right.h
  exact Ne.symm (punif_n_ne_top n)

lemma meas_set_process_singleton [MeasurableSpace X]  [TopologicalSpace X] [BorelSpace X] [MeasurableSingletonClass X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (A : BlackBoxAlgorithm X)
  (z : prob.Instances)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (u : X)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let x t ω := A.query (y t ω)
  ∀ t, MeasurableSet {ω : Ω| x (t + 1) ω = u} := by
    intro f y x t
    have alg_adapted : Adapted G y := by
      dsimp[y]
      apply adap_bbalg fm prob_meas hm filt rand h_rand f (prob.measurable z) A
    have : Measurable (x (t + 1)) := by
      apply Measurable.comp A.ms_query
      exact (alg_adapted (t + 1)).measurable.mono (hm (t + 1)) le_rfl
    exact this (measurableSet_singleton u)

lemma drift_meas0 [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  MeasurableSet[(G t)] {ω | hitting (fun t ω => (potential.g z) (y t ω)) non_positive 0 N ω ≥ t + 1} := by
  intro f y --g T not_found_opt
  refine IsStoppingTime.measurableSet_gt ?_ t
  apply my_runtime_is_stopping_time
  simp_all
  intro t
  refine meas_to_strongly_meas ((fun t ω => potential.g z (y t ω)) t) ?adap.fm
  apply (potential_adapted fm hm filt prob_meas prob z A potential rand h_rand t).measurable

lemma drift_int_a [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (ε : Real)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1 }
  Integrable ((not_found_opt t) (fun _ => -ε)) μ := by
  intro f y g T not_found_opt
  dsimp[not_found_opt,T,g]
  apply Integrable.indicator
  apply integrable_const
  apply hm t
  apply drift_meas0 fm hm filt prob_meas prob z A potential rand h_rand t

lemma drift_int_b  [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  (fm : IsFiniteMeasure μ)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (prob_meas : IsProbabilityMeasure μ)
  (prob : FunctionClass X)
  (z : prob.Instances)
  (A : BlackBoxAlgorithm X)
  (potential : Potential prob A)
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (t : ℕ)
  :
  let f := prob.F z
  let y := run_black_box_algorithm f rand A
  let g t ω := (potential.g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1 }
  Integrable ((not_found_opt t) ({ω | g (t+1) ω = 0}.indicator (1 : Ω → ℝ))) μ := by
  intro f y g T not_found_opt
  dsimp[not_found_opt,T,g]
  apply Integrable.indicator
  refine Integrable.indicator ?h.h ?hh
  apply integrable_const
  apply measurable_set_potential_0 fm hm filt prob_meas prob A potential z rand h_rand t
  apply hm t
  apply drift_meas0 fm hm filt prob_meas prob z A potential rand h_rand t


theorem algorithm0_onemax_class_drift
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : ℕ+)
  (z : (onemax_class n).Instances)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (N : ℕ)
  :
  let A := algorithm0 n
  let f := (onemax_class n).F z
  let y := run_black_box_algorithm f rand A
  let g t ω := ((potential0 n).g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator { ω | T ω ≥ t+1 }
  (∀ t : ℕ, 0 ≤ᵐ[μ] condexp (G t) μ ((not_found_opt t) (g t - g (t + 1) - fun _ => ε0 n)))
  := by
    let ε := ε0 n
    intro A f y g T not_found_opt t
    let x t ω := A.query (y t ω)
    let g' t := (not_found_opt t) (fun _ => -ε) + (not_found_opt t) ({ω | x (t+1) ω = bitstringCompl z.val}.indicator (1:Ω→ℝ))

    have algorithm0_adapted :
      let y t ω := run_black_box_algorithm ((onemax_class n).F z) rand A t ω
      Adapted G y := by
      apply adap_bbalg fm prob_meas hm filt rand h_rand
      exact fun ⦃t⦄ _ => trivial

    have equiv2 t :  {ω | g t ω = 0} = {ω | x t ω = bitstringCompl ↑z} := by
      ext ω
      dsimp [g, potential0, potential0_fun,x]
      split_ifs <;> simp_all

    have x_equiv : ∀ t, ∀ ω, A.query (y t ω) = x t ω := by
      intro t ω
      exact rfl

    have drift : g' t = (not_found_opt t) (g t - g (t+1)  - (fun _ => ε )) := by
      apply funext
      intro ω
      dsimp[g',g,not_found_opt]
      by_cases h : ω ∈ {ω | T ω ≥ t + 1}

      have h2: t+1 ≤ T ω := by exact h

      have h' : x t ω ≠ bitstringCompl z.val := by
        by_contra opt_at_t

        have h_neg2 : T ω ≤ t := by
          dsimp[T,g]
          apply hitting_le_of_mem2
          dsimp[potential0,potential0_fun]
          dsimp at x_equiv
          rw[x_equiv]
          rw[opt_at_t]
          dsimp[non_positive]
          simp

        have h_neg : T ω < t + 1 := by exact lt_succ_of_le h_neg2
        apply contradictory_inequalities_n (ge_iff_le.mpr h2) h_neg

      simp_rw[Set.indicator_of_mem h]
      simp[h']
      dsimp[Set.indicator]

      apply my_simp_add
      by_cases h2 : x (t + 1) ω = bitstringCompl z.val

      simp_rw[if_pos h2]
      dsimp[potential0,potential0_fun]
      simp_all
      have x_equiv : ∀ t, A.query (y t ω) = x t ω := by intro t; exact rfl
      dsimp at x_equiv
      rw[x_equiv,h2]
      simp

      simp[h2]
      dsimp[potential0,potential0_fun]
      dsimp at x_equiv
      rw[x_equiv (t+1)]
      simp_all
      dsimp[potential0]
      simp_all

    have meas_rs : ∀ t, MeasurableSet {ω | x (t + 1) ω = bitstringCompl z.val} := by
      apply meas_set_process_singleton fm hm filt prob_meas _ A z rand h_rand (bitstringCompl z.val)

    have meas0: MeasurableSet[(G t)] {ω | hitting (fun t ω => if x t ω = bitstringCompl z.val then 0 else 1) non_positive 0 N ω ≥ t + 1} := by
      apply drift_meas0 fm hm filt prob_meas (onemax_class n) z A (potential0 n) rand h_rand t

    have int_a : Integrable ((not_found_opt t) (fun _ => -ε)) μ := by
      exact drift_int_a fm hm filt prob_meas (onemax_class n) z (algorithm0 n) (potential0 n) rand h_rand ε t

    have int_b : Integrable ((not_found_opt t) ({ω | g (t+1) ω = 0}.indicator (1 : Ω → ℝ))) μ := by
      exact drift_int_b fm hm filt prob_meas (onemax_class n) z (algorithm0 n) (potential0 n) rand h_rand t

    calc

      0 =ᵐ[μ] (not_found_opt t) (fun _ => -ε) + (not_found_opt t) (fun _ => ε) := by
        refine Filter.EventuallyEq.symm (my_ae_eq_of_eq ?h4)
        intro ω
        have h1 : (fun _: Ω => -ε) = -(fun _ => ε) := by exact rfl
        have h2: (not_found_opt t (- (fun _ : Ω => ε))) = - (not_found_opt t (fun _ : Ω => ε)) := by apply Set.indicator_neg'
        rw[h1,h2]
        simp[add_left_neg]

      _ ≤ᵐ[μ] (not_found_opt t) (fun _ => -ε) + (not_found_opt t) (condexp (G t) μ ({ω | g (t+1) ω = 0}.indicator (1 :Ω→ℝ) )) := by
        refine Filter.EventuallyLE.add_le_add ?hf3 ?hg3
        apply Filter.EventuallyLE.refl
        apply my_ae_ind_mul
        dsimp[x,y]
        apply algorithm0_opt_prob fm prob_meas n z hm filt rand h_rand

      _ =ᵐ[μ] (not_found_opt t) (fun _ => -ε) + condexp (G t) μ ((not_found_opt t) ({ω | g (t + 1) ω = 0}.indicator (1 : Ω → ℝ))) := by
        apply my_ae_ind_add
        apply EventuallyEq.symm
        apply condexp_meas_smul
        refine Integrable.indicator ?h.H.f_int.h ?h.H.f_int.hs
        apply integrable_const
        measurability
        measurability

      _ =ᵐ[μ] condexp (G t) μ ((not_found_opt t) fun _ => -ε) + condexp (G t) μ ((not_found_opt t) ({ω | g (t + 1) ω = 0}.indicator (1 : Ω → ℝ))) := by
        apply my_ae_ind_add_left
        refine EventuallyEq.symm (my_condexp_of_stronglyMeasurable (not_found_opt t fun _ => -ε) int_a (hm t) ?h.fm)
        measurability

      _ =ᵐ[μ] condexp (G t) μ ((not_found_opt t) (fun _ => -ε) + (not_found_opt t) ({ω | g (t + 1) ω = 0}.indicator (1 : Ω → ℝ))) := by
        apply my_ae_linear_condexp
        apply int_a
        apply int_b

      _ =ᵐ[μ] condexp (G t) μ (g' t) := by
        apply my_condexp_add_h2 ((not_found_opt t fun _ => -ε) + not_found_opt t ({ω | g (t + 1) ω = 0}.indicator 1)) (g' t)
        intro ω
        dsimp[g']
        rw[equiv2 (t+1)]

      _ =ᵐ[μ] condexp (G t) μ ((not_found_opt t) (g t - g (t + 1) - fun _ => ε)) := by rw[drift]


"""

    def create_prompt(self,t, current_definitions, current_theorems):
        return f"""

{self.global_prompt(t,self.step_id_drift)}        

{current_definitions}

{current_theorems}

/- Now, define ε{t}, and prove eps{t}_lt_one, eps{t}_pos, and algorithm{t}_onemax_class_drift
   Following the example in runtime_algorithm0_onemax_class, you might find the lemmas meas_set_process_singleton,
   drift_meas0, drift_int_a, and drift_int_b helpful.

-/


lemma eps{t}_lt_one (n : PNat) : ε{t} n < 1 := by sorry
lemma eps{t}_pos (n : PNat) : 0 < ε{t} n := by sorry

theorem algorithm{t}_onemax_class_drift
  (fm : IsFiniteMeasure μ)
  (prob_meas : IsProbabilityMeasure μ)
  (n : PNat)
  (z : (onemax_class n).Instances)
  (hm : ∀t, G t ≤ m0)
  (filt : ∀t, G t ≤ G (succ t))
  (rand : ℕ → Ω → (ℕ → Set.Icc (0:ℝ) 1))
  (h_rand : rand_unif2 μ G rand)
  (N : ℕ)

  :
  let A := algorithm{t} n
  let f := (onemax_class n).F z
  let y := run_black_box_algorithm f rand A
  let g t ω := ((potential{t} n).g z) (y t ω)
  let T := hitting g non_positive 0 N
  let not_found_opt t := Set.indicator {{ ω | T ω ≥ t+1 }}
  (∀ t : ℕ, 0 ≤ᵐ[μ] condexp (G t) μ ((not_found_opt t) (g t - g (t + 1) - fun _ => ε{t} n)))
  := by sorry

      """

    def names_to_replace(self,t):
        return f"eps{t}_lt_one,eps{t}_pos,algorithm{t}_onemax_class_drift"

    def expected_definitions(self,t):
        return f"ε{t}"

    def expected_theorems(self,t):
        return f"eps{t}_lt_one,eps{t}_pos,algorithm{t}_onemax_class_drift"
        