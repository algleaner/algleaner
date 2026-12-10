# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

import argparse
import os
import re
import socket
import subprocess
import sys
import wandb


from llm_lean import *
from llm_backends import (AnthropicBackend, HuggingFaceBackend, MLXBackend, OpenAICompatibleBackend,
                          VLLMCompletionsBackend, HumanInputBackend, HeadlessClaudeBackend,
                          HeadlessAgentBackend)
from lean_utils import *
from alg_search_problem import *
from lean_pipeline import pipeline_from_lean_file, pipeline_from_lean_source
from luby import luby_generator
from checkpoint import (Checkpointer, load_checkpoint, restore_chain_state,
                        wrap_luby_gens_for_counting)


def record_generation(combined, t: int, handoff: str, args, pipeline_path: str,
                      leanec4_rev: str, problem: str | None = None) -> str:
    """Write what generation ``t`` produced to <generation_output_dir>/<run>/generation_<t>/.

    Files: consolidated.lean (preamble + every stage, as pp_code_to_lean would write it),
    accepted_declarations.lean (only the accepted responses), handoff.lean (what generation t+1
    receives), summary.json, and a copy of this generation's prompt logs. Never raises: a failed
    record must not stop the run.
    """
    import json, shutil, datetime
    run_name = getattr(wandb.run, "name", None) or "norun"
    out = os.path.join(args.generation_output_dir, run_name, f"generation_{t}")
    try:
        os.makedirs(out, exist_ok=True)
        consolidated = combined.consolidated_code()
        accepted = combined.accepted_declarations()
        with open(os.path.join(out, "consolidated.lean"), "w", encoding="utf-8") as fh:
            fh.write(consolidated)
        with open(os.path.join(out, "accepted_declarations.lean"), "w", encoding="utf-8") as fh:
            fh.write(accepted)
        with open(os.path.join(out, "handoff.lean"), "w", encoding="utf-8") as fh:
            fh.write(handoff or "")
        stages = []
        for i, prob in enumerate(combined.problems):
            stages.append({
                "index": i,
                "name": getattr(getattr(prob, "_stage", None), "name", None) or str(i),
                "accepted_chars": len((combined.new_sub_definitions[i] or "")
                                      + (combined.new_sub_theorems[i] or "")),
            })
        summary = {
            "generation": t,
            "completed_at": datetime.datetime.now().isoformat(timespec="seconds"),
            "wandb_run_name": run_name,
            "wandb_run_id": getattr(wandb.run, "id", None),
            "pipeline": pipeline_path,
            "problem": problem or args.problem,
            "leanec4_rev": leanec4_rev,
            "num_stages": len(combined.problems),
            "consolidated_lines": consolidated.count("\n") + 1,
            "accepted_lines": accepted.count("\n") + 1,
            "accepted_contains_sorry": "sorry" in accepted,
            "stages": stages,
        }
        with open(os.path.join(out, "summary.json"), "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=1)
        # Copy this generation's prompt logs (generation 1 lives at the run root; skip gen<k>/ dirs).
        logs_root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "prompt_logs", run_name)
        sub = os.environ.get("PROMPT_LOG_SUBDIR", "")
        src = os.path.join(logs_root, sub) if sub else logs_root
        if os.path.isdir(src):
            dst = os.path.join(out, "prompt_logs")
            os.makedirs(dst, exist_ok=True)
            for f in os.listdir(src):
                if os.path.isfile(os.path.join(src, f)):
                    shutil.copy2(os.path.join(src, f), dst)
        print(f"[record] generation {t} recorded in {out}", flush=True)
    except Exception as e:  # never stop the run because of bookkeeping
        print(f"[record] WARNING: could not record generation {t}: {e}", flush=True)
    return out


def collect_generation_handoff(combined, t: int) -> str:
    """Build the Lean text generation ``t`` hands to generation ``t+1``.

    Injected as ``initial_lean`` of the next generation's Stage 0 (see
    ``pipeline_from_lean_source``'s ``prev_stage_definitions``).

    Historically this was just ``new_sub_definitions[0]`` — Stage 0's design-rationale
    comment block — so the successor was asked to improve on an algorithm whose code and
    whose drift constants were both absent from its context.  We keep the rationale (it is
    the prose description of PREV the design-lock form reads) and add the definitions of
    every stage the pipeline file marks ``handoff: yes``.

    The stage bodies need no parsing here: ``new_sub_definitions[i]`` is already the output
    of ``extract_declarations`` (``lake exe list_decls``) over that stage's own
    ``expected_definitions``, so it holds exactly those declarations, delimited by Lean's
    parser.  All this function decides is WHICH stages travel, and that is declared in the
    ``@stage`` header rather than inferred from naming conventions.
    """
    parts: list[str] = []

    # Resolve NEXT/PREV to concrete generation indices BEFORE handing off, mirroring
    # LeanStageProblem._fmt exactly. Two reasons:
    #   * the rationale is free prose written during generation t, where PREV meant t-1 and
    #     NEXT meant t. The successor injects this text and _fmt runs over it AGAIN with its
    #     own t+1, so an unresolved "PREV" would silently come to mean t — off by one. The
    #     Stage-0 design-lock form uses both words in its field labels, so the model's answer
    #     very likely echoes them.
    #   * after this pass the text contains no NEXT/PREV tokens, so the successor's _fmt is a
    #     no-op on it and the substitution stays idempotent across arbitrarily many generations.
    # Standalone prose words become readable names ("PREV" -> "algorithm0"); occurrences
    # embedded in identifiers (algorithmPREV_step, AlgPREVState, εPREV) keep _fmt's bare-digit
    # form. The lookarounds are what separate the two cases: the PREV in "algorithmPREV_step"
    # is not at a word boundary, so the first pass leaves it for the second.
    def _resolve(s: str) -> str:
        s = re.sub(r"(?<![A-Za-z0-9_])NEXT(?![A-Za-z0-9_])", f"algorithm{t}", s)
        s = re.sub(r"(?<![A-Za-z0-9_])PREV(?![A-Za-z0-9_])", f"algorithm{t - 1}", s)
        return s.replace("NEXT", str(t)).replace("PREV", str(t - 1))

    # Stage 0's design rationale: the prose description of PREV, and the only thing that
    # crossed the boundary before this change.
    rationale = (combined.new_sub_definitions[0] or "").strip()
    if rationale:
        parts.append(rationale)

    for i in range(combined.num_problems):
        problem = combined.problems[i]
        if not getattr(problem, "is_handoff_stage", lambda: False)():
            continue
        code = (combined.new_sub_definitions[i] or "").strip()
        if not code:
            print(f"[handoff] WARNING: stage {i} ({problem.problem_name()}) is marked "
                  f"handoff but produced no definitions; generation {t + 1} will not see them.",
                  flush=True)
            continue
        parts.append(f"-- @from_generation_{t}: "
                     f"{problem.expected_definitions(t) or ''}\n{code}")

    return _resolve("\n\n".join(parts))


def attempt_n_steps(llm, n, restart_id, pipeline_source, t=1, prev_defs=None,
                    stall_limit=100, *, chk=None, resume_inner_state=None,
                    outer_state_for_ckpt=None, llm_informal=None):
    """Run up to *n* attempts on a freshly-built ProblemChain.

    ``pipeline_source`` is the **content** of the .lean pipeline file, not a
    path. Passing the content directly lets resume use the version embedded
    in the checkpoint instead of whatever happens to be on disk.

    Aborts early if no completion-level progress is made for ``stall_limit``
    consecutive attempts. Progress is the max ``current_problem`` index ever
    reached — ``current_problem`` itself oscillates on inner-Luby backtracks,
    so the monotone "best level so far" is the signal we watch.

    Checkpointing hooks:
      - If ``chk`` is given, ``chk.maybe_save(...)`` is called after every
        ``combined.attempt()``. The saved state includes ``outer_state_for_ckpt``
        merged with the within-attempt position so resume can continue exactly
        where we stopped.
      - If ``resume_inner_state`` is given, the ProblemChain is built fresh and
        then its mutable state is overwritten from the dict. ``n`` in this
        mode is the *remaining* budget for the resumed attempt.
    """
    print(f"**** ATTEMPTING UP TO {n} STEPS (t={t}, stall_limit={stall_limit}, "
          f"resume={'yes' if resume_inner_state else 'no'})")
    problems = pipeline_from_lean_source(pipeline_source, llm, t=t, restart_id=restart_id,
                                         prev_stage_definitions=prev_defs)
    combined = ProblemChain(llm, problems, restart_id=restart_id, luby_unit=3,
                            llm_informal=llm_informal)
    wrap_luby_gens_for_counting(combined)

    if resume_inner_state is not None:
        restore_chain_state(combined, resume_inner_state["chain"])
        best_level = resume_inner_state.get("best_level", -1)
        steps_since_progress = resume_inner_state.get("steps_since_progress", 0)
    else:
        best_level = -1
        steps_since_progress = 0

    outer_state_for_ckpt = outer_state_for_ckpt or {}

    for i in range(n):
        combined.attempt()
        lvl = getattr(combined, "completion_level",
                      getattr(combined, "current_problem", 0))
        if lvl > best_level:
            best_level = lvl
            steps_since_progress = 0
        else:
            steps_since_progress += 1

        if chk is not None:
            chk.maybe_save(
                combined,
                outer_state={
                    **outer_state_for_ckpt,
                    "n_remaining": n - i - 1,
                    "best_level_attempt": best_level,
                    "steps_since_progress": steps_since_progress,
                },
                current_level=lvl,
            )

        if combined.complete:
            break
        if steps_since_progress >= stall_limit:
            print(f"**** STALL: no level progress in {stall_limit} steps "
                  f"(best={best_level}); aborting attempt for outer restart")
            break
    return combined

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument("--backend", type=str, default="openai",
                        choices=["mlx", "anthropic", "huggingface", "openai", "vllm", "human", "headless",
                                 "headless-lib"],
                        help="LLM backend to use (default: openai). "
                             "'headless' calls the Claude Code CLI (claude -p) once per attempt; "
                             "'headless-lib' drives another agent CLI through the `headless` tool; "
                             "'human' prints each prompt and reads the answer from stdin. "
                             "Use 'vllm' for raw /v1/completions with client-side chat template "
                             "(matches original GoedelProver V2 inference, no default system prompt).")
    parser.add_argument("--model", type=str, default="Goedel-LM/Goedel-Prover-V2-32B",
                        help="Model name or path (backend-specific). "
                             "Defaults: mlx=models/Goedel-Prover-V2-8B-8bit, "
                             "anthropic=claude-sonnet-4-6, "
                             "huggingface=google/gemma-4-E4B-it, "
                             "openai=default")
    parser.add_argument("--openai-base-url", type=str, default="http://localhost:8000/v1",
                        help="Base URL for OpenAI-compatible backend (default: http://localhost:8000/v1)")
    parser.add_argument("--informal-base-url", type=str, default=None,
                        help="Base URL of a second vLLM server used for informal (prose-only) stages. "
                             "If omitted, informal stages use the same backend as formal stages.")
    parser.add_argument("--informal-model", type=str, default="google/gemma-4-27b-it",
                        help="Model name served at --informal-base-url (default: google/gemma-4-27b-it)")
    parser.add_argument("--max-model-len", type=int, default=38000,
                        help="Context window of the formal (Goedel) vLLM server in tokens (default: 38000). "
                             "Used to cap max_new_tokens so prompt + output never exceeds this limit.")
    parser.add_argument("--informal-max-model-len", type=int, default=40960,
                        help="Context window of the informal (Gemma) vLLM server in tokens (default: 40960). "
                             "Used to cap max_new_tokens for prose-only stages.")
    parser.add_argument("--informal-num-samples", type=int, default=1,
                        help="Number of design proposals to generate in informal (prose-only) "
                             "stages such as DesignLock (default: 1). When > 1, the informal model "
                             "generates this many candidate designs and then selects the most promising "
                             "one before passing it to the formal stages.")
    parser.add_argument("--sequential-informal", action="store_true", default=False,
                        help="Generate informal (prose-only) stage samples sequentially rather than "
                             "in parallel (default: off — samples are generated in parallel). "
                             "When enabled, each sample k receives a prompt that includes all k-1 "
                             "previous outputs and asks the model to produce a different output. "
                             "Only affects informal/prose stages; formal stages are unchanged.")
    parser.add_argument("--thinking", action="store_true", default=False,
                        help="Enable thinking mode for MLX backend (default: off)")
    parser.add_argument("--temperature", type=float, default=1.0,
                        help="Sampling temperature for formal stages (default: 1.0)")
    parser.add_argument("--informal-temperature", type=float, default=None,
                        help="Sampling temperature for informal (prose) stages. "
                             "Defaults to --temperature if not set.")
    parser.add_argument("--top-p", type=float, default=0.95,
                        help="Top-p nucleus sampling (default: 0.95)")
    parser.add_argument("--repetition-penalty", type=float, default=1.0,
                        help="Repetition penalty (default: 1.0)")
    parser.add_argument("--no-sample", action="store_true", default=False,
                        help="Disable sampling (greedy decoding)")
    parser.add_argument("--max-tokens", type=int, default=24000,
                        help="Maximum new tokens to generate per formal stage sample (default: 24000). "
                             "HuggingFace+MPS crashes above ~8192 due to the 4 GB tensor limit.")
    parser.add_argument("--informal-max-tokens", type=int, default=6000,
                        help="Maximum new tokens per informal (prose-only) stage sample (default: 6000). "
                             "Design proposals are prose, not Lean code, so they are much shorter than "
                             "formal proofs.")
    parser.add_argument("--lean-timeout", type=int, default=600,
                        help="Hard wall-clock timeout (seconds) per Lean proof check. A watchdog "
                             "SIGKILLs the REPL process group if a check exceeds this — the only "
                             "reliable guard against a non-terminating Lean KERNEL typecheck, which "
                             "set_option maxHeartbeats does NOT bound. Default: 600.")
    parser.add_argument("--reasoning-effort", type=str, default="high",
                        choices=["none", "low", "medium", "high", "xhigh", "max"],
                        help="Reasoning effort for formal (Lean proof) stages. GLM-5.2's chat "
                             "template floors every value except 'high' at 'max'; 'none' disables "
                             "thinking entirely. Default: high.")
    parser.add_argument("--informal-reasoning-effort", type=str, default="high",
                        choices=["none", "low", "medium", "high", "xhigh", "max"],
                        help="Reasoning effort for informal (prose/design) stages. GLM-5.2's chat "
                             "template floors every value except 'high' at 'max', so 'high' is the "
                             "lowest *thinking* level; 'none' disables thinking entirely "
                             "(enable_thinking=False) so the model answers directly. Use 'none' (or a "
                             "larger --informal-max-tokens) if the design stage exhausts its token "
                             "budget mid-thought. Default: high.")
    parser.add_argument("--lean-dir", type=str, default=default_lean_dir(),
                        help="Lean project the proofs are checked against "
                             "(default: $LEAN_PROJECT_DIR, else <repo>/lean)")
    parser.add_argument("--pipeline", type=str,
                        default=os.path.join(default_lean_dir(), "problems", "pipeline_optimisation_v2.lean"),
                        help="Path to the annotated Lean pipeline file")
    parser.add_argument("--problem", type=str, default=None,
                        help="Optimisation problem to target, applied as a 'problem card' that "
                             "replaces the @problem_imports / @problem_binding / @problem_facts "
                             "regions of the pipeline file. Either a bare name, looked up as "
                             "<pipeline dir>/cards/<name>.lean, or a path to a card file. "
                             "Omit to use the pipeline file exactly as it is on disk (which has "
                             "its default problem baked in).")
    parser.add_argument("--max-generations", type=int, default=1,
                        help="Number of generational improvement loops to run (default: 1)")
    parser.add_argument("--luby-unit", type=int, default=200,
                        help="Base unit (in inner-attempt steps) for the outer Luby restart "
                             "sequence (default: 200). The k-th outer attempt is allotted "
                             "luby_k * unit steps where luby_k follows 1,1,2,1,1,2,4,…")
    parser.add_argument("--stall-limit", type=int, default=100,
                        help="Abort an outer attempt early if no completion-level progress "
                             "is made in this many consecutive inner attempts (default: 100). "
                             "Set to 0 to disable stall-based termination and rely only on "
                             "the Luby budget.")
    parser.add_argument("--checkpoint-dir", type=str, default="checkpoints",
                        help="Directory under which checkpoint files are written, "
                             "namespaced by wandb run name (default: ./checkpoints).")
    parser.add_argument("--checkpoint-period-minutes", type=float, default=60.0,
                        help="Save a periodic checkpoint every N minutes in addition to "
                             "new-best-level milestones (default: 60). Set to 0 to disable "
                             "the periodic trigger and rely only on level milestones.")
    parser.add_argument("--resume", type=str, default=None,
                        help="Resume from a checkpoint. Argument may be a directory "
                             "(uses latest.pkl.gz inside) or a specific .pkl.gz file. "
                             "Wandb run id is read from the checkpoint and reattached.")
    parser.add_argument("--reload-pipeline", action="store_true", default=False,
                        help="With --resume: re-read the pipeline from --pipeline (and re-apply the "
                             "problem card: --problem, else the one recorded in the checkpoint) "
                             "instead of using the copy embedded in the checkpoint. Use this to pick "
                             "up a pipeline fix; the stage list must be unchanged.")
    parser.add_argument("--generation-output-dir", type=str, default="results",
                        help="After each completed generation t, write its record (consolidated "
                             "Lean file, accepted declarations, handoff, summary.json) to "
                             "<dir>/<wandb run name>/generation_<t>/ (default: ./results).")
    parser.add_argument("--num-samples", type=int, default=1,
                        help="Number of parallel LLM samples per attempt (pass@k, default: 1)")
    parser.add_argument("--prose", action="store_true", default=False,
                        help="Ask the model to write a proof plan / error analysis before the code "
                             "(default: off — model outputs code directly, saving token budget)")
    parser.add_argument("--select-best", action="store_true", default=False,
                        help="When multiple samples pass Lean, ask the model to select the best one "
                             "(default: off — first correct sample is used). "
                             "Only has an effect when --num-samples > 1. "
                             "When enabled, LLMwithLean._select_best_passing() in llm_lean.py "
                             "is called after parallel Lean compilation: it builds a prompt that "
                             "lists all passing solutions numbered 1..N and asks the model to reply "
                             "with a single integer. The model is told to prefer shorter, cleaner, "
                             "and more idiomatic proofs. The integer is parsed with a regex; on "
                             "parse failure or an out-of-range reply, solution 1 is used as fallback. "
                             "The selection call goes through the same backend and llm_inference() "
                             "path as the proof-generation calls.")
    # ---- headless backend (claude -p, one fresh call per attempt) ----
    parser.add_argument("--claude-bin", type=str, default=None,
                        help="Path to the claude CLI for --backend headless (default: $CLAUDE_BIN or "
                             "'claude' on PATH). A shell alias is not visible to subprocesses.")
    parser.add_argument("--claude-timeout", type=float, default=1700.0,
                        help="Per-call wall-clock timeout (s) for --backend headless. Default 1700 stays "
                             "below llm_lean._LLM_FUTURE_TIMEOUT (1800) so pass@k threads are not leaked.")
    parser.add_argument("--claude-extra-args", type=str, default="",
                        help="Extra flags appended to every claude -p call (shell-quoted string).")
    parser.add_argument("--claude-auth", type=str, default="subscription",
                        choices=["subscription", "inherit"],
                        help="How the claude CLI authenticates. 'inherit' passes the environment "
                             "through unchanged, so the CLI bills ANTHROPIC_API_KEY if it is set and "
                             "uses its own login otherwise. 'subscription' (default) removes "
                             "ANTHROPIC_API_KEY/ANTHROPIC_AUTH_TOKEN from the child environment, so "
                             "calls can never bill an API account by accident.")
    parser.add_argument("--claude-no-safe-mode", action="store_true", default=False,
                        help="Do not pass --safe-mode (lets CLAUDE.md, memory, skills, hooks, MCP load).")
    parser.add_argument("--claude-limit-wait-hours", type=float, default=6.0,
                        help="On a usage limit, sleep and retry for up to this long "
                             "(main-thread calls only) before stopping the run. Default 6.")
    # ---- headless-lib backend (the `headless` tool: pi, codex, gemini, ... ) ----
    parser.add_argument("--headless-agent", type=str, default="pi",
                        choices=["pi", "claude", "codex", "cursor", "gemini", "opencode",
                                 "antigravity"],
                        help="Agent CLI that --backend headless-lib drives through the headless "
                             "tool (default: pi). Needs `npm install -g @roberttlange/headless` "
                             "and `pip install headless-cli`, plus that agent's own CLI.")
    parser.add_argument("--headless-allow", type=str, default="read-only",
                        choices=["read-only", "yolo"],
                        help="Tool permission mode for --backend headless-lib (default: read-only). "
                             "headless always gives the agent SOME tools; read-only narrows pi to "
                             "read,grep,find,ls instead of read,bash,edit,write. There is no "
                             "no-tools mode, unlike --backend headless.")
    parser.add_argument("--headless-bin", type=str, default=None,
                        help="Path to the `headless` executable (default: $HEADLESS_CLI_BIN, "
                             "$HEADLESS_BIN, or 'headless' on PATH).")
    parser.add_argument("--headless-max-cost-usd", type=float, default=None,
                        help="Stop the run once the cost reported by the headless backends reaches "
                             "this many US dollars (default: no limit). The figure is the CLI's own "
                             "estimate, the limit is checked before each call, and it applies to "
                             "this invocation only (a resumed run starts counting from zero).")
    parser.add_argument("--headless-usage-log", type=str, default=None,
                        help="JSONL file for per-call usage of the headless backends (default: "
                             "$HEADLESS_USAGE_LOG, else results/headless_usage_<ts>_<pid>.jsonl).")
    args = parser.parse_args()

    if args.backend == "mlx":
        model = args.model or "models/Goedel-Prover-V2-8B-8bit"
        backend = MLXBackend(model_name=model, enable_thinking=args.thinking)
    elif args.backend == "anthropic":
        # --model defaults to the Goedel-Prover name, so `args.model or ...` never fell back:
        # without an explicit --model this sent "Goedel-LM/Goedel-Prover-V2-32B" to the API.
        model = args.model if args.model != parser.get_default("model") else "claude-sonnet-4-6"
        backend = AnthropicBackend(model_name=model)
    elif args.backend == "huggingface":
        model = args.model or "google/gemma-4-E4B-it"
        backend = HuggingFaceBackend(model_name=model)
    elif args.backend == "openai":
        model = args.model or "default"
        backend = OpenAICompatibleBackend(base_url=args.openai_base_url, model_name=model)
    elif args.backend == "vllm":
        model = args.model or "Goedel-LM/Goedel-Prover-V2-32B"
        backend = VLLMCompletionsBackend(base_url=args.openai_base_url, model_name=model,
                                         reasoning_effort=args.reasoning_effort)
    elif args.backend == "human":
        model = "human"
        backend = HumanInputBackend()
    elif args.backend == "headless":
        if args.model == parser.get_default("model"):
            parser.error("--backend headless needs an explicit --model "
                         "(a Claude Code alias such as 'opus', or a full model ID)")
        model = args.model
        import shlex
        headless_kwargs = dict(
            claude_bin=args.claude_bin,
            timeout_s=args.claude_timeout,
            extra_args=shlex.split(args.claude_extra_args),
            safe_mode=not args.claude_no_safe_mode,
            auth=args.claude_auth,
            usage_log=args.headless_usage_log,
            limit_wait_hours=args.claude_limit_wait_hours,
            max_cost_usd=args.headless_max_cost_usd,
        )
        backend = HeadlessClaudeBackend(model_name=model, effort=args.reasoning_effort,
                                        role="formal", **headless_kwargs)
        # The informal instance shares the formal one's usage log and scratch dir.
        headless_kwargs["usage_log"] = backend.usage_log
        headless_kwargs["work_dir"] = backend.work_dir
    elif args.backend == "headless-lib":
        if args.model == parser.get_default("model"):
            parser.error("--backend headless-lib needs an explicit --model in the form "
                         "<provider>/<model> (headless splits provider/model on the FIRST slash, "
                         "so spell the provider out)")
        model = args.model
        headless_kwargs = dict(
            agent=args.headless_agent,
            allow=args.headless_allow,
            binary=args.headless_bin,
            timeout_s=args.claude_timeout,
            usage_log=args.headless_usage_log,
            limit_wait_hours=args.claude_limit_wait_hours,
            max_cost_usd=args.headless_max_cost_usd,
        )
        backend = HeadlessAgentBackend(model_name=model, effort=args.reasoning_effort,
                                       role="formal", **headless_kwargs)
        headless_kwargs["usage_log"] = backend.usage_log
        headless_kwargs["work_dir"] = backend.work_dir

    llm = LLMwithLean(
        backend=backend,
        max_sampling_tokens=args.max_tokens,
        max_model_len=args.max_model_len,
        temperature=args.temperature,
        top_p=args.top_p,
        repetition_penalty=args.repetition_penalty,
        do_sample=not args.no_sample,
        lean_cwd=args.lean_dir,
        num_samples=args.num_samples,
        prose=args.prose,
        select_best=args.select_best,
        lean_timeout=args.lean_timeout,
    )

    llm_informal = None
    if args.informal_base_url or args.backend in ("human", "headless", "headless-lib"):
        if args.backend == "human":
            informal_backend = HumanInputBackend()
        elif args.backend == "headless-lib":
            informal_backend = HeadlessAgentBackend(model_name=model,
                                                    effort=args.informal_reasoning_effort,
                                                    role="informal", **headless_kwargs)
        elif args.backend == "headless":
            # Same model and harness as the formal stages (as in human mode, where one
            # session answered both), but with --informal-reasoning-effort.
            informal_backend = HeadlessClaudeBackend(model_name=model,
                                                     effort=args.informal_reasoning_effort,
                                                     role="informal", **headless_kwargs)
        else:
            informal_backend = OpenAICompatibleBackend(
                base_url=args.informal_base_url,
                model_name=args.informal_model,
                api_key="EMPTY",
                reasoning_effort=args.informal_reasoning_effort,
            )
        informal_temperature = args.informal_temperature if args.informal_temperature is not None else args.temperature
        llm_informal = LLMwithLean(
            backend=informal_backend,
            max_sampling_tokens=args.informal_max_tokens,
            max_model_len=args.informal_max_model_len,
            temperature=informal_temperature,
            top_p=args.top_p,
            repetition_penalty=args.repetition_penalty,
            do_sample=not args.no_sample,
            lean_cwd=args.lean_dir,
            num_samples=args.informal_num_samples,
            prose=False,
            select_best=(args.informal_num_samples > 1),
            sequential_informal=args.sequential_informal,
            lean_timeout=args.lean_timeout,
        )
        seq_label = ", sequential" if args.sequential_informal else ""
        print(f"[informal] Using {informal_backend!r} for prose-only stages "
              f"({args.informal_num_samples} sample(s)"
              f"{', with selection' if args.informal_num_samples > 1 else ''}{seq_label})")

    leanec4_dir = args.lean_dir
    try:
        leanec4_rev = subprocess.check_output(
            ["git", "-C", leanec4_dir, "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
        ).decode().strip()
    except subprocess.CalledProcessError:
        leanec4_rev = "unknown"
    print(f"[launch] leanec4 git sha: {leanec4_rev}")

    wandb_config = llm.wandb_config() | {
        "pipeline": args.pipeline,
        "problem": args.problem or "(pipeline default)",
        "max_generations": args.max_generations,
        "backend": args.backend,
        "model": model,
        "reasoning_effort": args.reasoning_effort,
        "informal_reasoning_effort": args.informal_reasoning_effort,
        "openai_base_url": args.openai_base_url,
        "leanec4_rev": leanec4_rev,
        "luby_unit": args.luby_unit,
        "stall_limit": args.stall_limit,
    }

    # ---- Load checkpoint (if any) so we can hand the saved wandb run_id to init ----
    resume_state = load_checkpoint(args.resume) if args.resume else None
    wandb_init_kwargs = dict(entity=os.environ.get("WANDB_ENTITY"),
                             project=os.environ.get("WANDB_PROJECT", "algleaner"),
                             config=wandb_config)
    if resume_state is not None:
        saved_run_id = resume_state["outer"].get("wandb_run_id")
        if saved_run_id:
            wandb_init_kwargs.update(id=saved_run_id, resume="must")
            print(f"[resume] reattaching wandb run id={saved_run_id}")
    wandb.init(**wandb_init_kwargs)
    # Offline/disabled wandb runs have no generated name, but checkpoints and prompt logs are
    # stored under the run name. Give such runs a unique local name; a resumed run keeps the
    # name recorded in its checkpoint, so that it continues in the same directories.
    if not wandb.run.name:
        import datetime
        saved_name = ((resume_state or {}).get("meta") or {}).get("wandb_run_name")
        wandb.run.name = saved_name or f"local-{datetime.datetime.now():%Y%m%d-%H%M%S}-{wandb.run.id}"

    from mem_monitor import start_memory_monitor
    start_memory_monitor(interval_seconds=30)

    # ---- Pipeline source: pinned by the checkpoint on resume, else read from disk.
    if resume_state is not None:
        meta = resume_state.get("meta", {})
        pipeline_source = meta.get("pipeline_content")
        if pipeline_source is None:
            # Pre-v2 checkpoints: fall back to whatever's on disk now.
            print("[resume] WARNING: checkpoint has no embedded pipeline; "
                  f"falling back to --pipeline {args.pipeline}")
            with open(args.pipeline, encoding="utf-8") as fh:
                pipeline_source = fh.read()
            pipeline_path_for_meta = args.pipeline
        elif args.reload_pipeline:
            with open(args.pipeline, encoding="utf-8") as fh:
                pipeline_source = fh.read()
            pipeline_path_for_meta = args.pipeline
            problem = args.problem or (meta.get("args_dict") or {}).get("problem")
            if problem:
                from lean_pipeline import apply_problem_card_file
                pipeline_source, card_path = apply_problem_card_file(
                    pipeline_source, problem, args.pipeline)
                print(f"[resume] --reload-pipeline: re-read {args.pipeline} and re-applied "
                      f"problem card {problem} ({card_path})")
            else:
                print(f"[resume] --reload-pipeline: re-read {args.pipeline} (no problem card)")
        else:
            pipeline_path_for_meta = meta.get("pipeline_path", args.pipeline)
            print(f"[resume] using pipeline embedded in checkpoint "
                  f"(original path: {pipeline_path_for_meta}, "
                  f"{len(pipeline_source)} bytes)")
        if meta.get("argv"):
            print(f"[resume] original invocation: {' '.join(meta['argv'])}")
    else:
        with open(args.pipeline, encoding="utf-8") as fh:
            pipeline_source = fh.read()
        pipeline_path_for_meta = args.pipeline
        # Apply the problem card, if one was named. This happens BEFORE the source is
        # embedded in the checkpoint, so a resumed run reuses the same problem without
        # needing --problem again.
        if args.problem:
            from lean_pipeline import apply_problem_card_file
            pipeline_source, card_path = apply_problem_card_file(
                pipeline_source, args.problem, args.pipeline)
            print(f"[launch] problem card applied: {args.problem} ({card_path})")

    # stall_limit=0 means "disabled" — pass a sentinel that no run can hit.
    effective_stall_limit = args.stall_limit if args.stall_limit > 0 else 10**9
    period_seconds = (args.checkpoint_period_minutes * 60.0
                      if args.checkpoint_period_minutes > 0 else float("inf"))

    effective_problem = args.problem or (
        ((resume_state or {}).get("meta") or {}).get("args_dict") or {}).get("problem")
    chk_meta = {
        "pipeline_path": pipeline_path_for_meta,
        "pipeline_content": pipeline_source,
        "argv": list(sys.argv),
        "args_dict": vars(args),
        "leanec4_rev": leanec4_rev,
        "wandb_run_name": wandb.run.name,
    }
    chk = Checkpointer(
        save_dir=args.checkpoint_dir,
        run_name=wandb.run.name,
        period_seconds=period_seconds,
        meta=chk_meta,
        best_level=(resume_state["best_level"] if resume_state else -1),
    )

    # ---- Outer state init: fresh or resumed ----
    if resume_state is not None:
        outer = resume_state["outer"]
        t_start = outer["t"]
        prev_defs = outer["prev_defs"]
        attempt_id = outer["attempt_id"]
        outer_luby_count = outer["outer_luby_count"]
        pending_n = outer["n_remaining"]
        pending_inner_resume = {
            "chain": resume_state["inner"],
            "best_level": outer.get("best_level_attempt", -1),
            "steps_since_progress": outer.get("steps_since_progress", 0),
        }
        print(f"[resume] t={t_start} attempt_id={attempt_id} "
              f"outer_luby_count={outer_luby_count} pending_n={pending_n} "
              f"best_level={chk.best_level}")
    else:
        t_start = 1
        prev_defs = None
        attempt_id = 1
        outer_luby_count = 0
        pending_n = None
        pending_inner_resume = None

    combined = None
    t = t_start
    while t <= args.max_generations:
        # Prompt logs of generation t >= 2 go to prompt_logs/<run>/gen<t>/ (round numbers restart
        # at r0 in every generation and would otherwise overwrite the previous generation's logs).
        os.environ["PROMPT_LOG_SUBDIR"] = "" if t == 1 else f"gen{t}"
        print(f"\n============================== GENERATION t={t} ==============================")
        luby_seq = luby_generator(unit=args.luby_unit)
        # Advance outer luby to the saved position (no-op on a fresh run).
        for _ in range(outer_luby_count):
            next(luby_seq)
        while True:
            if pending_n is not None:
                # Resumed mid-attempt: use saved remaining budget and inner state.
                n = pending_n
                inner_resume = pending_inner_resume
                pending_n = None
                pending_inner_resume = None
            else:
                n = next(luby_seq)
                outer_luby_count += 1
                inner_resume = None

            outer_state_for_ckpt = {
                "t": t,
                "prev_defs": prev_defs,
                "attempt_id": attempt_id,
                "outer_luby_count": outer_luby_count,
                "wandb_run_id": wandb.run.id,
            }
            combined = attempt_n_steps(llm, n, attempt_id, pipeline_source, t=t,
                                       prev_defs=prev_defs,
                                       stall_limit=effective_stall_limit,
                                       chk=chk,
                                       resume_inner_state=inner_resume,
                                       outer_state_for_ckpt=outer_state_for_ckpt,
                                       llm_informal=llm_informal)
            attempt_id += 1
            if combined.complete:
                prev_defs = collect_generation_handoff(combined, t)
                print(f"============================== GENERATION t={t} COMPLETE")
                print(f"Extracted definitions for next generation:\n{prev_defs}")
                record_generation(combined, t, prev_defs, args, pipeline_path_for_meta,
                                  leanec4_rev, problem=effective_problem)
                try:
                    wandb.log({"generation_complete": t})
                except Exception as e:
                    print(f"[wandb] Logging failed (non-fatal): {e}", flush=True)
                # Reset outer luby state for the next generation.
                outer_luby_count = 0
                attempt_id = 1
                # Checkpoint the generation boundary (also resets the level milestones, so the
                # next generation is checkpointed at every new stage). A resume from this
                # checkpoint starts generation t+1 at Stage 0 with this handoff.
                try:
                    chk.save_generation_start(combined, {
                        "t": t + 1,
                        "prev_defs": prev_defs,
                        "attempt_id": 1,
                        "outer_luby_count": 0,
                        "wandb_run_id": wandb.run.id,
                        "n_remaining": None,
                        "best_level_attempt": -1,
                        "steps_since_progress": 0,
                    }, t_next=t + 1)
                except Exception as e:  # never stop the run because of bookkeeping
                    print(f"[ckpt] WARNING: generation-boundary checkpoint failed: {e}", flush=True)
                break
        t += 1

    print("============================== ALL GENERATIONS COMPLETE")
    combined.pp_code_to_lean()
    wandb.finish()
