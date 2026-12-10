# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0


import tempfile
import sys
import os
import subprocess
import threading
import time

class _CountingSemaphore:
    """threading.Semaphore wrapper that also exposes the current in-use count,
    so a monitoring thread can report saturation (see mem_monitor.py)."""

    def __init__(self, value):
        self.cap = value
        self._sem = threading.Semaphore(value)
        self._lock = threading.Lock()
        self._active = 0

    def __enter__(self):
        self._sem.acquire()
        with self._lock:
            self._active += 1
        return self

    def __exit__(self, *exc_info):
        with self._lock:
            self._active -= 1
        self._sem.release()

    @property
    def active(self):
        with self._lock:
            return self._active


# Cap concurrent `lake exe list_decls` processes. Each cold-loads Mathlib
# (~5 GB RSS, ~5s), so this bounds head-node RAM/CPU. With the head node reserved
# for Lean verification (no co-located vLLM), there is ample headroom — measured
# on a live run: 8 processes ≈ 38 GB peak on an 856 GB node, so 24 is comfortable.
# Override via the MAX_LIST_DECLS env var.
MAX_LIST_DECLS = int(os.environ.get("MAX_LIST_DECLS", 24))
_LIST_DECLS_SEM = _CountingSemaphore(MAX_LIST_DECLS)


# --- list_decls duration accounting ---------------------------------------------------
# Each `lake exe list_decls` cold-loads the full Mathlib environment (it only parses, but
# imports Mathlib for its notation — see Leanec4/ListDecls.lean), so at late stages a single
# call is both slow and the dominant head-node RAM consumer. To make that visible we time
# every call. There are THOUSANDS of calls per run, so we do NOT wandb.log per call (that
# would inflate the global step axis and drown the per-attempt metrics); instead we
# accumulate here under a lock and let the pipeline flush aggregates into its existing
# per-attempt wandb.log via pop_list_decls_stats(). Per-call durations still go to stderr.
_LD_STATS_LOCK = threading.Lock()
_LD_STATS = {"count": 0, "total_s": 0.0, "max_s": 0.0,
             "count_extract": 0, "count_combine": 0, "fail_count": 0}


def _record_list_decls_duration(mode, duration_s, ok):
    """Thread-safe: fold one list_decls subprocess duration into the accumulator and
    echo it to stderr. `mode` is 'extract' (2-arg) or 'combine' (4-arg)."""
    with _LD_STATS_LOCK:
        _LD_STATS["count"] += 1
        _LD_STATS["total_s"] += duration_s
        if duration_s > _LD_STATS["max_s"]:
            _LD_STATS["max_s"] = duration_s
        key = f"count_{mode}"
        _LD_STATS[key] = _LD_STATS.get(key, 0) + 1
        if not ok:
            _LD_STATS["fail_count"] += 1
    print(f"[list_decls] {mode} {duration_s:.1f}s ok={ok}", file=sys.stderr, flush=True)


def pop_list_decls_stats():
    """Return list_decls duration aggregates accumulated since the last call, then reset.
    Meant to be merged into the pipeline's per-attempt wandb.log payload. Returns {} when
    no calls have happened, so the caller logs nothing for an empty window."""
    with _LD_STATS_LOCK:
        n = _LD_STATS["count"]
        if n == 0:
            return {}
        stats = {
            "list_decls/count": n,
            "list_decls/total_s": _LD_STATS["total_s"],
            "list_decls/max_s": _LD_STATS["max_s"],
            "list_decls/mean_s": _LD_STATS["total_s"] / n,
            "list_decls/count_extract": _LD_STATS.get("count_extract", 0),
            "list_decls/count_combine": _LD_STATS.get("count_combine", 0),
            "list_decls/fail_count": _LD_STATS["fail_count"],
        }
        for k in _LD_STATS:
            _LD_STATS[k] = 0.0 if isinstance(_LD_STATS[k], float) else 0
        return stats


def default_lean_dir():
    """The Lean project the pipeline checks against: $LEAN_PROJECT_DIR, else <repo>/lean."""
    return os.environ.get("LEAN_PROJECT_DIR") or os.path.normpath(
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean"))


def _tmp_dir(cwd):
    """Put Lean temp files in the workspace tmp/ dir (predictable, easy to clean up)."""
    d = os.path.join(os.path.abspath(cwd), "tmp")
    os.makedirs(d, exist_ok=True)
    return d


def _advance_block_comment_depth(line, depth):
    """Return the Lean block-comment nesting depth at the END of *line*, given the
    depth at its start. `--` only starts a line comment at depth 0; inside `/- … -/`
    the only things that matter are further `/-` (nesting) and `-/`."""
    i, n = 0, len(line)
    while i < n:
        two = line[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/":
            depth = max(0, depth - 1)
            i += 2
        elif depth == 0 and two == "--":
            break
        else:
            i += 1
    return depth


def hoist_imports(code):
    """Move the snippet's top-level `import` lines to the very top of the file.

    Lean itself is happy with comments before the imports, but kimina-lean-server
    is not: its `split_snippet()` treats as the import header only the leading run
    of blank/`import` lines, and STOPS at the first other line — which for our
    pipeline preambles is the opening `/-  PIPELINE OVERVIEW …` comment. The header
    then comes out EMPTY and the imports stay in the body. kimina sends every
    command after a REPL's first one with `env: 0` (i.e. into the already-built
    environment), where Lean rejects imports with

        invalid 'import' command, it must be used in the beginning of the file

    so the first check of a run passes (fresh REPL, no env) and every later check
    that reuses that REPL fails. Hoisting the import block keeps the file
    semantically identical (only comments/blank lines preceded it) while making the
    header extractable on any kimina version — which also re-enables REPL reuse and
    matches the prewarmed pool built by scripts/gen_init_repls.py.

    Only the file prologue is rearranged: the scan stops at the first real command,
    and `import`-looking lines inside comments are left alone.
    """
    lines = code.split("\n")
    depth = 0
    import_lines = []
    for i, line in enumerate(lines):
        depth_at_start = depth
        depth = _advance_block_comment_depth(line, depth)
        if depth_at_start > 0:
            continue                      # inside a block comment
        stripped = line.strip()
        if not stripped or stripped.startswith("--") or stripped.startswith("/-"):
            continue                      # blank line or comment
        if stripped.startswith("import "):
            import_lines.append(i)
            continue
        break                             # first real command — prologue is over

    if not import_lines:
        return code

    hoisted = [lines[i] for i in import_lines]
    seen = set(import_lines)
    rest = [line for i, line in enumerate(lines) if i not in seen]
    return "\n".join(hoisted) + "\n\n" + "\n".join(rest).lstrip("\n")


def _show_parse_error_source(stderr):
    """Add the offending source lines to list_decls' parse errors.

    The errors point into a temporary file that the model never sees, by line and column only.
    Quoting the lines lets it find the place in its own answer. A common case is an error at the
    END of a line: the parser read the following line as a continuation of the expression (for
    example a line that begins with `-`), or the expression is incomplete.
    """
    import re
    out, seen = [], set()
    for line in stderr.splitlines():
        m = re.match(r"^(.*\.lean):(\d+):(\d+): error: (.*)$", line)
        if not m:
            out.append(line)
            continue
        if line in seen:                      # list_decls reports each error twice
            continue
        seen.add(line)
        path, row, col, msg = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
        out.append(f"line {row}, column {col} of the combined file: error: {msg}")
        try:
            with open(path, encoding="utf-8") as fh:
                src = fh.read().split("\n")
        except OSError:
            continue
        lo = max(0, row - 3)
        hi = min(len(src), row + 2)
        for k in range(lo, hi):
            mark = ">>" if k == row - 1 else "  "
            out.append(f"  {mark} {src[k]}")
            if k == row - 1:
                out.append("     " + " " * col + "^ the parser stopped here")
        out.append("  (lines of your answer as they were inserted into the file; an error at the end of a "
                   "line usually means that an expression is incomplete, often because a line that "
                   "begins with an operator such as `-` was read as a continuation of the line above it)")
    return "\n".join(out)


def _check_list_decls_parse_errors(stderr, context):
    """list_decls prints '--- Parse Errors' to stderr but still exits 0, silently
    truncating any declaration whose body failed to parse (e.g. a tactic macro
    like measurable_tuple whose defining import is missing from the input file).
    Treat that as a hard failure: a truncated extraction poisons every later
    stage that receives the declaration as 'already proven'."""
    if stderr and "--- Parse Errors" in stderr:
        raise Exception(
            f"list_decls reported parse errors during {context} — extraction "
            f"would be silently truncated. Check that the input file's imports "
            f"cover every tactic/macro used in the declarations.\nSTDERR:\n"
            f"{_show_parse_error_source(stderr)}")


def extract_declarations(lean_code, decl_names, cwd):
    if not decl_names:
        return ""
    with tempfile.NamedTemporaryFile(mode="w+", delete=False, dir=_tmp_dir(cwd)) as temp:
        temp.write(lean_code)
        temp.flush()
        cmd = ['lake', 'exe', 'list_decls', temp.name, decl_names]
        try:
            with _LIST_DECLS_SEM:
                _t0 = time.perf_counter()
                result = subprocess.run(
                    cmd,
                    cwd=cwd,
                    capture_output=True,
                    text=True,
                    check=True)
                _record_list_decls_duration("extract", time.perf_counter() - _t0, ok=True)
            _check_list_decls_parse_errors(result.stderr, "extract_declarations")
            return result.stdout
        except subprocess.CalledProcessError as e:
            _record_list_decls_duration("extract", time.perf_counter() - _t0, ok=False)
            print("Command failed!")
            print(f"Return Code: {e.returncode}")
            print(f"STDERR: {e.stderr}")
            raise Exception(e.stderr)


def remove_and_insert_declarations(code_to_remove_from,
                                   decls_to_remove,
                                   code_to_insert_from,
                                   decls_to_insert,
                                   cwd):

    prefix = "tmp_"
    try:
        import wandb
        if wandb.run and wandb.run.name:
            safe_name = "".join(c for c in wandb.run.name if c.isalnum() or c in ('-', '_'))
            if safe_name:
                prefix = f"{safe_name}_"
    except ImportError:
        pass

    tmp = _tmp_dir(cwd)
    with tempfile.NamedTemporaryFile(mode="w+", delete=False, prefix=prefix, suffix=".lean", dir=tmp) as temp_remove:
        with tempfile.NamedTemporaryFile(mode="w+", delete=False, prefix=prefix, suffix=".lean", dir=tmp) as temp_insert:
            temp_remove.write(code_to_remove_from)
            temp_remove.flush()
            temp_insert.write(code_to_insert_from)
            temp_insert.flush()
            cmd = ['lake', 'exe', 'list_decls', temp_remove.name,
                   decls_to_remove, temp_insert.name, decls_to_insert]
            print("List_decls command: ", cmd, file=sys.stderr)
            try:
                with _LIST_DECLS_SEM:
                    _t0 = time.perf_counter()
                    result = subprocess.run(
                        cmd,
                        cwd=cwd,
                        capture_output=True,
                        text=True,
                        check=True)
                    _record_list_decls_duration("combine", time.perf_counter() - _t0, ok=True)
                _check_list_decls_parse_errors(result.stderr, "remove_and_insert_declarations")
                return result.stdout
            except subprocess.CalledProcessError as e:
                _record_list_decls_duration("combine", time.perf_counter() - _t0, ok=False)
                print("Command failed!")
                print(f"Return Code: {e.returncode}")
                print(f"STDERR: {e.stderr}")
                raise Exception(e.stderr)
