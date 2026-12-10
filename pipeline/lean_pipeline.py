# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""
lean_pipeline.py
================
Parse an annotated Lean 4 file and construct a list of :class:`LeanStageProblem`
instances ready to be passed to :class:`ProblemChain`.

See ``Leanec4/problems/README.md`` for a full description of the annotation
format and worked examples.  A brief reference follows.

Annotation syntax
-----------------
A pipeline file is a valid Lean 4 source with structured block comments.
The overall layout is::

    <preamble>          -- imports, open, set_option, variable …

    /- @global_prompt   -- optional; shown before every stage's task
    …prose…
    -/

    /- @stage
    name:             StageName
    problem_name:     Human-readable label  (optional, defaults to name)
    expected_defs:    foo, barNEXT          (definitions the LLM must produce)
    expected_thms:    myLemmaNEXT           (theorems the LLM must prove)
    names_to_replace: foo, barNEXT, old*   (remove from context; * = conditional)
    global_prompt:    no                    (optional; suppress global prompt here)
    handoff:          yes                   (optional; carry this stage's definitions into
                                             the next generation — see below)
    -/

    … Lean context code (shown to the LLM as given background) …

    /- @initial_theorems   -- optional; background theorems for this stage
    … Lean code …
    -/

    /- @task
    … natural-language instructions for the LLM …
    -/

    … Lean stub declarations with sorry …

    /- @end_stage -/

Conditional replacement (``*`` suffix)
---------------------------------------
A name in ``names_to_replace`` suffixed with ``*`` is removed from the
accumulated context **only if** the LLM produces a new definition with that
name.  Without ``*``, removal is unconditional.  Use ``*`` when a stage may
optionally refine an earlier definition::

    names_to_replace: varNEXT, oldThm*

The ``*`` also propagates to ``expected_defs`` / ``expected_thms``: if a name
appears in both ``names_to_replace`` with ``*`` and in ``expected_defs``, it is
treated as an *optional* extraction — no error is raised when the LLM omits it.
This symmetry ensures that the context assembled for subsequent stages is always
consistent regardless of whether the LLM chose to redefine the name.

NEXT / PREV placeholders
-------------------------
Use ``NEXT`` and ``PREV`` inside Lean identifiers as templates for the
algorithm-generation index *t*::

    AlgNEXTState        →  Alg2State       (t = 2)
    algorithmNEXT_step  →  algorithm2_step
    algorithmPREV_step  →  algorithm1_step

Both tokens are valid Lean 4 identifier fragments so the file compiles in VS
Code while acting as a Python template.  Inside ``@task`` prose (a Lean block
comment) you may write the index in any style, e.g. ``algorithm{t}``.

Generational handoff (``handoff: yes``)
---------------------------------------
When generation *t* completes, its successor's Stage 0 is seeded with the previous
generation's design rationale plus the definitions of every stage marked ``handoff: yes``
(assembled by ``collect_generation_handoff`` in ``run_pipeline.py`` and passed as
``prev_stage_definitions``).  Mark a stage when generation *t+1* needs its output:

* the stage defining ``AlgNEXTState`` / ``algorithmNEXT_*`` — so ``algorithmPREV_step``
  resolves at *t+1*, and so the design-lock form can see the step rule it must improve on;
* the stage defining ``εNEXT`` / ``pNEXT`` / ``pjNEXT`` — so ``driftNEXT_beats_driftPREV``,
  which reads ``εPREV n * pPREV n``, typechecks at *t+1*.

Which declarations travel is therefore stated here, in the pipeline file, rather than
inferred from naming conventions by the driver.  At *t = 1* the ``PREV`` constants come
from the library instead (``RandomSearch.lean`` defines ``ε0``, ``p0``, ``pj0``).

Problem cards
-------------
A pipeline file may leave the concrete optimisation problem open, stating its obligations
against a neutral binding (``problemClass`` / ``problemWitness``) instead.  Three regions
are then sentinel-delimited::

    -- @problem_imports_begin  …  -- @problem_imports_end     (in the import block)
    -- @problem_binding_begin  …  -- @problem_binding_end     (in the Lean preamble)
    -- @problem_facts_begin    …  -- @problem_facts_end       (inside @global_prompt)

and a *problem card* (``problems/cards/<name>.lean``) supplies a replacement for each,
under a matching ``-- @<section>`` header.  ``--problem <name>`` selects one;
:func:`apply_problem_card` does the splice.  See ``Leanec4/problems/README.md``.

The sentinels delimit the DEFAULT problem's content rather than a placeholder, so the
pipeline file still elaborates standalone in an editor and omitting ``--problem`` is a
no-op.  The splice is applied where the pipeline file is read from disk, i.e. before the
source is embedded in the checkpoint, so a resumed run keeps its problem.

Notes
-----
* A stage must contain exactly one ``@task`` block.
* ``initial_theorems()`` is empty by default.  Add an optional
  ``@initial_theorems`` block before ``@task`` if background theorems are
  needed for the stage.
* The ``@global_prompt`` block appears once before the first ``@stage``.
  Inside the text, ``{t}`` is replaced by the algorithm-generation index and
  ``{step_id}`` by the current step number.  Per-stage suppression:
  ``global_prompt: no`` in the ``@stage`` header.
"""

from __future__ import annotations

import os
import re
import textwrap
from dataclasses import dataclass, field, replace
from typing import Optional

from alg_search_problem import AlgSearchProblem

# Strips the design-rationale block (Stage 0 prose stored as -- comments) from accumulated
# definitions before formal proving stages see them. The sentinel markers are written by
# AlgSearchProblem.attempt() when it stores a prose stage's output.
_DESIGN_RATIONALE_RE = re.compile(
    r'-- @design_rationale_start\n.*?\n-- @design_rationale_end\n?',
    re.DOTALL,
)

# ---------------------------------------------------------------------------
# Problem cards
# ---------------------------------------------------------------------------
#
# A pipeline file states its obligations against a problem-neutral binding
# (``problemClass`` / ``problemWitness``) plus a prose block describing the concrete
# problem.  Both live between sentinel comments:
#
#     -- @problem_imports_begin  …  -- @problem_imports_end   (in the import block)
#     -- @problem_binding_begin  …  -- @problem_binding_end   (in the Lean preamble)
#     -- @problem_facts_begin    …  -- @problem_facts_end     (inside @global_prompt)
#
# A *problem card* is a small .lean file supplying replacements for those regions,
# each introduced by a ``-- @<section>`` header:
#
#     -- @problem_imports
#     import Leanec4.Problems.LeadingOnes
#
#     -- @problem_binding
#     abbrev problemClass (n : PNat) := leadingones_class n
#     …
#
#     -- @problem_facts
#     -- THIS RUN'S PROBLEM IS LEADINGONES. …
#
# The sentinels in the pipeline file delimit the DEFAULT problem's content rather than
# a placeholder, so the pipeline file still elaborates standalone in an editor and
# running without a card is a no-op.

PROBLEM_CARD_SECTIONS = ("problem_imports", "problem_binding", "problem_facts")


def parse_problem_card(card_source: str) -> dict[str, str]:
    """
    Parse a problem card and return ``{section_name: replacement_text}``.

    Sections are introduced by a ``-- @<name>`` line and run until the next such
    line or end of file.  Unknown section names are an error (they are almost
    always a typo that would otherwise silently do nothing), and every section in
    :data:`PROBLEM_CARD_SECTIONS` must be present.
    """
    header_re = re.compile(r"^--\s*@(\w+)\s*$", re.M)
    matches = list(header_re.finditer(card_source))
    if not matches:
        raise ValueError(
            "problem card contains no '-- @<section>' headers; expected one each of "
            + ", ".join(PROBLEM_CARD_SECTIONS)
        )

    sections: dict[str, str] = {}
    for i, m in enumerate(matches):
        name = m.group(1)
        end = matches[i + 1].start() if i + 1 < len(matches) else len(card_source)
        body = card_source[m.end():end].strip("\n")
        if name not in PROBLEM_CARD_SECTIONS:
            raise ValueError(
                f"problem card has unknown section '@{name}'; expected one of "
                + ", ".join(PROBLEM_CARD_SECTIONS)
            )
        if name in sections:
            raise ValueError(f"problem card has duplicate section '@{name}'")
        sections[name] = body

    missing = [s for s in PROBLEM_CARD_SECTIONS if s not in sections]
    if missing:
        raise ValueError(
            "problem card is missing required section(s): "
            + ", ".join("@" + m for m in missing)
        )
    return sections


def apply_problem_card(pipeline_source: str, card_source: str) -> str:
    """
    Splice *card_source*'s sections into *pipeline_source* and return the result.

    Every sentinel region in the pipeline file is replaced by the corresponding card
    section.  A missing sentinel region is an error: it means the pipeline file predates
    problem cards, and silently proceeding would run the card's problem name against the
    default problem's definitions.
    """
    sections = parse_problem_card(card_source)
    out = pipeline_source
    for name in PROBLEM_CARD_SECTIONS:
        region_re = re.compile(
            rf"(^--\s*@{name}_begin[^\n]*\n)(?:.*?)(^--\s*@{name}_end[^\n]*$)",
            re.S | re.M,
        )
        if not region_re.search(out):
            raise ValueError(
                f"pipeline file has no '-- @{name}_begin' … '-- @{name}_end' region; "
                "it does not support problem cards"
            )
        body = sections[name]
        replacement = (lambda b: lambda m: m.group(1) + (b + "\n" if b else "") + m.group(2))(body)
        out = region_re.sub(replacement, out, count=1)
    return out


def resolve_problem_card(problem: str, pipeline_path: str) -> str:
    """
    Resolve ``--problem`` to a card path.

    Accepts either a path to a card file or a bare name, which is looked up as
    ``<dir of pipeline file>/cards/<name>.lean``.
    """
    if os.path.isfile(problem):
        return problem
    candidate = os.path.join(os.path.dirname(pipeline_path) or ".",
                             "cards", f"{problem}.lean")
    if os.path.isfile(candidate):
        return candidate
    raise FileNotFoundError(
        f"problem card for '{problem}' not found: tried it as a path, and as {candidate}"
    )


def apply_problem_card_file(pipeline_source: str, problem: str, pipeline_path: str) -> tuple[str, str]:
    """
    Read the card named by *problem* and splice it into *pipeline_source*.

    Returns ``(patched_source, card_path)``.
    """
    card_path = resolve_problem_card(problem, pipeline_path)
    with open(card_path, encoding="utf-8") as fh:
        card_source = fh.read()
    return apply_problem_card(pipeline_source, card_source), card_path


# ---------------------------------------------------------------------------
# Data model
# ---------------------------------------------------------------------------

@dataclass
class StageData:
    """All information parsed from one @stage … @end_stage block."""
    name: str                          # identifier, used as problem_name
    problem_name: str                  # human-readable name (defaults to name)
    expected_defs: list[str]           # definition names to extract (may use {t})
    expected_thms: list[str]           # theorem names to extract (may use {t})
    names_to_replace: list[str]        # names to replace in the prompt (may use {t}); a name ending with ``*`` means conditional removal (only if the LLM redefines it)
    initial_lean: str                  # Lean context code (initial_definitions)
    initial_thms_lean: str             # Lean code for initial_theorems (usually "")
    task_text: str                     # natural-language task description
    stubs_lean: str                    # Lean stubs with sorry
    include_global_prompt: bool = True
    select: bool = True                # whether to run selection among passing candidates
    handoff: bool = False              # carry this stage's definitions into the NEXT generation
                                       # (see collect_generation_handoff in run_pipeline.py)


# ---------------------------------------------------------------------------
# Parser
# ---------------------------------------------------------------------------

# Pattern for a complete block comment.  We match lazily so nested /-...-/
# are handled roughly.  Lean 4 nests /- -/ but for our annotation blocks we
# never nest them, so a simple lazy match is fine.
_BLOCK_COMMENT_RE = re.compile(r"/-\s*(.*?)\s*-/", re.DOTALL)

# Matches the opening marker of a stage/task/etc annotation comment
_STAGE_OPEN_RE     = re.compile(r"/-\s*@stage\b(.*?)-/",            re.DOTALL)
_TASK_RE           = re.compile(r"/-\s*@task\b(.*?)-/",             re.DOTALL)
_INIT_THMS_RE      = re.compile(r"/-\s*@initial_theorems\b(.*?)-/", re.DOTALL)
_END_STAGE_RE      = re.compile(r"/-\s*@end_stage\s*-/",            re.DOTALL)


def _parse_header(header_text: str) -> dict[str, str]:
    """
    Parse a simple YAML-like key: value header (one key per line).
    Values may span multiple lines if subsequent lines are indented.
    """
    result: dict[str, str] = {}
    current_key: Optional[str] = None
    for raw_line in header_text.splitlines():
        # Strip a trailing Lean line comment first. Header values are name lists and short
        # flags, never text containing `--`, so this is safe — and without it a perfectly
        # natural `select: false  -- reason` parses as the value "false  -- reason", which
        # every boolean flag below then reads as TRUE. Stripping before the key match also
        # means a whole-line comment collapses to "" and is skipped, instead of being folded
        # into the preceding key as a continuation.
        line = re.sub(r"\s*--.*$", "", raw_line).strip()
        if not line:
            continue
        m = re.match(r"^(\w+)\s*:\s*(.*)", line)
        if m:
            current_key = m.group(1)
            result[current_key] = m.group(2).strip()
        elif current_key:
            # Continuation of previous value
            result[current_key] = result[current_key] + " " + line
    return result


def _split_names(raw: str) -> list[str]:
    """Split a comma/space-separated list of names, stripping whitespace."""
    if not raw:
        return []
    return [n.strip() for n in re.split(r"[,\s]+", raw) if n.strip()]


def parse_lean_preamble(lean_source: str) -> str:
    """
    Return everything in *lean_source* before the first ``@stage`` marker.

    This is the file-level preamble: import statements, ``open`` namespaces,
    ``set_option``, ``variable`` declarations, ``noncomputable section``, etc.
    It is used as the Lean compilation preamble so that the LLM-generated
    code is compiled in the same environment as the pipeline file itself.
    """
    first_stage = _STAGE_OPEN_RE.search(lean_source)
    if first_stage is None:
        return ""
    return lean_source[:first_stage.start()].strip()


def parse_lean_pipeline(lean_source: str) -> list[StageData]:
    """
    Parse *lean_source* and return a list of StageData objects in file order.
    """
    stages: list[StageData] = []

    # Find all @stage blocks
    for stage_match in _STAGE_OPEN_RE.finditer(lean_source):
        stage_start = stage_match.start()
        stage_header_text = stage_match.group(1)

        # Find the matching @end_stage after this @stage
        end_match = _END_STAGE_RE.search(lean_source, stage_match.end())
        if end_match is None:
            raise ValueError(
                f"@stage at position {stage_start} has no matching @end_stage"
            )
        stage_body = lean_source[stage_match.end() : end_match.start()]

        # Parse header
        header = _parse_header(stage_header_text)
        name = header.get("name", "UnnamedStage")
        problem_name = header.get("problem_name", name)
        expected_defs = _split_names(header.get("expected_defs", header.get("expected_def", "")))
        expected_thms = _split_names(header.get("expected_thms", header.get("expected_thm", "")))
        names_to_replace = _split_names(header.get("names_to_replace", header.get("name_to_replace", "")))
        include_global = header.get("global_prompt", "yes").lower() not in ("no", "false", "0")
        select = header.get("select", "true").lower() not in ("no", "false", "0")
        handoff = header.get("handoff", "no").lower() in ("yes", "true", "1")

        # Within the body, locate optional @initial_theorems block and @task block
        init_thms_lean = ""
        init_thms_match = _INIT_THMS_RE.search(stage_body)
        if init_thms_match:
            init_thms_lean = init_thms_match.group(1).strip()

        task_match = _TASK_RE.search(stage_body)
        if task_match is None:
            raise ValueError(
                f"@stage '{name}' has no @task block"
            )

        # initial_lean: everything before @initial_theorems (if present) or @task
        first_special = (init_thms_match or task_match).start()
        initial_lean = stage_body[:first_special].strip()

        # If @initial_theorems came before @task, skip past it for stubs
        task_end = task_match.end()
        task_text = task_match.group(1).strip()

        # stubs: everything after @task block until end of stage body
        stubs_lean = stage_body[task_end:].strip()

        stages.append(StageData(
            name=name,
            problem_name=problem_name,
            expected_defs=expected_defs,
            expected_thms=expected_thms,
            names_to_replace=names_to_replace,
            initial_lean=initial_lean,
            initial_thms_lean=init_thms_lean,
            task_text=task_text,
            stubs_lean=stubs_lean,
            include_global_prompt=include_global,
            select=select,
            handoff=handoff,
        ))

    return stages


def _extract_block_comment_content(lean_source: str, marker_re) -> str:
    """
    Extract the content of a ``/- @marker ... -/`` block using a depth-tracking
    character scan so that nested ``/- -/`` inside the block are handled correctly.

    Returns the text between the end of the opening marker and the matching
    closing ``-/``, stripped of leading/trailing whitespace.  Returns ``""``
    if the marker is not found.
    """
    m = marker_re.search(lean_source)
    if m is None:
        return ""
    # m.end() points just after the @marker word (and any trailing \b chars);
    # we need to find the -/ that closes the outermost /- that started before
    # the marker.  Walk forward tracking depth from the opening /-.
    inner_start = m.end()
    # Find where the /- that contains this marker began so we start at depth 1.
    pos = inner_start
    depth = 1
    while pos < len(lean_source) - 1 and depth > 0:
        if lean_source[pos:pos + 2] == "/-":
            depth += 1
            pos += 2
        elif lean_source[pos:pos + 2] == "-/":
            depth -= 1
            if depth == 0:
                break
            pos += 2
        else:
            pos += 1
    return lean_source[inner_start:pos].strip()


def parse_lean_global_prompt(lean_source: str) -> str:
    """
    Return the text inside the file-level ``/- @global_prompt ... -/`` block,
    or an empty string if none is present.

    The block should appear before the first ``@stage`` marker.  Inside the
    text, ``{t}`` and ``{step_id}`` are substituted at render time by
    :meth:`LeanStageProblem.global_prompt`.

    Uses a depth-tracking scan so nested ``/- -/`` in the block body are
    handled correctly (the regex approach stops at the first ``-/``).
    """
    _GLOBAL_PROMPT_OPEN_RE = re.compile(r"/-\s*@global_prompt\b")
    return _extract_block_comment_content(lean_source, _GLOBAL_PROMPT_OPEN_RE)


def parse_lean_select_prompt(lean_source: str) -> str:
    """
    Return the text inside the file-level ``/- @select_prompt ... -/`` block,
    or an empty string if none is present.

    This text is used as the selection criterion when ``--select-best`` is active:
    it is inserted into the prompt that asks the model to choose among passing
    solutions.  Write it as a single sentence or short paragraph describing what
    makes one solution better than another for *this particular pipeline*.
    """
    _SELECT_PROMPT_OPEN_RE = re.compile(r"/-\s*@select_prompt\b")
    return _extract_block_comment_content(lean_source, _SELECT_PROMPT_OPEN_RE)


def parse_lean_pipeline_file(path: str) -> list[StageData]:
    """Convenience wrapper that reads *path* and calls :func:`parse_lean_pipeline`."""
    with open(path, encoding="utf-8") as fh:
        return parse_lean_pipeline(fh.read())


def parse_lean_preamble_file(path: str) -> str:
    """Convenience wrapper that reads *path* and calls :func:`parse_lean_preamble`."""
    with open(path, encoding="utf-8") as fh:
        return parse_lean_preamble(fh.read())


# ---------------------------------------------------------------------------
# Design-lock extraction helper
# ---------------------------------------------------------------------------

# Labels used in the Stage-0 DesignLock template (and Stage-10a RuntimeDesign).
# Each entry is (field_key, regex matching the header line).
_DESIGN_FIELD_HEADERS: list[tuple[str, str]] = [
    ("state", r"STATE\s+tuple"),
    ("query", r"query\s+expression"),
    ("init",  r"init\s+expression"),
    ("step",  r"step\s+expression"),
]

# Regex for markers that signal the END of the last field we care about.
_DESIGN_STOP_RE = re.compile(
    r"^\s*(?:P[1-9]\s|SPEEDUP|HARD\s+ACCEPTANCE|GUARANTEEING)",
    re.IGNORECASE | re.MULTILINE,
)

# Compiled header pattern (used to find where each field starts and ends).
_DESIGN_HEADER_RE = re.compile(
    "|".join(pat for _, pat in _DESIGN_FIELD_HEADERS),
    re.IGNORECASE,
)


def extract_design_lock_fields(rationale_comment_block: str) -> str | None:
    """Parse a Stage-0 design rationale (stored as ``-- `` line comments) and
    return a compact ``/- ... -/`` block quoting the four key implementation
    fields (state, query, init, step) for injection into the Stage-1 task.

    Returns ``None`` if fewer than two of the expected fields are found.
    """
    # Strip the leading ``-- `` (or ``--``) prefix added when storing prose
    # stage output as Lean line comments.
    plain_lines: list[str] = []
    for line in rationale_comment_block.splitlines():
        if line.startswith("-- "):
            plain_lines.append(line[3:])
        elif line.rstrip() == "--":
            plain_lines.append("")
        else:
            plain_lines.append(line)
    text = "\n".join(plain_lines)

    # Locate each field: record both where the header starts (for bounding the
    # previous field's content) and where the content itself starts (for
    # extracting this field's content).
    field_spans: dict[str, tuple[int, int]] = {}  # key -> (header_start, content_start)
    for key, pat in _DESIGN_FIELD_HEADERS:
        m = re.search(pat, text, re.IGNORECASE)
        if m:
            eol = text.find("\n", m.end())
            content_start = eol + 1 if eol != -1 else m.end()
            field_spans[key] = (m.start(), content_start)

    if len(field_spans) < 2:
        return None

    # Sort by header position.
    ordered = sorted(field_spans.items(), key=lambda kv: kv[1][0])

    extracted: dict[str, str] = {}
    for idx, (key, (hstart, cstart)) in enumerate(ordered):
        # A field's content ends at the HEADER START of the next field (not its
        # content start), ensuring we don't pick up the next header label.
        if idx + 1 < len(ordered):
            next_hstart = ordered[idx + 1][1][0]
            end = next_hstart
            stop_m = _DESIGN_STOP_RE.search(text, cstart)
            if stop_m and stop_m.start() < end:
                end = stop_m.start()
        else:
            stop_m = _DESIGN_STOP_RE.search(text, cstart)
            end = stop_m.start() if stop_m else len(text)
        content = text[cstart:end].strip()
        if content:
            extracted[key] = content

    if len(extracted) < 2:
        return None

    label_names = {
        "state": "STATE tuple  (component order MUST match exactly)",
        "query": "query expression  (MUST use this exact sampling call)",
        "init":  "init expression",
        "step":  "step expression  (MUST NOT simplify — no 1/2 bias allowed)",
    }

    out: list[str] = [
        "/-",
        "⚠ MANDATORY DESIGN LOCK — implement the declarations below using EXACTLY these",
        "expressions.  Do NOT simplify, restructure, or substitute.",
        "  • state component ORDER must match so that query reads the correct component.",
        "  • step MUST use the bias / polarity / learned vector — NOT rand_bits_of_rand2 n (1/2).",
        "  • query MUST match the query expression below.",
        "",
    ]
    for key in ("state", "query", "init", "step"):
        if key in extracted:
            out.append(f"  {label_names[key]}:")
            for fl in extracted[key].splitlines():
                out.append(f"    {fl}")
            out.append("")
    out.append("-/")
    return "\n".join(out)


def _strip_rationale_to_plain_text(rationale_comment_block: str) -> str:
    """Remove the ``-- `` line-comment prefix and the @design_rationale sentinel
    markers from a stored Stage-0 rationale, returning the plain prose."""
    plain_lines: list[str] = []
    for line in rationale_comment_block.splitlines():
        stripped = line.strip()
        if stripped in ("-- @design_rationale_start", "-- @design_rationale_end",
                        "@design_rationale_start", "@design_rationale_end"):
            continue
        if line.startswith("-- "):
            plain_lines.append(line[3:])
        elif stripped == "--":
            plain_lines.append("")
        else:
            plain_lines.append(line)
    return "\n".join(plain_lines).strip()


# Wording of the reminder for prose stages that commit to something other than an algorithm
# design. Keyed by the name of the prose stage; the default wording is in the function below.
_LOCK_INTROS = {
    "ProblemDesign": (
        [
            "⚠ FORMALISATION LOCK — in Stage P0 you committed to the formalisation of the problem",
            "quoted below.  This stage only WRITES IT IN LEAN: the instance type, the admissible set,",
            "the objective and the witness must match it EXACTLY.  Do NOT change the formalisation",
            "here and do not make the problem easier.  If the committed formalisation turns out to be",
            "wrong, say so in your answer instead of silently writing something else.",
        ],
        "----- Stage P0 formalisation (verbatim) -----",
    ),
}


def build_design_lock_reminder(rationale_comment_block: str,
                               prev_stage_name: str | None = None) -> str | None:
    """Build the design-lock reminder injected into the implementation stage.

    ``prev_stage_name`` is the name of the prose stage whose text is carried over; stages listed
    in ``_LOCK_INTROS`` get their own wording and are always quoted verbatim.

    Prefers the compact four-field block from :func:`extract_design_lock_fields`
    (when the model filled the Stage-0 form labels literally).  If that structured
    parse fails — e.g. the model wrote its design in free-form prose / markdown
    instead of the ``STATE tuple:`` / ``query expression:`` … labels — fall back
    to quoting the ENTIRE Stage-0 design verbatim.  This guarantees the committed
    design is never silently dropped from the formal implementation stage's
    prompt (which otherwise tells the model to "implement the design accepted in
    Stage 0" with no design attached).

    Returns ``None`` only when there is no rationale content at all.
    """
    custom = _LOCK_INTROS.get(prev_stage_name or "")
    if custom is None:
        structured = extract_design_lock_fields(rationale_comment_block)
        if structured:
            return structured

    plain = _strip_rationale_to_plain_text(rationale_comment_block)
    if not plain:
        return None

    if custom is not None:
        intro, title = custom
        out = ["/-", *intro, "", title]
        out.extend(f"  {line}" for line in plain.splitlines())
        out.append("-" * len(title))
        out.append("-/")
        return "\n".join(out)

    out: list[str] = [
        "/-",
        "⚠ MANDATORY DESIGN LOCK — in Stage 0 you committed to the algorithm design",
        "quoted below.  This stage only FORMALISES that design: implement the",
        "declarations to match it EXACTLY — the state components and their order, the",
        "query expression, the init expression, and the step / update rule.  Do NOT",
        "redesign, simplify, or substitute a different algorithm here; design happens",
        "in Stage 0, not in this stage.",
        "",
        "----- Stage 0 design (verbatim) -----",
    ]
    out.extend(f"  {line}" for line in plain.splitlines())
    out.append("-------------------------------------")
    out.append("-/")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# AlgSearchProblem subclass generated from a StageData
# ---------------------------------------------------------------------------

class LeanStageProblem(AlgSearchProblem):
    """
    A dynamically-configured AlgSearchProblem whose content is driven by a
    :class:`StageData` object parsed from a Lean file.

    The *t* parameter is the algorithm-generation index (default 1) and is
    substituted for every ``{t}`` placeholder in names, prompts and stubs.
    """

    def __init__(self, llm, stage: StageData, preamble: str = "",
                 global_prompt_text: str = "", t: int = 1, restart_id: int = 0,
                 include_alg_problem_global_prompt: bool = False):
        self._stage = stage
        self._t = t
        self._preamble = preamble
        self._global_prompt_text = global_prompt_text
        self._include_alg_problem_global_prompt = include_alg_problem_global_prompt
        # Populated at runtime by ProblemChain when an informal stage (DesignLock,
        # RuntimeDesign) immediately precedes this formal stage.  When non-empty it
        # is injected between the @task block and the stubs so the model cannot
        # overlook the concrete expressions it must implement.
        self.design_lock_reminder: str = ""
        super().__init__(llm, restart_id=restart_id)

    def lean_preamble(self) -> str:
        return self._preamble

    def global_prompt(self, t: int, step_id: int) -> str:
        if self._global_prompt_text:
            text = (self._global_prompt_text
                    .replace("{t}", str(t))
                    .replace("{step_id}", str(step_id))
                    .replace("NEXT", str(t))
                    .replace("PREV", str(t - 1)))
            # Use line comments so embedded /- -/ in the text don't cause parse errors
            commented = "\n".join(f"-- {line}" for line in text.splitlines())
            return f"\n{commented}\n"
        if self._include_alg_problem_global_prompt:
            return super().global_prompt(t, step_id)
        return ""

    # ------------------------------------------------------------------
    # Helpers
    # ------------------------------------------------------------------

    def _fmt(self, s: str) -> str:
        """Replace ``NEXT`` → self._t and ``PREV`` → self._t - 1 in *s*.

        These tokens are valid Lean 4 identifier fragments, so e.g.
        ``AlgNEXTState`` and ``algorithmNEXT_step`` compile in VS Code while
        also acting as Python-side templates.

        ``PREV`` resolves to the previous algorithm generation (t - 1), which
        is useful when referencing the baseline in stubs or context blocks.
        """
        return s.replace("NEXT", str(self._t)).replace("PREV", str(self._t - 1))

    def _fmt_list(self, lst: list[str]) -> list[str]:
        return [self._fmt(n) for n in lst]

    # ------------------------------------------------------------------
    # AlgSearchProblem interface
    # ------------------------------------------------------------------

    def problem_name(self) -> str:
        return self._stage.problem_name

    def initial_definitions(self) -> str:
        return self._fmt(self._stage.initial_lean)

    def initial_theorems(self) -> str:
        return self._fmt(self._stage.initial_thms_lean)

    def create_prompt(self, t: int, current_definitions: str, current_theorems: str) -> str:
        parts = []

        if self._stage.include_global_prompt:
            step_id = self._infer_step_id()
            gp = self.global_prompt(t, step_id)
            if gp:
                parts.append(gp)

        # Strip design-rationale prose for formal stages (names_to_extract is not None).
        # The Stage 0 output is useful for Gemma's design stages but is noise for the
        # Goedel-Prover: it caused the model to analyse unreachable state-space edge
        # cases instead of following the proof recipe in the @task block.
        # Informal stages (names_to_extract is None) never call create_prompt via
        # prover_inference, so stripping here is safe for all pipeline stages.
        filtered_defs = _DESIGN_RATIONALE_RE.sub('', current_definitions).lstrip('\n')
        parts.append(filtered_defs)
        if current_theorems:
            parts.append(current_theorems)

        task = self._fmt(self._stage.task_text)
        parts.append(f"/- @task\n{task}\n-/")

        if self.design_lock_reminder:
            parts.append(self.design_lock_reminder)

        if self._stage.stubs_lean:
            stubs = self._fmt(self._stage.stubs_lean)
            parts.append(stubs)

        return "\n\n".join(parts)

    def names_to_replace(self, t: int) -> str:
        names = self._fmt_list(self._stage.names_to_replace)
        return ",".join(names) if names else ""

    def _optional_names(self) -> set[str]:
        """Names that are *-marked in names_to_replace — optional for the LLM to provide."""
        return {
            self._fmt(n.rstrip("*"))
            for n in self._stage.names_to_replace
            if n.endswith("*")
        }

    def expected_definitions(self, t: int) -> Optional[str]:
        optional = self._optional_names()
        defs = self._fmt_list(self._stage.expected_defs)
        result = [f"{n}*" if n in optional else n for n in defs]
        return ",".join(result) if result else None

    def expected_theorems(self, t: int) -> Optional[str]:
        optional = self._optional_names()
        thms = self._fmt_list(self._stage.expected_thms)
        result = [f"{n}*" if n in optional else n for n in thms]
        return ",".join(result) if result else None

    def do_select(self, t: int) -> bool:
        return self._stage.select

    def is_handoff_stage(self) -> bool:
        """Whether this stage's definitions are carried into the next generation.

        Declared by ``handoff: yes`` in the ``@stage`` header, so the pipeline file — not
        the driver — decides what crosses a generation boundary.
        """
        return self._stage.handoff

    def names_to_extract(self, t: int) -> Optional[str]:
        # Delegates to the already-filtered expected_definitions / expected_theorems.
        edefs = self.expected_definitions(t)
        ethms = self.expected_theorems(t)
        parts = [p for p in [edefs, ethms] if p]
        return ",".join(parts) if parts else None

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    # Map stage names to step IDs used in global_prompt().
    # You can extend this mapping or override in a subclass.
    _STEP_ID_MAP: dict[str, int] = {
        "ConstructAlgorithmComponents":   1,
        "ConstructRandomised":            2,
        "ConstructCompleteness":          3,
        "ConstructAdaptiveness":          4,
        "ConstructAlgorithmStructure":    5,
        "ConstructPotentialStep1":        6,
        "ConstructPotentialStep2":        7,
        "ConstructFiniteHittingTime":     8,
        "ConstructDrift":                 9,
        # Extended mapping for pipeline_compose_one_step.lean
        "ConstructAlgorithmComponents1a": 1,
        "ConstructAlgorithmComponents1ab": 1,
        "ConstructAlgorithmComponents1b": 1,
        "ConstructAlgorithmComponents2b": 2,
        "ConstructAlgorithmComponents2":  2,
        "ConstructAlgorithmComponents2c": 2,
        "ConstructAlgorithmComponents3":  2,
        "ConstructAlgorithmComponents6":  2,
        "ConstructAlgorithmComponents7":  2,
        "AlgorithmStateSpaceProperties":  3,
        "AlgorithmMeasurability":         4,
        "ConstructPotentialFunOpt":       7,
        "ConstructPotential":             7,
        "FiniteRuntime":                  8,
        "DriftProblem":                   9,
    }

    def _infer_step_id(self) -> int:
        return self._STEP_ID_MAP.get(self._stage.name, 1)


# ---------------------------------------------------------------------------
# Public factory
# ---------------------------------------------------------------------------

def pipeline_from_lean_file(
    lean_path: str,
    llm,
    t: int = 1,
    restart_id: int = 0,
    prev_stage_definitions: str | None = None,
    include_alg_problem_global_prompt: bool = False,
) -> list[LeanStageProblem]:
    """
    Parse *lean_path* and return a list of :class:`LeanStageProblem` instances
    ready to be passed to :class:`ProblemChain`.

    Parameters
    ----------
    lean_path:
        Path to the annotated Lean 4 pipeline file.
    llm:
        The LLMLean instance (or compatible object) to pass to each problem.
    t:
        Algorithm generation index (default 1); ``{t}`` in the Lean file is
        replaced by this value, ``{t-1}`` by t-1.
    restart_id:
        Passed through to every problem's constructor.
    include_alg_problem_global_prompt:
        If True and the lean file has no ``@global_prompt`` block, fall back to
        the hardcoded global prompt from :class:`AlgSearchProblem`.  Default is
        False so that the prompt is fully determined by the lean file.

    Example
    -------
    ::

        from lean_pipeline import pipeline_from_lean_file
        from alg_search_problem import ProblemChain

        problems = pipeline_from_lean_file("pipeline.lean", llm, t=1)
        chain = ProblemChain(llm, problems, restart_id=0)
        while not chain.complete:
            chain.attempt()
    """
    with open(lean_path, encoding="utf-8") as fh:
        source = fh.read()
    return pipeline_from_lean_source(
        source, llm, t=t, restart_id=restart_id,
        prev_stage_definitions=prev_stage_definitions,
        include_alg_problem_global_prompt=include_alg_problem_global_prompt,
    )


def pipeline_from_lean_source(
    source: str,
    llm,
    t: int = 1,
    restart_id: int = 0,
    prev_stage_definitions: str | None = None,
    include_alg_problem_global_prompt: bool = False,
) -> list[LeanStageProblem]:
    """Same as :func:`pipeline_from_lean_file` but takes the Lean source as a string.

    Useful when the pipeline content is embedded in a checkpoint and we want
    to resume without reading from disk.
    """
    preamble = parse_lean_preamble(source)
    global_prompt_text = parse_lean_global_prompt(source)
    select_prompt_text = parse_lean_select_prompt(source)
    stages = parse_lean_pipeline(source)
    if prev_stage_definitions and stages:
        stages[0] = replace(stages[0], initial_lean=prev_stage_definitions)
    if select_prompt_text:
        llm.selection_context = select_prompt_text
    return [
        LeanStageProblem(llm, stage, preamble=preamble,
                         global_prompt_text=global_prompt_text,
                         t=t, restart_id=restart_id,
                         include_alg_problem_global_prompt=include_alg_problem_global_prompt)
        for stage in stages
    ]
