# Pipeline Problem Files

This directory contains annotated Lean 4 files that define multi-stage LLM search
problems.  Each file is a valid Lean 4 source that also embeds structured comments
understood by `lean_pipeline.py`.  The Python side parses these comments to build a
`ProblemChain` of `LeanStageProblem` instances, one per stage.

---

## File structure

```
<Lean preamble>          -- import statements, open, set_option, variable …

/- @global_prompt        -- optional, appears once before any @stage
…prose…
-/

/- @stage …header… -/   -- opens stage 1
…initial context Lean code…
/- @initial_theorems     -- optional block for theorems shown before the task
…Lean code…
-/
/- @task
…natural-language instructions for the LLM…
-/
…Lean stub declarations with `sorry`…
/- @end_stage -/

/- @stage …header… -/   -- opens stage 2
…
/- @end_stage -/
```

The **preamble** (everything before the first `@stage`) is compiled verbatim as
the Lean header for every LLM response.  It must contain all necessary `import`
and `open` statements.

---

## @stage header fields

```
/- @stage
name:             StageName
problem_name:     Human-readable label   (optional, defaults to name)
expected_defs:    foo, barNEXT           (definitions the LLM must produce)
expected_thms:    myLemmaNEXT            (theorems the LLM must prove)
names_to_replace: foo, barNEXT, old*    (what to remove from the accumulated context)
global_prompt:    no                     (optional; suppress the global prompt for this stage)
-/
```

### `expected_defs` / `expected_thms`

Comma-separated names of declarations that the LLM is expected to output.  These
drive two mechanisms:

1. **Extraction** — after compilation, `list_decls` extracts these declarations
   from the LLM response so they can be accumulated in the context for subsequent
   stages.
2. **Insertion** — during prompt assembly, `list_decls` inserts these declarations
   from the LLM response into the compiled Lean file in place of the stubs.

Names may use `NEXT` / `PREV` placeholders (see below).

### `names_to_replace`

Comma-separated names to **remove** from the accumulated context before compiling
the LLM response.  This prevents "already declared" errors when the LLM redefines
a name from an earlier stage.

Append `*` to a name to make removal **conditional**: the declaration is removed
from the context only if the LLM actually produces a new definition with that name.
This allows a stage to optionally refine an earlier definition without breaking the
pipeline when the LLM leaves it unchanged.

```
names_to_replace: foo, barNEXT*
```

The `*` automatically propagates to `expected_defs` / `expected_thms`:
if `barNEXT` is `*`-marked in `names_to_replace` and also listed in `expected_defs`,
the pipeline treats `barNEXT` as an optional extraction — no error is raised if the
LLM omits it.

### `global_prompt: no`

Add this line to suppress the file-level `@global_prompt` for a particular stage.

---

## @global_prompt

An optional block that appears **once**, before the first `@stage`.  Its text is
prepended to every stage's prompt (unless a stage sets `global_prompt: no`).

Inside the text, `{t}` is replaced by the algorithm-generation index and
`{step_id}` by the current step number.

```
/- @global_prompt
Our problem is to design an algorithm that …
You are currently at STEP {step_id}.
-/
```

The text is rendered as Lean line comments (`-- …`) so that embedded `/-` / `-/`
pairs do not confuse the parser.

---

## @task

Every stage must contain exactly one `@task` block.  Its contents become the
natural-language task description sent to the LLM.  Because the block is a Lean
block comment it is invisible to the elaborator, so you may write `{t}` or other
template syntax freely.

```
/- @task
Define processNEXT and prove processNEXT_increase.
The state type is ProcNEXTState and the step function is processNEXT_step.
-/
```

---

## @initial_theorems

An optional block that appears **before** `@task` inside a stage.  Its Lean code
is provided to the LLM as the `initial_theorems()` context — it is compiled
alongside `initial_definitions()` but kept logically separate for readability.

---

## Lean stubs

Any Lean code appearing **after** `@task` and **before** `@end_stage` is treated
as *stubs* — placeholder declarations with `sorry`.  The stubs appear at the end
of the prompt so the LLM knows the expected signature of each declaration.  They
are replaced by the LLM's actual output during compilation.

```
/- @task … -/

def processNEXT_step (state : ProcNEXTState) : ProcNEXTState := sorry

lemma processNEXT_increase (state : ProcNEXTState) :
    processNEXT_query state < processNEXT_query (processNEXT_step state) := by
  sorry

/- @end_stage -/
```

---

## NEXT / PREV placeholders

Use `NEXT` and `PREV` inside Lean identifiers as templates for the
algorithm-generation index `t`:

| In the file       | At runtime (t = 2) |
|-------------------|--------------------|
| `AlgNEXTState`    | `Alg2State`        |
| `algorithmNEXT_step` | `algorithm2_step` |
| `algorithmPREV_step` | `algorithm1_step` |

Both tokens are valid Lean 4 identifier fragments, so the `.lean` file compiles
cleanly in VS Code while also acting as a Python-side template.  Inside `@task`
prose (which is inside a Lean block comment) you may write the index in any style,
e.g. `algorithm{t}`.

---

## How context accumulates across stages

`ProblemChain` (in `alg_search_problem.py`) manages the sequence of stages:

1. The **preamble** (Lean imports/opens) is constant across all stages.
2. Each stage's `initial_definitions()` code is drawn from the Lean code that
   appears between `@stage` and `@task` in the file.
3. When a stage completes successfully, its extracted declarations become
   `new_sub_definitions` / `new_sub_theorems` for that stage.
4. For each subsequent stage, the accumulated context is built by concatenating
   the `initial_definitions`, the extracted declarations from all prior stages,
   and the current stage's own `initial_definitions`.
5. If a later stage's `names_to_replace` (after `*` resolution) covers every
   declaration from an earlier stage's output, that earlier stage's output is
   omitted from the context to avoid "already declared" conflicts.

`list_decls` (a Lean binary in `leanec4`) does the low-level work of removing
specified declarations from the accumulated context and inserting the LLM's new
declarations at the correct position (immediately before any remaining declarations
that may depend on the replaced ones).

---

## Problem cards (`--problem`)

A card can be written by hand, as described below, or produced from a description in English with
`write_card.sh` at the top of the repository. That script runs `pipeline_problem_card.lean`, a
three-stage pipeline in this directory, and checks the resulting card with Lean; see "Your own
problem" in the README.

A pipeline file can state its obligations against a problem-neutral binding and take the
concrete optimisation problem from a **problem card**, so that targeting a different
problem needs no edit to the pipeline file.

Three regions of the pipeline file are sentinel-delimited:

```
-- @problem_imports_begin  …  -- @problem_imports_end     (in the import block)
-- @problem_binding_begin  …  -- @problem_binding_end     (in the Lean preamble)
-- @problem_facts_begin    …  -- @problem_facts_end       (inside @global_prompt)
```

A card lives in `cards/<name>.lean` and supplies a replacement for each, under a matching
`-- @<section>` header:

```lean
-- @problem_imports
import Leanec4.Problems.LeadingOnes

-- @problem_binding
abbrev problemClass (n : PNat) := leadingones_class n
def problemWitness (n : PNat) : (problemClass n).Instances := …

-- @problem_facts
-- THIS RUN'S PROBLEM IS LEADINGONES. …
```

Run with `--problem leadingones` (a bare name resolves to `cards/<name>.lean` next to the
pipeline file; a path also works). Omitting `--problem` splices nothing and uses the
pipeline file as it stands.

Notes:

* The sentinels delimit the **default** problem's content, not a placeholder, so the
  pipeline file still elaborates standalone in an editor. `cards/onemax.lean` is a
  byte-identical round-trip of `pipeline_optimisation.lean`'s three regions.
* The splice happens before the source is embedded in the checkpoint, so a resumed run
  reuses the problem it started with — `--problem` need not be repeated on resume.
* `@problem_binding` is real Lean, compiled into the preamble of *every* stage. It must
  define `problemClass` (a reducible `abbrev`, so `rfl`/`simp`/`show` see through it) and
  `problemWitness`.
* `@problem_facts` is Lean line comments and becomes the only description of the objective
  the model receives. Anything a stage needs to know about the problem belongs there.
* `NEXT`/`PREV` substitution is applied to the rendered prompt by a blind string replace,
  so avoid those substrings in a card except where you mean the generation index.
* Parsing and splicing live in `lean_pipeline.py`
  (`parse_problem_card` / `apply_problem_card` / `resolve_problem_card`), and every error
  case — missing section, unknown section, missing sentinel region, unresolvable name —
  raises rather than silently producing a half-patched prompt.

---

## Example files

| File | Description |
|------|-------------|
| `pipeline_trivial.lean` | Two-stage example: design a process (stage 1), prove it is slower than a baseline (stage 2). |
| `pipeline_trivial2.lean` | Two-stage example with a `*`-conditional redefinition: define a real-valued variable (stage 1), optionally redefine it and prove a second property (stage 2). |
| `pipeline_example.lean` | Larger example with the full algorithm-search pipeline. |
| `pipeline_compressed_*.lean` | Variants of the full pipeline with stages merged or compressed. |
