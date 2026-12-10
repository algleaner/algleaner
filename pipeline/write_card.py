#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Card writer: from an English description of an optimisation problem to a problem card.

Used by write_card.sh, in two steps around a run of lean/problems/pipeline_problem_card.lean:

  prepare   description.txt  ->  an input card: the English text, and no Lean
  assemble  the finished run ->  lean/problems/cards/<name>.lean, checked with Lean

The run in between has a language model commit to a formalisation (Stage P0), write it as five
Lean definitions (P1) and prove five facts about it (P2). `assemble` puts those into the three
sections of an ordinary card and checks that the card compiles in the preamble of the
algorithm-design pipeline, which is where the driver will splice it.

Lean checks that the card is well-typed and that the five facts hold. It cannot check that the
definitions say what the English text meant: read the card before using it.
"""
import argparse
import datetime
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "scripts"))
from verification import assess, assess_live_output, prepare_check, prepare_live_check

WRITER_PIPELINE = os.path.join(REPO, "lean", "problems", "pipeline_problem_card.lean")
DESIGN_PIPELINE = os.path.join(REPO, "lean", "problems", "pipeline_optimisation_v2.lean")
LEAN_DIR = os.path.join(REPO, "lean")

# What a card from the writer may use beyond the imports of the design pipeline.
CARD_IMPORTS = [
    "import Leanec4.Common",
    "import Leanec4.Mutation",
    "import Mathlib.Data.Finset.Card",
    "import Mathlib.Data.Real.Basic",
    "import Mathlib.Order.Bounds.Basic",
]
DEFS = ["ProblemIndex", "problemInstanceSet", "problemF", "problemClass", "problemWitness"]
THMS = ["problem_F_nonconstant", "problem_no_constant_optimum", "problem_instances_differ",
        "problem_optimum_exists", "problem_witness_intermediate"]

# The five facts as the design pipeline's model is told about them. The statements are the ones
# pinned by the guards of Stage P2, so they do not depend on what the model wrote.
FACT_STATEMENTS = """\
theorem problem_F_nonconstant (n : PNat) (hn : 2 ≤ n) :
    ∀ z : (problemClass n).Instances, ∃ x y : Bitstring n,
      (problemClass n).F z x ≠ (problemClass n).F z y
theorem problem_no_constant_optimum (n : PNat) (hn : 2 ≤ n) :
    ∀ x : Bitstring n, ∃ z : (problemClass n).Instances,
      ¬ (∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x)
theorem problem_instances_differ (n : PNat) (hn : 2 ≤ n) :
    ∃ (z₁ z₂ : (problemClass n).Instances) (x : Bitstring n),
      (problemClass n).F z₁ x ≠ (problemClass n).F z₂ x
theorem problem_optimum_exists (n : PNat) :
    ∀ z : (problemClass n).Instances, ∃ x : Bitstring n,
      ∀ y : Bitstring n, (problemClass n).F z y ≤ (problemClass n).F z x
theorem problem_witness_intermediate (n : PNat) (hn : 2 ≤ n) :
    ∃ x : Bitstring n,
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) x
          < (problemClass n).F (problemWitness n) y) ∧
      (∃ y : Bitstring n, (problemClass n).F (problemWitness n) y
          < (problemClass n).F (problemWitness n) x)"""

PRELUDE_SIGNATURES = """\
lemma onemax_le_sub_one_of_getBit_false {n : PNat} (x : Bitstring n) (v : Fin n)
    (hv : getBit x v = false) : onemax x ≤ (n : ℝ) - 1
lemma onemax_eq_zero_iff {n : PNat} (x : Bitstring n) : onemax x = 0 ↔ x = all_zeros_bitstring n
lemma onemax_flipBit_split {n : PNat} (x : Bitstring n) (i : Fin n) :
    onemax (flipBit x i) - onemax x = bool_to_real (!getBit x i) - bool_to_real (getBit x i)
lemma onemax_flipBit_of_false {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = false) : onemax (flipBit x i) = onemax x + 1
lemma onemax_flipBit_of_true {n : PNat} (x : Bitstring n) (i : Fin n)
    (h : getBit x i = true) : onemax (flipBit x i) = onemax x - 1"""


def die(msg: str):
    print(f"write_card: ERROR: {msg}", file=sys.stderr)
    sys.exit(1)


def read(path: str) -> str:
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def comment(text: str, indent: str = "") -> str:
    """`text` as Lean line comments."""
    return "\n".join(("-- " + indent + line).rstrip() for line in text.split("\n"))


def clean_description(text: str) -> str:
    """The description as it can safely sit inside a Lean comment and a prompt.

    Three things would otherwise go wrong. A comment delimiter in the text would end the comment
    block that holds the prompt. A line of the form `@word` would be read as a section marker of
    the card. And the driver replaces the upper-case strings NEXT and PREV in every prompt by
    generation numbers, which would garble words such as PREVIOUS.
    """
    text = text.replace("\r\n", "\n").replace("\t", "    ").strip("\n")
    if not text.strip():
        die("the description is empty")
    text = text.replace("/-", "/ -").replace("-/", "- /")
    lines = []
    for line in text.split("\n"):
        line = line.rstrip()
        if re.fullmatch(r"\s*@\w+", line):
            line = line.replace("@", "(at) ", 1)
        lines.append(line)
    text = "\n".join(lines)
    garbled = sorted(set(re.findall(r"\w*(?:NEXT|PREV)\w*", text)))
    if garbled:
        for word in garbled:
            text = text.replace(word, word.capitalize())
        print(f"write_card: note: wrote {', '.join(garbled)} with a capital letter only, because "
              "the driver replaces upper-case NEXT and PREV in prompts.", file=sys.stderr)
    return text


def region(text: str, begin: str, end: str, which: int = 0) -> str:
    """The text between the `which`-th line equal to `begin` and the following line `end`."""
    lines = text.split("\n")
    starts = [i for i, line in enumerate(lines) if line.strip() == begin]
    if which >= len(starts):
        die(f"marker {begin!r} (occurrence {which + 1}) not found in {WRITER_PIPELINE}")
    i = starts[which]
    for j in range(i + 1, len(lines)):
        if lines[j].strip() == end:
            return "\n".join(lines[i + 1:j]).strip("\n")
    die(f"marker {end!r} not found after {begin!r} in {WRITER_PIPELINE}")


# ------------------------------------------------------------------------------------ prepare
def prepare(args):
    desc = clean_description(read(args.description))
    card = f"""/- Input for the card writer (lean/problems/pipeline_problem_card.lean).
   The problem in English and no Lean: Stage P1 of that pipeline writes the definitions.
   Made by pipeline/write_card.py from {os.path.basename(args.description)}. Not a card for the design pipelines. -/

-- @problem_imports
{chr(10).join(CARD_IMPORTS)}

-- @problem_binding
-- (empty: the model writes the definitions at Stage P1)

-- @problem_facts
{comment(desc)}
"""
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as fh:
        fh.write(card)
    from lean_pipeline import apply_problem_card
    apply_problem_card(read(WRITER_PIPELINE), card)                       # fails loudly if malformed
    print(f"write_card: input card written to {os.path.relpath(args.out, REPO)} "
          f"({len(desc.split())} words of description)")


# ----------------------------------------------------------------------------------- assemble
def newest_generation(runs_dir: str) -> str:
    found = []
    for run in os.listdir(runs_dir) if os.path.isdir(runs_dir) else []:
        gen = os.path.join(runs_dir, run, "generation_1")
        if os.path.isfile(os.path.join(gen, "accepted_declarations.lean")):
            found.append((os.path.getmtime(os.path.join(gen, "accepted_declarations.lean")), gen))
    if not found:
        die(f"no finished run under {runs_dir}. The pipeline did not get through Stage P2, so there "
            "is nothing to make a card from. If the run was interrupted, resume it with "
            "RESUME=checkpoints/<run-name> and the same command.")
    return max(found)[1]


def split_stages(accepted: str) -> dict:
    parts = re.split(r"^-- =+ Stage (\d+) =+\s*$", accepted, flags=re.M)
    return {int(parts[i]): parts[i + 1].strip("\n") for i in range(1, len(parts) - 1, 2)}


def strip_comments(lean: str) -> str:
    lean = re.sub(r"/-.*?-/", "", lean, flags=re.S)
    return re.sub(r"--[^\n]*", "", lean)


_RATIONALE_MARKER = re.compile(r"^\s*(--\s*)*@design_rationale_(start|end)\s*$")
_SECTION_LINE = re.compile(r"^--\s*@(\w+)\s*$")       # what the driver reads as a card section


def plain_rationale(block: str) -> str:
    """The prose of Stage P0, without the driver's comment prefix and marker lines.

    A model sometimes wraps its prose in a code fence, comments every line a second time, or
    repeats the driver's marker lines; all of that is undone here.
    """
    def uncomment(lines):
        return [l[3:] if l.startswith("-- ") else ("" if l.strip() == "--" else l) for l in lines]

    lines = [l for l in uncomment(block.split("\n")) if not _RATIONALE_MARKER.match(l)]
    body = [k for k, l in enumerate(lines) if l.strip()]
    if len(body) >= 2 and lines[body[0]].strip().startswith("```") and lines[body[-1]].strip() == "```":
        lines = lines[body[0] + 1:body[-1]]
    nonempty = [l for l in lines if l.strip()]
    if nonempty and all(l.startswith("--") for l in nonempty):
        lines = uncomment(lines)
    lines = [l for l in lines if not _RATIONALE_MARKER.match(l)]
    return "\n".join(lines).strip("\n")


def no_section_lines(lean: str) -> str:
    """Comment lines of the form `-- @word` would be read as card sections: reword them."""
    return "\n".join(l.replace("@", "(at) ", 1) if _SECTION_LINE.match(l) else l for l in lean.split("\n"))


def build_card(name, description, rationale, defs, thms, prelude, source, model, run_name) -> str:
    today = datetime.date.today().isoformat()
    # indented, so that no line of the model's prose can start a card section
    safe_rationale = "\n".join(("  " + l).rstrip() for l in
                               rationale.replace("/-", "/ -").replace("-/", "- /").split("\n"))
    defs, thms = no_section_lines(defs), no_section_lines(thms)
    header = f"""/-
  PROBLEM CARD — {name}.

  WRITTEN BY A LANGUAGE MODEL FROM AN ENGLISH DESCRIPTION, with ./write_card.sh ({today};
  description: {source}; model: {model}; run: {run_name}).

  READ THIS CARD BEFORE YOU USE IT. Lean has checked that the definitions below are well-typed,
  that the five `problem_*` theorems hold for them, and that the card compiles in the preamble of
  pipeline_optimisation_v2.lean. Lean has NOT checked, and cannot check, that the definitions say
  what the English description meant. Every runtime bound proved with this card holds for the
  problem as defined here. Compare the description in @problem_facts with the five definitions
  in @problem_binding; the model's own account of its choices is quoted at the end of this
  comment.

  Sections, as in every card: @problem_imports and @problem_binding are Lean, compiled into the
  preamble of every stage; @problem_facts is the text the algorithm-designing model is given.
  ⚠ The driver replaces the upper-case strings NEXT and PREV in prompts by generation numbers.

  ── The model's formalisation rationale (Stage P0), verbatim; prose, checked by nobody ──

{safe_rationale}
-/
"""
    binding = f"""-- @problem_binding
-- Generic facts about `Bitstring n` and `onemax` (the same in every card from the writer).
{prelude}

-- The problem: five definitions written by the model (Stage P1).
{defs}

-- Facts about the problem, proved by the model (Stage P2). Their statements are fixed by the
-- writer; see @problem_facts.
{thms}
"""
    facts = f"""-- @problem_facts
-- THIS RUN'S PROBLEM, AS IT WAS DESCRIBED IN ENGLISH:
--
{comment(description, "    ")}
--
-- ITS FORMALISATION. Written by a language model from the description above and checked by Lean.
-- These five declarations are in the Lean preamble, so the names are always in scope:
--
{comment(defs, "    ")}
--
-- `problemClass` is an `abbrev` assembled from the three definitions before it, so
-- `(problemClass n).F z x` is DEFINITIONALLY `problemF n z.val x`: `rfl`, `show` and
-- `simp [problemClass]` all see through it. `problemWitness n` is one concrete instance.
--
-- FACTS AVAILABLE ABOUT THIS OBJECTIVE. All five are proved in the preamble; use them by name.
--
{comment(FACT_STATEMENTS, "    ")}
--
--  · `problem_optimum_exists` gives a fitness-maximal point on every instance.
--  · `problem_witness_intermediate` is a search point of strictly intermediate fitness on
--    `problemWitness n`: the fact Stage 9d needs.
--  · The other three say that the class is not degenerate: the objective is not constant, no
--    single bitstring is optimal for every instance, and two instances differ somewhere.
-- NOTHING ELSE IS GIVEN ABOUT THIS OBJECTIVE: no range, no closed form for the optimum, no
-- statement about how it responds to a bit flip. A proof that needs such a fact has to state and
-- prove it from the five definitions above.
--
-- GENERIC BITSTRING FACTS, also in the preamble:
--
{comment(PRELUDE_SIGNATURES, "    ")}
"""
    imports = "-- @problem_imports\n" + "\n".join(CARD_IMPORTS) + "\n"
    return header + "\n" + imports + "\n" + binding + "\n" + facts


def lean_check(card_text: str, check_path: str) -> tuple[bool, str]:
    """Compile the card where the design pipeline puts it, with the writer's guards behind it."""
    from lean_pipeline import apply_problem_card
    writer = read(WRITER_PIPELINE)
    spliced = apply_problem_card(read(DESIGN_PIPELINE), card_text)
    lines = spliced.split("\n")
    end = [i for i, line in enumerate(lines) if line.startswith("-- @problem_binding_end")]
    if not end:
        die("no @problem_binding_end in the design pipeline")
    guards = region(writer, "-- [guards: begin]", "-- [guards: end]", 0) + "\n\n" + \
        region(writer, "-- [guards: begin]", "-- [guards: end]", 1)
    check = "\n".join(lines[:end[0] + 1]) + f"""

-- ===== card writer: checks appended to the preamble of the design pipeline =====
{guards}

"""
    expectation = {"path": os.path.abspath(check_path), "runtime_proof": "proved",
                   "runtime_theorem": THMS[0], "additional_theorems": THMS[1:]}
    check, presence_nonce = prepare_check(check, expectation)
    check, live_nonce = prepare_live_check(check)
    with open(check_path, "w", encoding="utf-8") as fh:
        fh.write(check)
    try:
        proc = subprocess.run(["lake", "env", "lean", os.path.abspath(check_path)], cwd=LEAN_DIR,
                              capture_output=True, text=True, timeout=1800)
    except FileNotFoundError:
        die("`lake` not found: install elan and run scripts/setup_lean.sh")
    except subprocess.TimeoutExpired:
        return False, "Lean card check timed out"
    out = proc.stdout + proc.stderr
    problems, _ = assess_live_output(out, live_nonce)
    if proc.returncode:
        problems.append(f"Lean exited with code {proc.returncode}")
    if re.search(r": error", out):
        problems.append("Lean reports errors")
    result = assess(expectation, out, presence_nonce, errors=problems,
                    sorry_warnings=len(re.findall(r"warning: declaration uses 'sorry'", out)))
    return result["status"] == "VERIFIED", ("; ".join(result["reasons"]) + "\n" + out
                                            if result["reasons"] else out)


def assemble(args):
    gen = newest_generation(args.runs)
    run_name = os.path.basename(os.path.dirname(gen))
    stages = split_stages(read(os.path.join(gen, "accepted_declarations.lean")))
    if sorted(stages) != [0, 1, 2]:
        die(f"expected the accepted output of three stages in {gen}, found stages {sorted(stages)}")
    rationale, defs, thms = plain_rationale(stages[0]), stages[1].strip(), stages[2].strip()
    for n in DEFS:
        if not re.search(rf"\b(def|abbrev)\s+{n}\b", strip_comments(defs)):
            die(f"the run did not define `{n}`")
    for n in THMS:
        if not re.search(rf"\b(theorem|lemma)\s+{n}\b", strip_comments(thms)):
            die(f"the run did not prove `{n}`")
    garbled = sorted(set(re.findall(r"\w*(?:NEXT|PREV)\w*", defs + "\n" + thms)))
    if garbled:
        die("the model's Lean contains " + ", ".join(garbled) + ". The driver replaces upper-case "
            "NEXT and PREV in prompts, so the design pipeline would see different text. Rename by "
            "hand in " + os.path.join(gen, "accepted_declarations.lean") + " and assemble again.")

    writer = read(WRITER_PIPELINE)
    prelude = region(writer, "-- [card prelude: begin]", "-- [card prelude: end]")
    description = clean_description(read(args.description))
    card = build_card(args.name, description, rationale, defs, thms, prelude,
                      os.path.basename(args.description), args.model or "not recorded", run_name)

    from lean_pipeline import parse_problem_card
    try:
        parse_problem_card(card)
    except ValueError as e:
        die(f"the assembled card is not a well-formed card: {e}")

    check_path = os.path.join(os.path.dirname(gen), "card_check.lean")
    print("write_card: checking the card in the preamble of "
          f"{os.path.relpath(DESIGN_PIPELINE, REPO)} with Lean ...", flush=True)
    ok, report = lean_check(card, check_path)
    with open(os.path.join(os.path.dirname(gen), "card_check.log"), "w", encoding="utf-8") as fh:
        fh.write(report)
    if not ok:
        rejected = os.path.join(os.path.dirname(gen), f"{args.name}.rejected.lean")
        with open(rejected, "w", encoding="utf-8") as fh:
            fh.write(card)
        print(report[-3000:], file=sys.stderr)
        die(f"the card does not pass the Lean check. It was NOT installed; see {rejected} and "
            f"{os.path.join(os.path.dirname(gen), 'card_check.log')}")

    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as fh:
        fh.write(card)
    axioms = sorted(set(re.findall(r"depends on axioms: \[([^\]]*)\]", report)))
    rel = os.path.relpath(args.out, REPO)
    print(f"""
write_card: card written to {rel}
  Lean check: passed. The card compiles in the preamble of the design pipeline, the five
  problem_* theorems have the pinned statements, and they depend only on: {'; '.join(axioms) or 'no axioms'}.

  NOT checked: that the definitions mean what your description says. Read the card first:
    {rel}
  It starts with the model's own account of how it read your text, and where it resolved an
  ambiguity. If the formalisation is not what you meant, edit the description and run again.

  Then design an algorithm for it:
    MODEL=<model> PROBLEM={args.name} ./run.sh
""")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("prepare", help="description -> input card for pipeline_problem_card.lean")
    p.add_argument("description")
    p.add_argument("out")
    p.set_defaults(fn=prepare)
    a = sub.add_parser("assemble", help="finished run -> problem card, checked with Lean")
    a.add_argument("--name", required=True)
    a.add_argument("--description", required=True)
    a.add_argument("--runs", required=True, help="the --generation-output-dir of the run")
    a.add_argument("--out", required=True)
    a.add_argument("--model", default="")
    a.set_defaults(fn=assemble)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
