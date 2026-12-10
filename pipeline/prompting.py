# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

# Portions adapted from Goedel-Prover-V2 (Apache-2.0),
# commit 2e9036e118464aa96a8bebaf9f5b9d091aa3585c, src/utils.py.
# Modified for AlgLeaner by Per Kristian Lehre: diagnostic rendering refactored
# into helpers and prompt handling integrated with the staged pipeline.
# Inherited prompt wording, extraction conventions and feedback formatting are
# retained for consistency with the experiments. See the repository's NOTICE
# and LICENSE for attribution and licence terms.

"""Prompts for the formal stages, and Lean errors rendered as feedback for the model.

Three things happen here:

* `get_error_str` turns the messages Lean returned for a candidate into text for the next
  prompt, with each error located in the code by `<error>` ... `</error>` markers;
* `LeanPromptHandler.prover_inference` and `generate_correction_prompt` build the first prompt
  of a stage and the prompt of a correction round;
* `LeanPromptHandler.extract_code` takes the Lean code out of a model response.

The FORMAT of these prompts ("Complete the following Lean 4 code: ...", the wording of the
correction request, the `<error>` markers, the header put in front of extracted code) is the
one used by DeepSeek-Prover-V2 and Goedel-Prover-V2. It is the prompt format of the
open-weight prover used in the paper, and all runs of the paper used it, so it is kept
unchanged.
"""
import re

# With truncation on (`error_thres`), at most this many errors are rendered ...
_MAX_ERRORS = 8
# ... and at most this many lines of an error that spans several lines.
_MAX_SPAN_LINES = 6
# Lines of code shown before the line an error starts on.
_LINES_BEFORE = 4

# Put in front of extracted code. It is the standard file header of the provers named above.
# The driver removes it again (llm_lean.hoist_imports / LLMwithLean.handle) and uses the
# imports of the pipeline file instead; it is kept so that extraction returns what it always did.
_EXTRACTED_CODE_HEADER = ("import Mathlib\nimport Aesop\n\nset_option maxHeartbeats 0\n\n"
                          "open BigOperators Real Nat Topology Rat\n\n")

# Fenced code blocks, in order of preference. The last block of a response is the answer.
_CODE_FENCES = (r'```lean4\n(.*?)\n```', r'```lean4\n(.*?)```', r'```lean\n(.*?)```')

_ANSWER_FORMAT = "Your response MUST contain the complete Lean 4 proof enclosed in a single ```lean4 ... ``` code block."
_CORRECTED_ANSWER_FORMAT = "Your response MUST contain the complete corrected Lean 4 proof enclosed in a single ```lean4 ... ``` code block."


def _error_span(error, code_lines):
    """Where a Lean message points: zero-based (start_line, start_col, end_line, end_col).

    The Lean REPL (via kimina-lean-server) omits `pos`/`endPos` entirely when they are null,
    rather than emitting them as JSON null, so a missing key is treated exactly like None.
    """
    pos = error.get('pos')
    if pos is None:                       # a message without a position: top of the file
        start_line, start_col = 0, 0
    else:
        start_line, start_col = pos['line'] - 1, pos['column'] - 1

    end_pos = error.get('endPos')
    if end_pos is not None:
        end_line, end_col = end_pos['line'] - 1, end_pos['column'] - 1
        # Lean can report an endPos BEFORE the pos on the same line (e.g. the "invalid
        # 'import' command" error). Marking line[start:end] would then mark nothing and
        # repeat text already shown, garbling the snippet. Mark an empty span instead.
        if end_line == start_line and end_col < start_col:
            end_col = start_col
        return start_line, start_col, end_line, end_col

    # A point error: mark one character, or the end of the line if the point is beyond it.
    width = 0
    if start_line < len(code_lines):
        print("start_line < len(code_lines)")
        width = len(code_lines[start_line])
    if start_col >= width:
        print("start_col >= line_len")
        return start_line, width, start_line, width
    return start_line, start_col, start_line, start_col + 1


def _char_offset(code_lines, line, col):
    """Position in the file of column `col` of line `line` (for the log only)."""
    return sum(len(text) + 1 for text in code_lines[:line]) + col


def _marked_snippet(code_lines, span, truncate):
    """The code around an error, with <error> and </error> at its start and end."""
    start_line, start_col, end_line, end_col = span
    first = code_lines[start_line]
    if start_line == end_line:
        out = [first[:start_col] + "<error>" + first[start_col:end_col] + "</error>" + first[end_col:]]
    else:
        out = [first[:start_col] + "<error>" + first[start_col:]]
        if not truncate:
            out.extend(code_lines[k] for k in range(start_line + 1, end_line))
        else:
            shown_until = min(end_line, start_line + _MAX_SPAN_LINES)
            out.extend(code_lines[k] for k in range(start_line + 1, shown_until))
            if end_line > start_line + _MAX_SPAN_LINES:
                last_shown = code_lines[shown_until - 1]
                indent = len(last_shown) - len(last_shown.lstrip(' '))
                out.append("\n" + " " * indent + "... --[Truncated]-- ...")
        if end_line < len(code_lines):
            last = code_lines[end_line]
            out.append(last[:end_col] + "</error>" + last[end_col:])
    if end_line + 1 < len(code_lines):    # one line of context after the error
        out.append(code_lines[end_line + 1])
    return "".join(line + "\n" for line in out)


def get_error_str(code, errors, error_thres, system_errors=""):
    """Render Lean's messages for `code` as the error report of a correction prompt.

    `errors` is the list of messages returned by the Lean server. With `error_thres`, only the
    first errors are rendered and long multi-line errors are shortened. `system_errors` is
    text about failures outside Lean's messages (a timeout, a missing declaration, ...).
    """
    print(f"----Generating error string for code {code}")
    code_lines = code.split('\n')
    shown = _MAX_ERRORS if error_thres else len(errors)

    parts = []
    for number, error in enumerate(errors[:shown], start=1):
        span = _error_span(error, code_lines)
        start_line, start_col, end_line, end_col = span
        print(f"start_line: {start_line}, start_col: {start_col}")
        print(f"start_char_pos: {_char_offset(code_lines, start_line, start_col)}, "
              f"end_char_pos: {_char_offset(code_lines, end_line, end_col)}")

        parts.append(f"\nError {number}:\n")
        parts.append("\nCorresponding Code:\n```lean4\n")
        before = "".join(code_lines[k] + "\n"
                         for k in range(start_line - _LINES_BEFORE, start_line) if k >= 0)
        if start_line < len(code_lines):
            parts.append(before + _marked_snippet(code_lines, span, error_thres))
        else:
            parts.append(f"[Error: Invalid line number {start_line + 1}]\n" + before)
        parts.append("\n```\n")
        parts.append(f"\nError Message: {error['data']}\n")

    if len(errors) > shown:
        parts.append(f"\n... [Omitted {len(errors) - shown} more errors] ...\n")
    if system_errors != "":
        parts.append(f"Lean returned the following errors:\n{system_errors}\n\n")

    err_str = "".join(parts)
    print(f"Generated error string: {err_str}")
    return err_str


def _task_prompt(statement, instruction=""):
    """The opening request of a formal stage."""
    return (f"Complete the following Lean 4 code:\n\n```lean4\n{statement}```\n\n"
            f"{instruction}{_ANSWER_FORMAT}")


def _estimate_tokens(messages):
    """Rough size of a conversation: 1 token ≈ 4 characters."""
    return sum(len(m.get("content", "")) for m in messages) // 4


class LeanPromptHandler:
    """Builds the formal-stage prompts and extracts Lean code from model responses."""

    def extract_code(self, response):
        """The last fenced Lean block of `response`, behind the standard header; "None" if absent."""
        for fence in _CODE_FENCES:
            blocks = re.findall(fence, response, re.DOTALL)
            if blocks:
                return _EXTRACTED_CODE_HEADER + blocks[-1]
        return "None"

    def prover_inference(self, lean4_code, split_by_first_theorem=True, prose=True):
        """The first prompt of a stage. Returns the conversation twice (prompt, history)."""
        if split_by_first_theorem:
            # Keep the statement of the first theorem only and leave its proof open.
            statement = lean4_code.split(":= by")[0] + ":= by sorry"
        else:
            statement = lean4_code

        instruction = ""
        if prose:
            instruction = (
                "In 3-5 bullet points (≤ 150 words total), sketch the key proof steps and any critical lemmas "
                "you will use. Then immediately give the complete Lean 4 proof.\n\n"
            )
        messages = [{"role": "user", "content": _task_prompt(statement, instruction)}]
        return messages, messages

    def generate_correction_prompt(self, statement, history, previous_response, error_report,
                                   round_number=1, max_prompt_length=32768*3/4, prose=True):
        """The prompt of a correction round.

        `history` is the conversation up to (not including) the failed attempt,
        `previous_response` the model's failed attempt and `error_report` what
        `get_error_str` made of Lean's messages for it. `statement` is the task of the stage;
        it is only used when `history` is empty. Returns the conversation twice (prompt, history).
        """
        conversation = list(history)

        # Rebuild the TASK turn when there is no history.  Without this the conversation
        # opens on an `assistant` message: the model is handed a failed proof and told to fix
        # it, with the statement, the available API and the task text all absent from the
        # prompt.  That is not a rare path — retry()'s overflow guard resets the history — and
        # on run pleasant-elevator-712 it produced correction rounds whose replies were
        # variations on "I cannot see the definitions", degenerating to a bare `sorry` by
        # round 3.  Keeping this at index 0 also makes the shortening below correct as written:
        # it removes the turns at indices 1 and 2, so the task turn survives every round of it.
        if not conversation and statement:
            conversation.append({"role": "user", "content": _task_prompt(statement)})

        # The failed attempt, reduced to its code block. The reasoning around it is the main
        # source of context-window blow-up on correction rounds.
        code_block = re.search(r'```lean4?\n(.*?)\n?```', previous_response, re.DOTALL)
        attempt = f"```lean4\n{code_block.group(1)}\n```" if code_block else previous_response
        conversation.append({"role": "assistant", "content": attempt})

        # Lean's errors, and the request for a new attempt.
        diagnosis = "In one sentence, state what caused the error and what you will change. " if prose else ""
        conversation.append({"role": "user", "content": (
            f"The proof (Round {round_number - 1}) is not correct. "
            f"Following is the compilation error message, where we use <error></error> to signal the position of the error.\n\n{error_report}"
            f"\n\n{diagnosis}"
            f"{_CORRECTED_ANSWER_FORMAT}"
        )})

        num_tokens = self._shorten(conversation, max_prompt_length)
        if num_tokens > max_prompt_length:
            print(f"Warning: Final prompt length ~{num_tokens} still exceeds {max_prompt_length}. Proceeding anyway.")
        return conversation, conversation

    @staticmethod
    def _shorten(conversation, max_prompt_length):
        """Shorten `conversation` in place until it fits; return its estimated size.

        Earlier correction rounds are dropped first, oldest first. When only the task, the
        last attempt and the last error report remain, the attempt and then the error report
        are cut.
        """
        num_tokens = _estimate_tokens(conversation)
        while num_tokens > max_prompt_length:
            if len(conversation) > 3:
                # Remove the oldest correction round (the attempt and the errors for it).
                del conversation[1:3]
                num_tokens = _estimate_tokens(conversation)
                continue

            print(f"Warning: Cannot shorten prompt by removing messages. "
                  f"Essential context is ~{num_tokens} tokens (limit {max_prompt_length}). "
                  "Attempting content truncation...")
            # With the task turn present the order is task, attempt, errors; without it the
            # only turn that can be cut is the one at index 1.
            has_task = len(conversation) == 3
            max_chars = int(max_prompt_length * 4 // 3)

            if has_task:
                attempt = conversation[1]["content"]
                if len(attempt) > max_chars:
                    half = max_chars // 2
                    conversation[1]["content"] = attempt[:half] + attempt[-half:]
                    print(f"Info: Truncating long assistant message.")
                    num_tokens = _estimate_tokens(conversation)
                    if num_tokens <= max_prompt_length:
                        break

            report_index = 2 if has_task else 1
            report = conversation[report_index]["content"]
            if len(report) > max_chars:
                conversation[report_index]["content"] = report[:max_chars]
                print(f"Info: Truncating long user error feedback.")
                num_tokens = _estimate_tokens(conversation)
                if num_tokens <= max_prompt_length:
                    break

            if num_tokens > max_prompt_length:
                print(f"Warning: Prompt is still too long (~{num_tokens} tokens) after all truncations. Proceeding anyway.")
            break
        return num_tokens
