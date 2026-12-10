# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Checkpointing for ProblemChain-based pipeline runs.

We save the minimal mutable state needed to resume a run from any point where
``combined.attempt()`` has just returned. The ProblemChain and its sub-problems
are NOT pickled — they are rebuilt from the pipeline file on resume — so the
checkpoint is robust to refactoring of those classes and only captures the
data that genuinely changes during execution.

Triggers:
  - whenever the run reaches a global-best completion_level for the first time
  - every ``period_seconds`` (default 3600s = 60 min)

Files (under ``<save_dir>/<wandb_run_name>/``):
  - ``latest.pkl.gz``      — overwritten on every save
  - ``level_<NN>.pkl.gz``  — milestone, never overwritten
"""

import gzip
import os
import pickle
import time
from pathlib import Path
from typing import Optional


# ProblemChain mutable state attributes that must be captured.
# Anything not in this list is either rebuilt on resume (problems, llm, luby_gens)
# or is a constant (luby_unit is included for round-trip safety).
_CHAIN_STATE_KEYS = [
    # ProblemChain-specific
    "current_problem",
    "new_sub_definitions",
    "new_sub_theorems",
    "failed_solutions_history",
    "backtrack_counts",
    "state_stack",
    "current_limits",
    "attempts_at_current_level",
    "luby_unit",
    # Inherited from AlgSearchProblem
    "iteration",
    "inner_iteration",
    "completion_level",
    "complete",
    "current_definitions",
    "current_theorems",
    "current_prompt",
    "artefact",
    "new_definitions",
    "new_theorems",
    "result",
    "restart_id",
]


def wrap_luby_gens_for_counting(chain) -> None:
    """Wrap ``chain.luby_gens`` so we can replay the advance position later.

    Must be called immediately after ``ProblemChain.__init__``. At that point
    each generator has had exactly one ``next()`` call (alg_search_problem.py
    line 495), so we initialise the counts to 1. The wrapping is transparent
    to ``ProblemChain.attempt()`` because the wrapper implements ``__next__``.
    """
    counts = [1] * chain.num_problems
    orig_gens = chain.luby_gens

    class _Counter:
        __slots__ = ("_gen", "_idx")

        def __init__(self, gen, idx):
            self._gen = gen
            self._idx = idx

        def __next__(self):
            counts[self._idx] += 1
            return next(self._gen)

        def __iter__(self):
            return self

    chain.luby_gens = [_Counter(g, i) for i, g in enumerate(orig_gens)]
    chain._luby_counts = counts  # noqa: SLF001


def extract_chain_state(chain) -> dict:
    """Capture the mutable state of a (counter-wrapped) ProblemChain."""
    state = {k: _shallow_copy(getattr(chain, k)) for k in _CHAIN_STATE_KEYS}
    state["luby_counts"] = list(getattr(chain, "_luby_counts",
                                        [1] * chain.num_problems))
    state["num_problems"] = chain.num_problems
    return state


def restore_chain_state(chain, state: dict) -> None:
    """Restore ProblemChain mutable state from a saved state dict.

    ``chain`` must already be a freshly constructed ProblemChain (with
    ``wrap_luby_gens_for_counting`` applied) whose sub-problems were rebuilt
    from the same pipeline file. This function overwrites all mutable
    attributes and re-advances the per-problem luby generators to the saved
    position so the next ``next()`` call returns the correct Luby value.
    """
    if chain.num_problems != state["num_problems"]:
        raise ValueError(
            f"Pipeline shape changed: checkpoint has {state['num_problems']} "
            f"stages, current pipeline has {chain.num_problems}"
        )
    for k in _CHAIN_STATE_KEYS:
        # Tolerate keys absent from older checkpoints (e.g. backtrack_counts added
        # later): keep the freshly-constructed chain's default for those.
        if k in state:
            setattr(chain, k, state[k])
    # Each fresh gen already consumed one next() in __init__; advance the rest.
    target_counts = state["luby_counts"]
    current_counts = list(chain._luby_counts)  # noqa: SLF001
    for i, (target, current) in enumerate(zip(target_counts, current_counts)):
        for _ in range(target - current):
            next(chain.luby_gens[i])
    # current_limits was restored above; the in-memory gen position now matches.


def _shallow_copy(x):
    # Top-level containers may alias live state. Shallow-copy them so saving
    # cannot observe mutations made between extraction and pickle.dump().
    if isinstance(x, list):
        return list(x)
    if isinstance(x, dict):
        return dict(x)
    return x


class Checkpointer:
    """Stateful saver that fires on (new-best-level) or (every period_seconds).

    ``meta`` is an opaque dict captured at construction and embedded in every
    saved checkpoint. Used to pin the pipeline source, original argv/args, and
    git revisions so a resume reconstructs the exact launch configuration.
    """

    def __init__(self, save_dir, run_name: str, period_seconds: float = 3600.0,
                 *, meta: Optional[dict] = None, best_level: int = -1,
                 last_save_time: Optional[float] = None):
        self.dir = Path(save_dir) / run_name
        self.dir.mkdir(parents=True, exist_ok=True)
        self.period_seconds = period_seconds
        self.best_level = best_level
        self.last_save_time = (last_save_time if last_save_time is not None
                               else time.time())
        self.meta = dict(meta) if meta else {}

    def maybe_save(self, chain, outer_state: dict,
                   current_level: int) -> Optional[str]:
        """Save a checkpoint if a trigger fires. Returns reason string or None."""
        now = time.time()
        reasons: list[str] = []
        new_milestone: Optional[int] = None
        if current_level > self.best_level:
            reasons.append(f"best-level-{current_level}")
            new_milestone = current_level
        if now - self.last_save_time >= self.period_seconds:
            reasons.append("periodic")
        if not reasons:
            return None

        state = {
            "schema_version": 2,
            "saved_at": now,
            "saved_at_iso": time.strftime("%Y-%m-%dT%H:%M:%S",
                                          time.localtime(now)),
            "reasons": reasons,
            "outer": outer_state,
            "inner": extract_chain_state(chain),
            "current_level": current_level,
            "best_level": max(current_level, self.best_level),
            "meta": dict(self.meta),
        }

        self._write(self.dir / "latest.pkl.gz", state)
        if new_milestone is not None:
            self._write(self.dir / f"level_{new_milestone:02d}.pkl.gz", state)
            self.best_level = new_milestone
        self.last_save_time = now
        return ",".join(reasons)

    def save_generation_start(self, chain, outer_state: dict, t_next: int) -> None:
        """Checkpoint the boundary between two generations and reset the level milestones.

        Called after generation ``t_next - 1`` is recorded. ``outer_state`` must have
        ``t = t_next``, the handoff in ``prev_defs`` and ``n_remaining = None``, so a resume
        starts generation ``t_next`` at Stage 0 (the saved inner chain is then ignored).
        Writes latest.pkl.gz and gen<t_next>_start.pkl.gz. Without the reset, the milestone
        counter would still be at the last stage of the finished generation, and the new
        generation would only ever be saved by the periodic trigger.
        """
        now = time.time()
        self.best_level = -1
        state = {
            "schema_version": 2,
            "saved_at": now,
            "saved_at_iso": time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(now)),
            "reasons": [f"generation-{t_next}-start"],
            "outer": outer_state,
            "inner": extract_chain_state(chain),
            "current_level": -1,
            "best_level": -1,
            "meta": dict(self.meta),
        }
        self._write(self.dir / "latest.pkl.gz", state)
        self._write(self.dir / f"gen{t_next}_start.pkl.gz", state)
        self.last_save_time = now

    def _write(self, path: Path, state: dict) -> None:
        tmp = path.with_suffix(path.suffix + ".tmp")
        with gzip.open(tmp, "wb") as f:
            pickle.dump(state, f, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, path)
        size = path.stat().st_size
        print(f"[ckpt] saved {path.name} ({size:,} bytes) "
              f"reasons={','.join(state['reasons'])}")


def load_checkpoint(path: str) -> dict:
    """Load a checkpoint. ``path`` may be a directory (uses latest.pkl.gz) or a file."""
    p = Path(path)
    if p.is_dir():
        p = p / "latest.pkl.gz"
    if not p.exists():
        raise FileNotFoundError(f"No checkpoint at {p}")
    with gzip.open(p, "rb") as f:
        return pickle.load(f)
