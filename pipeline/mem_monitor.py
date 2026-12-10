# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

import os
import sys
import threading
import time

try:
    import psutil
except ImportError:
    psutil = None


def _process_tree_rss_bytes(pid):
    root = psutil.Process(pid)
    procs = [root] + root.children(recursive=True)
    total = 0
    for p in procs:
        try:
            total += p.memory_info().rss
        except psutil.Error:
            pass
    return total


def _report_line():
    parts = []

    if psutil is not None:
        try:
            tree_gb = _process_tree_rss_bytes(os.getpid()) / (1024 ** 3)
            parts.append(f"tree_rss={tree_gb:.1f}GB")
        except psutil.Error as e:
            parts.append(f"tree_rss=err({e})")

        try:
            vm = psutil.virtual_memory()
            parts.append(f"sys_available={vm.available / (1024 ** 3):.1f}/{vm.total / (1024 ** 3):.1f}GB")
        except Exception:
            pass
    else:
        parts.append("psutil_unavailable")

    try:
        from lean_checker import alive_worker_count, MAX_LEAN_WORKERS
        parts.append(f"repl_workers={alive_worker_count()}/{MAX_LEAN_WORKERS}")
    except Exception as e:
        parts.append(f"repl_workers=err({e})")

    try:
        from lean_utils import _LIST_DECLS_SEM
        parts.append(f"list_decls_active={_LIST_DECLS_SEM.active}/{_LIST_DECLS_SEM.cap}")
    except Exception as e:
        parts.append(f"list_decls_active=err({e})")

    return " ".join(parts)


def _monitor_loop(interval_seconds):
    while True:
        try:
            print(f"[memwatch] {time.strftime('%H:%M:%S')} {_report_line()}", flush=True)
        except Exception as e:
            print(f"[memwatch] error: {e}", file=sys.stderr, flush=True)
        time.sleep(interval_seconds)


def start_memory_monitor(interval_seconds=30):
    """Start a daemon thread that periodically logs head-node memory and Lean
    process concurrency to stdout. Intended to give the last few lines before
    an OOM kill (which leaves no traceback) enough signal to diagnose without
    needing `sacct` after the fact."""
    if psutil is None:
        print("[memwatch] psutil not installed — memory monitor will only report Lean process counts", flush=True)
    t = threading.Thread(target=_monitor_loop, args=(interval_seconds,), daemon=True)
    t.start()
    return t
