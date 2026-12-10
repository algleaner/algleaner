#!/usr/bin/env python3
# Copyright 2023-2026 Per Kristian Lehre
# SPDX-License-Identifier: Apache-2.0

"""Manage only process groups owned by this checkout (Unix, standard library)."""

import argparse
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import secrets
import signal
import subprocess
import sys
import time

ROOT = str(Path(__file__).resolve().parents[1])


def start_time(pid):
    result = subprocess.run(["ps", "-p", str(pid), "-o", "lstart="],
                            capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ""


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False


def stop_group(pid, timeout=5.0):
    """Signal a group whose ownership the caller has already established."""
    try:
        os.killpg(pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            os.killpg(pid, 0)
        except ProcessLookupError:
            return
        time.sleep(0.1)
    try:
        os.killpg(pid, signal.SIGKILL)
    except ProcessLookupError:
        pass


@contextmanager
def record_lock(path):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_suffix(path.suffix + ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def read_record(path):
    data = json.loads(path.read_text())
    if (data.get("checkout") != ROOT or type(data.get("pid")) is not int
            or data["pid"] <= 1 or not data.get("started") or not data.get("token")):
        raise ValueError(f"invalid or foreign ownership record: {path}")
    return data


def launch(args):
    path = Path(args.state).resolve()
    with record_lock(path):
        if path.exists():
            previous = read_record(path)
            if alive(previous["pid"]):
                raise ValueError(f"ownership record still refers to a running process: {path}")
            path.unlink()
        with open(args.log, "ab", buffering=0) as log:
            # The supervisor remains alive to collect workers if the server crashes.
            command = [sys.executable, str(Path(__file__).resolve()), "run", "--", *args.command]
            proc = subprocess.Popen(command, cwd=args.cwd, stdout=log,
                                    stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL,
                                    start_new_session=True)
        try:
            started = start_time(proc.pid)
            if not started or proc.poll() is not None:
                raise ValueError("server exited before its ownership could be recorded")
            data = {"checkout": ROOT, "pid": proc.pid, "started": started,
                    "token": secrets.token_hex(16)}
            path.write_text(json.dumps(data) + "\n")
        except BaseException:
            stop_group(proc.pid)
            proc.wait()
            raise
        print(proc.pid, data["token"], flush=True)


def stop(args):
    path = Path(args.state).resolve()
    with record_lock(path):
        if not path.exists():
            return
        data = read_record(path)
        if args.token and data["token"] != args.token:
            raise ValueError("ownership token differs; leaving the server untouched")
        pid = data["pid"]
        if not alive(pid):
            path.unlink()
            return
        if start_time(pid) != data["started"] or os.getpgid(pid) != pid:
            raise ValueError("process identity changed; refusing to stop it")
        stop_group(pid)
        path.unlink()


def owns(args):
    data = read_record(Path(args.state))
    if data["token"] != args.token or start_time(data["pid"]) != data["started"]:
        return 1
    pid = args.pid
    for _ in range(64):
        if pid == data["pid"]:
            return 0
        if pid <= 1:
            break
        parent = subprocess.run(["ps", "-p", str(pid), "-o", "ppid="],
                                capture_output=True, text=True)
        if parent.returncode or not parent.stdout.strip():
            break
        pid = int(parent.stdout.strip())
    return 1


def run(args):
    """Forward interruption to our child group, including its Lean/model workers."""
    proc = None
    interrupted = []

    def interrupt(signum, frame):
        interrupted.append(signum)
        if proc is not None:
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass

    for sig in (signal.SIGINT, signal.SIGTERM):
        signal.signal(sig, interrupt)
    proc = subprocess.Popen(args.command, start_new_session=True)
    try:
        while proc.poll() is None and not interrupted:
            time.sleep(0.1)
        if interrupted:
            stop_group(proc.pid, timeout=2.0)
        code = proc.wait()
        return 128 + interrupted[0] if interrupted else (code if code >= 0 else 128 - code)
    finally:
        stop_group(proc.pid, timeout=1.0)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    launch_parser = sub.add_parser("start")
    launch_parser.add_argument("--state", required=True)
    launch_parser.add_argument("--cwd", required=True)
    launch_parser.add_argument("--log", required=True)
    launch_parser.add_argument("command", nargs=argparse.REMAINDER)
    stop_parser = sub.add_parser("stop")
    stop_parser.add_argument("--state", required=True)
    stop_parser.add_argument("--token")
    owns_parser = sub.add_parser("owns")
    owns_parser.add_argument("--state", required=True)
    owns_parser.add_argument("--token", required=True)
    owns_parser.add_argument("--pid", type=int, required=True)
    run_parser = sub.add_parser("run")
    run_parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args(argv)
    if hasattr(args, "command"):
        if args.command[:1] == ["--"]:
            args.command = args.command[1:]
        if not args.command:
            parser.error("a command is required")
    try:
        if args.action == "start":
            launch(args)
        elif args.action == "stop":
            stop(args)
        elif args.action == "owns":
            return owns(args)
        else:
            return run(args)
    except (OSError, ValueError) as exc:
        print(f"[owned_process] {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
