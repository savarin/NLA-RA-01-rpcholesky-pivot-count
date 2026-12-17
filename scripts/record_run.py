#!/usr/bin/env python3
"""Run the README's four checks once on the current commit and save the records in verification/.

Usage, from the repository root:   uv run scripts/record_run.py [--keep-build] [--hours 2] [--gib 8]

It refuses to start unless every file a Verification run covers (Lean sources, Lake files, toolchain, Comparator
configuration, check scripts, certificates) matches the last commit, so the run covers exactly that commit. Then:
  1. the project build after the Mathlib cache: the project's own .lake/build is removed first (--keep-build skips
     this), then `lake build`;
  2. `uv run scripts/check_boundary.py`;
  3. `bash scripts/run_comparator.sh` (with LOCAL=1 on macOS, where Comparator's sandbox does not exist);
  4. `bash scripts/negative_control.sh` (the same).
Each step runs in its own process group under a time and memory cap, sampled every quarter second; on a breach the
whole group is stopped. Records go to verification/<date>-<commit>/: one output file per step, with this machine's
paths replaced by `.` and `~`, and run.json with the commit, toolchain, machine, times and peak memory. Finally it
prints the README's Verification row, with the negative control's change left for you to put in words.

To run each step through a machine's own job guard instead, set RECORD_RUN_WRAPPER to a command prefix; a "peak N
GiB" line in the guard's output is then preferred to this script's own sample. This script and check_records.py are
not covered by a run: they record and check, and decide nothing about the proof.
"""
import argparse
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COVERED = ["lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "comparator.json", "scripts",
           "certificates", ":(exclude)scripts/check_records.py", ":(exclude)scripts/record_run.py"]
LOCAL = ["env", "LOCAL=1"] if sys.platform == "darwin" else []
STEPS = [
    ("build", ["lake", "build"]),
    ("boundary", ["uv", "run", "scripts/check_boundary.py"]),
    ("comparator", [*LOCAL, "bash", "scripts/run_comparator.sh"]),
    ("negative-control", [*LOCAL, "bash", "scripts/negative_control.sh"]),
]


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=True).stdout.strip()


def group_rss(pgid):
    out = subprocess.run(["ps", "-A", "-o", "pgid=,rss="], capture_output=True, text=True).stdout
    return sum(int(rss) for g, rss in (line.split() for line in out.splitlines() if line.strip())
               if int(g) == pgid) * 1024


def run_step(cmd, hours, gib):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    start, peak, reason = time.monotonic(), 0, "exit"
    proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                            start_new_session=True)
    output = []
    reader = threading.Thread(target=lambda: output.append(proc.stdout.read()), daemon=True)
    reader.start()
    while proc.poll() is None:
        peak = max(peak, group_rss(proc.pid))
        over_time, over_memory = time.monotonic() - start > hours * 3600, peak > gib * 2**30
        if over_time or over_memory:
            reason = "time cap" if over_time else "memory cap"
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            break
        time.sleep(0.25)
    reader.join()
    return "".join(output), proc.returncode, reason, round(time.monotonic() - start, 1), peak


def scrub(text):
    text = text.replace(str(ROOT), ".")
    return text.replace(str(Path.home()), "~")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--keep-build", action="store_true", help="keep the project's own build outputs")
    parser.add_argument("--hours", type=float, default=2.0, help="time cap per step (default 2)")
    parser.add_argument("--gib", type=float, default=8.0, help="memory cap per step, whole group (default 8)")
    args = parser.parse_args()
    commit = git("rev-parse", "HEAD")
    dirty = git("status", "--porcelain", "--", *COVERED)
    if dirty:
        sys.exit(f"files a run covers differ from the last commit; commit them first:\n{dirty}")
    wrapper = shlex.split(os.environ.get("RECORD_RUN_WRAPPER", ""))
    now = datetime.now().astimezone()
    out = ROOT / "verification" / f"{now:%Y-%m-%d}-{commit[:7]}"
    out.mkdir(parents=True, exist_ok=True)
    if not args.keep_build:
        shutil.rmtree(ROOT / ".lake" / "build", ignore_errors=True)
    config = json.loads((ROOT / "comparator.json").read_text())
    record = {
        "commit": commit,
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "started": now.isoformat(timespec="seconds"),
        "machine": f"{platform.system()} {platform.release()}, {platform.machine()}",
        "lean_threads": os.environ.get("LEAN_NUM_THREADS", "default"),
        "caps": f"each step: {args.hours:g} h, {args.gib:g} GiB for its whole process group",
        "project_build": "kept" if args.keep_build else "project outputs removed first; Mathlib cache kept",
        "steps": [],
    }
    for name, cmd in STEPS:
        text, code, reason, seconds, peak = run_step([*wrapper, *cmd], args.hours, args.gib)
        guard = re.search(r"peak ([0-9.]+) GiB", text) if wrapper else None
        text = re.sub(r"; output kept in \S+", "", text)
        (out / f"{name}.txt").write_text(scrub(text))
        step = {"step": name, "command": " ".join(cmd), "seconds": seconds, "exit": code, "stopped_by": reason,
                "peak_gib": float(guard.group(1)) if guard else round(peak / 2**30, 1)}
        if name == "build":
            jobs = re.search(r"Build completed successfully \((\d+) jobs\)", text)
            step["jobs"] = int(jobs.group(1)) if jobs else None
        record["steps"].append(step)
        print(json.dumps(step), flush=True)
    record["finished"] = datetime.now().astimezone().isoformat(timespec="seconds")
    record["passed"] = all(s["exit"] == 0 and s["stopped_by"] == "exit" for s in record["steps"])
    (out / "run.json").write_text(json.dumps(record, indent=2) + "\n")
    s = {x["step"]: x for x in record["steps"]}
    kernels = "Lean kernel and NanoDa" if config.get("enable_nanoda") else "Lean kernel"
    print(f"\nrecords: verification/{out.name}/   passed: {record['passed']}")
    if record["passed"]:
        jobs = f"{s['build']['jobs']:,} jobs, " if s["build"].get("jobs") else ""
        print(f"| {commit[:7]} | {record['toolchain'].split(':')[-1]} | {jobs}{s['build']['seconds']:,.0f} s; peak "
              f"{s['build']['peak_gib']} GiB | passed; only the three standard axioms | {kernels}: passed, "
              f"{s['comparator']['seconds']:,.0f} s; peak {s['comparator']['peak_gib']} GiB | baseline accepted; "
              f"<the change, in words> rejected, {s['negative-control']['seconds']:,.0f} s | {now:%Y-%m-%d} |")
    return 0 if record["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
