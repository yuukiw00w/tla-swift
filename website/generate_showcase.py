#!/usr/bin/env python3
"""Regenerate website/showcase.json from the shipped examples.

The bug showcase is static, like the playground: each pair is a
broken model and its fixed twin, both shipped under Examples/, with
the CLI's check output (counterexample trace for the broken twin,
exhausted state space for the fixed one) captured here from a real
`tla` run. Slice64Tests pins the committed JSON against Examples/
and the library's check, so stale data fails `swift test`; rerun
this script to refresh it.

Usage: swift build && python3 website/generate_showcase.py
       [--tla PATH]   (default: .build/debug/tla, then release)
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "Examples"
OUT = ROOT / "website" / "showcase.json"

# (id, title, category, summary, fix, broken file, fixed file,
#  extra tla flags for both twins)
PAIRS = [
    (
        "negative-balance",
        "The transfer that overdraws",
        "Negative balance",
        "The amount is an Int, so the checker tries every value in "
        "-3...3 -- including -3. A transfer of -3 from alice takes "
        "3 from bob, and the no-overdraft invariant falls in a "
        "single step. The bug is an input nobody pictured, not an "
        "interleaving.",
        "Guard the transfer: only a positive amount that alice can "
        "cover fires. Every reachable state then keeps both "
        "balances non-negative, and the state space exhausts.",
        "bank-transfer.swift",
        "bank-transfer-guarded.swift",
        [],
    ),
    (
        "check-then-act-race",
        "The last seat, sold twice",
        "Race (check-then-act)",
        "Alice and bob each check that a seat is free, and only "
        "later book it. Both checks pass before either booking "
        "lands, so one seat is sold twice. No single action is "
        "wrong; the interleaving is the bug.",
        "Fuse check and book into one atomic action. The second "
        "booking sees seats == 0 and is refused, so the seat is "
        "sold at most once in every interleaving.",
        "race.swift",
        "race-fixed.swift",
        [],
    ),
    (
        "lock-order-deadlock",
        "Two locks, taken in opposite orders",
        "Deadlock",
        "Task one takes lockA then lockB; task two takes lockB "
        "then lockA. Each can hold one lock and wait for the other "
        "forever. Deadlock checking is off by default, so this "
        "pair runs with -checkDeadlock.",
        "One global lock order: both tasks take lockA before "
        "lockB. Whoever holds lockA can always finish and "
        "release, so no reachable state is deadlocked.",
        "deadlock.swift",
        "deadlock-fixed.swift",
        ["-checkDeadlock"],
    ),
    (
        "starvation-without-fairness",
        "The job that never runs",
        "Starvation without fairness",
        "Every path through the job ends in done, but nothing says "
        "start or finish is ever called: stuttering forever is a "
        "legal run, so the eventually property fails. Safety "
        "alone cannot rule out a scheduler that never schedules.",
        "Fairness on both actions: a run that could call start "
        "(then finish) forever but never does is ruled out, so "
        "the job finishes on every fair run.",
        "job.swift",
        "job-fair.swift",
        [],
    ),
    (
        "duplicate-delivery",
        "The message processed three times",
        "Duplicate delivery",
        "The set remembers what was delivered, but nothing checks "
        "it, so the same message is processed again and again. "
        "At-least-once delivery without deduplication is a "
        "counterexample in three steps.",
        "Check the set before processing: a message that was "
        "already delivered is refused, so each message is "
        "processed at most once.",
        "duplicate-delivery.swift",
        "duplicate-delivery-guarded.swift",
        [],
    ),
    (
        "unbounded-growth",
        "The bounded queue with an unbounded sink",
        "Unbounded growth",
        "The queue itself is bounded at capacity 2, but received "
        "is not: items pass through forever and the received "
        "list outgrows its bound. Bounding one stage of a "
        "pipeline does not bound the pipeline.",
        "Bound the total number of items in flight, split "
        "between queue and received. The state space becomes "
        "finite and exhausts.",
        "bounded-queue.swift",
        "bounded-queue-guarded.swift",
        [],
    ),
]


def fail(message):
    print(f"generate_showcase: error: {message}", file=sys.stderr)
    sys.exit(1)


def module_name(file_name):
    """Mirror TLASwift.moduleName(fromFileName:)."""
    base = file_name
    if base.endswith(".swift"):
        base = base[: -len(".swift")]
    if base.endswith(".tla"):
        base = base[: -len(".tla")]
    parts = re.split(r"[^A-Za-z0-9]+", base)
    joined = "".join(p[:1].upper() + p[1:] for p in parts if p)
    if not joined or joined[0].isdigit():
        return "Main"
    return joined


def find_tla():
    if "--tla" in sys.argv:
        return Path(sys.argv[sys.argv.index("--tla") + 1])
    for candidate in (ROOT / ".build/debug/tla", ROOT / ".build/release/tla"):
        if candidate.is_file():
            return candidate
    fail("no tla binary; run `swift build` first or pass --tla PATH")


def capture(tla, file_name, flags, want_exit):
    path = EXAMPLES / file_name
    if not path.is_file():
        fail(f"missing Examples/{file_name}")
    source = path.read_text(encoding="utf-8")
    run = subprocess.run(
        [str(tla), *flags, str(path)], capture_output=True, text=True)
    if run.returncode != want_exit:
        fail(f"tla {' '.join(flags)} Examples/{file_name} exited "
             f"{run.returncode}, expected {want_exit}:\n"
             f"{run.stdout}{run.stderr}")
    marker = "\n====\n"
    split = run.stdout.find(marker)
    if split < 0 or "Check: " not in run.stdout:
        fail(f"unexpected tla output for {file_name}:\n{run.stdout}")
    check = run.stdout[split + len(marker):].strip("\n")
    explored = re.search(r"explored (\d+) states", check)
    if not explored:
        fail(f"no explored-state count in check output for {file_name}")
    print(f"{file_name}: exit {run.returncode}, "
          f"{explored.group(1)} states")
    return {
        "file": file_name,
        "module": module_name(file_name),
        "source": source,
        "check": check,
        "exitCode": run.returncode,
        "exploredStates": int(explored.group(1)),
        "flags": flags,
    }


def main():
    tla = find_tla()
    pairs = []
    for pair_id, title, category, summary, fix, broken, fixed, flags in PAIRS:
        pairs.append({
            "id": pair_id,
            "title": title,
            "category": category,
            "summary": summary,
            "fix": fix,
            "broken": capture(tla, broken, flags, want_exit=1),
            "fixed": capture(tla, fixed, flags, want_exit=0),
        })
    OUT.write_text(
        json.dumps({"pairs": pairs}, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"wrote {len(pairs)} pairs to {OUT}")


if __name__ == "__main__":
    main()
