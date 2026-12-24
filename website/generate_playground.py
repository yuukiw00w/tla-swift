#!/usr/bin/env python3
"""Regenerate website/playground.json from the shipped examples.

The playground's first paint is static: each entry carries the example source, the TLA+ the CLI generates
for it, and the CLI's check output, all captured here from a real
`tla` run. Slice63Tests pins the committed JSON against Examples/
and the library's compile/check, so stale data fails `swift test`;
rerun this script to refresh it. Since slice 90 the page also
runs the checker live in the browser (WebAssembly); this data
is the no-JS/first-paint fallback, and
website/check-playground-wasm.mjs pins the built module's
verdicts against it.

Usage: swift build && python3 website/generate_playground.py
       [--tla PATH]   (default: .build/debug/tla, then release)
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "Examples"
OUT = ROOT / "website" / "playground.json"

# (title, example file). A spread of verdicts: invariant violation,
# exhausted proof, parameter exploration, temporal violation under
# fairness, and a queue.
ENTRIES = [
    ("Counter (violates)", "counter.swift"),
    ("Bounded counter (holds)", "bounded-counter.swift"),
    ("Bank transfer (violates)", "bank-transfer.swift"),
    ("Bank transfer, guarded (holds)", "bank-transfer-guarded.swift"),
    ("Job without fairness (stalls)", "job.swift"),
    ("Job with fairness (finishes)", "job-fair.swift"),
    ("Signal (never settles)", "signal.swift"),
    ("Bounded queue (violates)", "bounded-queue.swift"),
]


def fail(message):
    print(f"generate_playground: error: {message}", file=sys.stderr)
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


def main():
    tla = find_tla()
    examples = []
    for title, file_name in ENTRIES:
        path = EXAMPLES / file_name
        if not path.is_file():
            fail(f"missing Examples/{file_name}")
        source = path.read_text(encoding="utf-8")
        run = subprocess.run(
            [str(tla), str(path)], capture_output=True, text=True)
        if run.returncode not in (0, 1):
            fail(f"tla Examples/{file_name} exited {run.returncode}:\n"
                 f"{run.stdout}{run.stderr}")
        # CLI output: the generated module, then the Check: block.
        marker = "\n====\n"
        split = run.stdout.find(marker)
        if split < 0 or "Check: " not in run.stdout:
            fail(f"unexpected tla output for {file_name}:\n{run.stdout}")
        module = run.stdout[: split + len(marker)]
        check = run.stdout[split + len(marker):].strip("\n")
        explored = re.search(r"explored (\d+) states", check)
        if not explored:
            fail(f"no explored-state count in check output for {file_name}")
        examples.append({
            "title": title,
            "file": file_name,
            "module": module_name(file_name),
            "source": source,
            "tla": module,
            "check": check,
            "exitCode": run.returncode,
            "exploredStates": int(explored.group(1)),
        })
        print(f"{file_name}: exit {run.returncode}, "
              f"{explored.group(1)} states")
    OUT.write_text(
        json.dumps({"examples": examples}, indent=2, ensure_ascii=False)
        + "\n",
        encoding="utf-8",
    )
    print(f"wrote {len(examples)} examples to {OUT}")


if __name__ == "__main__":
    main()
