#!/usr/bin/env python3
"""Run tla-swift against the public tlaplus/Examples models.

The examples (https://github.com/tlaplus/Examples, MIT-licensed)
are not vendored into this repository. Point this script at a
checkout:

    swift build -c release --product tla
    python3 Conformance/run_examples.py ~/path/to/Examples

Each specification directory carries a manifest.json listing its
models (a .cfg beside a .tla module) with the mode, the recorded
runtime, the result TLC produced (success, safety failure,
liveness failure), and often the distinct-state count. This
harness runs the exhaustive-search models whose recorded runtime
is at most --max-runtime seconds (default 1) and whose recorded
distinct states are at most --max-distinct (default 200,000),
compares the verdict, and compares the distinct-state count
whenever both sides exhaust the space. Deadlock checking is on,
as in TLC by default, unless the .cfg says CHECK_DEADLOCK.

Exit status is 0 when every selected model matches, 1 otherwise.
--json writes the per-model records.
"""

import argparse
import glob
import json
import os
import re
import subprocess
import sys
import time


def runtime_seconds(runtime):
    if runtime == "unknown":
        return None
    hours, minutes, seconds = (int(part) for part in runtime.split(":"))
    return hours * 3600 + minutes * 60 + seconds


def selected_models(root, max_runtime, max_distinct):
    models = []
    for manifest_path in sorted(
            glob.glob(os.path.join(root, "specifications/*/manifest.json"))):
        with open(manifest_path) as handle:
            manifest = json.load(handle)
        for module in manifest["modules"]:
            for model in module["models"]:
                if model["mode"] != "exhaustive search":
                    continue
                if model["result"] == "unknown":
                    continue
                runtime = runtime_seconds(model["runtime"])
                if runtime is None or runtime > max_runtime:
                    continue
                if model.get("distinctStates", 0) > max_distinct:
                    continue
                models.append((module["path"], model))
    return models


def classify(exit_code, output):
    if exit_code == "timeout":
        return "timeout"
    if "no violation; state space exhausted" in output:
        return "success"
    if "invariant" in output and "violated" in output:
        return "safety failure"
    if "action property" in output and "violated" in output:
        # TLC reports a violated [] step property (the
        # refinement shape) as a temporal-property failure.
        return "liveness failure"
    if "temporal" in output.lower() or "liveness" in output.lower():
        # A []P safety property (acp's AC1) is reported as a
        # temporal-property violation with a finite trace and
        # no loop; the manifest records it as a safety
        # failure. A liveness violation loops back.
        if "temporal property" in output.lower() \
                and "violated" in output.lower() \
                and "Back to state" not in output:
            return "safety failure"
        return "liveness failure"
    if "deadlock" in output.lower():
        return "deadlock"
    if "bound" in output.lower() and exit_code != 0:
        return "bound-exceeded"
    if exit_code == 2 or "error" in output.lower():
        return "error"
    return f"exit{exit_code}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("examples", help="path to a tlaplus/Examples checkout")
    parser.add_argument("--max-runtime", type=int, default=1,
                        help="recorded TLC runtime cap, seconds")
    parser.add_argument("--max-distinct", type=int, default=200000,
                        help="recorded distinct-state cap")
    parser.add_argument("--timeout", type=int, default=25,
                        help="per-model timeout, seconds")
    parser.add_argument("--tla", default=".build/release/tla",
                        help="path to the tla binary")
    parser.add_argument("--json", help="write per-model records here")
    args = parser.parse_args()

    root = os.path.abspath(args.examples)
    models = selected_models(root, args.max_runtime, args.max_distinct)
    print(f"{len(models)} models selected", flush=True)
    records = []
    for module_path, model in models:
        config = os.path.join(root, model["path"])
        module = os.path.join(root, module_path)
        with open(config) as handle:
            config_text = handle.read()
        command = [os.path.abspath(args.tla), "--max-states", "3000000"]
        if "CHECK_DEADLOCK" not in config_text:
            command.append("-checkDeadlock")
        command += ["-config", config, module]
        start = time.time()
        try:
            # Run from the checkout root, as the manifest's
            # TLC runs did: EWD998ChanTrace reads its trace
            # by the root-relative path
            # specifications/ewd998/EWD998ChanTrace.ndjson.
            process = subprocess.run(
                command, capture_output=True, text=True,
                timeout=args.timeout, cwd=root)
            output = process.stdout + process.stderr
            exit_code = process.returncode
        except subprocess.TimeoutExpired as expired:
            output = expired.stdout or ""
            if isinstance(output, bytes):
                output = output.decode(errors="replace")
            exit_code = "timeout"
        elapsed = time.time() - start
        found = re.search(r"explored (\d+) states", output)
        explored = int(found.group(1)) if found else None
        verdict = classify(exit_code, output)
        expected = model["result"]
        match = verdict == expected
        note = ""
        if verdict == "success" and "distinctStates" in model:
            if explored != model["distinctStates"]:
                match = False
                note = (f" distinct {explored} !="
                        f" manifest {model['distinctStates']}")
        line = next(
            (text for text in output.splitlines()
             if text.startswith("Check:") or "error" in text.lower()), "")
        records.append({
            "model": model["path"], "module": module_path,
            "expected": expected, "verdict": verdict,
            "explored": explored,
            "manifestDistinct": model.get("distinctStates"),
            "match": match, "elapsed": round(elapsed, 1),
            "line": line[:200],
        })
        print(f"{'OK ' if match else 'DIFF'} {model['path']} "
              f"expected={expected} got={verdict} explored={explored} "
              f"manifest={model.get('distinctStates')} {elapsed:.1f}s"
              f"{note} {line[:120]}", flush=True)

    if args.json:
        with open(args.json, "w") as handle:
            json.dump(records, handle, indent=1)
    matched = sum(1 for record in records if record["match"])
    print(f"\n{matched}/{len(records)} match")
    return 0 if matched == len(records) else 1


if __name__ == "__main__":
    sys.exit(main())
