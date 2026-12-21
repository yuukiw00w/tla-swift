#!/usr/bin/env python3
"""Run tla-swift against an external tla-ts conformance corpus.

The corpus (packages/conformance/test/tlc in a tla-ts checkout, ~60k
files) is not vendored into this repository. Point this script at it:

    swift build
    python3 Conformance/run_corpus.py ~/path/to/tla-ts/packages/conformance/test/tlc

Each test file carries YAML front matter in a comment header
(description / outcome / flags / config / ...) and a recorded TLC
transcript at the end. This harness reads the declared `outcome`,
runs the `tla` binary on the module in a temp directory with a
timeout, and classifies the result. Expression tests (flags:
[expression], a `Test == ...` definition) are wrapped in the
invariant context from tla-ts's own harness
(packages/conformance/scripts/test-file.ts): a dummy state variable
whose invariant is `conformance_state /\\ Test`. A test whose
`contexts:` metadata excludes the invariant context runs in the
first context it declares instead (assume/init/next/property, the
same wrappers tla-ts uses), so no expression test is skipped for
its context.

Deadlock checking is on, as in TLC by default, unless the test's
config says CHECK_DEADLOCK FALSE or its args pass -deadlock.
`-tool` is passed unless the test is flagged exit-only, matching
the tla-ts harness (tool markup changes AssertError's message
matching).

Metadata `args:` are TLC CLI arguments passed through to the `tla`
binary; `includes:` are sibling files copied beside the module
(fixtures, user modules); `files:` are output files the run must
produce. A `correct:` recording (the outcome tla-ts holds correct
where TLC has a flagged bug) overrides the declared outcome.

Exit status is 0 when every selected test matches its declared
outcome, 1 otherwise. --json writes the per-test records.
"""

import argparse
import collections
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HEADER = re.compile(r"^\(\*---\n(.*?)\n---\*\)\n", re.S)
RECORDED = re.compile(r"\n\(\*--- recorded\n.*?\n---\*\)\n?$", re.S)
MODULE_END = re.compile(r"^={4,}[ \t]*$", re.M)


def parse_metadata(text):
    """Minimal YAML subset: the keys this harness needs.

    Handles `key: value`, `key: [a, b]`, block lists (`key:` then
    `  - item`) and block scalars (`key: |` then indented lines).
    """
    match = HEADER.match(text)
    if not match:
        return None
    meta = {}
    lines = match.group(1).splitlines()
    index = 0
    while index < len(lines):
        line = lines[index]
        key_match = re.match(r"^([a-z_]+):\s*(.*)$", line)
        if not key_match:
            index += 1
            continue
        key, value = key_match.groups()
        if value in ("|", "|-", ">", ">-"):
            block = []
            index += 1
            while index < len(lines) and (lines[index].startswith("  ") or not lines[index]):
                block.append(lines[index][2:] if lines[index].startswith("  ") else "")
                index += 1
            meta[key] = "\n".join(block).rstrip("\n") + "\n"
            continue
        if value == "":
            items = []
            index += 1
            while index < len(lines) and re.match(r"^\s+- ", lines[index]):
                item = re.sub(r"^\s+- ", "", lines[index]).strip()
                items.append(item.strip('"').strip("'"))
                index += 1
            if key == "correct":
                # Nested recording, per context: the exit under the
                # context actually run is the outcome held correct
                # where TLC is buggy ("all" applies to every run).
                exits = {}
                context = "all"
                while index < len(lines) and (
                        lines[index].startswith("  ") or not lines[index]):
                    context_match = re.match(
                        r"^  ([a-z]+):\s*$", lines[index])
                    exit_match = re.match(
                        r"^\s+exit:\s*(-?\d+)", lines[index])
                    if context_match:
                        context = context_match.group(1)
                    elif exit_match and context not in exits:
                        exits[context] = int(exit_match.group(1))
                    index += 1
                meta["correct_exits"] = exits
            meta[key] = items
            continue
        if value.startswith("[") and value.endswith("]"):
            inner = value[1:-1].strip()
            meta[key] = [item.strip() for item in inner.split(",")] if inner else []
        else:
            meta[key] = value.strip().strip('"')
        index += 1
    return meta


def module_source(text):
    text = HEADER.sub("", text, count=1)
    text = RECORDED.sub("\n", text)
    return text


# The expression contexts from tla-ts's harness: appended source
# and config per context name.
EXPRESSION_CONTEXTS = {
    "assume": ("ASSUME Test\n", ""),
    "init": (
        "VARIABLE conformance_state\n"
        "Init == conformance_state = Test\n"
        "Next == UNCHANGED conformance_state\n"
        "Inv == conformance_state\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    ),
    "next": (
        "VARIABLE conformance_state\n"
        "Init == conformance_state = TRUE\n"
        "Next == conformance_state' = Test\n"
        "Inv == conformance_state\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    ),
    "invariant": (
        "VARIABLE conformance_state\n"
        "Init == conformance_state = TRUE\n"
        "Next == UNCHANGED conformance_state\n"
        "Inv == conformance_state /\\ Test\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    ),
    "property": (
        "VARIABLE conformance_state\n"
        "Spec == conformance_state = TRUE"
        " /\\ [][UNCHANGED conformance_state]_conformance_state\n"
        "Prop == [](conformance_state /\\ Test)\n",
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    ),
}


def expression_module(source, context="invariant"):
    appended = EXPRESSION_CONTEXTS[context][0]
    ends = list(MODULE_END.finditer(source))
    if not ends:
        return None
    at = ends[-1].start()
    return source[:at] + appended + source[at:]


def classify(returncode, stdout, stderr):
    """Map a tla run to an outcome class, plus explored states."""
    states = None
    found = re.search(r"explored (\d+) states", stdout)
    if found:
        states = int(found.group(1))
    if returncode == 0:
        if "no violation within bound" in stdout or "undecided" in stdout:
            return "bound-exceeded", states
        return "success", states
    if returncode == 1:
        if "temporal property" in stdout and "violated" in stdout:
            return "liveness-violation", states
        if "invariant" in stdout and "violated" in stdout:
            return "safety-violation", states
        if "crashed" in stdout:
            return "evaluation-failure", states
        if "action property" in stdout:
            # An implied action violation is TLC exit 13.
            return "liveness-violation", states
        if 'Check: postcondition "' in stdout:
            return "assumption-violation", states
        if "deadlock" in stdout:
            return "deadlock", states
        return "violation-other", states
    message = stderr.strip()
    if "not supported" in message or "no module loading" in message:
        return "unsupported", states
    return "rejected", states


# Which actual classes satisfy a declared outcome. `rejected` is our
# parse/semantic/config error (exit 2): TLC reports some of those as
# evaluation failures (e.g. level checking, exit 76) and some as parse
# or config errors, so it satisfies all three declared outcomes.
# `unsupported` never satisfies anything: it is a gap, not a verdict.
ACCEPTED = {
    "success": {"success"},
    "safety-violation": {"safety-violation"},
    "liveness-violation": {"liveness-violation"},
    "deadlock": {"deadlock"},
    "evaluation-failure": {"evaluation-failure", "rejected"},
    "parse-error": {"rejected"},
    "config-error": {"rejected"},
    "assumption-violation": {
        "assumption-violation", "evaluation-failure", "rejected",
    },
    "assertion-failure": {"evaluation-failure", "rejected"},
    "state-space-too-large": {"bound-exceeded"},
    "usage-error": {"rejected"},
    "tlc-error": {"rejected", "evaluation-failure"},
    "system-error": {"rejected", "evaluation-failure"},
    "any": {
        "success", "safety-violation", "liveness-violation", "deadlock",
        "evaluation-failure", "rejected", "bound-exceeded",
    },
}


# TLC exit codes to outcome classes, for `correct:` recordings.
CORRECT_EXIT_OUTCOMES = {
    0: "success", 1: "tlc-error", 10: "assumption-violation",
    11: "deadlock", 12: "safety-violation",
    13: "liveness-violation", 14: "assertion-failure",
    75: "evaluation-failure", 76: "evaluation-failure",
    77: "evaluation-failure", 150: "parse-error",
    151: "config-error", 152: "state-space-too-large",
    255: "tlc-error",
}


def expected_outcome(meta, context="all"):
    exits = meta.get("correct_exits") or {}
    exit_code = exits.get(context, exits.get("all"))
    if exit_code is not None:
        return CORRECT_EXIT_OUTCOMES.get(exit_code, meta["outcome"])
    return meta["outcome"]


def failure_category(expected, actual):
    if actual == "unsupported":
        return "unsupported-feature"
    if actual == "timeout":
        return "timeout"
    if actual == "bound-exceeded":
        return "bound-exceeded"
    if actual == "rejected":
        return "parser-or-semantic-gap"
    return "verdict-difference"


def signature(message):
    text = re.sub(r"^error: \S+\.tla: ", "", message)
    text = re.sub(r"line \d+", "line N", text)
    text = re.sub(r"'[^']*'", "'X'", text)
    text = re.sub(r"\b\d+\b", "N", text)
    return text[:160]


def collect(corpus, directories, max_bytes):
    tests = []
    for directory in directories:
        root = os.path.join(corpus, directory)
        for dirpath, _, filenames in os.walk(root):
            for filename in sorted(filenames):
                if not filename.endswith(".tla"):
                    continue
                path = os.path.join(dirpath, filename)
                if os.path.getsize(path) > max_bytes:
                    continue
                text = open(path, encoding="utf-8", errors="replace").read()
                meta = parse_metadata(text)
                if not meta or "outcome" not in meta:
                    continue
                tests.append({
                    "id": os.path.relpath(path, corpus)[:-len(".tla")],
                    "path": path,
                    "meta": meta,
                    "source": module_source(text),
                })
    tests.sort(key=lambda test: test["id"])
    return tests


def stride_sample(tests, limit):
    if limit is None or len(tests) <= limit:
        return tests
    step = len(tests) / limit
    return [tests[int(index * step)] for index in range(limit)]


def run_one(binary, test, timeout, max_states):
    meta = test["meta"]
    test_args = meta.get("args") or []
    if isinstance(test_args, str):
        test_args = [test_args]
    includes = meta.get("includes") or []
    if isinstance(includes, str):
        includes = [includes]
    output_files = meta.get("files") or []
    if isinstance(output_files, str):
        output_files = [output_files]
    flags = meta.get("flags") or []
    if isinstance(flags, str):
        flags = [flags]
    config = meta.get("config") or ""
    if not isinstance(config, str):
        config = ""
    source = test["source"]
    run_context = "all"
    if "expression" in flags:
        contexts = meta.get("contexts") or []
        if isinstance(contexts, str):
            contexts = [contexts]
        context = "invariant"
        if contexts and "invariant" not in contexts:
            context = next(
                (name for name in contexts
                 if name in EXPRESSION_CONTEXTS), None)
            if context is None:
                return {"actual": "skipped",
                        "category": "harness-context",
                        "message": f"unknown contexts {contexts}",
                        "states": None}
        wrapped = expression_module(source, context)
        if wrapped is None:
            return {"actual": "skipped", "category": "harness-context",
                    "message": "no module end line", "states": None}
        source = wrapped
        run_context = context
        config = EXPRESSION_CONTEXTS[context][1] + config
    module_name = os.path.basename(test["path"])
    with tempfile.TemporaryDirectory() as tmp:
        module_path = os.path.join(tmp, module_name)
        with open(module_path, "w", encoding="utf-8") as handle:
            handle.write(source)
        if config:
            with open(module_path[:-len(".tla")] + ".cfg", "w",
                      encoding="utf-8") as handle:
                handle.write(config)
        for include in includes:
            source_path = os.path.join(
                os.path.dirname(test["path"]), include)
            target_path = os.path.join(tmp, include)
            os.makedirs(os.path.dirname(target_path), exist_ok=True)
            if os.path.isdir(source_path):
                shutil.copytree(source_path, target_path)
            else:
                shutil.copyfile(source_path, target_path)
        command = [binary, "--max-states", str(max_states)]
        # The tla-ts harness runs TLC with -tool unless the test
        # is flagged exit-only (AssertError tests, whose exact
        # message match tool markup would break).
        if "exit-only" not in flags:
            command.append("-tool")
        if ("CHECK_DEADLOCK FALSE" not in config
                and "-deadlock" not in test_args):
            command.append("-checkDeadlock")
        command += test_args
        command.append(module_path)
        try:
            done = subprocess.run(command, capture_output=True, text=True,
                                  timeout=timeout, cwd=tmp)
        except subprocess.TimeoutExpired:
            return {"actual": "timeout", "category": "timeout",
                    "message": f"over {timeout}s", "states": None}
        missing_files = [
            name for name in output_files
            if not os.path.exists(os.path.join(tmp, name))
        ]
    actual, states = classify(done.returncode, done.stdout, done.stderr)
    stderr_lines = done.stderr.strip().splitlines()
    stdout_lines = [
        line for line in done.stdout.strip().splitlines()
        if line.startswith("Check:")
    ]
    message = (stderr_lines or stdout_lines or [""])[0]
    if missing_files:
        return {"actual": actual,
                "message": f"missing output file {missing_files[0]}",
                "states": states, "category": "harness-files",
                "context": run_context}
    return {"actual": actual, "message": message, "states": states,
            "category": None, "context": run_context}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("corpus", help="path to tla-ts packages/conformance/test/tlc")
    parser.add_argument("--dirs", nargs="+",
                        default=["expressions", "standard", "checker"])
    parser.add_argument("--limit", type=int, default=None,
                        help="stride-sample at most N tests (deterministic)")
    parser.add_argument("--max-bytes", type=int, default=8192)
    parser.add_argument("--timeout", type=float, default=10.0)
    parser.add_argument("--max-states", type=int, default=100_000)
    parser.add_argument("--binary", default=".build/debug/tla")
    parser.add_argument("--json", default=None, help="write per-test records here")
    parser.add_argument("--show", type=int, default=15,
                        help="failure signatures to print")
    args = parser.parse_args()

    args.binary = os.path.abspath(args.binary)
    tests = stride_sample(collect(args.corpus, args.dirs, args.max_bytes),
                          args.limit)
    records = []
    for test in tests:
        result = run_one(args.binary, test, args.timeout, args.max_states)
        expected = expected_outcome(test["meta"], result.get("context", "all"))
        passed = (result["actual"] in ACCEPTED.get(expected, set())
                  and result["category"] != "harness-files")
        if not passed and result["category"] is None:
            result["category"] = failure_category(expected, result["actual"])
        records.append({
            "id": test["id"], "expected": expected,
            "actual": result["actual"], "passed": passed,
            "category": result["category"], "message": result["message"],
            "states": result["states"],
        })

    def summarise(rows, label):
        total = len(rows)
        passed = sum(1 for row in rows if row["passed"])
        skipped = sum(1 for row in rows if row["actual"] == "skipped")
        rate = f"{100.0 * passed / total:.1f}%" if total else "-"
        print(f"{label:16} {passed:5}/{total:<5} {rate:>7}  skipped {skipped}")

    for directory in args.dirs:
        summarise([r for r in records if r["id"].startswith(directory + "/")],
                  directory)
    summarise(records, "TOTAL")
    categories = collections.Counter(
        r["category"] for r in records if not r["passed"])
    print("failure categories:", dict(categories.most_common()))
    signatures = collections.Counter(
        signature(r["message"]) for r in records
        if not r["passed"] and r["actual"] != "skipped")
    print(f"top failure signatures (of {len(signatures)} distinct):")
    for text, count in signatures.most_common(args.show):
        print(f"  {count:4}  {text}")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as handle:
            json.dump(records, handle, indent=1)
    return 0 if all(r["passed"] for r in records) else 1


if __name__ == "__main__":
    sys.exit(main())
