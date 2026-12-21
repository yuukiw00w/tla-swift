#!/usr/bin/env python3
"""Differential-test liveness verdicts against the real TLC.

The general harness (verify_with_tlc.py) compares verdicts only
coarsely (ok vs any violation). This one focuses on temporal
properties: every model in Conformance/liveness/ plus the temporal
Examples (job, flap, signal and their fair variants) is checked by
our CLI and by TLC on the generated TLA+ + derived .cfg, in two
modes:

  - default: deadlock checking off on both sides
    (CHECK_DEADLOCK FALSE in the cfg),
  - deadlock: -checkDeadlock on our side, CHECK_DEADLOCK TRUE in
    the cfg, so a model that both deadlocks and breaks a temporal
    property must be reported the same way by both.

The compared verdict is the category: ok / invariant / temporal /
deadlock. Distinct-state counts are compared in default mode when
both exhaust the space. The models cover @eventually,
@alwaysEventually, @eventuallyAlways, @leadsTo (including a
vacuous antecedent), weak vs strong fairness, fairness that
becomes vacuous, per-argument-instance fairness (enum and Int
parameters), stuttering in terminal states, and safety+liveness
violated together.

Fetch tla2tools.jar and a JRE first (see Conformance/README.md,
"Real TLC / SANY verification"), build the CLI, then run:

  JAVA=/path/to/java TLA2TOOLS_JAR=/path/to/tla2tools.jar \
      python3 Conformance/verify_liveness_with_tlc.py

Exit code 0 when every comparison agrees, 1 on any mismatch,
2 on setup problems.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_with_tlc import derive_cfg, run, tlc_verdict

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = [
    "job.swift",
    "job-fair.swift",
    "flap.swift",
    "flap-strong-fair.swift",
    "signal.swift",
]


def our_category(cli_stdout: str, cli_exit: int):
    if "temporal property" in cli_stdout and "violated" in cli_stdout:
        category = "temporal"
    elif "deadlock reached" in cli_stdout:
        category = "deadlock"
    elif "invariant" in cli_stdout and "violated" in cli_stdout:
        category = "invariant"
    elif cli_exit == 0 and "no violation" in cli_stdout:
        category = "ok"
    else:
        category = f"error(exit{cli_exit})"
    match = re.search(r"explored (\d+) states", cli_stdout)
    states = int(match.group(1)) if match else None
    exhausted = "state space exhausted" in cli_stdout
    return category, states, exhausted


def main() -> int:
    java = os.environ.get("JAVA", "java")
    jar = os.environ.get("TLA2TOOLS_JAR")
    tla_bin = os.environ.get("TLA_BIN", str(ROOT / ".build/debug/tla"))
    if not jar or not Path(jar).exists():
        print("TLA2TOOLS_JAR must point at tla2tools.jar", file=sys.stderr)
        return 2
    if not Path(tla_bin).exists():
        print(f"tla CLI not built at {tla_bin} (swift build first)",
              file=sys.stderr)
        return 2

    models = sorted((ROOT / "Conformance/liveness").glob("*.swift"))
    models += [ROOT / "Examples" / name for name in EXAMPLES]
    failures = []
    comparisons = 0
    with tempfile.TemporaryDirectory(prefix="tla-liveness-") as tmp:
        work = Path(tmp)
        for model in models:
            base = run([tla_bin, str(model)])
            tla = base.stdout.split("\n====\n")[0] + "\n====\n"
            module = re.search(r"MODULE (\w+)", tla).group(1)
            (work / f"{module}.tla").write_text(tla)
            cfg = derive_cfg(tla)
            for mode in ("default", "deadlock"):
                comparisons += 1
                if mode == "deadlock":
                    cli = run([tla_bin, "-checkDeadlock", str(model)])
                    mode_cfg = cfg.replace(
                        "CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE")
                else:
                    cli = base
                    mode_cfg = cfg
                (work / f"{module}.cfg").write_text(mode_cfg)
                tlc = run(
                    [java, "-jar", jar, "-workers", "1",
                     f"{module}.tla"],
                    cwd=work,
                )
                verdict, distinct = tlc_verdict(tlc.stdout + tlc.stderr)
                category, states, exhausted = our_category(
                    cli.stdout, cli.returncode)
                agree = verdict == category
                count_note = ""
                if (mode == "default" and exhausted and verdict == "ok"
                        and states is not None):
                    if distinct != states:
                        agree = False
                        count_note = f" states ours={states} tlc={distinct}"
                    else:
                        count_note = f" states={states}"
                status = "OK " if agree else "FAIL"
                print(
                    f"{status} {model.name:34} {mode:8} "
                    f"ours={category:10} tlc={verdict}{count_note}"
                )
                if not agree:
                    failures.append(f"{model.name} ({mode})")
                    print("--- generated TLA+ ---")
                    print(tla)
                    print("--- cfg ---")
                    print(mode_cfg)
                    print("--- our CLI ---")
                    print(cli.stdout + cli.stderr)
                    print("--- TLC ---")
                    print(tlc.stdout + tlc.stderr)
    print(f"\n{comparisons - len(failures)}/{comparisons} "
          f"liveness comparisons agree "
          f"({len(models)} models x 2 modes)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
