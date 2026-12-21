#!/usr/bin/env python3
"""Verify generated TLA+ against the real SANY parser and TLC checker.

For every Swift model in Examples/ (the source-frontend inputs; the DSL
and macro examples are library code whose generated TLA+ is pinned
byte-identical to a source example by the equivalence tests), this
script:

  1. runs the `tla` CLI, capturing the generated TLA+ module and our
     checker's verdict / explored-state count,
  2. derives a .cfg from the generated module (SPECIFICATION Spec,
     INVARIANT / PROPERTY / VIEW / SYMMETRY / CONSTRAINT /
     ACTION_CONSTRAINT entries read from the definitions and the
     `\\* KIND name` comments codegen emits, CHECK_DEADLOCK FALSE to
     match our checker's default, CONSTANTS Null = Null when the
     module declares it),
  3. parses the module with SANY (tla2sany.SANY) and model-checks it
     with TLC (tlc2.TLC),
  4. compares TLC's verdict and distinct-state count with ours.

The tla2tools.jar is not committed. Fetch it and a JRE (see
Conformance/README.md, "Real TLC / SANY verification"), then run:

  JAVA=/path/to/java TLA2TOOLS_JAR=/path/to/tla2tools.jar \
      python3 Conformance/verify_with_tlc.py

Exit code 0 when every model agrees, 1 on any mismatch, 2 on setup
problems. State counts are compared only when both checkers exhaust
the state space (a violation stops exploration at a search-order
dependent point); verdicts are always compared.
"""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "Examples"
# Library-code examples: not CLI inputs. Their generated TLA+ is
# byte-identical to bank-transfer-dict-guarded.swift (DSLTests /
# MacroTests), which is verified here.
SKIP = {"dsl-bank.swift", "macro-bank.swift"}


def run(cmd, cwd=None, timeout=300):
    return subprocess.run(
        cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout
    )


def derive_cfg(tla: str) -> str:
    """Build the .cfg TLC needs from the generated module text."""
    lines = ["SPECIFICATION Spec", "CHECK_DEADLOCK FALSE"]
    constants = re.search(r"^CONSTANTS (.+)$", tla, re.M)
    if constants:
        # Model values (Null, @symmetric cases) assign to themselves.
        lines.append("CONSTANTS")
        lines += [f"{name.strip()} = {name.strip()}"
                  for name in constants.group(1).split(",")]
    marked = {}
    for kind, name in re.findall(
        r"\\\* (VIEW|SYMMETRY|CONSTRAINT|ACTION_CONSTRAINT|PROPERTY) (\w+)",
        tla,
    ):
        marked[name] = kind
    # Definitions after Spec: invariants, temporal predicates, step
    # predicates, view, symmetry, refinement mapping/instance/property,
    # temporal properties.
    after_spec = tla.split("Spec ==", 1)[1] if "Spec ==" in tla else ""
    defs = re.findall(r"^(\w+) ==", after_spec, re.M)
    # Temporal predicate bases are referenced by <name>Property defs.
    bases = set()
    for body in re.findall(r"^\w+Property == (.+)$", after_spec, re.M):
        # Longest operators first: <>[]P must not match as <> then
        # fail on the bracket, which would drop P from bases and
        # misclassify the predicate as an invariant in the cfg.
        bases.update(re.findall(r"(?:\[\]<>|<>\[\]|<>|~>)\s*(\w+)", body))
        bases.update(re.findall(r"(\w+)\s*~>", body))
    for name in defs:
        if name in marked:
            lines += [marked[name], name]
        elif name.endswith("Property"):
            lines += ["PROPERTY", name]
        elif name in bases or name.startswith("RefinementInstance"):
            continue
        elif re.search(rf"^{name} == \[.*\|->", after_spec, re.M):
            continue  # refinement mapping record
        else:
            lines += ["INVARIANT", name]
    return "\n".join(lines) + "\n"


def our_verdict(cli_stdout: str, cli_exit: int):
    match = re.search(r"explored (\d+) states", cli_stdout)
    states = int(match.group(1)) if match else None
    exhausted = "state space exhausted" in cli_stdout
    return cli_exit, states, exhausted


def tlc_verdict(output: str):
    distinct = None
    match = re.search(r"(\d+) distinct states found", output)
    if match:
        distinct = int(match.group(1))
    if "No error has been found" in output:
        return "ok", distinct
    if "Invariant" in output and "is violated" in output:
        return "invariant", distinct
    if "Temporal property" in output and "was violated" in output:
        return "temporal", distinct
    if "Action property" in output and "violated" in output:
        return "action", distinct
    if "Deadlock reached" in output:
        return "deadlock", distinct
    return "error", distinct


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
    version = run([java, "-jar", jar, "-help"])
    print((version.stdout + version.stderr).splitlines()[0])

    models = sorted(
        p for p in EXAMPLES.glob("*.swift") if p.name not in SKIP
    )
    failures = []
    with tempfile.TemporaryDirectory(prefix="tla-verify-") as tmp:
        work = Path(tmp)
        # Sibling modules a generated module may INSTANCE (refines).
        for sibling in EXAMPLES.glob("*.tla"):
            (work / sibling.name).write_text(sibling.read_text())
        for model in models:
            cli = run([tla_bin, str(model)])
            tla = cli.stdout.split("\n====\n")[0] + "\n====\n"
            module = re.search(r"MODULE (\w+)", tla).group(1)
            (work / f"{module}.tla").write_text(tla)
            (work / f"{module}.cfg").write_text(derive_cfg(tla))
            sany = run(
                [java, "-cp", jar, "tla2sany.SANY", f"{module}.tla"],
                cwd=work,
            )
            sany_ok = sany.returncode == 0 and "Semantic errors" not in (
                sany.stdout + sany.stderr
            )
            tlc = run(
                [java, "-jar", jar, "-workers", "1", f"{module}.tla"],
                cwd=work,
            )
            verdict, distinct = tlc_verdict(tlc.stdout + tlc.stderr)
            exit_code, states, exhausted = our_verdict(
                cli.stdout, cli.returncode
            )
            agree = sany_ok and (
                (exit_code == 0 and verdict == "ok")
                or (exit_code == 1 and verdict in
                    ("invariant", "temporal", "action"))
            )
            count_note = ""
            if exhausted and verdict == "ok" and states is not None:
                if distinct != states:
                    agree = False
                    count_note = f" states ours={states} tlc={distinct}"
                else:
                    count_note = f" states={states}"
            status = "OK " if agree else "FAIL"
            print(
                f"{status} {model.name:38} module={module:22} "
                f"sany={'ok' if sany_ok else 'ERROR'} "
                f"ours=exit{exit_code} tlc={verdict}{count_note}"
            )
            if not agree:
                failures.append(model.name)
                print("--- generated TLA+ ---")
                print(tla)
                print("--- cfg ---")
                print(derive_cfg(tla))
                print("--- SANY ---")
                print(sany.stdout + sany.stderr)
                print("--- TLC ---")
                print(tlc.stdout + tlc.stderr)
        # Hand-written modules with their own .cfg: the example
        # two-phase commit and the three benchmark specs. Our checker
        # explores them through the .tla frontend; TLC through the
        # same .cfg. Distinct-state counts must match the recorded
        # benchmark values as well as each other.
        handwritten = [EXAMPLES / "TwoPhaseCommit.tla"]
        if os.environ.get("VERIFY_BENCHMARKS"):
            # Opt-in: our checker needs minutes on the two large specs
            # in a debug build; point TLA_BIN at a release build.
            handwritten += [
                ROOT / "Conformance/queue/Queue.tla",
                ROOT / "Conformance/commit/Commit.tla",
                ROOT / "Conformance/philosophers/Philosophers.tla",
            ]
        total = len(models)
        for module_path in handwritten:
            total += 1
            cli = run([tla_bin, "--max-states", "1000000", str(module_path)],
                      timeout=900)
            exit_code, states, exhausted = our_verdict(cli.stdout, cli.returncode)
            # SANY/TLC write trace/state artifacts beside the module;
            # run them on a copy so the working tree stays clean.
            copy_dir = work / module_path.stem
            copy_dir.mkdir(exist_ok=True)
            for sibling in module_path.parent.iterdir():
                if sibling.suffix in (".tla", ".cfg"):
                    (copy_dir / sibling.name).write_text(sibling.read_text())
            sany = run(
                [java, "-cp", jar, "tla2sany.SANY", module_path.name],
                cwd=copy_dir,
            )
            sany_ok = sany.returncode == 0
            tlc = run(
                [java, "-jar", jar, "-workers", "1", module_path.name],
                cwd=copy_dir, timeout=900,
            )
            verdict, distinct = tlc_verdict(tlc.stdout + tlc.stderr)
            agree = (
                sany_ok and exit_code == 0 and verdict == "ok"
                and exhausted and distinct == states
            )
            print(
                f"{'OK ' if agree else 'FAIL'} "
                f"{module_path.relative_to(ROOT)!s:38} "
                f"sany={'ok' if sany_ok else 'ERROR'} "
                f"ours=exit{exit_code} states={states} "
                f"tlc={verdict} distinct={distinct}"
            )
            if not agree:
                failures.append(str(module_path))
                print(tlc.stdout + tlc.stderr)
    print(f"\n{total - len(failures)}/{total} models agree")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
