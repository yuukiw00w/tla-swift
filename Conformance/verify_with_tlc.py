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

Models whose state space is unbounded (our checker reports the
search cut off at its state bound -- the prover examples) cannot be
exhausted by TLC either; those get SANY plus a depth-bounded TLC
run (-dfid 8, no violation expected) and no count comparison, and
the output line says so. The hand-written modules in Examples/ are
checked the same way under their own .cfg when one exists, else a
derived one; a THEOREM of the form Spec => <temporal formula> is
appended to the copy as a PROPERTY definition so TLC checks the
theorem statement itself. A module with no Spec (prove-smt.tla)
gets SANY only.

TLC writes state files under the system temp directory; on a VM
with a small tmpfs /tmp, point TMPDIR (and -Djava.io.tmpdir via
JAVA_TOOL_OPTIONS) at disk-backed storage first.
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
# Depth bound for the TLC cross-check of unbounded models.
DFID_DEPTH = 8


def run(cmd, cwd=None, timeout=300):
    return subprocess.run(
        cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout
    )


def theorem_properties(tla: str):
    """(name, formula) for THEOREM Name == Spec => <temporal formula>."""
    found = []
    pattern = re.compile(
        r"^THEOREM\s+(?:(\w+)\s*==\s*)?Spec\s*=>\s*(.+?)"
        r"(?=^THEOREM\s|^PROOF\b|^====)",
        re.M | re.S,
    )
    for index, (name, formula) in enumerate(pattern.findall(tla)):
        formula = " ".join(formula.split())
        found.append((f"Verify{name or index}", formula))
    return found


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
    # Predicates a THEOREM statement mentions are its subject, not
    # invariants (Done in prove-temporal.tla is false initially).
    for _name, formula in theorem_properties(tla):
        bases.update(re.findall(r"\b(\w+)\b", formula))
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
    cutoff = "search was cut off" in cli_stdout
    return cli_exit, states, exhausted, cutoff


def tlc_verdict(output: str, bounded: bool = False):
    distinct = None
    # Last match: a -dfid run reports distinct counts per level,
    # and the final line is the total.
    matches = re.findall(r"(\d+) distinct states found", output)
    if matches:
        distinct = int(matches[-1])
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
    if bounded and distinct is not None and "Error:" not in output:
        # A -dfid run that finds nothing prints no success line;
        # finishing the bounded search is the ok verdict.
        return "ok", distinct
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
            exit_code, states, exhausted, cutoff = our_verdict(
                cli.stdout, cli.returncode
            )
            # Unbounded model: TLC cannot exhaust it either, so
            # cross-check to a bounded depth instead of hanging.
            tlc_cmd = [java, "-jar", jar, "-workers", "1"]
            if cutoff:
                tlc_cmd += ["-dfid", str(DFID_DEPTH)]
            tlc = run(tlc_cmd + [f"{module}.tla"], cwd=work)
            verdict, distinct = tlc_verdict(
                tlc.stdout + tlc.stderr, bounded=cutoff
            )
            agree = sany_ok and (
                (exit_code == 0 and verdict == "ok")
                or (exit_code == 1 and verdict in
                    ("invariant", "temporal", "action"))
            )
            count_note = ""
            if cutoff:
                count_note = (
                    f" dfid{DFID_DEPTH} distinct={distinct}"
                    " (unbounded; no count compare)"
                )
            elif exhausted and verdict == "ok" and states is not None:
                if distinct != states:
                    agree = False
                    count_note = f" states ours={states} tlc={distinct}"
                else:
                    count_note = f" states={states}"
            status = "OK " if agree else "FAIL"
            print(
                f"{status} {model.name:38} module={module:22} "
                f"sany={'ok' if sany_ok else 'ERROR'} "
                f"ours=exit{exit_code} tlc={verdict}{count_note}",
                flush=True,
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
        # Hand-written modules: every Examples/*.tla, plus the
        # three benchmark specs under VERIFY_BENCHMARKS. Our checker
        # and TLC run under the same .cfg (the module's own when one
        # exists, else derived; CHECK_DEADLOCK FALSE appended when
        # absent, matching our default). THEOREM statements of the
        # form Spec => <temporal formula> become PROPERTY
        # definitions appended to the copy. A module with no Spec
        # gets SANY only.
        handwritten = sorted(EXAMPLES.glob("*.tla"))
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
            tla = module_path.read_text()
            module = re.search(r"MODULE (\w+)", tla).group(1)
            # SANY/TLC write trace/state artifacts beside the module;
            # run them on a copy so the working tree stays clean. The
            # copy is named after the module (prove-temporal.tla
            # declares MODULE ProveTemporal).
            copy_dir = work / f"hand-{module_path.stem}"
            copy_dir.mkdir(exist_ok=True)
            for sibling in module_path.parent.glob("*.tla"):
                if sibling != module_path:
                    (copy_dir / sibling.name).write_text(
                        sibling.read_text()
                    )
            properties = theorem_properties(tla)
            augmented = tla
            if properties:
                defs = "\n".join(
                    f"{name} == {formula}" for name, formula in properties
                )
                augmented = tla.replace("====", defs + "\n====", 1)
            (copy_dir / f"{module}.tla").write_text(augmented)
            sany = run(
                [java, "-cp", jar, "tla2sany.SANY", f"{module}.tla"],
                cwd=copy_dir,
            )
            sany_ok = sany.returncode == 0 and "Semantic errors" not in (
                sany.stdout + sany.stderr
            )
            label = str(module_path.relative_to(ROOT))
            if not re.search(r"^Spec ==", tla, re.M):
                # prove-smt.tla uses BY SMTT, this tool's SMT-backend
                # proof step; SANY does not know the operator. That
                # is a documented extension, not a defect, as long
                # as it is the only semantic error.
                sany_out = sany.stdout + sany.stderr
                extension_only = (
                    not sany_ok
                    and "Unknown operator: `SMTT'" in sany_out
                    and sany_out.count("Unknown operator") ==
                    sany_out.count("Unknown operator: `SMTT'")
                )
                if extension_only:
                    sany_ok = True
                print(
                    f"{'OK ' if sany_ok else 'FAIL'} {label:38} "
                    f"sany={'extension (BY SMTT unknown to SANY)' if extension_only else 'ok' if sany_ok else 'ERROR'} "
                    "(no Spec; SANY only)",
                    flush=True,
                )
                if not sany_ok:
                    failures.append(label)
                    print(sany.stdout + sany.stderr)
                continue
            sibling_cfg = module_path.with_suffix(".cfg")
            cfg = (
                sibling_cfg.read_text()
                if sibling_cfg.exists()
                else derive_cfg(tla)
            )
            for name, _formula in properties:
                if name not in cfg:
                    cfg += f"PROPERTY\n{name}\n"
            if "CHECK_DEADLOCK" not in cfg:
                cfg += "CHECK_DEADLOCK FALSE\n"
            (copy_dir / f"{module}.cfg").write_text(cfg)
            cli = run(
                [tla_bin, "--max-states", "1000000",
                 "-config", f"{module}.cfg", f"{module}.tla"],
                cwd=copy_dir, timeout=900,
            )
            exit_code, states, exhausted, cutoff = our_verdict(
                cli.stdout, cli.returncode
            )
            tlc_cmd = [java, "-jar", jar, "-workers", "1"]
            if cutoff:
                # Unbounded: rerun ours depth-bounded too, and
                # compare only that neither finds a violation.
                cli = run(
                    [tla_bin, "-dfid", str(DFID_DEPTH),
                     "-config", f"{module}.cfg", f"{module}.tla"],
                    cwd=copy_dir, timeout=900,
                )
                exit_code, states, exhausted, _ = our_verdict(
                    cli.stdout, cli.returncode
                )
                tlc_cmd += ["-dfid", str(DFID_DEPTH)]
            tlc = run(
                tlc_cmd + [f"{module}.tla"], cwd=copy_dir, timeout=900
            )
            verdict, distinct = tlc_verdict(
                tlc.stdout + tlc.stderr, bounded=cutoff
            )
            agree = sany_ok and (
                (exit_code == 0 and verdict == "ok")
                or (exit_code == 1 and verdict in
                    ("invariant", "temporal", "action"))
            )
            count_note = f"states={states} distinct={distinct}"
            if cutoff:
                count_note = (
                    f"dfid{DFID_DEPTH} distinct={distinct}"
                    " (unbounded; no count compare)"
                )
            elif exhausted and verdict == "ok" and distinct != states:
                agree = False
            print(
                f"{'OK ' if agree else 'FAIL'} {label:38} "
                f"sany={'ok' if sany_ok else 'ERROR'} "
                f"ours=exit{exit_code} tlc={verdict} {count_note}",
                flush=True,
            )
            if not agree:
                failures.append(label)
                print("--- cfg ---")
                print(cfg)
                print("--- ours ---")
                print(cli.stdout + cli.stderr)
                print("--- SANY ---")
                print(sany.stdout + sany.stderr)
                print("--- TLC ---")
                print(tlc.stdout + tlc.stderr)
    print(f"\n{total - len(failures)}/{total} models agree")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
