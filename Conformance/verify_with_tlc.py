#!/usr/bin/env python3
"""Verify generated TLA+ against the real SANY parser and TLC checker.

For every Swift model in Examples/ (the source-frontend inputs,
including the multi-file example as one model over both its files;
the DSL and macro examples are library code whose generated TLA+
is pinned byte-identical to a source example by the equivalence
tests), this script:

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

Three proof-syntax extensions are unknown to SANY and are accepted
as documented extensions, never silently: `BY SMTT` (the SMT
backend step), bare library-lemma citations (`BY AppendLen` and
kin; the names are read from the registry in
Sources/TLASwift/LibraryLemmas.swift), and an ASSUME/PROVE
statement as a BY/USE fact. The first two surface as SANY
"Unknown operator" semantic errors naming only extension
operators; the third is a SANY parse error, accepted only when
the module actually contains such a fact and a proof-stripped
copy parses cleanly. TLC parses the whole module too, so when an
extension is present TLC runs on a copy with proof bodies
replaced by PROOF OMITTED (proofs do not affect model checking;
theorem statements and the appended PROPERTY definitions stay).
Our checker always runs on the original module.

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
# State cap for the hand-written Examples: the finite ones exhaust
# in tens of states, and the unbounded prover examples (a queue
# that only grows) are cut off here and cross-checked depth-bounded
# instead. A cap of 1,000,000 made our checker grind through a
# million ever-longer queues before reporting the cutoff. The
# opt-in benchmark specs keep the large cap.
HANDWRITTEN_MAX_STATES = 2000
BENCHMARK_MAX_STATES = 1000000
# Heap for SANY/TLC. The break-continue example's generated
# module is 4.3 MB of unrolled paths; SANY's level check
# and TLC's semantic processing run out of the default heap
# (and TLC's 2 GB) on it, so the harness names the heap
# instead of depending on the machine's default.
JAVA_HEAP = "-Xmx4g"


def java_command(java, args):
    return [java, JAVA_HEAP, *args]


def swift_models():
    """(label, [paths]) for every Swift example model.

    The top-level Examples/*.swift files are one model each
    (minus SKIP); Examples/multi-file/ is one model split
    over several files, passed to the CLI together.
    """
    models = [
        (path.name, [path])
        for path in sorted(EXAMPLES.glob("*.swift"))
        if path.name not in SKIP
    ]
    for directory in sorted(
        path for path in EXAMPLES.iterdir() if path.is_dir()
    ):
        paths = sorted(directory.glob("*.swift"))
        if paths:
            label = directory.name + "/" + "+".join(
                path.name for path in paths
            )
            models.append((label, paths))
    return sorted(models)


def run(cmd, cwd=None, timeout=300):
    try:
        return subprocess.run(
            cmd, cwd=cwd, capture_output=True, text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as expired:
        # A hung checker is a FAIL for that model, not a crash
        # that loses every other model's result.
        return subprocess.CompletedProcess(
            cmd,
            124,
            stdout=expired.stdout or "",
            stderr=(expired.stderr or "")
            + f"\nError: timed out after {timeout}s\n",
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


def library_lemma_names():
    """Registry names from Sources/TLASwift/LibraryLemmas.swift."""
    registry = (
        ROOT / "Sources" / "TLASwift" / "LibraryLemmas.swift"
    ).read_text()
    return set(re.findall(r'^\s+name: "(\w+)"', registry, re.M))


def sany_extension_errors(output: str):
    """Extension operator names if every SANY error is one, else None.

    `BY SMTT` and bare library-lemma citations are this tool's
    proof-syntax extensions; SANY reports each as an unknown
    operator. Any other semantic error (or a parse error) is a
    real failure, not an extension.
    """
    if "***Parse Error***" in output or "Semantic errors" not in output:
        return None
    unknown = re.findall(r"Unknown operator: `([\w!]+)'", output)
    if not unknown:
        return None
    # Hiding a library lemma also draws SANY's fact-form error;
    # it is a consequence of the same extension, not a defect.
    hide_facts = output.count(
        "The only expression allowed as a fact in a HIDE is"
    )
    count = re.search(r"\*\*\* Errors: (\d+)", output)
    if count and int(count.group(1)) != len(unknown) + hide_facts:
        return None
    allowed = library_lemma_names() | {"SMTT"}
    if any(name.split("!")[-1] not in allowed for name in unknown):
        return None
    return unknown


def strip_proofs(tla: str) -> str:
    """Replace every proof body with PROOF OMITTED.

    For the TLC copy of a module whose proofs use an extension
    SANY/TLC cannot parse. Theorem statements stay; only the
    proof following each one is dropped.
    """
    terminator = re.compile(
        r"^(THEOREM|LEMMA|PROPOSITION|COROLLARY|EXTENDS|VARIABLES?|"
        r"CONSTANTS?|INSTANCE|LOCAL|====|----|\w+(\([^)]*\))? ==)"
    )
    out = []
    skipping = False
    for line in tla.splitlines():
        if skipping:
            if terminator.match(line):
                skipping = False
            else:
                continue
        if re.match(r"^PROOF\b", line):
            out.append("PROOF OMITTED")
            skipping = True
            continue
        out.append(line)
    return "\n".join(out) + "\n"


def definition_bodies(tla: str):
    """Definition name -> body text (continuation lines included)."""
    bodies = {}
    name = None
    for line in tla.splitlines():
        match = re.match(r"^(\w+)(\([^)]*\))? ==\s?(.*)$", line)
        if match:
            name = match.group(1)
            bodies[name] = match.group(3)
        elif name is not None and (
            line[:1] in (" ", "\t") or line.startswith("/\\")
            or line.startswith("\\/")
        ):
            bodies[name] += "\n" + line
        else:
            name = None
    return bodies


def _without_strings(body: str) -> str:
    return re.sub(r'"[^"]*"', '""', body)


def _is_temporal(name: str, bodies, seen=frozenset()) -> bool:
    """Body mentions primes/temporal operators, or a temporal def."""
    if name == "Spec" or name in seen or name not in bodies:
        return name == "Spec"
    body = _without_strings(bodies[name])
    if re.search(r"\[\]|<>|WF_|SF_|~>|'", body):
        return True
    return any(
        _is_temporal(ref, bodies, seen | {name})
        for ref in re.findall(r"\b(\w+)\b", body)
        if ref in bodies
    )


def _is_boolean_shaped(body: str, bodies=None, seen=frozenset()) -> bool:
    """Body reads as a predicate, not a set/value definition."""
    body = _without_strings(body).strip()
    if body.startswith("<<") or (body.startswith("[") and "|->" in body):
        return False
    # A bare alias (staysSmall == small in generated code, where
    # small == count < 3) or a bare Bool variable is a predicate;
    # dropping it would leave TLC exploring without the invariant
    # that bounds the model.
    alias = re.fullmatch(r"~?\(?(\w+)\)?", body)
    if alias:
        target = alias.group(1)
        if bodies and target in bodies and target not in seen:
            return _is_boolean_shaped(
                bodies[target], bodies, seen | {target}
            )
        return target not in ("Nat", "Int", "STRING", "BOOLEAN")
    return bool(
        re.search(
            r"<=|>=|#|=|<|>|\\in\b|\\notin\b|\\subseteq\b|/\\|\\/|"
            r"=>|<=>|\\A\b|\\E\b|\bTRUE\b|\bFALSE\b",
            body,
        )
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
    # Predicates a THEOREM statement mentions are its subject, not
    # invariants (Done in prove-temporal.tla is false initially).
    for _name, formula in theorem_properties(tla):
        bases.update(re.findall(r"\b(\w+)\b", formula))
    bodies = definition_bodies(tla)
    for name in defs:
        if name in marked:
            lines += [marked[name], name]
        elif name.endswith("Property"):
            lines += ["PROPERTY", name]
        elif name in bases or name.startswith("RefinementInstance"):
            continue
        elif re.search(rf"^{name} == \[.*\|->", after_spec, re.M):
            continue  # refinement mapping record
        elif _is_temporal(name, bodies) or not _is_boolean_shaped(
            bodies.get(name, ""), bodies
        ):
            # A fair-spec definition (FairSpec == Spec /\ WF_...)
            # or a set/value definition (Pairs == Nat \X Nat)
            # after Spec is not a state predicate; putting it in
            # the cfg as an INVARIANT makes both checkers reject
            # the cfg itself.
            continue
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
    if re.search(
        r"Error: (Attempted to apply|Evaluating|Division by zero|"
        r"The exception was a java\.lang\.ArithmeticException)",
        output,
    ):
        # A runtime evaluation crash (Tail of the empty
        # sequence in prove-seq-closure.tla): our checker
        # reports the same crash, so it is its own verdict
        # category, distinct from a parse/semantic error.
        return "crash", distinct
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
    version = run(java_command(java, ["-jar", jar, "-help"]))
    print((version.stdout + version.stderr).splitlines()[0])

    models = swift_models()
    failures = []
    with tempfile.TemporaryDirectory(prefix="tla-verify-") as tmp:
        work = Path(tmp)
        # Sibling modules a generated module may INSTANCE (refines).
        for sibling in EXAMPLES.glob("*.tla"):
            (work / sibling.name).write_text(sibling.read_text())
        for label, paths in models:
            cli = run([tla_bin, *[str(path) for path in paths]])
            tla = cli.stdout.split("\n====\n")[0] + "\n====\n"
            module = re.search(r"MODULE (\w+)", tla).group(1)
            (work / f"{module}.tla").write_text(tla)
            (work / f"{module}.cfg").write_text(derive_cfg(tla))
            sany = run(
                java_command(java, ["-cp", jar, "tla2sany.SANY",
                                    f"{module}.tla"]),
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
            tlc_cmd = java_command(
                java, ["-jar", jar, "-workers", "1"])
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
                or ("model crashed" in cli.stdout
                    and verdict == "crash")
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
                f"{status} {label:38} module={module:22} "
                f"sany={'ok' if sany_ok else 'ERROR'} "
                f"ours=exit{exit_code} tlc={verdict}{count_note}",
                flush=True,
            )
            if not agree:
                failures.append(label)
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
                java_command(java, ["-cp", jar, "tla2sany.SANY",
                                    f"{module}.tla"]),
                cwd=copy_dir,
            )
            sany_out = sany.stdout + sany.stderr
            sany_ok = sany.returncode == 0 and "Semantic errors" not in (
                sany_out
            )
            # Documented proof-syntax extensions SANY cannot
            # parse: BY SMTT and bare library-lemma citations
            # (unknown operators, and nothing else), and an
            # ASSUME/PROVE statement as a BY/USE fact (a parse
            # error, accepted only if the module contains such a
            # fact and the proof-stripped copy parses cleanly).
            extension = None
            if not sany_ok:
                extension = sany_extension_errors(sany_out)
            if not sany_ok and extension is None and re.search(
                r"\b(BY|USE) ASSUME\b", tla
            ):
                stripped_dir = copy_dir / "stripped"
                stripped_dir.mkdir(exist_ok=True)
                for sibling in module_path.parent.glob("*.tla"):
                    if sibling != module_path:
                        (stripped_dir / sibling.name).write_text(
                            sibling.read_text()
                        )
                (stripped_dir / f"{module}.tla").write_text(
                    strip_proofs(augmented)
                )
                retry = run(
                    java_command(
                        java,
                        ["-cp", jar, "tla2sany.SANY",
                         f"{module}.tla"],
                    ),
                    cwd=stripped_dir,
                )
                if retry.returncode == 0 and "Semantic errors" not in (
                    retry.stdout + retry.stderr
                ):
                    extension = ["ASSUME/PROVE fact"]
            if extension:
                sany_ok = True
            sany_note = (
                f"extension ({', '.join(sorted(set(extension)))})"
                if extension
                else "ok" if sany_ok else "ERROR"
            )
            label = str(module_path.relative_to(ROOT))
            if not re.search(r"^Spec ==", tla, re.M):
                print(
                    f"{'OK ' if sany_ok else 'FAIL'} {label:38} "
                    f"sany={sany_note} (no Spec; SANY only)",
                    flush=True,
                )
                if not sany_ok:
                    failures.append(label)
                    print(sany_out)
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
            # TLC parses proofs too, so an extension module runs
            # TLC on a proof-stripped copy (same cfg, same Spec);
            # our checker always runs on the original.
            tlc_dir = copy_dir
            if extension:
                tlc_dir = copy_dir / "tlc"
                tlc_dir.mkdir(exist_ok=True)
                for sibling in module_path.parent.glob("*.tla"):
                    if sibling != module_path:
                        (tlc_dir / sibling.name).write_text(
                            sibling.read_text()
                        )
                (tlc_dir / f"{module}.tla").write_text(
                    strip_proofs(augmented)
                )
                (tlc_dir / f"{module}.cfg").write_text(cfg)
            max_states = (
                BENCHMARK_MAX_STATES
                if module_path.parent != EXAMPLES
                else HANDWRITTEN_MAX_STATES
            )
            cli = run(
                [tla_bin, "--max-states", str(max_states),
                 "-config", f"{module}.cfg", f"{module}.tla"],
                cwd=copy_dir, timeout=900,
            )
            exit_code, states, exhausted, cutoff = our_verdict(
                cli.stdout, cli.returncode
            )
            tlc_cmd = java_command(
                java, ["-jar", jar, "-workers", "1"])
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
                tlc_cmd + [f"{module}.tla"], cwd=tlc_dir, timeout=900
            )
            verdict, distinct = tlc_verdict(
                tlc.stdout + tlc.stderr, bounded=cutoff
            )
            agree = sany_ok and (
                (exit_code == 0 and verdict == "ok")
                or (exit_code == 1 and verdict in
                    ("invariant", "temporal", "action"))
                or ("model crashed" in cli.stdout
                    and verdict == "crash")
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
                f"sany={sany_note} "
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
