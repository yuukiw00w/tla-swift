# CLI

```shell
swift run tla [--format human|json] [--max-states N] [-checkDeadlock]
              [--watch] [TLC flags] <file.swift...|file.tla|file.cfg>
swift run tla lint [--format human|json] [-config FILE] [--watch]
                   <file.swift...|file.tla|file.cfg>
swift run tla prove [--format human|json] [-config FILE] [--watch]
                    [--invariant NAME] [--lemma NAME]
                    <file.swift...|file.tla|file.cfg>
swift run tla tlapm [--format human|json] [-config FILE] [--watch]
                    [--variant EXPR] [--via EXPR]
                    [--smt[=PATH]] <file.tla|file.cfg>
swift run tla --help
```

| Exit code | check | lint | prove | tlapm |
|---|---|---|---|---|
| 0 | No violation: state space exhausted, or none within the `--max-states` bound (a temporal property left undecided by the bound says so) | No warnings | Proved | Every obligation proved |
| 1 | Invariant/temporal/action property violated, deadlock reached (only with `-checkDeadlock`), model crashed, or postcondition failed; a trace is printed | At least one warning | Refuted by a counterexample | An obligation refuted |
| 2 | Usage, file, parse, or semantic error | Same | Same | Same |
| 3 | — | — | Undecided / temporal property unproven | Some obligation unproven, including a module with no theorems (nothing was discharged) |

Every command takes `--format human|json` (`--json` for short).
JSON mode prints exactly one object on stdout and nothing else —
no generated TLA+, no `Checking ...` line — carrying `command`,
`status`, `exitCode` (the process exit code), and the structured
detail: verdict and explored states, the counterexample trace
(each step's action and state), lint diagnostics, proof
obligations, or the diagnostic error with file/line/column.
A diagnostic error also carries `error.code`, its stable
classification (`parse`, `semantic`, `config`,
`missingModule`, `evaluation`, `usage`, or `file` for a
file the CLI could not read), mirroring tla-ts's named
error classes; the per-class mapping is in
the modeling notes, "Error taxonomy".
Values keep their types: integers, booleans, strings, and arrays
are native JSON; enum cases, dictionaries, optionals, sets, and
model values are tagged objects (`{"type":"enum",...}`), so
`.alice` is distinguishable from `"alice"` and a set from an
array. The human format is the default and is unchanged.

## Config discovery and watch mode

Config discovery follows TLC / tla-ts: a model reads the
`.cfg` beside it (`Counter.tla` reads `Counter.cfg`) unless
`-config` names another, the run prints which config it
read, and the JSON object carries it as a `config` field
(`{"path": ..., "source": "explicit"|"discovered"}`, or
`null`). A `.cfg` or extensionless input names its model:
`tla Counter.cfg` and `tla Counter` check `Counter.tla`,
or `Counter.swift` when no `.tla` sibling exists. A `.cfg`
beside (or given for) a Swift model applies to the
generated module: its `SPECIFICATION` / `INVARIANT` /
`PROPERTY` / `CONSTANTS` govern the check, lint, or proof
of the generated TLA+ instead of the doc-comment tags, so
a liveness `PROPERTY` there sees the generated `Spec`,
which carries no fairness.

Every command takes `--watch`: it polls the model, its
`.cfg`, and sibling `.tla`/`.cfg`/`.swift` modules
(`--watch-interval SECONDS`, default 0.5) and reruns the
command when one changes, printing each run's own outcome
and exit code, until Ctrl-C. With `--format json` each run
is one JSON object per line on stdout and the watch
banners go to stderr.

## Check and compile

`tla <file.swift>` transpiles the model to TLA+, prints the module,
and model checks it. Several `.swift` files merge into one model,
as swiftc merges them: types, helpers, and constants resolve
across files in any order, and the module name comes from the
first file (`tla Examples/multi-file/Model.swift
Examples/multi-file/Types.swift`); `lint` and `prove` take the
same list. An import of a known system module (Foundation,
SwiftUI, ...) is accepted and ignored; any other import is an
error, since tla-swift does not load modules. Access control and
inert attributes (`@available`, `@MainActor`, ...) are accepted
and ignored; what would change meaning is diagnosed. The generated module round-trips: parsing it
back and checking it gives the same verdict and explored-state count
as checking the Swift directly, for every shipped example — that is a
test.

Deadlock is not reported by default, as in tla-ts for a source file: a
job that reaches `done` terminates intentionally. Pass
`-checkDeadlock` to make it fail. `-workers N` (default 1) expands
each BFS level on up to N threads; results commit in exactly the
serial BFS order, so the verdict, distinct-state count, and
counterexample trace are identical for any N. Models that can observe
the run-global TLC runtime, `@refines` models, and simulation runs
stay serial.

## Checking `.tla` modules

A `.tla` file is parsed and checked directly, reading the `.cfg`
beside it when one exists, as TLC does:

```shell
$ swift run tla Examples/TwoPhaseCommit.tla
Checking TwoPhaseCommit.tla with TwoPhaseCommit.cfg (discovered beside the model)
Check: no violation; state space exhausted (explored 9 states)
```

The parser covers the module shape tla-swift generates plus typical
hand-written specs, and the `.cfg` supports `SPECIFICATION` or
`INIT` / `NEXT`, `INVARIANT`, `PROPERTY`, `CONSTRAINT`,
`ACTION_CONSTRAINT`, `CONSTANTS`, `CHECK_DEADLOCK`, `VIEW`,
`SYMMETRY`, `POSTCONDITION`, and `ALIAS`. TLC's CLI flags are
accepted: `-config`, `-continue`, `-dfid N`, `-simulate` /
`-generate`, `-deadlock`, `-Dkey=value`, `-coverage`, `-workers N`,
and display-only flags that do not change the verdict. Without a
`.cfg`, tla-swift infers the specification so a generated module
round-trips, where TLC would check nothing.

## Lint

`tla lint <file>` statically reports model smells decidable without
exploring the state space: `no-invariant`,
`liveness-without-fairness`, `no-actions`, unused declarations,
`never-assigned-variable`, `stuttering-action`,
`never-enabled-action`, `wide-parameter-bounds`,
`duplicate-action-path`, and `trivial-invariant`. Rules are
deliberately conservative, so there are no suppressions to configure.
Output is one `file:line: warning: [rule] message` per finding; exit
0 when clean, 1 with warnings, 2 on error.

## Prove

`tla prove <file>` proves invariants by induction instead of exploring
reachable states: it discharges `Init => Inv` and
`Inv /\ Next => Inv'` over every state satisfying the invariant,
reachable or not, so a proof needs no state bound. A refutation may
only show the invariant is not inductive and needs strengthening:

{{example:prove-strengthening.swift}}

The checker passes this model, `prove` refutes `small` alone, and
`prove --lemma inSync` proves it with the lemma conjoined to the
induction hypothesis. The step search is exact for the linear integer
fragment (Fourier–Motzkin elimination, witnesses verified by exact
evaluation); outside the fragment the answer is `undecided` (exit 3)
with a reason, never a guessed proof. A `.tla` module may also carry
`THEOREM`/`PROOF` proof syntax, decomposed into obligations for the
same prover; a `BY` fact may be an arbitrary expression, proved from
the context before it may be assumed for the goal, and `USE`/`HIDE`
steps add facts and definitions to the context for the rest of a
proof sequence or remove them (hiding only narrows the search: a
narrowed obligation is unproven, never refuted, and a BY citation
brings a hidden fact or definition back for that leaf).
`BY ONLY`/`USE ONLY` restrict an obligation to exactly the
cited facts and definitions, as in TLAPM (uncited definitions
stay folded); `BY PTL` (bare or beside cited facts) requests
the external LS4 temporal backend with the built-in temporal
rules as fallback, a bare `BY LS4` / `BY LS4T(seconds)`
requests that backend alone, and `BY <facts>, LS4` also falls
back to the built-in prover; `BY Isabelle` /
`BY Isa("blast")` / `BY Zenon` request those external
backends (discovered from `$TLA_ISABELLE` / `$TLA_ZENON` /
`$TLA_LS4` or PATH, or `--isabelle=PATH` / `--zenon=PATH` /
`--ls4=PATH` with `--ls4-timeout SECONDS`), with the
obligation translated to an Isabelle/HOL theory session, a
TPTP problem, or separated-normal-form TRP clauses for LS4
(state predicates abstracted as atoms; only LS4's `UNSAT`
proves, and `SAT` is a model of the abstraction, not a
counterexample) and only the backend's success response
proving -- failure, absence, timeout, or an untranslatable
goal stays unproven, and a backend never refutes. The
generated Isabelle theory is verified against the official
Isabelle2026 bundle (download and unpack it outside the
repository, then point `$TLA_ISABELLE` at its
`bin/isabelle`; steps in the README). `tla tlapm <file.tla>`
is the same engine restricted to THEOREM/PROOF obligations.
ASSUME/PROVE may nest as an assumption item or a
`SUFFICES` step (and as a BY/USE/HIDE fact here), with
its assumptions scoped to that subproof; it is not a
general expression. The step structure is checked:
`TAKE` introduces only binders of a universal goal,
`WITNESS` supplies only witnesses for an existential
goal (membership discharged), `PICK` introduces names
only from a discharged or assumed existential, `CASE`
steps close a goal only when their assumptions are
exhaustive, and `DEFINE` may not shadow a name already
in scope. Tuple binders (`<<a, b>> \in S`) in
`TAKE`/`PICK`/`WITNESS` are checked componentwise
(shape and arity must match, every component name
fresh; the tuple membership decomposes over a product
set or a set of tuples); a structurally invalid step
is unproven with
the problem named and proves nothing. The standard
modules carry library lemmas (`LenInNat`, `AppendLen`,
`AppendSeq`, `TailSeq`, `CardinalityInNat`,
`UnionFinite`, `NatSubsetInt`,
`DivModIdentity`, `ModBounds`, `NatMulClosed`,
`SubsetCardinalityLe`, `HeadNat`, `SeqElementNat`,
`ConcatHead`, `SubSeqHead`, `ConcatElement`,
`SubSeqElement`,
and kin; the full
registry is in the README), citable as
BY/USE/HIDE facts when the owning module is
`EXTENDS`-ed: the statement is discharged from no
context before it may be assumed, and a cited universal
lemma is instantiated at the terms the context gives
memberships for, keeping only the instances that can
reach the goal (an antecedent the facts already
establish, or a consequent the goal or facts already
read), so irrelevant instances do not split the
assumption branches. There is no
Isabelle/TLA+ object logic or extended Zenon, and the
PTL/LS4 backend is the real LS4 decision procedure over
an atom abstraction rather than TLAPM's full PTL
encoding: this is the minimal TLAPM analogue, not a
TLAPM reimplementation.
