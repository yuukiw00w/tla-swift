# tla-swift

Formally verify Swift code with [TLA+](https://github.com/tlaplus/tlaplus).

tla-swift transpiles a Swift model to TLA+ and model checks it, in the same
spirit as [tla-ts](https://github.com/aidenybai/tla-ts) does for TypeScript.
The CLI is called `tla`, like the original.

> **Status: tenth vertical slice.** This is the beginning of a port, not a
> finished tool. tla-ts is a transpiler plus a full reimplementation of TLC
> and TLAPM (roughly 474k LOC of core code); tla-swift currently covers a
> small Swift subset with a bounded checker. [TODO.md](TODO.md) is the map
> of what remains, and it is long. What works today is listed below, and
> everything else fails with an explicit error instead of being silently
> miscompiled.

## How it works

1. Run `swift run tla counter.swift` (or build the `tla` executable).
2. tla-swift transpiles the Swift model into a TLA+ module and prints it.
3. It model checks the invariants by breadth-first search and reports either
   a counterexample trace or that no violation was found.

```swift
// counter.swift
var count = 0

func increment() {
    count += 1
}

func small() -> Bool {
    count < 3
}
```

```shell
$ swift run tla Examples/counter.swift
---- MODULE Counter ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES count
vars == <<count>>
Init == count = 0
increment == count' = count + 1
Next == increment
Spec == /\ Init
        /\ [][Next]_vars
small == count < 3
====
Check: invariant "small" violated (explored 4 states)
Counterexample trace:
  Init: count = 0
  increment: count = 1
  increment: count = 2
  increment: count = 3
```

The exit code is 1 here. `Examples/bounded-counter.swift` shows the guarded
version whose invariant holds in every reachable state (exit code 0).

Actions may take parameters, and the checker tries every value of each
parameter's type over the tla-ts bounds (Int: -3 to 3, Bool: both values,
String: `""`, `"a"`, `"b"`). That is how the bank transfer from the tla-ts
documentation fails in one step -- a transfer of -3 overdraws the other
account:

```shell
$ swift run tla Examples/bank-transfer.swift
...
transfer(amount) ==
    /\ alice' = alice - amount
    /\ bob' = bob + amount
Next == \E amount \in -3..3 : transfer(amount)
...
Check: invariant "noOverdraft" violated (explored 2 states)
Counterexample trace:
  Init: alice = 2, bob = 2
  transfer(amount: -3): alice = 5, bob = -1
```

`Examples/bank-transfer-guarded.swift` adds `guard` conditions and exhausts
with no violation. `Examples/bank-transfer-accounts.swift` is the same
transfer in the tla-ts shape -- `enum Account { case alice, bob }` with
`from` / `to` parameters and `switch` dispatch -- and its guarded twin
exhausts too, and `Examples/bank-transfer-dict.swift` is the full
tla-ts shape with a dictionary state variable (`balances[from]`); its
guarded twin exhausts in five states. `Examples/bounded-queue.swift` is the
tla-ts queue benchmark in miniature (arrays as TLA+ sequences), and
`Examples/duplicate-delivery-guarded.swift` prevents duplicate delivery
with a set; each has a violating and a guarded version.
[docs/modeling.md](docs/modeling.md)
records the design:
a common IR with a source frontend (this one), a result-builder DSL
frontend, and a Swift Macros frontend, the bounds table, and
guard semantics.

Name a model that is separate from your app code `[name].tla.swift`, such as
`counter.tla.swift`; the module name is derived from the file name either
way (`counter.swift` and `counter.tla.swift` both become `Counter`).

## CLI

```shell
swift run tla [--format human|json] [--max-states N] [-checkDeadlock]
              [--watch] [TLC flags] <file.swift...|file.tla|file.cfg>
swift run tla lint [--format human|json] [-config FILE] [--watch]
                   <file.swift...|file.tla|file.cfg>
swift run tla prove [--format human|json] [-config FILE] [--watch]
                    [--invariant NAME] [--lemma NAME]
                    [--variant EXPR] [--via EXPR]
                    <file.swift...|file.tla|file.cfg>
swift run tla tlapm [--format human|json] [-config FILE] [--watch]
                    [--variant EXPR] [--via EXPR]
                    <file.tla|file.cfg>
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
docs/modeling.md, "Error taxonomy".
Values keep their types: integers, booleans, strings, and arrays
are native JSON; enum cases, dictionaries, optionals, sets, and
model values are tagged objects (`{"type":"enum",...}`), so
`.alice` is distinguishable from `"alice"` and a set from an
array. The human format is the default and is unchanged.

Config discovery follows TLC / tla-ts: a model reads the `.cfg`
beside it (`Counter.tla` reads `Counter.cfg`) unless `-config`
names another, the run prints which config it read
(`Checking TwoPhaseCommit.tla with TwoPhaseCommit.cfg
(discovered beside the model)`), and the JSON object carries
it as a `config` field (`{"path": ..., "source":
"explicit"|"discovered"}`, or `null`). A `.cfg` or
extensionless input names its model (`tla Counter.cfg` and
`tla Counter` check `Counter.tla`, or `Counter.swift` when no
`.tla` sibling exists). A `.cfg` beside (or given for) a Swift
model applies to the generated module: its `SPECIFICATION` /
`INVARIANT` / `PROPERTY` / `CONSTANTS` govern the check, lint,
or proof of the generated TLA+ instead of the doc-comment
tags, so a liveness `PROPERTY` there sees the generated
`Spec`, which carries no fairness.

Every command takes `--watch`: it polls the model, its
`.cfg`, and sibling `.tla`/`.cfg`/`.swift` modules
(`--watch-interval SECONDS`, default 0.5) and reruns the
command when one changes, printing each run's own outcome
and exit code, until Ctrl-C. With `--format json` each run
is one JSON object per line on stdout and the watch banners
go to stderr.

The checker is **bounded**: it explores at most `--max-states` distinct
states (default 10000). If the bound cuts the search off, the output says so
explicitly ("no violation within bound ... this is not a proof"). Only
"state space exhausted" means the invariants hold for the whole model.
Unlike tla-ts, there is no TLAPM reimplementation; `tla prove`
(and `tla tlapm <file.tla>`, the same obligation engine
restricted to a module's THEOREM/PROOF declarations)
discharges safety invariants by induction over the linear integer
fragment, temporal properties by WF1/SF1/variant proof obligations
under the fairness tags, and decomposes THEOREM/PROOF proofs
into obligations for the same prover (see "Prove" below), which
is a small subset of what TLAPM does. Temporal properties and
liveness are also checked over the explored state graph (see
below). A `.tla` module can also be checked
directly (see "TLA+ input" below).

### Lint

`tla lint <file>` statically reports model smells that are
decidable without exploring the state space. (The tla-ts
lint-plugin is a code-style plugin for that repository's own
TypeScript; this is the model-file analogue.) Rules are
deliberately conservative — each fires only on a shape that is
a mistake or dead weight in essentially every model containing
it, so there are no suppressions to configure:

- `no-invariant` — nothing is checked: no invariant, temporal
  or action property, or refinement
- `liveness-without-fairness` — a temporal property with no
  `@fair` / `@strongFair` action, so stuttering forever is legal
- `no-actions` — state but no actions, so nothing moves
- `unused-variable` / `unused-constant` / `unused-helper` /
  `unused-parameter` — declared but never read or called
- `never-assigned-variable` — read, but no action assigns it;
  a constant in effect
- `stuttering-action` — assigns nothing on any path
- `never-enabled-action` — a literally false guard on every path
- `wide-parameter-bounds` — over 10,000 argument combinations
  enumerated per step
- `duplicate-action-path` — two paths assign identically
- `trivial-invariant` — literally `true`

Output is one `file:line: warning: [rule] message` per finding;
exit 0 when clean, 1 with warnings, 2 on a parse or semantic
error. `.tla` input gets the subset whose shapes the lowering
preserves (TLA+ definitions all lower to helper operators, so
the unused-helper/constant/parameter, wide-bounds, and
duplicate-path rules are Swift-input only). The library entry
points are `lint(source:moduleName:)` and
`lintTLA(source:config:)`, returning `[LintDiagnostic]`.
`Examples/job.swift` trips `liveness-without-fairness` on
purpose — that is the example's point — and
`Examples/view-nonce.swift` trips `unused-variable` for the
nonce the view projects away.

### Prove

`tla prove <file>` proves invariants by induction instead of
exploring reachable states: it discharges `Init => Inv` and
`Inv /\ Next => Inv'` by searching for a counterexample step
over *every* state satisfying the invariant, reachable or not.
A proof therefore needs no state bound, and a refutation is not
necessarily a reachable violation — it may only show the
invariant is not inductive and needs strengthening.
`Examples/prove-strengthening.swift` is the shape: the checker
passes it (`x` and `y` move together, so `x <= 3` reachable),
`prove` refutes `small` alone (`x = 3, y = 0` steps to `x = 4`),
and `prove --lemma inSync` proves it with the lemma `x == y`
conjoined to the induction hypothesis.

By default the hypothesis is the conjunction of all invariants;
`--invariant NAME` (repeatable) selects a subset, and
`--lemma NAME` conjoins a Bool computed property without making
it a checked invariant. Adding the strengthening fact as another
invariant works too, since all invariants are conjoined.

When a step refutes the induction, `prove` also searches the
model's Bool computed properties (and unselected invariants)
for a strengthening conjunction that proves — singles first,
then pairs — and prints it as a ready-to-rerun
`Strengthening candidate: --lemma NAME` line. The library
shape is `proveWithSuggestions(...)` (and the TLA+/DSL
variants), returning a `ProofAttempt` whose `suggestedLemmas`
is non-empty only when the conjoined proof actually succeeds.
When no named lemma proves, predicates are synthesised from
the counterexample instead — pair differences and sums pinned
to their initial values, one-sided variants, the weakest pair
bound that still excludes the counterexample, and
single-variable bounds, over integer variables, dictionary
entries (`balances[.alice] + balances[.bob] == 6`,
`Examples/prove-synthesized-dict.swift`), and collection
sizes (`queue.count + received.count <= 3`) and element sums
(`queue.reduce(0, +) + received <= 10`,
`Examples/prove-element-sum.swift`), plus Bool facts
(a pinned flag, a pair equivalence, guarded bounds such as
`!open || x <= 2`), coefficient forms (`a == 2 * b`), and
quantified aggregates over a dictionary's entries — the
total (`balances.values.reduce(0, +) == 9`) and all-entries
bounds (`balances.values.allSatisfy { $0 >= 0 }`,
`Examples/prove-synthesized-total.swift`), which no pair of
entries can express when there are three or more accounts —
and all-elements bounds over integer arrays and sets
(`queue.allSatisfy { $0 >= 0 }`,
`Examples/prove-all-satisfy.swift`), which no count or
element-total fact can express —
each holding in every initial state, and tried the same way,
singles and pairs first, then a counterexample-guided
iteration for conjunctions of three or more (conjoin a
lemma excluding the current counterexample, prove again,
repeat, within a bounded budget;
`Examples/prove-synthesized-cegis.swift` needs three); a
verified conjunction is printed as a
`Synthesized strengthening lemma: a + b == 6` line
(`Examples/prove-synthesized.swift`) and returned in
`ProofAttempt.synthesizedLemmas`, rendered in the model's
syntax (`x = y` for a TLA+ module). Nothing is suggested on
the strength of the generation heuristics alone: a genuinely
false invariant gets no suggestion.

The step search is exact for the linear integer fragment: each
action path, parameter combination, and disjunctive branch of
`Inv /\ guards /\ ~Inv'` becomes linear integer constraints
(dictionary entries such as `balances[.alice]` are variables,
as are array lengths and set cardinalities — `queue.count`,
`Len(queue)`, `Cardinality(active)` — with append/tail shifting
them exactly and insert/remove bounding them; element sums
(`queue.reduce(0, +)`, `pending.reduce(0, +)`,
`balances.values.reduce(0, +)`) are variables too — append
adds the element, tail subtracts the head (the same variable
a `queue.first` read is), insert/remove split on membership,
an array update swaps the old element for the value, and a
shape the fragment cannot relate (a set literal with a
repeated non-literal element, a union) stays undecided;
all-elements bounds (`queue.allSatisfy { $0 >= 0 }`,
`pending.allSatisfy { $0 <= 3 }`,
`balances.values.allSatisfy { $0 >= 0 }`) bound a generic
element of the collection, every known dictionary entry,
the head and other element readings in the branch, and
(for a constant bound) the element sum against the count,
and a negated bound splits over the places the violating
element can come from (an old element, the appended or
inserted value, a literal's element, an updated entry);
dictionary totals written as entry sums, quantified facts
over finite
domains such as `\A a \in DOMAIN balances`, and division or
remainder by a constant are in the fragment, and a square
gets a tangent-bundle lower bound; typed Bool variables are
0/1 variables in the fragment and enum variables are
enumerated), decided by Fourier–Motzkin
elimination. A feasible branch yields a witness state that is
verified by exact evaluation before it is reported, so a
refutation is always a real step. Outside the fragment —
nonlinear conjuncts the witness does not satisfy (a square's
upper bound, say), relevant string variables, evaluation
traps, branch explosions —
the answer is `undecided` (exit 3) with a reason, never a guessed
proof. The step search also carries a work budget of 100,000
branch combinations (invariant branches × guard branches ×
negated branches, summed over paths): a while-unrolled invariant
multiplies a hundred branches by a hundred paths, and past the
budget the search stops and reports `undecided` naming the
budget instead of running until killed — a refutation found
before the budget runs out still stands. Combinations whose
interval facts already contradict each other are pruned before
solving, so the unrolled branches mostly cost their facts, not
an elimination each. Crash-freedom is not part of the obligation, and the
checker's search pruning (`@constraint`, `@actionConstraint`,
VIEW, SYMMETRY) is not assumed, so a proof here implies the
invariant in the checker while a refuting step might be one the
checker prunes. This is the minimal TLAPM analogue, not
a TLAPM reimplementation. The
library entry points are
`prove(source:moduleName:invariants:lemmas:)`,
`proveTLA(source:config:...)`, and `prove(_:moduleName:...)` for
DSL models, returning `ProofResult`
(`proved` / `refuted` / `undecided`).

Temporal properties are proved by obligations, not by exploring
the graph. For `R ~> S` under weak fairness on one action
instance `A`, the WF1 obligations are
`Inv /\ R /\ ~S => ENABLED <<A>>_vars`,
`Inv /\ R /\ ~S /\ [Next]_vars => S' \/ R'`, and
`Inv /\ R /\ ~S /\ <<A>>_vars => S'`; a variant `v` (a
natural-number ranking) weakens the last two to
`S' \/ (R' /\ v' <= v)` and `S' \/ v' < v`, plus
`Inv /\ R /\ ~S => v >= 0`. `Inv` is the model's invariant
conjunction, used only once it has itself been proved by
induction. A chain of such steps through intermediate
predicates drawn from the model (its Bool operators,
variable/literal comparisons, each disjoined with the target)
and variant candidates drawn from integer variables and
computed properties, enum ordinals, Bool variables, and
collection counts proves `P ~> Q`; `<>Q` is `Init ~> Q`,
`[]<>Q` is `Inv ~> Q`, and `<>[]Q` reaches a preserved
predicate implying `Q`. Each obligation is a state or step
implication for the same fragment (finite-domain obligations
are decided by exact enumeration). What the obligations cannot
discharge is `unproven` with the closest failing obligation
named, unless the finite checker refutes the property with a
lasso or exhausts the graph (labelled as exhaustive, and
skipped where search pruning would change the behavior set).
Without fairness, only a target that already holds is provable:
stuttering forever is a legal behavior. Under strong fairness
on `A`, the SF1 rule replaces WF1's enabledness obligation
with the weaker premise `R /\ ~S ~> ENABLED <<A>>_vars \/ S`
-- the action need only be enabled infinitely often, not
continuously -- and that premise is itself proved by the same
chain search with SF1 disabled inside it, so the argument
cannot circle. The ranking function can also be supplied:
a `/// @variant 3 * a + b` tag beside a temporal tag, the
`variant:` argument of the library entry points (a Swift
expression for source input, a TLA+ expression for `.tla`
input), `tla prove --variant EXPR`, a DSL
`Eventually(..., variant:)` term, or a macro
`@Variant("3 * a + b")` beside `@Eventually` and kin. A
supplied variant is type-checked as `Int` and tried ahead of
the automatic candidates, which cannot spell a weighted sum
of two variables; it is proof-only and changes neither the
checker nor the generated TLA+. Intermediate predicates can
be supplied the same way: repeatable `/// @via aliceBalance
== 0` tags beside a temporal tag (in chain order), the
`via:` argument of the library entry points, repeatable
`tla prove --via EXPR`, a DSL `Eventually(..., via: [...])`
term list, or repeatable `@Via("aliceBalance == 0")` macros.
A supplied intermediate is type-checked as a Bool state
predicate; the named chain is tried first, in order, and
the predicates then head the automatic candidate list, so a
staging predicate the candidates cannot spell (over a
dictionary subscript, say) can still carry the chain. A
wrong intermediate proves nothing. There is no PTL calculus
and no liveness proof script.
`Examples/prove-temporal.swift`, `Examples/prove-variant.swift`,
`Examples/prove-via.swift`,
and `Examples/flap-strong-fair.swift` (SF1; the same model
under weak fairness is refuted) are the shapes; the library
entry points are `proveTemporal(source:moduleName:...)`,
`proveTemporalTLA(source:config:...)`, and
`proveTemporal(_:moduleName:...)` for DSL and macro models,
returning `[TemporalProofResult]`.

A `.tla` module may also carry `THEOREM` / `LEMMA` /
`PROPOSITION` / `COROLLARY` declarations with structured
proofs (`PROOF OBVIOUS` / `OMITTED` / `BY ... DEF ...`, and
`<1>1. ... <1> QED` steps, nested, with `SUFFICES` / `CASE` /
`HAVE` / `PICK` / `TAKE` / `WITNESS` / `DEFINE` / `USE` /
`HIDE` and `ASSUME ... PROVE ...` statements). The checker
ignores them,
as TLC does. `tla prove` on such a module decomposes each
proof into obligations and discharges what it can:
`Spec => []Inv` by induction, `Inv /\ [Next]_vars => Inv'` as
the step half, state-predicate implications by the linear
fragment, `Spec => P ~> Q` / `Spec => <>Q` / `Spec => []<>Q` /
`Spec => <>[]Q` by the temporal obligations above (the
fairness the proof relies on must be assumed by the antecedent
itself), and a QED step from the discharged steps before it.
A `BY` fact may be an arbitrary expression, as in TLAPM
(`PROOF BY n + 1 >= 1, (Spec => <>Q) DEF Inv`): each
expression fact is proved from the context -- ASSUME items,
discharged steps, and earlier BY facts in the same list --
before it may be assumed for the goal, so `BY FALSE`
proves nothing. A fact that is refuted or undecided keeps
the obligation unproven with the fact named in the reason.
A bare name keeps its old meaning (discharged step, earlier
proved theorem, definition, or backend), so a definition
used as a fact is written parenthesised, `BY (Inv)`.
ASSUME/PROVE also appears in the nested positions SANY
allows -- as an assumption item inside another ASSUME
list (labelled or not) and as a `SUFFICES ASSUME ...
PROVE ...` step -- and as a `BY`/`USE`/`HIDE`
expression fact here; it is not a general expression,
so a definition body stays a parse error. A nested
ASSUME/PROVE states the implication (and, for
`NEW CONSTANT n \in S`, the universal quantification)
it reads as, so its assumptions and introduced names
never leak into the enclosing context; a SUFFICES
ASSUME/PROVE must imply the goal as that statement,
and its assumptions then scope to the remaining steps
of the proof sequence. `USE facts [DEF defs]` and
`HIDE facts [DEF defs]` steps
(named, anonymous `<1>. USE ...`, or unnamed `<1> USE ...`)
adjust the context for the rest of the proof sequence: USE
adds facts under the same contract as BY (an expression
fact is discharged first, a named fact must already be
proved), and HIDE removes facts and folds definitions,
which only narrows the search -- a narrowed obligation
that is not discharged is unproven, never refuted, and an
explicit BY citation brings a hidden fact or definition
back for that leaf. Definitions start usable (the prover
unfolds operators by default, unlike TLAPM), so `USE DEF`
is what undoes a `HIDE DEF`; but `BY ONLY` and `USE ONLY`
restrict the obligation (or the rest of the sequence) to
exactly the cited facts and definitions, as in TLAPM:
context facts do not carry in, CASE implications close the
goal only when cited, and uncited definitions stay folded
(an expression fact under ONLY is still discharged from
the full context before it may be cited). A `BY` naming
`PTL` (bare or beside cited facts) requests the external
LS4 temporal backend (see below) and keeps the built-in
temporal rules -- WF1/SF1/variant obligations and
leads-to chains through discharged steps, including legs
whose first source Init implies for an eventually goal --
as a fallback; a bare `BY LS4` (or `LS4T(seconds)`)
requests that backend alone, never substituted silently,
while `BY <facts>, LS4` also falls back to the built-in
prover. A `BY` naming Isabelle or Zenon requests that
external backend (see below). A proved ASSUME/PROVE lemma
or step establishes the implication, not the bare goal.
The step structure is checked against the goal and
context each step stands in: `TAKE` introduces only
binders of a universal goal (matching domains, fresh
names, renaming allowed), `WITNESS` supplies only
witnesses for an existential goal (membership
discharged first), `PICK` introduces names only from a
discharged or assumed existential (or its own proof of
one), `CASE` steps close a goal only when their
assumptions are exhaustive, and `DEFINE` may not shadow
a name already in scope. Tuple binders
(`<<a, b>> \in S`) in `TAKE`/`PICK`/`WITNESS` are
checked componentwise under the same contract (shape
and arity must match, every component name fresh;
`WITNESS` reads its witness componentwise and
discharges the tuple membership, which the fragment
decomposes over a product set or a set of tuples).
A structurally invalid step is
an unproven obligation naming the problem and leaves
the goal and context unchanged, so it proves nothing;
a `BY`/`USE`/`HIDE` citation must name a discharged
step that established a fact (TAKE/WITNESS/DEFINE/USE/
HIDE steps establish none). Step forms are not theorem
statements. `OMITTED` and unknown `BY` facts are
reported as unproven obligations (exit 3), never as
proved; a refuted obligation exits 1. A `BY SMTT(...)` step requests the SMT
backend explicitly and discovers a solver even without
`--smt`, and a `SMTT` fact anywhere in the list requests
it for the expression facts too. `BY Isabelle`,
`BY Isa("blast")`, and `BY Zenon` likewise request those
external backends, discovered from `$TLA_ISABELLE` /
`$TLA_ZENON` or `PATH` (or `--isabelle=PATH` /
`--zenon=PATH`): the obligation -- cited/context facts
plus the goal -- is translated to an Isabelle/HOL
theory session or a TPTP first-order problem (ordered
-ring axioms for the arithmetic symbols), and only the
backend's success response proves. Failure, a missing
executable, a timeout, and a goal outside the
translatable fragment (integer/Bool arithmetic and
logic, quantification over Int/Nat/BOOLEAN/ranges;
temporal goals included) stay unproven with the reason
named; a backend never refutes. Facts outside the
fragment are dropped, which only makes the goal harder.
The Isabelle tactic is checked against an allowlist
(auto, blast, force, simp, arith, nlinarith, metis,
...), so a
proof script cannot smuggle `sorry` into the generated
theory. This is deliberately not TLAPM's Isabelle/TLA+
object logic or its extended Zenon. `BY LS4`, `BY
LS4T(seconds)`, and `BY PTL` likewise request the LS4
propositional-temporal-logic decision procedure (in
TLAPM, `PTL` and `LS4` name the same backend),
discovered from `$TLA_LS4` or `PATH` (or `--ls4=PATH`,
with `--ls4-timeout SECONDS`): the negated obligation --
initial facts, cited proved steps/theorems/library
lemmas held always (never under an ASSUME/CASE
hypothesis, which would be unsound to lift), and the
negated goal -- is translated to separated normal form
(TRP clauses: initial, always, next, and sometime
clauses) and only LS4's `UNSAT` proves. State
predicates below the Boolean/temporal structure are
abstracted as atoms by syntactic shape, `WF`/`SF`
expand to their definitions with `ENABLED` atomic, and
preservation clauses are added for atoms reading only
variables an `UNCHANGED` covers, so an induction QED
(`BY <1>1, <1>2, LS4 DEF Spec`) and a fairness goal
close when the cited steps supply the state facts. A
`SAT` answer is a model of the abstraction, not a
counterexample: failure, absence, timeout, and an
untranslatable goal stay unproven with the reason named
(under the spelling the script used, `LS4` or `PTL`),
and the backend never refutes. Building LS4 itself is
external: clone https://github.com/ianhomer/ls4, and on
Linux recompile the bundled `core/aiger.o` (it ships as
a Mach-O object) before `make r`, then put
`core/ls4_release` on `PATH` as `ls4`. Isabelle is
likewise external: download the official Linux bundle
(`Isabelle2026_linux.tar.gz`, about 1.4 GB) from
https://isabelle.in.tum.de/installation.html (or a
mirror such as https://mirror.clarkson.edu/isabelle/),
unpack it outside the repository, and put its
`bin/isabelle` on `PATH` or point `$TLA_ISABELLE` /
`--isabelle=PATH` at it. The generated theory was
verified against Isabelle2026 this way: a plain
obligation, a quantified one, a div/mod identity, and
a goal following from its cited range fact all build
and prove (the generated proof supplies the cited
facts to the tactic with `using assms`, without which
Isar tactics never see them); a nonlinear obligation
the tactic cannot close stays unproven with the
reason named. One session build takes tens of
seconds, so the per-obligation timeout defaults to
60 s. A temporal
obligation takes the same supplied ranking and
intermediates as a PROPERTY obligation: a `\* @variant
EXPR` or repeatable `\* @via EXPR` annotation in the
comment block above the THEOREM (or above one proof step,
overriding the theorem's) names them where the proof
stands -- an annotation may name a module operator or a
local `DEFINE` -- and `tla prove --variant/--via` applies
to theorems too, overriding annotations. A structured
proof may instead stage through intermediate leads-to
steps (`Spec => P ~> Stage`, `Spec => Stage ~> Q`)
closed at QED by transitivity. A malformed annotation is
an unproven obligation naming it, never a silent drop.
The standard modules also carry library lemmas, citable
as `BY` / `USE` / `HIDE` facts bare (`BY LenInNat`) or
qualified (`BY Sequences!LenInNat`) when the owning
module is `EXTENDS`-ed (Integers, Sequences, and
FiniteSets each bring Naturals); citing one whose module
is not extended is unproven naming the module to add,
and a proved theorem or a definition of the same name
in the module wins over the library. A citation is not
trusted: the lemma's statement is discharged from no
context before it may be assumed, so the registry only
holds lemmas the fragment can actually prove.
A subset leaf splits on the right side's finiteness --
finite, the subset is finite and no larger; infinite,
`Cardinality` is unspecified, so the subset lemmas keep
the finiteness premise -- and a general product splits
on the factors' signs, carrying the product's sign and
magnitude bounds, which closes natural multiplication
and the sign rules. Division and remainder share
one quotient/remainder pair per division in the fragment
-- exact by a constant divisor, sign-split by a variable
one, with a quotient product linearised through the
identity `a = b * (a \div b) + (a % b)` (the remainder
parenthesised: TLA+ `%` binds no tighter than `+`) -- so
the identity and the remainder bounds are lemmas too,
and the same facts prove outright or as Swift-model
invariants with a variable divisor held nonzero.
Element readings propagate the element type the same
way: `Head(s)` reads as the first element and `s[i]`
as a canonical element variable, and a holding
`s \in Seq(Nat)` bounds either split on the index
being in range, so the bound is only usable under a
range premise the proof carries (`Len(s) >= 1`,
`i \in 1..Len(s)`) -- without one the out-of-range
reading is unspecified and nothing is claimed.
A cited universal lemma is instantiated at the terms
the context gives memberships for (an unbounded binder
at the names the goal and facts read), as any universal
fact in context now is; only the instances that can
reach the goal are kept -- an antecedent mentioning
every binder that the facts already establish, or a
consequent subterm mentioning every binder that the
goal or the facts already read, at the instantiated
terms -- so an irrelevant instance cannot split the
assumption branches, and an indexed lemma stays
citable in a context full of other names. The registry
(`libraryLemmas` in the library API):

| Module | Lemmas |
|---|---|
| Naturals | `NatSubsetInt` (`\A n \in Nat : n \in Int`), `NatNonnegative` (`n >= 0`), `NatAddClosed` (`a + b \in Nat`), `NatDivClosed` (`a \div b \in Nat` for `b > 0`), `NatModClosed`, `NatModLt` (`a % b < b` for `b > 0`), `NatMulClosed` (`a * b \in Nat`) |
| Integers | `IntAddClosed`, `IntSubClosed`, `IntNatOrNeg` (`n \in Nat \/ -n \in Nat`), `IntSquareNonnegative` (`n * n >= 0`), `IntLeTransitive`, `DivModIdentity` (`a = b * (a \div b) + (a % b)` for `b # 0`), `ModBounds` (`0 <= a % b < b` for `b > 0`), `ModBoundsNegative`, `DivInInt`, `ModInInt`, `DivNonnegative`, `DivLeDividend`, `IntMulClosed`, `MulNonnegative`, `MulNonpositive` |
| Sequences | `LenInNat` (`Len(s) \in Nat` for `s \in Seq(Int)`), `AppendLen`, `ConcatLen`, `TailLen` (under `Len(s) >= 1`), `EmptySeqLen`, `EmptySeq` (`<<>> \in Seq(Int)`), `AppendSeq`, `TailSeq`, `ConcatSeq`, `SubSeqSeq` (membership closure: the element type is preserved), `SeqNatSubsetInt` (`Seq(Nat)` into `Seq(Int)`), `HeadNat` (`Head(s) \in Nat` under `Len(s) >= 1`), `TailHeadNat` (under `Len(s) >= 2`), `SeqElementNat` (`s[i] \in Nat` under `i \in 1..Len(s)`), `ConcatHead` (`Head(s \o t) = Head(s)` under `Len(s) >= 1`), `ConcatHeadEmpty` (`Head(s \o t) = Head(t)` under `Len(s) = 0 /\ Len(t) >= 1`), `SubSeqHead` (`Head(SubSeq(s, m, n)) = s[m]` under `1 <= m <= n`), `ConcatElement` (`(s \o t)[i] = s[i]` for `i \in 1..Len(s)`, `= t[i - Len(s)]` past the seam), `SubSeqElement` (`SubSeq(s, m, n)[i] = s[m + i - 1]` inside its range) |
| FiniteSets | `CardinalityInNat` (under `IsFiniteSet(S)`), `EmptySetFinite`, `EmptyCardinality`, `SingletonCardinality`, `SingletonFinite`, `UnionFinite`, `UnionCardinalityLe`, `IntersectCardinalityLe`, `DifferenceCardinalityLe`, `SubsetFinite`, `SubsetCardinalityLe` (both under `IsFiniteSet(T)` for `S \subseteq T`) |

`Examples/prove-theorem.tla`, `Examples/prove-smt.tla`,
`Examples/prove-temporal.tla`,
`Examples/prove-theorem-variant.tla`,
`Examples/prove-theorem-via.tla`,
`Examples/prove-by-fact.tla`,
`Examples/prove-use-hide.tla`,
`Examples/prove-nested-assume.tla`, and
`Examples/prove-library-lemmas.tla`,
`Examples/prove-div-mod.tla`,
`Examples/prove-subset-product.tla`,
`Examples/prove-seq-closure.tla`, and
`Examples/prove-seq-elements.tla` are the shapes. The
library entry point is
`proveTheoremsTLA(source:config:modules:variant:via:smt:isabelle:zenon:ls4:)`,
returning `[TheoremProofResult]` with per-obligation
statuses. TLAPM
proper — the Isabelle/TLA+ object logic and the
extended Zenon — remains out of scope; the PTL/LS4
backend above is the real LS4 decision procedure over
an atom abstraction, not TLAPM's full PTL encoding.

## Temporal properties

Tags in doc comments, mirroring tla-ts's JSDoc tags, state rules about
the future. A tag sits immediately above the declaration it annotates;
an unknown or misplaced tag is a semantic error, so a typo cannot
silently become prose.

```swift
/// @fair
func finish() { ... }

/// @eventually
func finishes() -> Bool { status == .done }
```

- `@eventually`, `@alwaysEventually` (`[]<>P`), `@eventuallyAlways`
  (`<>[]P`), and `@leadsTo other` (`P ~> other`) on a Bool predicate
  without parameters (a function or a computed property). The
  predicate is not also an invariant. `@invariant` spells the
  default classification explicitly, which is how a computed
  property becomes an invariant instead of a plain derived
  operator.
- `@fair` (weak) and `@strongFair` (strong) on an action: runs that
  could call the action forever but never do are ignored. Fairness is
  per argument instance, as tla-ts prints it
  (`\A amount \in -3..3 : WF_vars(deposit(amount))`), and only steps
  that change a variable count, as in `WF_vars` / `SF_vars`.
- `@constraint` on a Bool predicate cuts the search: states where it
  is false are not explored, and invariants are not checked there.
- `@bounded <parameter> <domain>` on an action narrows a parameter to
  an explicit finite domain -- a closed range (`/// @bounded amount
  1...2`) or a list of values (`/// @bounded amount [0, 5, 100]`,
  reaching outside the Int bounds), once per parameter, beside
  `@fair` / `@strongFair` if wanted. The domain is a constant
  expression (it may read the model's constants, not its state);
  `Next` and fairness quantify over exactly the values written, as
  the DSL's `Param(..., in:)` and the macros' `@Bounded` do. Without
  the tag the tla-ts bounds table is the domain, unchanged.
- `@always` is a rule about each step. It takes the state before the
  step as a labelled tuple of state variables, and plain names read
  the state after it, mirroring tla-ts's
  `(before: { count: number }) => count >= before.count`:

  ```swift
  /// @always
  func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }
  ```

  The fields listed are the variables read (a subset is fine), each
  spelled with its type. In TLA+ it is the action property
  `[][count' >= count]_vars`, so a step that changes no variable is
  exempt. A violation is its own result (`.actionViolated`) with the
  trace ending at the offending step.
- `@actionConstraint` prunes transitions instead of states, with the
  same `before` parameter (which it may omit, reading only the after
  state). A pruned transition is not enabled: it does not count
  against deadlock, and fairness does not force it.
- `@view` on a parameterless function or computed property of any
  return type projects the state for deduplication (TLC's `VIEW`):
  states with the same view value count as one distinct state, and
  only the first representative is explored or invariant-checked.
  Actions and invariants still see the concrete state. In the
  generated TLA+ the view definition carries a `\* VIEW name`
  comment, which the TLA+ frontend reads back when no `.cfg` is
  present. See `Examples/view-nonce.swift` (3 explored states
  instead of 5). A record view (`[String: Any]`) is typed by
  its fields, each at its own type, and other predicates
  read the fields by name -- `view.count` and
  `view["open"]` are the same field read, generating
  `view.count` / `view.open`; see
  `Examples/record-view.swift`.
- `@symmetric` on an enum declaration (the Swift analogue of
  tla-ts tagging a literal-union type alias) declares its cases
  interchangeable (TLC's `SYMMETRY`): states equal up to a
  permutation of the cases merge, so `Examples/symmetric-users.swift`
  explores 4 states (one per cardinality) instead of 8 subsets.
  The generated module declares the cases as model-value
  `CONSTANTS` (a TLC `SYMMETRY` set must permute model values,
  not strings) and prints `<Enum>Symmetry ==
  Permutations({u1, ...})` with a `\* SYMMETRY <Enum>Symmetry`
  comment; a real `.cfg` assigns each constant to itself and
  says `SYMMETRY <Enum>Symmetry`.
- `@refines <path> [Spec]` on a mapping function returning a
  `[String: Any]` dictionary literal keyed by the abstract
  variables declares refinement of an abstract contract (a
  hand-written `.tla`, with sibling `.cfg` constants, or another
  Swift model): every concrete state is projected through the
  mapping, projected initial states must satisfy the abstract
  `Init`, and every concrete step must project to a stuttering
  step or an abstract `Next` step (a named abstract `Spec` also
  transfers its fairness and temporal conjuncts). The generated
  TLA+ prints the mapping record, an `INSTANCE ... WITH`
  substitution, and the refinement property. See
  `Examples/refines-bank.swift` with `Examples/AbstractBank.tla`
  (a two-phase ledger refining an abstract bank; preparing is
  the stuttering step). With `@refines`, every tla-ts tag is
  supported.

A violation is a lasso: a prefix trace, then `Back to state N` for a
loop or a `Stuttering` step for a run that stalls. If the
`--max-states` bound cuts the search off, liveness is reported
undecided rather than proved. Safety comes first: an invariant
violation or a crash found during the search is reported before
deadlock or liveness.

Deadlock (a state where no action can run) is not reported by
default, as in tla-ts for a source file: a job that reaches `done`
terminates intentionally. Pass `-checkDeadlock` to make it fail.

Examples: `Examples/job.swift` stalls without fairness,
`Examples/job-fair.swift` finishes, `Examples/flap.swift` needs the
strong fairness of `Examples/flap-strong-fair.swift`,
`Examples/signal.swift` repeats but never settles,
`Examples/never-decreases.swift` breaks its step rule at `reset`, and
`Examples/small-step.swift` prunes large jumps.

## Several files, imports, access control, attributes

A model may be split over several Swift files; pass them all and
they merge into one module the way swiftc merges them -- types,
helpers, and constants resolve across files in any order, the
module name comes from the first file, a duplicate declaration
names both files, a circular constant definition names the
cycle, and any other error names the file and line it came from:

```shell
$ swift run tla Examples/multi-file/Model.swift Examples/multi-file/Types.swift
...
Check: no violation; state space exhausted (explored 5 states)
```

`lint` and `prove` take the same file list. The library spells
it `compile(sources: [SourceFile], moduleName:)`, and likewise
`check` / `lint` / `prove` / `proveTemporal`.

An `import` of a known system module (`Foundation`, `SwiftUI`,
`Dispatch`, ...; also `@_exported import`, `@preconcurrency
import`, `import struct Foundation.Date`) is accepted and
ignored: the model subset needs nothing from it, and a name the
model uses from such a module still fails as an unknown name.
Any other import is an error naming the module -- tla-swift
does not load modules, so pass the model's own files together
instead of importing them.

Access control (`public`, `private(set)`, `fileprivate`, ...)
and attributes that do not change the model (`@available`,
`@MainActor`, `@discardableResult`, `@frozen`, ...) are accepted
and ignored, so a model file can carry the annotations real app
code carries; a model is one module, so `private` does not hide
a declaration from another file of the same model. What would
change meaning is diagnosed, never silently dropped: a property
wrapper or macro attribute (`@State`, `@Model`),
`@available(..., unavailable)`, and the `lazy` / `weak` /
`unowned` / `indirect` modifiers.

Errors point at the offending token: a parse error and an
unknown name or function carry a 1-based column, the CLI
prints the source line with a caret under it, and an
unknown name suggests the closest declared one:

```shell
$ swift run tla Model.swift
error: Model.swift:4:5: unknown name 'cuont'; did you mean 'count'?
    cuont < 3
    ^^^^^
```

The library spells it `error.rendered(source:)` for one
file and `error.rendered(sources:)` for a multi-file model
(the snippet comes from the file the error names);
`error.description` keeps its wording, with the column and
the suggestion added.

## Supported Swift subset

- Enums: top-level `enum Account { case alice, bob }` (several `case`
  lines allowed). An `Int` or `String` raw type
  (`enum Priority: Int { case low = 1, normal, high = 5 }`) keeps the
  plain-case domain and TLA+ spelling; `priority.rawValue` reads the
  declared or Swift-implicit raw value (Int counts up, String
  defaults to the case name) and `Priority(rawValue: raw)` is the
  optional case with that raw value, or nil. Duplicate raw values,
  a raw type beside associated values, and any other raw type are
  semantic errors. An enum is the
  Swift analogue of a tla-ts literal union: a parameter of enum type
  ranges over exactly the cases, which is how a domain is narrowed.
  Cases print in TLA+ as strings (`{"alice", "bob"}`), as tla-ts
  prints `"alice" | "bob"`, and traces stay Swift-like
  (`transfer(from: .alice, amount: -3)`). Associated values are part
  of the domain: `enum Status { case idle; case failed(code: Int) }`
  ranges over every case/payload combination (an `Int` payload over
  `-3...3`; `@bounded` narrows it), every case of a payload enum
  prints as a record (`[tag |-> "failed", code |-> 3]`,
  `[tag |-> "idle"]`), and switch binds the
  payload (`case .failed(let code)`). A recursive payload, a
  payload labelled `tag`, and `allCases` on a payload enum are
  semantic errors. See `Examples/payload-enum.swift`.
- State: top-level `var count = 0` with an `Int`, `Bool`, `String`, or
  enum initial value (optional type annotation, e.g. `var count: Int = 0`,
  `var owner: Account = .alice`; `.alice` and `Account.alice` both work).
- Tuples: `var pair: (count: Int, ready: Bool) = (count: 0, ready: false)`
  as state, a local, a parameter, and a helper/computed result, read
  by label or position (`pair.count`, `pair.0`) and assigned whole or
  element by element (`pair.ready = true`). A tuple is a finite
  record value (`[arg1 |-> 0, arg2 |-> FALSE]` in TLA+; a parameter
  ranges over the element domains' product); labels are access
  spelling only, so a labelled and an unlabelled tuple of the same
  element types are the same value. The DSL spells it
  `Tuple2<Int, Bool>` (up to `Tuple4`; wider tuples are source-only),
  the macros take the tuple spelling as written. See
  `Examples/raw-enum-tuple.swift`.
- Dictionaries: `var balances: [Account: Int] = [.alice: 2, .bob: 2]`
  (enum keys, or String keys whose domain is the initial keys). A
  dictionary is a total function over its key domain: an enum-keyed one
  must initialise every case, reads are `balances[from]` /
  `balances[.alice]`, writes are `balances[from] -= amount` or
  `= expr`, the total `balances.values.reduce(0, +)` and the
  all-values bound `balances.values.allSatisfy { $0 >= 0 }` on
  Int values (DSL `balances.valuesSum` /
  `balances.allValuesSatisfy { $0 >= 0 }`), and equality and
  whole-dictionary assignment work. In TLA+
  it is a record (`[alice |-> 2, bob |-> 2]`, as tla-ts prints an
  object) updated with `EXCEPT`. Deviation from Swift: subscript reads
  the value type, not an Optional, because the function is total over
  its key domain. Dictionary parameters and nested dictionaries are
  clear errors for now.
- Optionals: `var pending: Int? = nil`, assignment `= 3` / `= nil`,
  `== nil` / `!= nil`, `if let value = pending`, `guard let value =
  pending else { return }`, and `pending ?? 0`. Several conditions
  in one `if` / `guard` apply left to right (`if let value =
  pending, value > 0`, `guard open, let value = pending else
  { return }`): a later condition may read an earlier binding and
  is only evaluated where the earlier ones held. `if var` /
  `guard var` are clear errors. A parameter
  `amount: Int?` ranges over nil plus the Int bounds, as tla-ts adds
  null to a union. In TLA+, nil is the model value `Null`
  (`CONSTANTS Null` is declared when a model uses optionals). Force
  unwrap `!` is a clear error: a model must not crash.
- Arrays: `var queue: [Int] = []` / `[1, 2]`, `append(x)`,
  `removeFirst()` as a statement (read `queue.first` for the value),
  subscript read/write `queue[i]`, `queue.count`, `queue.isEmpty`,
  `queue.first`, the element sum `queue.reduce(0, +)` on `[Int]`
  (printed through a recursive `ElementSumSeq` operator; the DSL
  spells it `queue.sum`), the all-elements bound
  `queue.allSatisfy { $0 >= 0 }` on `[Int]` (a linear comparison
  bound on the element, named or `$0`; printed as the bounded
  universal `\A index \in DOMAIN queue: queue[index] >= 0`; DSL
  `queue.allSatisfy { $0 >= 0 }`), and equality. In TLA+ an array is a sequence
  (`<<1, 2>>`, `Append`, `Tail`, `Head`, `Len`, `queue[i + 1]`). An
  array parameter ranges over every array up to 3 long, the tla-ts
  bound for `T[]` (15 values for `[Bool]`, 400 for `[Int]`).
- Sets: `var seen: Set<Account> = []`, `insert(x)`, `remove(x)`,
  `contains(x)`, `seen.count`, `seen.isEmpty`, the element sum
  `pending.reduce(0, +)` on `Set<Int>` (a recursive
  `ElementSumSet` operator; DSL `pending.sum`), the
  all-elements bound `pending.allSatisfy { $0 <= 3 }` on
  `Set<Int>` (printed `\A element \in pending: element <= 3`),
  and equality, printed
  as a TLA+ set (`seen \cup {x}`, `x \in seen`, `Cardinality`). A set
  parameter ranges over every subset when that is at most 1024 subsets.
- Crashes: an out-of-bounds subscript, `removeFirst()` on an empty
  array, or integer overflow fails the check with the trace to the
  crashing call (exit code 1), as tla-ts fails a run on an
  engine-raised error. A trap is never silently treated as a disabled
  action; guard with `queue.count` / `isEmpty` instead.
- Constants: top-level `let limit = 3`.
- Actions: `func increment() { ... }` or with parameters,
  `func deposit(amount: Int) { balance += amount }` (also `_ amount` and
  `by amount` label forms; the type annotation is required and there are
  no default values). The body assigns to state variables with `=`, `+=`,
  or `-=`; several statements run with normal sequential Swift semantics.
  The checker calls each action with every combination of parameter values
  from the bounded domains above, and traces show the call, e.g.
  `deposit(amount: -3)`. A parameter name must not collide with a state
  variable, constant, enum, or function.
- Guards: `guard amount > 0 else { return }` and
  `if amount <= 0 { return }` are enabling conditions -- the action does
  not fire when they fail, rather than stuttering. `if` / `else` around
  assignments work the same way: `if count < 3 { count += 1 }` is disabled
  at `count == 3`; several conditions (`if open, count < 3`) are the
  nested `if` they mean, with the else body on each failing path. A bare `return` ends that execution path. Variables an
  action does not assign become `UNCHANGED` in the generated TLA+.
- `switch` in actions: enum cases, `Int` / `Bool` / `String` literal
  patterns, several patterns per case (`case 1, 2:`), and `default`. Each
  case is a path guarded by `subject = pattern`. Exhaustiveness follows
  the Swift compiler (a missing enum case without `default` is a semantic
  error; `Int` / `String` switches require `default`). `fallthrough`,
  `where` clauses, and value-binding patterns are clear errors.
- Invariants: `func small() -> Bool { count < 3 }` (local bindings plus
  one returned expression, with or without `return`).
- Temporal tags in doc comments (`/// @eventually` and friends; see
  "Temporal properties" above). Ordinary comments are prose.
- Locals: `let fee = amount + 1` and `var running = amount` inside
  actions, invariants, helpers, and computed properties, with normal
  sequential semantics. A local must not shadow a top-level name, a
  parameter, or an earlier local; assigning to a `let` is an error.
- Helpers and computed properties: a pure `func fee(for amount: Int)
  -> Int { ... }` (arguments and constants only; recursion is an
  error) and a state-reading `var total: Int { ... }` are emitted as
  TLA+ operators and may be used in any expression. A `-> Bool`
  function with parameters is a helper; without parameters it is an
  invariant. A computed `Bool` is a derived value, not an invariant
  by itself -- an invariant function references it to assert it.
- `for` loops: `for account in Account.allCases`, array/set literals,
  and static ranges (`1...3`, `0..<3`) unroll sequentially. Iterating
  a dynamic set branches over every iteration order (Swift leaves the
  order unspecified, so checking one order could miss a violation).
  Iterating a dynamic array unrolls by index against the array as it
  stood at loop entry (mutating it in the body changes neither what
  is iterated nor how many iterations run), capped at 100 iterations
  like a `while` loop: a longer array crashes the check with a trace
  naming the limit instead of silently truncating. Iterating a
  dictionary is a clear error (iterate its key enum's `allCases` and
  subscript instead). See `Examples/dynamic-array-iteration.swift`.
- `while` loops: `while` and `repeat`-`while` unroll up to 100
  iterations (the cap counts body executions), in actions and in
  pure bodies alike, with the same condition clauses as `if`
  (`while open, count > 0`, `while let value = pending`, and
  further clauses after the binding). Each exit depth is a path;
  depths that assign identically merge into one. A loop that has
  not exited at the cap crashes the check with a trace naming
  the limit instead of silently truncating -- in the generated
  TLA+ that path is `FALSE`, so TLC sees no successor there
  while the checker reports the crash, the same stricter-than-
  TLC stance as overflow. `break` and `continue`, labelled
  and unlabelled, work in `while` / `repeat`-`while` / `for`
  loops and `switch` (an unlabelled `break` in a switch
  inside a loop breaks the switch, as in Swift), including
  `guard ... else { break }` / `{ continue }`; a jump with
  no enclosing loop or switch, an unknown label, and
  `continue` to a switch label are clear errors. See
  `Examples/while-loops.swift` and
  `Examples/break-continue.swift`.
- Struct models: one top-level `struct` (plus enum declarations)
  desugars to the same IR as the top-level spelling -- stored
  properties are state, `mutating` methods are actions, computed
  properties and `-> Bool` methods are as above, and `self.` is
  accepted. An enum may be nested in the struct and spelled plainly
  (`Phase`, `Phase.running`) or qualified (`Job.Phase`,
  `Job.Phase.running`); the IR names enums flatly, so a nested enum
  and a top-level enum of the same name collide. A struct may also
  be nested in the model struct (or in another nested struct) and
  held as state through a stored property of that type
  (`var progress = Progress()`): the property desugars to one flat
  state variable per leaf field (`progress.done` is the variable
  `progressDone`), field reads and assignments rewrite to the flat
  name, assigning the whole value through the memberwise
  initializer (or a copy of another value of the same type)
  assigns every field in declaration order with omitted fields at
  their defaults, and comparing two whole values is the
  conjunction of the field comparisons. A whole value is not a
  term: it cannot be read, passed, returned, or stored in a
  collection, and a `let` field changes only by assigning the
  whole value, as in Swift. The DSL spells the same property
  `StructVar("progress", fields: [StructField("done", initial: 0),
  ...])`, read field by field through typed handles
  (`let done: Var<Int> = progress.done`) and assigned whole with
  `Assign(progress, fields: [...])`; the macros take the nested
  struct as written. Several top-level structs and mixing a struct
  with top-level state/actions are clear errors. See
  `Examples/struct-counter.swift` and `Examples/nested-struct.swift`.
- Expressions: identifiers, `Int` / `Bool` / `String` literals,
  `+ - * / %` (`+` also concatenates strings; `/` and `%` truncate
  toward zero as in Swift, with a correction in the generated TLA+,
  whose `\div` and `%` floor; a zero divisor crashes), `< <= > >=
  == !=`, `&& || !`, parentheses, unary minus, and the ternary
  `condition ? a : b` (printed as TLA+ `IF ... THEN ... ELSE ...`).
  Compound assignment works for all five arithmetic operators.
  `Double` / `Float` and floating-point literals are clear errors:
  model numbers are `Int`, as tla-ts's `number` is bounded integers.
- Strings: interpolation (`"n=\(count)-\(ready)"`; `Int`, `Bool`,
  `String`, and plain enum cases convert, anything else is a clear
  error), `count` / `isEmpty`, `hasPrefix` / `hasSuffix` /
  `contains`, `prefix` / `suffix` / `dropFirst` / `dropLast`
  (clamped at the ends as in Swift; a negative length crashes, as
  Swift traps; the `Substring` result is read as a `String`, so
  `String(label.prefix(2))` and the bare form are the same term),
  and `uppercased()` / `lowercased()` over ASCII letters (other
  characters pass through unchanged, in the checker and in the
  generated `UppercasedString` / `LowercasedString` operators
  alike). `String(describing:)` converts as interpolation does.
  The DSL spells these on `Term<String>` / `Var<String>` plus
  `Stringify(_:)`; the macros take them as written. See
  `Examples/string-operations.swift`.
- `//` and nested `/* */` comments; semicolons are optional.

Not supported yet (each is a clear parse or semantic error, and a TODO
item): nested collections, dictionary parameters and
iteration, closures and recursion, multiple files and
imports, floating point,
checking real app code in place. Type
checking in the source frontend is lightweight inference over the
subset, not the Swift type checker; the DSL frontend below is checked
by the Swift type checker. The inference does check the shapes it
can decide soundly, at analysis time and with the column of the
offending expression: assignments, arguments (including enum
payload arguments, in construction and in literal switch patterns),
operators, conditions, returns, and collection elements. A bare
`nil` is checked rather than treated as unknown -- it widens a
collection literal to optional elements (`[1, nil]` is `[Int?]`),
makes a ternary or `??` result optional, and is refused where a
non-optional value is required (an element, an operand, an
argument, a subscript key). A set variable does not compare with
an array variable; only the literal spelling (`seen == [.a, .b]`)
is a set comparison.

## The result-builder DSL frontend

The same model can be declared as a Swift value with result builders
and typed symbolic expressions, for use from library code instead of
the CLI. It lowers to the same IR, so the generated TLA+ and the
check result are identical to the source spelling (the equivalence
tests pin that for the counter, bank, queue, job, view, and symmetric
examples):

```swift
import TLASwift

enum Account: ModelEnum { case alice, bob }

let bank = TLAModel {
    let balances = Var("balances", initial: [Account.alice: 2, .bob: 2])
    Action(
        "transfer",
        Param<Account>("from"), Param<Account>("to"),
        Param<Int>("amount")
    ) { from, to, amount in
        Guard(amount > 0)
        Guard(balances[from] >= amount)
        Assign(balances, from, balances[from] - amount)
        Assign(balances, to, balances[to] + amount)
    }
    Invariant("noOverdraft", balances[.alice] >= 0 && balances[.bob] >= 0)
}

let result = try check(bank, moduleName: "Bank")
let tla = try compile(bank, moduleName: "Bank")
```

What this buys over parsing source: the Swift type checker checks the
model (`Term<Bool>` cannot be assigned to a `Var<Int>`), models are
values a function can parameterise (a limit passed through a
`Constant`) or compose from fragments, an enum's cases are its finite
domain, and `Param<Int>("amount", in: 1...2)` narrows a parameter to
an explicit domain (the source frontend's `@bounded` tag). Names are still
strings, so duplicate or unknown names are semantic errors. Step
predicates (`Always` / `ActionConstraint` with a `before` reader),
pure helpers (`Helper`, any parameter count), statement-bodied
predicates, helpers, and derived operators (`Return(value)`, a
`Guard` whose else returns, branches and bounded loops
accumulating into a `Local` -- the source and macro spellings
write the same bodies with `return`), actions of any
parameter count, `Switch`, bounded `ForEach`, collection literal
terms (`Term([a, b])`, `Term(setElements:)`,
`Term(dictionaryEntries:)`), term-form constants and initial
values, record views (a `RecordView` handle whose fields
read as `view.count`, pinned with `Declare(view)`), predicate
components over a `Derived<Bool>` handle (`Invariant(small)`),
and `lint(model, moduleName:)` are in the DSL too, each pinned
equivalent to the source spelling. See
`Examples/dsl-bank.swift` and [docs/modeling.md](docs/modeling.md).

## The Swift Macros frontend

The same model can be written as real declarations the Swift
compiler parses and type-checks. `@Model` on a struct generates the
DSL construction code as a `tlaModel` member; `@ModelEnum` on an
enum generates its `ModelEnum` conformance (or, for an enum with
associated values, its `ModelPayloadEnum` conformance and case
declaration; the DSL spelling writes that declaration out). Stored properties are
state, `mutating` methods are actions, computed properties are
derived operators, and `-> Bool` methods are invariants, with
type-safe tag attributes (`@Fair`, `@Eventually`, `@View`,
`@Always` / `@ActionConstraint` step predicates taking
`before: BeforeState`, `@Bounded("amount", 1...2)` or
`@Bounded("amount", [1, 3])`, `@Model(symmetric: User.self)`)
replacing the source frontend's comment tags; helper methods,
`switch`, and bounded `for` loops in actions are part of the
subset, as are collection literals, record views (in
computed-property or function form; a field is read with
the cast subscript real Swift requires,
`(view["count"] as? Int ?? 0)`), predicate
tags on computed `Bool` properties, and constant/initial
expressions (`let limit = 1 + 1` is the model's). An enum may be
nested in the struct with `@ModelEnum` on it (and `@Symmetric`
beside it for interchangeable cases, since `@Model(symmetric:)`
cannot name a type nested in the struct it annotates); the DSL
takes the nested type directly (`Var<Job.Phase>`). A tag in a
place it cannot mean anything is a macro diagnostic, not
silently ignored:

```swift
import TLASwiftMacros

@ModelEnum
enum Account { case alice, bob }

@Model
struct Bank {
    var balances: [Account: Int] = [.alice: 2, .bob: 2]

    mutating func transfer(from: Account, to: Account, amount: Int) {
        guard amount > 0 else { return }
        guard balances[from, default: 0] >= amount else { return }
        balances[from, default: 0] -= amount
        balances[to, default: 0] += amount
    }

    func noOverdraft() -> Bool {
        balances[.alice, default: 0] >= 0
            && balances[.bob, default: 0] >= 0
    }
}

let result = try check(Bank.tlaModel, moduleName: "Bank")
let tla = try compile(Bank.tlaModel, moduleName: "Bank")
```

It lowers to the same IR, so the generated TLA+ and check result
are identical to the source and DSL spellings (the equivalence
tests pin that for the counter, bank, queue, job, view, and
symmetric examples). A macro sees syntax only, so the supported
syntax is the model subset and anything outside it —
value-binding switch patterns, recursive helpers — is a
macro diagnostic, not a silent misreading. Annotated code must be valid Swift, so a dictionary
read carries the `default:` Swift requires (the model dictionary
is total, so the default is dropped). The macro declarations are
a separate product, `TLASwiftMacros`, which re-exports the core
library; importing it is what pulls the SwiftSyntax macro plugin
into a build. The core product, `TLASwift` (source frontend,
DSL, CLI), has no macro dependency, so source/DSL-only users
never build SwiftSyntax. See
`Examples/macro-bank.swift` and [docs/modeling.md](docs/modeling.md).

## TLA+ input

A `.tla` file is parsed and checked directly, reading the `.cfg` beside
it when one exists (`Counter.tla` reads `Counter.cfg`, as TLC does):

```shell
$ swift run tla Examples/TwoPhaseCommit.tla
Checking TwoPhaseCommit.tla with TwoPhaseCommit.cfg
Check: no violation; state space exhausted (explored 9 states)
```

`Examples/TwoPhaseCommit.tla` / `.cfg` is a hand-written reduced
two-phase commit. The parser covers the module shape tla-swift
generates plus typical hand-written specs: `EXTENDS` of Integers /
Naturals / Sequences / FiniteSets / TLC and the CommunityModules
Folds / Functions / FiniteSetsExt / SequencesExt /
UndirectedGraphs / VectorClocks / SVG, constants and variables,
operators with arguments (including operator parameters `f(_)` and
`LAMBDA`), sets, ranges, tuples, records, functions, `EXCEPT`,
`IF` / `CASE` / `LET`, quantifiers and `CHOOSE` (tuple binders
`<<a, b>> \in S` included), bullet lists, prime, `UNCHANGED`, and
temporal `[]` / `<>` / `~>` with `WF_vars` / `SF_vars` fairness.
Standard operators (`Len`, `Head`, `Tail`, `Append`, `SubSeq`,
`SelectSeq`, `SortSeq`, `Cardinality`, `IsFiniteSet`, `ToString`,
`Permutations`, `:>`, `@@`, `BOOLEAN`, `Nat` / `Int` / `STRING` /
`Seq(S)` membership) are built in; membership, inclusion, and
cardinality of infinite or structured sets are decided without
enumerating them, and enumerating an infinite set is a clear error.

Transitions are constructed from the generated / typical shape: `Next`
as a disjunction of actions, each a conjunction of guards, primed
equalities, `UNCHANGED`, and relational conjuncts constraining
primed variables (`x' > x /\ x' <= 3`, `x' \in S`), possibly under
an existential over a finite constant domain. `ENABLED A` evaluates
as an expression in invariants, properties, and guards, and `Init`
may determine several initial states (disjunction, quantification,
`x \in 1..3`, two-sided bounds), all enumerated. A primed or
initial variable no constraint determines finitely — unconstrained,
one-sided bounds, ranging over `Nat` — and a state-dependent binder
domain are clear errors, not guesses (docs/modeling.md records the
domain-inference scope). The `.cfg`
supports `SPECIFICATION` or `INIT` / `NEXT`, `INVARIANT`, `PROPERTY`,
`CONSTRAINT`, `ACTION_CONSTRAINT`, `CONSTANTS` assignments (model
values included), `CHECK_DEADLOCK`, `VIEW`, `SYMMETRY`
(permutation sets over model values; the permutations are applied
as given, not composed into a group), `POSTCONDITION`, and
`ALIAS` (a record alias replaces the state in counterexample
traces); constant overrides (`<-`) are a clear error for now.
`INSTANCE` of a standard module or an inner module (named
`M == INSTANCE Mod WITH v <- e`, or bare) expands in place;
there is no module loading.

Without a `.cfg`, TLC checks nothing; tla-swift instead infers, so a
generated module round-trips: `Spec` (or `Init` / `Next`) gives the
specification, `\* PROPERTY` / `\* CONSTRAINT` /
`\* ACTION_CONSTRAINT` / `\* VIEW` / `\* SYMMETRY` comments and
temporal definitions become
properties and constraints, and unreferenced Bool definitions become
invariants. Constants become model values of their own name (that is
how the generated `CONSTANTS Null` works); a constant used as a set
needs a `.cfg` assignment. Deadlock is off unless `-checkDeadlock` or
`CHECK_DEADLOCK TRUE`, matching the Swift-input default rather than
TLC's. Diagnostics carry line numbers but are not SANY's wording, and
there is no level checking (proofs) yet. Ambiguous operator
precedence is rejected as SANY rejects it: adjacent infix
operators whose precedence ranges overlap (`x % 2 + 1`,
`8 \div 2 * 2`, chained relations, mixed `/\` with `\/`)
need parentheses, as do prefix-operator conflicts
(`ENABLED x'`, `[]x = 1`, `SUBSET s \cup t` -- write
`ENABLED (x' = 1)`), and generated TLA+ is parenthesised
by the same rule so it round-trips. `EXTENDS` and `INSTANCE`
load sibling `.tla` modules beside the checked file, and TLC's CLI
flags are accepted: `-config`, `-continue`, `-dfid N`, `-simulate` /
`-generate` with `-depth` and `-seed`, `-deadlock`, `-Dkey=value`,
`-coverage`, `-workers N`, and the display-only flags (`-view`,
`-difftrace`, `-terse`, `-nowarning`, `-invlevel`), which do not
change the verdict. `-workers N` (default 1) expands each BFS level
on up to N threads: successor generation and the pure per-successor
evaluations run in parallel, but results commit in exactly the
serial BFS order, so the verdict, distinct-state count, and
counterexample trace are identical for any N. A model that can
observe the run-global TLC runtime (registers, `Trace`,
`PickSuccessor`, `PrintT`, file IO) or carries `@refines`, and a
simulation run, stay serial — their semantics are order-dependent.

Every Swift example round-trips: compiling it, parsing the generated
module back, and checking it gives the same verdict and explored-state
count as checking the Swift directly. That is a test, not a hope.

The three models tla-ts benchmarks — two-phase commit, dining
philosophers, bounded queue — are imported under
[Conformance/](Conformance/README.md) and reproduce the recorded
distinct-state counts exactly (282,251 / 128,889 / 44,044, no
violations), at roughly one to two orders of magnitude more wall
time than TLA-ts reports on its hardware (release on the Linux
development VM, single worker: commit ~41 s, philosophers ~5 s,
queue ~0.5 s; the measured history is in
[Conformance/README.md](Conformance/README.md)). Small variants pin their
counts in the regular test run; the full models are opt-in
(`TLA_CONFORMANCE_FULL=1 swift test --filter Conformance`). Against
tla-ts's wider conformance corpus (not vendored; the harness in
[Conformance/run_corpus.py](Conformance/run_corpus.py) takes an
external checkout), a 900-test batch over expressions / standard /
checker currently matches the declared outcome on 889 tests
(98.8%, no skips; six recordings predate TLC's 2026-12-27
BagIn and negative-divisor changes, which this checker
follows), and the full eligible corpus of 3280 tests
on 3263 (99.5%) as last run in full;
the ranked gaps are recorded in
[Conformance/README.md](Conformance/README.md).

## API

```swift
import TLASwift

let tla = try compile(source: source, moduleName: "Counter")
let tlaResult = try checkTLA(source: moduleText, config: cfgText) // config optional

let result = try check(source: source, moduleName: "Counter", maxStates: 10_000)
switch result {
case .violated(let violation):
    print(violation.invariant, violation.actions) // e.g. "small", ["increment", ...]
    // Parameterised actions appear as calls: "transfer(amount: -3)"
case .actionViolated(let violation):
    print(violation.property, violation.actions) // an @always step rule
case .temporalViolated(let violation):
    print(violation.property, violation.actions, violation.loopBackToState as Any)
case .deadlocked(let deadlock):
    print("deadlock", deadlock.actions) // only with checkDeadlock: true
case .crashed(let crash):
    print(crash.message, crash.actions) // a trap, with the trace to it
case .noViolationWithinBound(let explored, let bound):
    print("no violation within \(bound) states (\(explored) explored)")
case .temporalUndecidedWithinBound(let explored, let bound, let properties):
    print("liveness undecided within \(bound) states: \(properties)")
case .noViolationExhausted(let explored):
    print("invariants hold; \(explored) states explored")
}
```

Errors are thrown as `TLAError` (typed throws), with 1-based line numbers
for parse and semantic errors.

## Development

Work is TODO-driven and test-first, in the style of t_wada: keep
[TODO.md](TODO.md) current, turn the next item into a test list, write a
failing test (Red), make it pass with the simplest implementation (Green),
then refactor and check the item off. Undecided specifications stay in
TODO.md instead of being guessed.

```shell
swift test
swift run tla Examples/counter.swift
```

Swift 6 language mode, warnings treated as errors. The only
external dependency is swift-syntax (pinned to the toolchain's
major version), used by the macro plugin alone. On macOS the
floor is macOS 27; Linux is supported as the development and
CI platform.

CI is prepared in
[.github/workflows/ci.yml](.github/workflows/ci.yml): `swift
test` on Linux (the `swift:6.4` container) and macOS, a Linux
release build with CLI smoke checks (check and lint exit codes
on the examples), and a website build. The workflow's YAML and
its Linux commands are validated locally; it has not run on
GitHub yet — the repository exists but the first push is
still pending — and the macOS job's toolchain setup in
particular is unverified.

The documentation site lives in [website/](website/README.md):
Markdown sources under `website/content/`, built by the
dependency-free `python3 website/build_site.py` into
`website/dist/` (gitignored) with internal-link checking and
example code embedded from `Examples/` at build time, so pages
cannot drift from the shipped examples. Its playground page is an
example browser with a live checker — eight shipped examples with
their generated TLA+ and check results pre-generated from real
`tla` runs and pinned by tests as the first paint/fallback; the
source is editable in the browser, editing marks the outputs
stale, and Run checker in browser runs the checker compiled to
WebAssembly in a Web Worker on the edited source (the
eighty-sixth slice verified it compiles and runs as WebAssembly,
the eighty-eighth dropped the core's Foundation dependency,
shrinking the stripped module from ~58 MB to ~12 MB, ~3.5 MB
gzipped, and the ninetieth wired it into the page and the Pages
workflow, pinning the module's verdicts against the
pre-generated results in CI; website/README.md records the
measurements and the design). Its
bug showcase page pairs six classic bugs (negative balance,
check-then-act race, lock-order deadlock, starvation without
fairness, duplicate delivery, unbounded growth) as broken/fixed
shipped examples, each broken twin with its counterexample trace
and each fixed twin with its exhausted state space, likewise
pre-generated from real runs and pinned by tests.
[.github/workflows/pages.yml](.github/workflows/pages.yml)
deploys it to GitHub Pages once the first push lands and
Pages is enabled.

## Credit and license

Inspired by and modelled on [tla-ts](https://github.com/aidenybai/tla-ts)
by Aiden Bai and contributors, which is MIT-licensed; the counter example
and module shape follow its README. tla-swift is an independent Swift
implementation, not a line-by-line port of its source.

MIT. See [LICENSE](LICENSE).
