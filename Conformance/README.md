# Conformance benchmarks

The three models [tla-ts](https://github.com/aidenybai/tla-ts) reports
in its README benchmark table, imported unchanged from
`packages/tla-ts/benchmarks/` in that repository (MIT-licensed; see
the credit in the top-level README):

| Directory | Model | Recorded distinct states |
| --- | --- | ---: |
| `commit/` | Two-phase commit, 7 participants | 282,251 |
| `philosophers/` | Dining philosophers, 5 seats | 128,889 |
| `queue/` | Bounded queue, 3 items, capacity 4 | 44,044 |

"Recorded" is tla-ts's README: TLC and TLA-ts report the same state
counts on every model. tla-swift's checker counts distinct reachable
states the same way (a state cut off by a `CONSTRAINT` is not
explored, as in TLC), and it reproduces all three counts exactly,
with no invariant violation:

```shell
swift build -c release --product tla
.build/release/tla --max-states 1000000 Conformance/commit/Commit.tla
# Check: no violation; state space exhausted (explored 282251 states)
.build/release/tla --max-states 1000000 Conformance/philosophers/Philosophers.tla
# Check: no violation; state space exhausted (explored 128889 states)
.build/release/tla --max-states 1000000 Conformance/queue/Queue.tla
# Check: no violation; state space exhausted (explored 44044 states)
```

## Tests

Small variants (2 participants, 2 seats, 2 items at capacity 2) pin
their state counts — 49, 113, and 441, derived by an independent
brute-force enumeration of each transition relation — in the regular
test run. The full-size models are opt-in:

```shell
TLA_CONFORMANCE_FULL=1 swift test --filter Conformance
```

## Timings

Measured 2026-12-20 on the Linux development VM (x86_64, 4 vCPU,
Swift 6.4.3), single worker, wall time including process startup.
The TLC / TLA-ts columns are tla-ts's README numbers (Apple M4 Pro,
one worker, including JVM/Node startup), so the columns are not
measured on the same machine and are only a rough scale reference:
tla-swift is currently one to two orders of magnitude slower on the
two larger models. The evaluator is a tree-walking interpreter over
string-keyed environments; closing the gap is TODO work, not a
correctness gap — the state counts and verdicts match.

| Model | TLC (README) | TLA-ts (README) | tla-swift release (VM) | tla-swift debug (VM) |
| --- | ---: | ---: | ---: | ---: |
| Two-phase commit | 4.32 s | 2.01 s | 79.1 s | 278.6 s |
| Dining philosophers | 1.06 s | 0.71 s | 27.5 s | 99.3 s |
| Bounded queue | 0.37 s | 0.17 s | 0.70 s | 2.83 s |

Peak memory (release, VM): commit ~121 MB, philosophers ~70 MB,
queue ~32 MB.

The twenty-third slice (2026-12-21) remeasured on the same VM
class (x86_64, Swift 6.4.3, release, single worker, wall time
including startup; the VM's shared-CPU cap makes absolute times
not comparable with the table above, so the before column is the
same session's pre-slice HEAD `80647fd`). Semantic additions
since the tenth slice had regressed the benchmarks well past
the table; the slice found and removed the repeated work:

| Model | Before (80647fd) | After |
| --- | ---: | ---: |
| Two-phase commit | >320 s (killed) | 121.8 s |
| Dining philosophers | 61.1 s | 23.9 s |
| Bounded queue | 2.53 s | 1.26 s |

Peak memory after: commit ~125 MB, philosophers ~72 MB,
queue ~34 MB. State counts unchanged (282,251 / 128,889 /
44,044, no violation), and the 900-test corpus batch stayed at
893/900 (99.2%).

What dominated, in rough order: building the runtime behavior
trace (`Trace`) for every state and every new successor —
O(depth) each — even when nothing in the model can read it
(now built only when `Trace`/`PickSuccessor` is mentioned);
re-evaluating a set expression per element in function-set /
record-set / `SUBSET` / `\\subseteq` membership (the codomain
and `Messages` are now evaluated once when the shape has no
expression-level membership semantics); materialising binder
combinations per quantifier evaluation; deep `Expr` equality
comparisons in the membership operator and operator-set
resolution; sort keys rebuilt per comparison in set
canonicalisation; and per-successor overheads (variable-name
arrays, duplicate identity hash lookups, repeated successor
environments, call-description strings for already-seen
successors). The evaluator is still a tree-walking interpreter
over string-keyed environments; name interning / compiled
guards remain a next step.

The twenty-eighth slice (2026-12-21) added deterministic
parallel checking (`-workers N`, docs/modeling.md): each BFS
level's successor generation and pure per-successor evaluations
run on worker threads, and results commit in exactly the serial
order, so verdicts, state counts, and traces are identical for
any worker count (pinned by Slice28Tests). Measured in one
session on the same VM class (release, wall time including
startup; queue/philosophers interleaved repeated runs, commit
one run each). This VM's shared-CPU cap is about
1.5 cores, so it cannot show what more workers do on real
hardware: two workers help modestly, four oversubscribe the cap
and lose to overhead. State counts unchanged (282,251 /
128,889 / 44,044, no violation):

| Model | 1 worker | 2 workers | 4 workers |
| --- | ---: | ---: | ---: |
| Two-phase commit | 123.0 s | 105.1 s | 137.6 s |
| Dining philosophers | 23.7 s | 20.5 s | 25.0 s |
| Bounded queue | 1.27 s | 1.22 s | ~1.7 s |

Peak memory rises with the successor bundles held between
evaluation and commit (levels are processed in 2048-state
slices to bound it): commit ~125 MB serial, ~153 MB at two
workers; philosophers ~71 MB / ~83 MB; queue ~34 MB / ~44 MB.

The thirtieth slice (2026-12-21) sped up the evaluator itself.
A `gprofng` profile of philosophers at the pre-slice HEAD
(`326501f`) was dominated by `swift_retain`/`swift_release`
(~38% combined), dictionary find/copy, `Hasher` finalisation,
and sort-key string building in set canonicalisation — not by
any one semantic routine. Measured in one session on the same
VM class (release, single worker, wall time including startup;
queue three runs and philosophers/commit two runs each side,
medians shown). State counts unchanged (282,251 / 128,889 /
44,044, no violation), the 900-test corpus batch stayed at
893/900 (99.2%), and `-workers 2` on philosophers agrees with
the serial result (9.9 s on this ~1.5-core VM):

| Model | Before (326501f) | After | Speedup |
| --- | ---: | ---: | ---: |
| Two-phase commit | 120.4 s | 79.8 s | 1.5x |
| Dining philosophers | 24.0 s | 11.0 s | 2.2x |
| Bounded queue | 1.29 s | 1.24 s | 1.0x |

Peak memory rose with the wider unboxed `Value` (below):
commit ~126 MB -> ~285 MB, philosophers ~72 MB -> ~150 MB,
queue ~34 MB -> ~47 MB. That is the slice's deliberate
trade-off; a state-fingerprint store that does not retain every
state would be the way to buy it back.

What changed, all semantics-preserving and pinned by
Slice30Tests: the model is prepared once before checking —
constant operators and closed subexpressions fold to literals
(`Messages` is built once, not per membership test), and small
scalar operators inline at identifier/literal arguments
(`Right(seat)`), with shadowing, capture, side-effecting or
failing constants, and shape-sensitive builtins (`AssertError`,
`ToJsonArray`, product membership) conservatively excluded;
`Value` and `Expr.Kind` are unboxed except for their recursive
cases, so scalars no longer allocate; state identity uses a
structural fast hash with bucketed equality instead of
`[[Value]: Int]` dictionary hashing; scalar sets canonicalise
without sort-key strings; binder/CHOOSE/set-builder/function
constructor evaluation and successor generation reuse one
environment instead of copying the dictionary per binding or
argument combination; interval-domain functions index directly
in application and `EXCEPT` where TLC's linear-search failure
semantics allow. Full name interning (integer-keyed
environments) was not done: the profile said retain/release
and repeated constant work dominated, and interning remains
the next step if the gap to TLC matters more than the memory.

The thirty-first slice (2026-12-21) bought the memory back
with a state-fingerprint store: identity deduplication by
128-bit fingerprint in a flat open-addressing table instead
of retained identity keys, and, in a pure model with no
`@refines`, concrete state bodies dropped once expanded —
only the BFS frontier, initial states, parent links (parent /
action / argument-combination indices), and per-state
concrete fingerprints stay. Traces are reconstructed by
replaying the parent chain and matching each step's concrete
fingerprint; temporal predicate values are evaluated at
insertion, so liveness needs only the graph structure plus
those values. Impure models and `@refines` retain bodies as
before (replay would re-run side effects; mapped states are
evaluated over the whole graph) but still get fingerprint
deduplication. Fingerprint equality is identity equality, as
with TLC's 64-bit fingerprints: a 128-bit collision merging
two distinct states is a ~10^-28 probability at this scale
(docs/modeling.md, "Thirty-first slice"). Measured in one
session on the same VM class (release, single worker, wall
time including startup, peak RSS; queue three runs,
philosophers/commit one run each side). State counts
unchanged, the 900-test corpus batch stayed at 893/900
(99.2%), and `-workers 2` on philosophers agrees with the
serial result (8.8 s, ~56 MB):

| Model | Before (bb8f420) | After |
| --- | ---: | ---: |
| Two-phase commit | 79.2 s, ~285 MB | 76.0 s, ~92 MB |
| Dining philosophers | 10.9 s, ~150 MB | 10.3 s, ~44 MB |
| Bounded queue | 1.19 s, ~47 MB | 1.19 s, ~35 MB |

The thirty-second slice (2026-12-21) interned names on the
evaluator hot path. A `gprofng` profile of philosophers at
the pre-slice HEAD (`3a3a562`) had retain/release at ~24%,
string hashing (`Hasher` seed/finalize/combine, `String.hash`)
at ~15%, and dictionary finds at ~8%: every identifier read
hashed its name into a `[String: Value]` environment and
every operator call into `[String: AnalyzedOperator]`. Names
now intern once to integer ids — an identifier or
function-call expression carries its id from construction —
the environment is a small integer-keyed entry list scanned
linearly, the operator table is an integer-keyed dictionary,
binder/parameter/variable writes use ids cached on their
declarations, and the constant environment is built once per
model instead of per state. The scope is the hot path only:
solver assignments, refinement mappings, constant tables,
code generation, and lint keep string-keyed dictionaries.
Measured in one session on the same VM class (release,
single worker, wall time including startup, peak RSS,
medians of three runs; commit's before column is slice 31's
recorded time, not remeasured pre-slice this session).
State counts unchanged, the 900-test corpus batch stayed at
893/900 (99.2%), and `-workers 2` on philosophers agrees
with the serial result (7.94 s):

| Model | Before (3a3a562) | After |
| --- | ---: | ---: |
| Two-phase commit | 76.0 s, ~92 MB | 69.14 s, ~92 MB |
| Dining philosophers | 10.32 s, ~45 MB | 8.61 s, ~45 MB |
| Bounded queue | 1.19 s, ~45 MB | 1.12 s, ~45 MB |

Retain/release is now the dominant cost by a wide margin;
the next step would be borrowing parameters or a
trail-based environment, not more name work. The slice also
raised the package floor to macOS 27 (user decision),
reverting the `String.contains` availability workarounds.

The thirty-third slice (2026-12-21) took that step. A
`gprofng` profile of philosophers had `swift_retain` ~17% and
`swift_release` ~15%, with `Value` witness copy/destroy ~9%:
the evaluator copied the environment and operator table per
operator call and binder scope (a copy retains every entry,
the first write copy-on-writes) and copied `AnalyzedOperator`
out of the table per lookup. `borrowing` parameters alone
measured flat, so scoping became trail-based — one
environment and operator table thread through evaluation by
`inout`, bindings restore on scope exit including on a throw,
arguments still evaluate in the caller's bindings — and
operators are boxed in the table so a lookup retains one
reference. Parallel workers trail on their own copies;
verdicts, counts, traces, and the serial-fallback conditions
are unchanged, as are peak memory (~92/~45/~36 MB) and the
900-test corpus batch (893/900, 99.2%). Same-session
interleaved release A/B on a loaded VM (load ~1.3-2.5;
absolute times inflated versus the quiet-session records
above, medians of three, commit two runs each):

| Model | Before (eee5938) | After |
| --- | ---: | ---: |
| Two-phase commit | 101.5 s | 89.3 s |
| Dining philosophers | 12.79 s | 11.05 s |
| Bounded queue | 1.81 s | 1.80 s |

In the philosophers profile, retain+release fell from ~31%
of CPU to ~12%; what remains is spread across the evaluator
proper and `Value` witness traffic. `-workers 2` on
philosophers agrees with the serial result.

The fortieth slice (2026-12-21) went after the queue, which
none of the earlier optimisation had moved much. A `gprofng`
profile (release, twenty runs) had retain/release at ~25%,
the builtin dispatch (`String.split` on the operator name
plus an arguments-array map per `Len`/`Head`/`Tail`/`Append`
call) at ~9% inclusive, `Seq(S)` membership re-deciding each
element against the range expression, and `checkComparable`
paid per model-value candidate when searching `Items`.
`Len`/`Head`/`Tail`/`Append` now dispatch by interned id
with the general builtin path (and its errors) as fallback,
a `Seq(S)` range bound in the environment is decided once
per sequence, model-value pairs are trivially comparable
unless typed values of different types (the one case
`checkComparable` rejects), the identifier marker test is a
single byte, `isTypedModelValue` is a byte test, the
per-state environment is built in one entry-array pass, and
successor generation skips the PickSuccessor guard arrays
when no guard mentions it. Same-session interleaved release
A/B, single worker, wall time including startup (queue
median of seven, philosophers median of three, commit two
runs each side); state counts unchanged, peak RSS unchanged
(queue ~36 MB, philosophers ~44 MB, commit ~92 MB), the
900-test corpus batch stayed at 895/900 (99.4%), and
`-workers 2` on the queue agrees with the serial result:

| Model | Before (10f4d00) | After |
| --- | ---: | ---: |
| Two-phase commit | 70.5 s | 61.9 s |
| Dining philosophers | 8.53 s | 8.08 s |
| Bounded queue | 1.07 s | 0.58 s |

The forty-first slice (2026-12-21) shrank `Value` itself. Its
widest case was `.enumeration(typeName:caseName:)`: two inline
`String`s made `MemoryLayout<Value>` 33 bytes with a 40-byte
stride, and `DictionaryEntry` an 80-byte stride, so every value
copy, array element, dictionary entry, environment entry, and
state body paid for a payload most values do not have. Boxing
just that case (`indirect case enumeration`) leaves the 16-byte
string/array payloads widest: `Value` is now 17 bytes with a
24-byte stride and `DictionaryEntry` 41 bytes with a 48-byte
stride. The alternatives were worse trades: interned type/case
ids or one encoded string reach the same 24-byte stride but
change the public case shape (and interning adds a registry),
while boxing every reference payload reaches a 16-byte stride
only by allocating a box for each string, collection, and model
value and adding its retain/release to every copy. Equality,
hashing, canonical ordering, and the structural fingerprint are
unchanged (Slice41Tests pins the layout, enumeration semantics,
and workers=1/2 agreement). Same-session interleaved release
A/B, single worker, wall time including startup and peak RSS
(queue median of seven, philosophers median of three, commit
median of two runs each side); state counts unchanged, the
900-test corpus batch stayed at 895/900 (99.4%), and
`-workers 1`/`-workers 2` agree on queue and philosophers:

| Model | Before (ab37da8) | After |
| --- | ---: | ---: |
| Two-phase commit | 61.44 s, ~91.8 MB | 54.74 s, ~78.7 MB |
| Dining philosophers | 7.96 s, ~44.6 MB | 6.92 s, ~41.0 MB |
| Bounded queue | 0.60 s, ~35.8 MB | 0.50 s, ~32.3 MB |

The forty-second slice (2026-12-21) borrowed state bodies
through successor generation. The philosophers profile had
`swift_retain`/`swift_release` at roughly 38% of CPU, with
the attributed callers mostly inside `successors` itself:
copying each `AnalyzedParameter` and `ActionPath` out of
iteration per argument combination, the state/action/model/
combinations/base environment passed by value, the argument
array copied into every result, and `identity(of:)` copying
the state when no VIEW/SYMMETRY transform applies. Now
`successors` borrows its inputs, threads one environment
`inout` across a state's actions with parameter bindings
restored by trail, indexes parameters/paths/guards/
assignments in place, and returns the combination index
instead of an argument copy; the per-successor helpers and
fingerprint walks borrow their arrays too. Same-session
interleaved release A/B, single worker, wall time including
startup (queue median of seven, philosophers median of
three, commit median of two runs each side; commit runs were
noisy — 52.02/52.36 s before, 53.85/49.04 s after, plus an
RSS pair at 52.67 s -> 48.70 s); peak RSS unchanged, state
counts unchanged, the 900-test corpus batch stayed at
895/900 (99.4%), and `-workers 1`/`-workers 2` agree on
queue and philosophers. Philosophers retain+release fell to
roughly 23% of CPU:

| Model | Before (d7ba89b) | After |
| --- | ---: | ---: |
| Two-phase commit | 52.19 s, ~78.8 MB | 51.45 s, ~78.8 MB |
| Dining philosophers | 6.89 s, ~41.1 MB | 4.70 s, ~41.3 MB |
| Bounded queue | 0.53 s, ~32.4 MB | 0.46 s, ~32.3 MB |

The hundred-and-twelfth slice (2026-12-25) remeasured at the
pre-slice HEAD (`caac3e7`) and profiled commit and
philosophers with `gprofng`. Commit was dominated by record
comparison: `checkComparable` (23.8% inclusive) sorted each
record's entries by building a sort-key string per field
name on every comparison, set canonicalisation hashed every
message record into a `Set` and merged duplicates with a
quadratic `valuesEqual` pass, and `setElementSortKey`
built keys from mapped-and-joined intermediate strings.
Now entries whose keys are one scalar kind sort by the
scalar itself (exactly the sort-key order), sort keys are
appended into one string, a set of dictionaries (or arrays)
with no optional/set/infinite part canonicalises by
sorting keyed pairs and dropping adjacent duplicates, scalar
equality skips the comparability checks it always passes,
record equality tries the pairwise entry order first,
EXCEPT walks its path by index instead of rebuilding the
remaining path per level, and fingerprint strings mix eight
bytes at a time. Same-session interleaved release A/B,
single worker, wall time including startup (commit two
pairs, philosophers three, queue seven; medians shown);
state counts unchanged, peak RSS unchanged (commit
~80 MB, philosophers ~43 MB, queue ~34 MB), the 900-test
corpus batch stayed at 895/900 (99.4%), and `-workers 2`
agrees with the serial result on queue and philosophers.
The queue median is flat within run-to-run noise (the runs
overlap); no queue improvement is claimed:

| Model | Before (caac3e7) | After |
| --- | ---: | ---: |
| Two-phase commit | 52.31 s | 40.89 s |
| Dining philosophers | 5.42 s | 4.98 s |
| Bounded queue | 0.45 s | 0.46 s |

Two things this reconciliation found and fixed, both of which the
small variants exposed before the full models ran:

- Shared-domain binders (`\A first, second \in Participants`) did
  not parse, and a binder domain depending on an earlier binder
  (`\E fork \in {Left(seat), Right(seat)}`) was rejected. The
  latter now ranges over the union of its domains with a membership
  guard restoring the exact dependent domain, and a disjunction
  under `Next`'s binders distributes into separate actions.
- Membership in a function set (`phase \in [Seats -> {...}]`, the
  TypeOK shape) enumerated every function in the set, per state.
  Function-set, record-set, and `SUBSET` membership are now decided
  elementwise, like `Seq(S)` already was. Before that fix the
  philosophers model did not finish within 250 s in release; after
  it (and caching the operator table and argument combinations
  instead of rebuilding them per successor) it takes 27.5 s.

## Corpus harness

The wider conformance corpus is not vendored: tla-ts's
`packages/conformance/test/tlc` holds ~60k test files (expressions,
standard modules, checker, syntax, temporal, generated, imported,
...), each a `.tla` module whose header comment declares the
expected `outcome` (success, safety-violation, evaluation-failure,
...) and whose tail records TLC's exit code and transcript per
context. `run_corpus.py` runs this checker against an external
checkout of that corpus and classifies every result (match,
unsupported feature, parser/semantic gap, verdict difference,
timeout, harness skip):

```shell
swift build
python3 Conformance/run_corpus.py \
  ~/path/to/tla-ts/packages/conformance/test/tlc --limit 180
```

Expression tests (`Test == ...`) run in the invariant context of
tla-ts's own harness (a dummy variable whose invariant is the
test); the other four contexts are not run yet, and tests whose
metadata needs CLI `args:`, included files, or a non-invariant
context are counted as harness skips, not passes. Deadlock checking
is on, as in TLC by default. Selection is a deterministic stride
sample over the sorted paths of the chosen directories, files up to
8 KiB, so a batch is reproducible and not cherry-picked. The
regular test run keeps only the small derived cases in
`CorpusSliceTests`; corpus batches are opt-in via this script.

First batch (2026-12-20, expressions + standard + checker,
180 tests), before and after the eleventh slice's fixes:

| Directory | Before | After |
| --- | ---: | ---: |
| expressions | 29/54 (53.7%) | 35/54 (64.8%) |
| standard | 23/69 (33.3%) | 32/69 (46.4%) |
| checker | 23/57 (40.4%) | 23/57 (40.4%) |
| total | 75/180 (41.7%) | 90/180 (50.0%) |

A 900-test batch after the same fixes: 406/900 (45.1%) —
expressions 189/270 (70.0%), standard 133/346 (38.4%), checker
84/284 (29.6%), with 106 harness skips. Failure categories there:
196 unsupported feature, 105 parser/semantic gap, 87 verdict
difference. The largest known gaps then, in rough order: standard
modules beyond the five built in (TLCExt, Json, Bags,
Randomization, Toolbox, Reals), `ENABLED`, relational `Next`
shapes the successor construction rejects, several initial states
and Init shapes the solver rejects, `TLCGet`/`TLCSet` registers,
`.cfg` `POSTCONDITION`/`ALIAS`/`VIEW`/`SYMMETRY`, recursive
function definitions `F[x \in S] == ...`, TLC's laziness and
32-bit overflow/value-ordering quirks, and `RandomElement`'s
nondeterministic semantics (a decision, not just code).

The twelfth slice (2026-12-21) closed the middle three: `ENABLED`
as an expression, several initial states, and relational `Next`
successor construction, all through one predicate solver
(docs/modeling.md). Same batches, before and after:

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 35/54 (64.8%) | 38/54 (70.4%) |
| 180 (standard) | 32/69 (46.4%) | 32/69 (46.4%) |
| 180 (checker) | 23/57 (40.4%) | 30/57 (52.6%) |
| 180 total | 90/180 (50.0%) | 100/180 (55.6%) |
| 900 (expressions) | 189/270 (70.0%) | 200/270 (74.1%) |
| 900 (standard) | 133/346 (38.4%) | 133/346 (38.4%) |
| 900 (checker) | 84/284 (29.6%) | 149/284 (52.5%) |
| 900 total | 406/900 (45.1%) | 482/900 (53.6%) |

Harness skips unchanged (18 and 106). Failure categories after,
900 batch: 139 unsupported feature, 81 parser/semantic gap, 92
verdict difference (87 before). The verdict-difference count rose
while matches rose by 76: several tests TLC records as evaluation
failures purely from its left-to-right evaluation order — reading
a primed variable before the conjunct that assigns it
(`(IF x' = 1 THEN ...) /\ x' = 1`, `LET v == x' + 1 IN v = 2 /\
x' = 1`), `TRUE <=> x = 1` as `Init`, `PrintT(y)` before `y` is
assigned in `Init` — now succeed under the logical semantics, and
two of the 180-batch tests that previously "passed" only because
the relational shape was rejected outright now count as verdict
differences for the same reason. That deviation is deliberate
(docs/modeling.md): the solver implements the existential
semantics, not TLC's conjunct-order quirks. The remaining
checker verdict differences are mostly constraint/deadlock
interaction shapes; the bulk elsewhere is TLC laziness, 32-bit
overflow, and value-ordering quirks in expressions/standard.

Largest known gaps now, in rough order: standard modules beyond
the five built in (TLCExt 30 and Json 24 of the 900 batch, Bags,
Randomization, Toolbox, Reals), `.cfg` `POSTCONDITION` (18) /
`ALIAS` / `VIEW` / `SYMMETRY`, unknown-operator shapes (infix
operator definitions among them), `TLCGet`/`TLCSet` registers,
recursive function definitions, TLC laziness and 32-bit
overflow/value-ordering quirks, `RandomElement` semantics, the
other expression contexts, and harness `args:`/`includes:`
support (102 of the 106 skips).

The thirteenth slice (2026-12-21) closed the top of that list:
the TLCExt, Json, Bags, and Randomization standard modules (the
operators the corpus actually uses, plus `_Possible` and
`_JsonTrace`), `TLCGet`/`TLCSet` registers with the statistic
keys, and `.cfg` `POSTCONDITION`. Same batches, before and after:

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 38/54 (70.4%) | 39/54 (72.2%) |
| 180 (standard) | 32/69 (46.4%) | 52/69 (75.4%) |
| 180 (checker) | 30/57 (52.6%) | 33/57 (57.9%) |
| 180 total | 100/180 (55.6%) | 124/180 (68.9%) |
| 900 (expressions) | 200/270 (74.1%) | 207/270 (76.7%) |
| 900 (standard) | 133/346 (38.4%) | 234/346 (67.6%) |
| 900 (checker) | 149/284 (52.5%) | 163/284 (57.4%) |
| 900 total | 482/900 (53.6%) | 604/900 (67.1%) |

Harness skips unchanged (18 and 106); no previously matching
test regressed. Failure categories after, 900 batch: 97 verdict
difference, 57 parser/semantic gap, 35 unsupported feature, 1
timeout, plus the harness skips. Semantics decisions recorded in
docs/modeling.md: `RandomSubset` / `RandomSetOfSubsets` /
`RandomElement` choose deterministically (canonical first)
instead of TLC's seeded RNG, `TLCFP` is a value-only fingerprint
without TLC's exact polynomial or pinned values, and the
`BagOfAll` TLC bug the corpus itself flags as wrong is not
reproduced (that test counts as a verdict difference here).
Largest remaining gaps then: `Nat`/`Int`/`Seq(S)` as values,
invariant verdict differences, `ALIAS`/`VIEW`/`SYMMETRY`,
Toolbox/Reals, and harness `args:`/`includes:` support.

The sixteenth slice (2026-12-21) closed the first two as far as
they were one cause: infinite sets are symbolic values with TLC's
overridden-value equality, membership, and inclusion, and the
checker evaluates invariants, constraints, and deadlock in TLC's
order (invariant on every generated state before constraints
exclude it, excluded states not distinct, state constraint before
action constraint, excluded successors not deadlock). Same
batches, before and after:

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 39/54 (72.2%) | 41/54 (75.9%) |
| 180 (standard) | 52/69 (75.4%) | 52/69 (75.4%) |
| 180 (checker) | 33/57 (57.9%) | 35/57 (61.4%) |
| 180 total | 124/180 (68.9%) | 128/180 (71.1%) |
| 900 (expressions) | 207/270 (76.7%) | 214/270 (79.3%) |
| 900 (standard) | 234/346 (67.6%) | 245/346 (70.8%) |
| 900 (checker) | 163/284 (57.4%) | 168/284 (59.2%) |
| 900 total | 604/900 (67.1%) | 627/900 (69.7%) |

Harness skips unchanged (18 and 106); no previously matching test
regressed (23 new matches in the 900 batch). Failure categories
after, 900 batch: 74 verdict difference (97 before), 57
parser/semantic gap, 35 unsupported feature, 1 timeout, plus the
harness skips. Semantics and the one deliberate deviation (no
invariant recheck for a successor already in the graph) are
recorded in docs/modeling.md. Largest remaining gaps: the rest of
the verdict differences (evaluation-failure vs
safety-violation/success shapes), `ALIAS`/`VIEW`/`SYMMETRY`,
Toolbox/Reals, infix operator definitions, and harness
`args:`/`includes:` support.

What the eleventh slice fixed, each pinned by a derived test in
`CorpusSliceTests`: the TLC function operators `:>` and `@@` (and
`\leq`/`\geq`), `LAMBDA` and operator parameters `f(_)` with
`SelectSeq`/`SortSeq`, `ToString` and `Permutations`, tuple
binders `<<a, b>> \in S` in quantifiers, set filters, function
constructors and `CHOOSE`, SANY's no-rebinding rule, TLA+ operator
precedence (the old table misread `1..2 \X 1..2` and `-7 \div 2`),
membership and inclusion decided without enumerating infinite or
structured sets (`{-1, 1} \subseteq Int`, a function on `1..n` in
`Seq(Nat)`, `{<<a, b>> \in Nat \X Nat : a < b}`), `IsFiniteSet`
and `Cardinality` of structured sets, lazy function application
(`[x \in Nat |-> x + 1][41]`), and the sequence operators on the
function form of a sequence.

Seventeenth slice (VIEW / SYMMETRY), same batches remeasured:

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 41/54 (75.9%) | 41/54 (75.9%) |
| 180 (standard) | 52/69 (75.4%) | 52/69 (75.4%) |
| 180 (checker) | 35/57 (61.4%) | 37/57 (64.9%) |
| 180 total | 128/180 (71.1%) | 130/180 (72.2%) |
| 900 (expressions) | 214/270 (79.3%) | 214/270 (79.3%) |
| 900 (standard) | 245/346 (70.8%) | 245/346 (70.8%) |
| 900 (checker) | 168/284 (59.2%) | 177/284 (62.3%) |
| 900 total | 627/900 (69.7%) | 636/900 (70.7%) |

Harness skips unchanged (18 and 106); the gain is entirely in the
checker directory, as expected for `VIEW`/`SYMMETRY`. Failure
categories after, 900 batch: 74 verdict difference, 58
parser/semantic gap, 25 unsupported feature (35 before — the
VIEW/SYMMETRY cases), 1 timeout, plus the harness skips. Largest
remaining gaps: the verdict differences, `ALIAS`, Toolbox/Reals,
infix operator definitions, and harness `args:`/`includes:`
support. Semantics are recorded in docs/modeling.md ("VIEW and
SYMMETRY").

Eighteenth slice (verdict-difference sweep). The 74 verdict
differences in the 900 batch, classified by shape (counts
approximate; a test can sit in two shapes). By expected → actual:
success→evaluation-failure 23, evaluation-failure→safety-violation
20, evaluation-failure→success 17, assumption-violation→
assumption-violation 5, success→safety-violation 4,
parse-error→evaluation-failure 3, tlc-error→safety-violation 1,
parse-error→success 1.

| Shape | ~Count | Resolution |
| --- | ---: | --- |
| Incomparable comparison/equality/membership/normalization | 17 | TLC `compareTo` semantics, stop-at-first-difference |
| Laziness / avoiding infinite enumeration | 12 | Lazy EXCEPT/DOMAIN, per-element `\subseteq`, interval values, lazy arguments |
| 32-bit overflow and oversize literals | 11 | Signed 32-bit checker arithmetic (div-wrap bug not reproduced) |
| Misc standard-module edges | 8 | RandomSubset/Len/SubSeq/Assert/product flattening |
| Solver logical semantics vs TLC conjunct order | 6 | Deliberate deviation, kept |
| Harness classification (assumption-violation) | 5 | Harness ACCEPTED set fixed |
| TLCGet registers (spec/action/-D) | 4 | Implemented |
| Parse-error classification | 4 | SANY semantic rejections |
| EXCEPT outside domain | 3 | Warn-and-unchanged, as TLC |
| CHOOSE ordering | 2 | Size-first canonical order (runtime-string order remains) |
| Tuple-binder length | 2 | Lazy path crashes; reducible path is a flagged TLC bug, kept as deviation |
| Int/Nat vs model value | 2 | Unequal, as TLC |

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 41/54 (75.9%) | 50/54 (92.6%) |
| 180 (standard) | 52/69 (75.4%) | 55/69 (79.7%) |
| 180 (checker) | 37/57 (64.9%) | 38/57 (66.7%) |
| 180 total | 130/180 (72.2%) | 143/180 (79.4%) |
| 900 (expressions) | 214/270 (79.3%) | 249/270 (92.2%) |
| 900 (standard) | 245/346 (70.8%) | 267/346 (77.2%) |
| 900 (checker) | 177/284 (62.3%) | 182/284 (64.1%) |
| 900 total | 636/900 (70.7%) | 698/900 (77.6%) |

Per-test comparison against the pre-slice run: 62 gained, 0
regressed. Failure categories after, 900 batch: 11 verdict
difference (the deliberate deviations and flagged TLC bugs in
docs/modeling.md, "Verdict-difference sweep"), 59
parser/semantic gap, 25 unsupported feature, 1 timeout, 106
harness skips. Semantics are recorded in docs/modeling.md.


Nineteenth slice (parser/semantic gaps and unsupported shapes).
The 59 parser/semantic gaps and 25 unsupported features in the
900 batch, classified by shape:

| Shape | Count | Resolution |
| --- | ---: | --- |
| INSTANCE (standard named/local, inner module + WITH) | 7 | Expanded in place; qualified `M!Op` |
| `Any` set (unknown name) | 8 | Symbolic infinite set; comparison crashes |
| `.cfg ALIAS` | 8 | Display-only trace alias |
| Unsatisfiable Init rejected | 7 | Success with zero states, as TLC |
| UNCHANGED of a general expression / definition chain | 6 | `e' = e` relational constraint |
| Recursive function `F[x \in S] == ...` | 7 | Function constructor bound to F |
| TLCEval unknown | 5 | Materialisation (identity on values) |
| Bags `(+)`/`(-)`/`\sqsubseteq`, exponent `^` | 8 | Infix operators with TLC validation |
| Labels `lab::`, subexpressions `A!1` | 4 | Transparent label; conjunct selection |
| Operator passed by name (`\cup`, `\o`, `<`) | 3 | Desugars to LAMBDA |
| Prefix definition `-. a == ...`, LET RECURSIVE | 2 | Parser-registered operators |
| EXCEPT `![1, 2]`, unbounded quantifier/CHOOSE | 3 | Comma path; fail only when evaluated |
| Reals / RealTime / Toolbox / _TLCTESpec EXTENDS | 9 | Still unsupported (clear error) |
| Misc (TLCGet config, symmetry error class, literal too big, _JsonTraceFile constant, POSTCONDITION unknown) | 5 | Still gaps (error-class differences) |

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 50/54 (92.6%) | 52/54 (96.3%) |
| 180 (standard) | 55/69 (79.7%) | 58/69 (84.1%) |
| 180 (checker) | 38/57 (66.7%) | 43/57 (75.4%) |
| 180 total | 143/180 (79.4%) | 153/180 (85.0%) |
| 900 (expressions) | 249/270 (92.2%) | 263/270 (97.4%) |
| 900 (standard) | 267/346 (77.2%) | 293/346 (84.7%) |
| 900 (checker) | 182/284 (64.1%) | 211/284 (74.3%) |
| 900 total | 698/900 (77.6%) | 767/900 (85.2%) |

Per-test comparison against the pre-slice run: 69 gained, 0
regressed. (Twelve tests that previously "passed" only because
rejection counted as an evaluation failure briefly regressed
when they started evaluating; their semantics — Bags operand
validation, `0 ^ 0`, Any comparison — were then matched to TLC
and they pass for the right reason.) Failure categories after,
900 batch: 12 verdict difference, 9 unsupported feature
(Reals/RealTime/Toolbox/_TLCTESpec), 5 parser/semantic gap,
1 timeout, 106 harness skips. Semantics are recorded in
docs/modeling.md ("Nineteenth slice"). Largest remaining gaps:
harness `args:`/`includes:` support (102 of the 106 skips),
the Reals/Toolbox modules, and the remaining verdict
differences (mostly TLC conjunct-order evaluation failures we
deliberately do not reproduce).

Twentieth slice (harness args/includes). `args:` pass through to
the CLI, `includes:` are copied beside the module, `files:` must
be produced, and a `correct:` recording overrides the declared
outcome where TLC has a flagged bug. Skips fell 106 -> 4 (the
non-invariant expression contexts). The modes the args name are
implemented: module loading for EXTENDS/INSTANCE, the
TransitiveClosure/IOUtils/AnySet override modules,
RandomSubsetSet, `-continue`, `-dfid`, `-simulate`/`-generate`,
`-config`, `-deadlock`, `-D`, `-coverage`, display-only flags,
`.cfg _POSSIBLE`/`_RL_REWARD`.

| Batch | Before | After |
| --- | ---: | ---: |
| 180 (expressions) | 52/54 (96.3%) | 53/54 (98.1%) |
| 180 (standard) | 58/69 (84.1%) | 67/69 (97.1%) |
| 180 (checker) | 44/57 (77.2%) | 53/57 (93.0%) |
| 180 total | 154/180 (85.6%) | 173/180 (96.1%) |
| 900 (expressions) | 263/270 (97.4%) | 268/270 (99.3%) |
| 900 (standard) | 293/346 (84.7%) | 335/346 (96.8%) |
| 900 (checker) | 211/284 (74.3%) | 278/284 (97.9%) |
| 900 total | 767/900 (85.2%) | 881/900 (97.9%) |

Per-test comparison against the pre-slice run: 114 gained, 0
regressed. Remaining failures, 900 batch: 8 verdict differences
(mostly TLC evaluation-order failures deliberately not
reproduced, plus the runtime-string CHOOSE order), 6
parser/semantic gaps (Reals/RealTime/Toolbox EXTENDS), 1
bound-exceeded (`-dfid 1`, a TLC bug), 4 harness-context skips.
Semantics are recorded in docs/modeling.md ("Twentieth slice").
Largest remaining gaps: the Reals/Toolbox modules and the
non-invariant expression contexts in the harness.

Twenty-first slice (3000-test batch). The stride sample widened
to 3000 (expressions 900, standard 1156, checker 944; the batch
overlaps the 900 batch only partly, since the stride differs).
The non-invariant expression contexts (assume/init/next/property)
are implemented in the harness, so skips are 0. Reals / RealTime /
Toolbox / _TLCTrace are bundled modules, `.cfg` definition
overrides work, TLCGet("config"/"revision") records match TLC's
shape, numeral/operator spellings and user infix/postfix
definitions parse, `-inv` is honored, action extraction covers
CASE traps, state-dependent existential bounds, variable alias
chains and function-constructor bodies, ASSUME-only and no-box
specs follow TLC's ordering, decimal literals are rejected, and
lazy filter/function membership and application plus Gson-lenient
JSON match TLC.

| Batch | Before | After |
| --- | ---: | ---: |
| 3000 (expressions) | 837/900 (93.0%) | 858/900 (95.3%) |
| 3000 (standard) | 1037/1156 (89.7%) | 1085/1156 (93.9%) |
| 3000 (checker) | 871/944 (92.3%) | 898/944 (95.1%) |
| 3000 total | 2745/3000 (91.5%) | 2841/3000 (94.7%) |
| 900 total | 881/900 (97.9%) | 889/900 (98.8%) |

Per-test comparison on the 3000 batch: 96 gained, 0 regressed.
Remaining failures, 3000 batch: 150 verdict differences (largest
clusters standard/tlc_ext 18, checker/simulate 10,
expressions/sets 10, expressions/operators 9,
standard/tlc_get_set 9), 3 parser/semantic gaps, 2 timeouts,
2 bound-exceeded, 1 harness-files, 1 unsupported. Semantics are
recorded in docs/modeling.md ("Twenty-first slice").

Twenty-second slice (6000-test batch = the whole corpus). The
three directories hold only 3280 tests of at most 8 KiB
(expressions 984, standard 1264, checker 1032), so `--limit 6000`
runs all of them; the batch is a superset of the 3000 batch (280
new tests). The harness now resolves `correct:` per context and
classifies temporal violations before invariant ones. Checker
modes (`-continue`, `-dfid`, `-invlevel`, `-tool`), simulation
constraint/liveness/reward/`file=` semantics, AssertError's
literal check, Trace/TLCCache/TLCGet records, membership type
errors, SANY and config rejections, Bags/Json/CHOOSE/SubSeq
edges, and module availability (AnySet, RandomSubsetSet) match
TLC. Semantics are recorded in docs/modeling.md ("Twenty-second
slice").

| Batch | Before | After |
| --- | ---: | ---: |
| 6000 (expressions) | 937/984 (95.2%) | 971/984 (98.7%) |
| 6000 (standard) | 1182/1264 (93.5%) | 1260/1264 (99.7%) |
| 6000 (checker) | 979/1032 (94.9%) | 1013/1032 (98.2%) |
| 6000 total (3280) | 3098/3280 (94.5%) | 3244/3280 (98.9%) |
| 3000 total | 2841/3000 (94.7%) | 2968/3000 (98.9%) |
| 900 total | 889/900 (98.8%) | 893/900 (99.2%) |

Per-test comparison: 146 gained and 0 regressed on the 6000
batch, 127 gained and 0 regressed on the 3000 batch. Remaining
failures, 6000 batch: 34 verdict differences and 2
parser/semantic gaps, no skips or timeouts. Largest clusters:
checker/next 8 and checker/init 5 and checker/unchanged 3 (the
predicate solver's logical semantics where TLC fails on
left-to-right evaluation order; deliberately not reproduced),
expressions/choose 4 (string/model-value intern order),
expressions/functions 4 (lazy function edges).


Thirty-seventh slice (corpus remainder). The full batch was
remeasured at 3243/3280 before the slice (one below the recorded
3244; the per-test diff below is against that measurement) and
the remaining 37 failures reclassified: 17 are the predicate
solver's logical semantics where TLC fails on left-to-right
evaluation order (checker/init 5, checker/next 8,
checker/unchanged 3, checker/enabled 1) — re-examined and kept
as a deliberate deviation, since reproducing TLC's evaluation
order would make correct specs fail on conjunct order. The other
20 are fixed: primed expressions reached lazily (`ENABLED F[1]`
over a lambda whose body assigns primed variables, a definition
whose body is `x'`, a lazy argument read primed), CHOOSE ordering
by string/model-value intern (first-appearance) order, lazy
function edges (EXCEPT over an infinite-domain constructor,
`DOMAIN` forcing a reducible interval-domain body but not a
product/SUBSET one, record selection forcing conversion,
tuple binders accepting function values and mixing with plain
binders), and assorted semantics (incomparable `Nat`/`STRING` and
typed model values, smaller-set-first UNION membership, `Any`
duplicates, Bags difference overflow, `RandomElement` over a
function set without enumerating it, the harness passing `-tool`
like the original, and rejecting an operator parameter in a
`RECURSIVE` definition wherever it sits — SANY checks only the
last parameter, a flagged bug whose `correct:` record is a parse
error).

| Batch | Before | After |
| --- | ---: | ---: |
| 6000 (expressions) | 970/984 (98.6%) | 984/984 (100%) |
| 6000 (standard) | 1260/1264 (99.7%) | 1264/1264 (100%) |
| 6000 (checker) | 1013/1032 (98.2%) | 1015/1032 (98.4%) |
| 6000 total (3280) | 3243/3280 (98.9%) | 3263/3280 (99.5%) |
| 900 total | 893/900 (99.2%) | 895/900 (99.4%) |

Per-test comparison on the full batch: 20 gained, 0 regressed.
The 17 remaining failures are exactly the solver-order deviation
above; there are no parser/semantic gaps left in the eligible
corpus.

## Real TLC / SANY verification

`verify_with_tlc.py` checks the generated TLA+ against the official
tools. The jar is not committed; fetch it and a JRE, then run:

```shell
curl -LO https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar
# any Java 11+ runtime works, e.g. a Temurin JRE tarball from adoptium.net
swift build
JAVA=/path/to/java TLA2TOOLS_JAR=$PWD/tla2tools.jar \
    python3 Conformance/verify_with_tlc.py
```

For each Swift model in `Examples/` (the DSL/macro examples are
library code whose output is byte-identical to a source example),
the script captures the generated module, derives a `.cfg` from it
(`SPECIFICATION Spec`, invariant/property/view/symmetry/constraint
entries from the definitions and codegen's `\* KIND name` comments,
model-value constants assigned to themselves, `CHECK_DEADLOCK
FALSE` matching this checker's default), parses it with SANY, and
model-checks it with TLC. Verdicts must agree; distinct-state
counts must agree whenever both checkers exhaust the space. The
hand-written modules in `Examples/` are checked the same way under
their own `.cfg` when one exists, else a derived one, with a
`THEOREM ... == Spec => <temporal formula>` appended to the copy
as a `PROPERTY` definition so TLC checks the theorem statement
itself; `VERIFY_BENCHMARKS=1` adds the three benchmark specs above
(point `TLA_BIN` at a release build — the two large specs take
minutes in a debug build).

Result (tla2tools v1.8.0, Temurin JRE 21): 24/24 models agreed in
the twenty-seventh slice. TLC on the benchmark specs reports
44,044 / 282,251 / 128,889 distinct states, exactly this checker's
counts. The run found two defects, both fixed: `@symmetric` cases
printed as strings, which TLC rejects in a `SYMMETRY` set (they
are model-value constants now), and `Examples/TwoPhaseCommit.cfg`
missing `CHECK_DEADLOCK FALSE`.

Re-run in the sixty-second slice (2026-12-23, same tla2tools
v1.8.0 / Temurin JRE 21) over every example added since — the
temporal, variant/via, synthesized-lemma, element-sum, and
allSatisfy models included: **42/42 models agree** (35 generated
Swift models + 7 hand-written `.tla` modules), and the liveness
differential below still agrees 46/46. Three models are unbounded
(`prove-all-satisfy`, `prove-element-sum`, `prove-nonlinear`, plus
the hand-written `prove-theorem.tla`): our checker cuts off at its
state bound, so TLC cross-checks them depth-bounded (`-dfid 8`, no
violation; 26,210 / 15,777 / 8 / 8 distinct states) with no count
comparison, and the harness says so per line. Before this slice
the harness ran TLC unbounded on those models and never finished.
One documented extension surfaced: `Examples/prove-smt.tla` uses
`BY SMTT`, this tool's SMT-backend proof step, which SANY rejects
as an unknown operator; the harness accepts exactly that error
and nothing else for that module. TLC writes state files under
the system temp directory — on a VM with a small tmpfs `/tmp`,
point `TMPDIR` and `-Djava.io.tmpdir` (via `JAVA_TOOL_OPTIONS`)
at disk-backed storage first. Harness logic is pinned by
`Conformance/test_verify_with_tlc.py` (7 tests).

Re-run again in the seventy-seventh slice (2026-12-24, same
tla2tools v1.8.0 / Temurin JRE 21) over all Examples, including
every prover module added since the sixty-second slice
(`prove-by-fact`, `prove-use-hide`, `prove-nested-assume`,
`prove-step-structure`, `prove-tuple-binders`,
`prove-library-lemmas`, `prove-div-mod`, `prove-subset-product`,
`prove-seq-closure`, `prove-seq-elements`, `prove-seq-decompose`):
**57/57 models agree** (39 generated Swift models + 18 hand-written
`.tla` modules), and the liveness differential below still agrees
46/46. No generated-TLA+ defect surfaced; every finding was in
the harness, which now:

- classifies definitions after `Spec` before deriving the cfg:
  a temporal definition (`FairSpec == Spec /\ WF_vars(Finish)`)
  or a set/value definition (`Pairs == Nat \X Nat`) is not an
  INVARIANT (both checkers reject such a cfg), while a bare alias
  of a Bool predicate (`staysSmall == small`) still is — dropping
  that one left TLC exploring an unbounded counter;
- accepts the three documented proof-syntax extensions SANY
  cannot parse — `BY SMTT`, bare library-lemma citations
  (`BY AppendLen`, qualified `Sequences!LenInNat`, and the HIDE
  fact-form error hiding one draws; names are read from the
  registry in `Sources/TLASwift/LibraryLemmas.swift`, so an
  unknown operator outside the registry still fails), and an
  ASSUME/PROVE statement as a BY/USE fact (a SANY parse error,
  accepted only when the module contains such a fact and a
  proof-stripped copy parses cleanly). TLC runs extension modules
  on a copy with proof bodies replaced by `PROOF OMITTED`
  (theorem statements and the appended PROPERTY definitions
  stay; our checker always runs on the original);
- caps the hand-written examples at 2,000 states before calling
  one unbounded (the finite ones exhaust in tens; the previous
  1,000,000 cap made our checker grind through a million
  ever-longer queues on `prove-library-lemmas.tla` before
  reporting the cutoff; the opt-in benchmarks keep 1,000,000);
- reports a hung checker as that model's FAIL (timeout) instead
  of aborting the run; and
- treats a runtime evaluation crash as its own verdict category:
  `prove-seq-closure.tla` offers `Tail(queue)` at the empty
  queue, and both checkers crash on it (2 states each) — agreement,
  distinct from a parse/semantic error.

Harness logic is now pinned by `Conformance/test_verify_with_tlc.py`
(15 tests).

Re-run again in the ninety-first slice (2026-12-24, same tla2tools
v1.8.0 / Temurin JRE 21) over all Examples, including the six
generated models added since the seventy-seventh slice
(`nested-enum`, `bounded-deposit`, `multi-condition`,
`predicate-statements`, `record-view`, `nested-struct`):
**63/63 models agree** (45 generated Swift models + 18 hand-written
`.tla` modules), SANY acceptance, verdict, and distinct-state
count wherever both exhaust, and the liveness differential below
still agrees 46/46. No defect surfaced in the generated TLA+ or
the harness; no code changed in this slice.

Re-run again in the hundred-sixth slice (2026-12-25, tla2tools
v1.8.0 / Temurin JRE 21, fetched to temp) over all Examples,
including every generated model added since the ninety-first
slice (`while-loops`, `dynamic-array-iteration`, `payload-enum`,
`string-operations`, `raw-enum-tuple`, `break-continue`, and the
multi-file example, which the harness now passes to the CLI as
one model over both its files): **70/70 models agree** (52
generated Swift models + 18 hand-written `.tla` modules), SANY
acceptance, verdict, and distinct-state count wherever both
exhaust, and the liveness differential below still agrees 46/46.
The first run was 66/69 and found two generated-TLA+ defects,
both fixed test-first (Slice106Tests): a payload enum's plain
cases printed as strings beside its payload cases' records, but
TLC has no total test separating the shapes (record-set
membership errors on the string, STRING membership errors on
the record, cross-shape equality errors), so every case of a
payload enum now prints as a record (`[tag |-> "idle"]`); and
the string case-conversion helpers read with `Head`/`Tail`,
which TLC rejects on strings, so they slice with `SubSeq` as
every other string operation already did. The third failure was
the harness's heap: `break-continue`'s generated module is
4.3 MB of unrolled paths and SANY's level check (and TLC's
semantic processing) run out of the default heap on it, so the
harness now names `-Xmx4g` explicitly; with it the model agrees
at 1,301 states. Harness logic is pinned by
`Conformance/test_verify_with_tlc.py` (17 tests).

`verify_liveness_with_tlc.py` differential-tests liveness verdicts
specifically, comparing the verdict category (ok / invariant /
temporal / deadlock) rather than just ok-vs-violation: the 18
models in `Conformance/liveness/` plus the temporal Examples
(job, flap, signal and their fair variants), each in default mode
and with deadlock checking on both sides — 23 models x 2 modes.
The models cover `@eventually`, `@alwaysEventually`,
`@eventuallyAlways`, `@leadsTo` (including a vacuous antecedent),
weak vs strong fairness, fairness that becomes vacuous,
per-argument-instance fairness (enum and Int parameters),
stuttering in terminal states, and safety+liveness violated
together. Result: 46/46 comparisons agree, including which
violation is reported when deadlock and a temporal property (or
an invariant) are both broken. The run found one defect, in the
harness itself: `derive_cfg`'s property-base regex dropped the
predicate of `<>[]P`, so P landed in the cfg as an INVARIANT and
TLC reported an invariant violation for `signal.swift` and the
eventually-always models — masked in the coarse comparison above,
where any violation agreed with any violation. Fixed (longest
operator first, `<>[]` spelled `<>\[\]`); our side of the
comparison is pinned by Slice38Tests.

## tlaplus/Examples models

`run_examples.py` checks this checker against the public
[tlaplus/Examples](https://github.com/tlaplus/Examples) models
(MIT-licensed; not vendored — point the script at a checkout).
Each specification's `manifest.json` records, per model, the
mode, TLC's result, its runtime, and often the distinct-state
count. The harness runs the exhaustive-search models whose
recorded runtime is at most 1 second and whose recorded
distinct states are at most 200,000 (90 models), compares the
verdict, and compares distinct-state counts whenever both
sides exhaust the space. Deadlock checking is on, as in TLC
by default, unless the `.cfg` says `CHECK_DEADLOCK`.

First run (slice 101, 2026-12-25): 25/90 matched. The
mismatches were triaged into defects, each fixed test-first
(Slice101Tests): prose before/after the module (TLA+ treats
it as a comment; digit-leading module names too), the
`\union` / `\intersect` / `\times` operator spellings,
proof-only EXTENDS modules (TLAPS, FiniteSetTheorems,
NaturalsInduction, FunctionTheorems), a `.cfg` constant
assignment overriding a definition (`Sentinel = Sentinel`),
quantified temporal properties (`\A n \in 1..12: []<>(hr =
n)`), fairness over a disjunction of actions
(`SF_vars(Take(p) \/ Release(p))`), INSTANCE refinement with
a primed substituted expression in a PROPERTY (in Next the
same form still fails evaluation, as in TLC), subscript
substitution (`Mapping!avars`), parameterized action
definitions inside a step predicate, `UNCHANGED` in a step
predicate, TLAPS proofs without the `PROOF` keyword, named
`ASSUME` facts, named QED steps, `LET x == CHOOSE x ...`
rebinding, and action names kept through a disjunction under
a quantifier so fairness can name them.

After the fixes: **45/90 match** (verdict and, where both
exhaust, distinct-state count). The remaining 45 are known
gaps, not verdict disagreements on models that run to
completion — with one exception: FlashProtocol's
MCFlashWithMutex succeeds on both sides but explores 2,786
states against the manifest's 2,024, so its `SYMMETRY`
reduction is weaker here than TLC's (open). The rest fail
before or during evaluation: CommunityModules not bundled
(Functions, SVG, UndirectedGraphs, VectorClocks,
SequencesExt; 7 models), fairness over a variable-subset
subscript or other unsupported fairness shapes (8), parser
gaps (recursive operators without `RECURSIVE`, PlusCal and
toolbox shapes, infix-operator definitions; 16), unknown
names from unexpanded INSTANCE/definition shapes (10),
temporal-property classification (2), and a binder
rebinding TLC accepts (1). No intentional deviation was
added in this slice; the corpus deviation above is
unchanged (900 batch still 895/900).

Slice 102 (2026-12-25) bundled the CommunityModules the
models use — Folds, Functions, FiniteSetsExt, SequencesExt,
UndirectedGraphs, VectorClocks, SVG (equivalent formulations;
three operators rewritten to evaluable forms with the same
value on finite inputs: `AllSubSeqs` in index order,
`ReplaceAllSubSeqs` as a left-to-right scan instead of a
bounded-sequence search, `AreConnectedIn` /
`ConnectedComponents` with path length bounded by the node
count; `SVGSerialize` returns TRUE and writes nothing, where
TLC's override also writes the animation frame — verdict and
state count are the same). The same models surfaced four
older defects, fixed with regression tests: a LET binding did
not shadow a state variable of the same name; PreparedModel
inlining could capture a LET-bound or definition-name
argument under the callee's binders; an operator argument
(`FoldLeft(op(_,_), ...)` passed on through a LAMBDA) was
dynamically scoped and could rebind to itself; and membership
expansion could capture an argument's free names under the
definition's binders. Fairness targets are now expanded as
expressions — a definition naming a disjunction
(`WF_vars(System)`), an existential over instances
(`WF_vars(\E p \in Peers : Close(p))`), and Next itself
(`WF_vars(Next)`) all become fairness on the combined
parameterless action rather than per-instance fairness;
`.cfg` constant assignments and substitutions may now depend
on each other in any order; `IOEnv` is the process
environment record; and membership in a function/record set
whose codomain contains `SUBSET` is checked symbolically
instead of enumerating the powerset.

After slice 102: **49/90 match**. Of the seven
CommunityModules models, MCDieHardest, DiningPhilosophers_anim
(58 states, as recorded), and MCtcp (1,182 states) now match.
The other four fail for reasons outside CommunityModules:
the YoYo models on action extraction with LET bindings
inside an IF branch (`unknown name 'upMsgs'`) and on
`ENABLED Next` inside an invariant (the predicate solver
cannot bound a primed variable there), EWD998ChanTrace on a
trace-file path relative to the Examples root rather than the
module directory, and Hanoi_anim on the `Bits` module's
infix `&` operator definition (parser gap cluster).

Slice 103 (2026-12-25) worked the remaining clusters. The
YoYo pair fell to three defects: LET bindings were
substituted in declaration order, so a later binding's
value kept an earlier binding's name (`noSndrs` defined
from `upMsgs`); the predicate solver expanded a definition
reference only one layer, so `ENABLED Next` with
`Next == Up` stopped at the identifier and tried to
enumerate primed variables from domains that do not exist;
and parameterized LET operators (`senders(v)`, read inside
an existential's domain) were inlined only in binary /
unary / conditional shapes and never registered with the
solver, while the combined fairness action's paths did not
substitute the action parameter into their prime
constraints. Fairness is now general: `WF_e(A)` with e a
subset of the variables (the cat's `WF_cat_box(Move_Cat)`,
kvstore's `WF_op(...)`, AlternatingBit's `WF_cvars(...)`)
or A a general action formula (nbacc's existential over a
conjunction, spanning's IF) is formula fairness — enabled
is `A /\ e' /= e` decided by the predicate solver, taken
is a step satisfying A that changes e — while fairness
naming Next disjuncts over every variable still attaches
to actions. Infix operator definitions read `&`, `&&`,
`**`, `++`, `||`, `$$`, `??`, `$`, `?` (Hanoi's Bits
module), with one precedence-climbing loop for user and
builtin operators so mixed forms group by precedence.
`RECURSIVE` declarations travel through EXTENDS and
INSTANCE (CarTalk), a LET binding shadowing its own
definition's name is not recursion (QueensPluscal), and
INSTANCE substitution alpha-renames inner binders and
parameters that a substitution value would capture or
rebind (the German protocol). Temporal properties also
read `P => <>Q` with P at the initial state only
(Chang-Roberts) and `[]<><<A>>_e` / `<><<A>>_e` as
recurring / occurring A-steps (LiveHourClock). Two state
identity defects surfaced along the way: a sequence
rebuilt as a function (`[j \in 1..Len(q)-1 |-> ...]`,
AlternatingBit's Lose) hashed apart from the Append-built
array, and dictionary entry order leaked into the
fingerprint; and the SYMMETRY permutation set is closed
under composition, so `Permutations(NODE) \union
Permutations(DATA)` identifies up to both together.

After slice 103: **67/90 match** (49 -> 67; verdict and,
where both exhaust, distinct-state count). Newly matching
include YoYo x2, Moving Cat x2, kvstore, AlternatingBit
(240 states), Hanoi x2, CarTalk, N-Queens x2, GermanData
(852), FlashProtocol (2,024, closing the slice-101 count
discrepancy), Chang-Roberts, LiveHourClock, nbacc,
spanning, and SpanTree. The remaining 23 fail before or
during evaluation: parser gaps (Paxos `[expr]` and `!`
shapes, acp / byzpaxos / locks `<<` / `<` definition
shapes, bcastByz binder form, LearnProofs / SDP definition
shapes, sums_even TAKE; 13), unknown names from
unexpanded INSTANCE shapes (CachingMemory x3, ewd840 /
ewd998 x3, SpanTreeTest4Nodes, glowingRaccoon; 8), the
PaxosHowToWinATuringAward pair (one of each), and
EWD998ChanTrace's trace path relative to the Examples
root. No intentional deviation was added; the corpus
deviation above is unchanged (900 batch still 895/900).

Slice 104 (2026-12-25) worked the INSTANCE and Paxos-family
clusters. INSTANCE expansion is now recursive: a module that
instantiates another (glowingRaccoon's stages/clean,
Voting's Consensus under Paxos's V) expands with WITH values
composed through the outer substitution, unsubstituted
parameters defaulting to the inner module's same-named
symbol under that substitution, and substitution values
read in the outer scope (LockHS's 3-argument pc_translation
beside Peterson's 1-argument one; nested WITH values
alpha-renamed against capture). The .cfg forms the cluster
needed all read now: scoped definition overrides
(`Ballot <-[Voting] MCBallot`), parameterized operator
substitution (`Reply <- MCReply`), standard-operator
overrides (`Nat <- MCNat`, `Seq <- MCSeq`), empty sections,
and assignments to undeclared constants, which TLC ignores
(acp's `timeout = timeout`). Parser gaps closed: tuple
fairness/step subscripts (`WF_<<x, y>>(A)`), unbounded
multi-binders (`\A X, Y, Z :`), `ENABLED <<Next>>_vars`,
lettered and anonymous proof steps (`<1>a TAKE`,
`<2> A = 0 => ...`, `<3>1 (sent ...) \subseteq ...`),
`BY DEFS`, DEFINE with function definitions and no commas,
theorem-statement references (`QuorumNonEmpty!:`), qualified
calls through an EXTENDed instance (`V!ShowsSafeAt(...)`),
a bullet list as an implication antecedent when the `=>`
aligns with the bullets (Paxos's Inv), and the
CommunityModules Bitwise module (`d ^^ k`, with a documented
negative-input deviation from TLC's two's-complement
override). Semantics gaps closed along the way: a universal
guard whose domain reads state or an action parameter
(VoteFor's `\A vt \in votes[a]`) is a guard, not a path
expansion; Init domains that read another variable through
a definition (`detected \in {FALSE, terminated}`) are not
collected before that variable is assigned; quantified
fairness whose formula binds the remaining argument
(`\A i : WF_vars(\E j : parProgNB(i, j))`) is formula
fairness; `[](P => []Q)` is a finite-prefix safety
property; a mapped-definition fairness action
(`terminationDetected' = TRUE`) is decided structurally;
UNION-of-builder and SUBSET-builder membership/domains
decide without enumerating the member sets; and a CASE
step's own reference inside its proof names the case
assumption (`USE <1>2`), with `BY <steps>, PTL` discharged
by the built-in prover from the cited steps (a bare
`BY Zenon` still stays unproven). The Examples harness now
runs from the checkout root, as the manifest's TLC runs did
(EWD998ChanTrace's root-relative trace path), and records a
`[]P` safety violation (acp's AC1, finite trace, no loop)
as the manifest's safety failure.

After slice 104: **88/90 match** (67 -> 88; verdict and,
where both exhaust, distinct-state count). The remaining
two: PaxosHowToWinATuringAward/MCPaxosTiny, which now
parses and checks but exceeds the harness's 25-second
per-model timeout at 3,921 manifest states (a performance
gap, not a verdict gap), and EWD998ChanTrace, whose
postcondition evaluation enumerates a function set in
CausalOrder past the enumeration cap. No intentional
deviation was added beyond the Bitwise negative-input one
above; the corpus deviation is unchanged (900 batch still
895/900).

## Examples batch widened (slice 113)

With the user's approval (2026-12-25) to process the
tlaplus/Examples model files as checker input, the batch
was widened to a recorded TLC runtime of at most 5
seconds (same distinct-state cap, 60-second per-model
timeout): 120 models selected, **99/120 match** before
this slice's fixes, **100/120** after. The 1-second batch's
two leftovers moved as follows.
PaxosHowToWinATuringAward/MCPaxosTiny (3,921 states)
timed out at 60 s; profiling showed set canonicalisation
building sort-key strings by repeated `String` appends
(62% inclusive). Sort keys now build into a reserved
UTF-8 byte buffer decoded once, and dictionary/array
keys are memoised in a bounded cache (the same message
records recur across states): 46.3 s after the buffer,
38.4 s after the cache, verdict and state count
unchanged, so the model now matches within the timeout.
EWD998ChanTrace no longer crashes enumerating
CausalOrder's function set: `CausalOrder` is a native
builtin building a topological order of the
happened-before relation (smallest ready entry in TLC's
value order; a permutation satisfying IsCausalOrder
whenever one exists, not necessarily CHOOSE's pick --
documented in Semantics.swift), with a one-entry memo
keyed by log and clock. The model now runs to a
postcondition verdict in about 31 s but still does not
match: the trace search stops after 5 explored states
and TraceAccepted is violated, where the manifest
records success. That remaining gap is recorded, not
papered over.

The other 19 mismatches in the widened batch, by cluster:
parse gaps (FiniteMonotonic `\cdot` identifier,
MCQuicksort, NanoBlockchain `[expr]`, byzpaxos `!`,
LeastCircularSubstring), unknown names (SimplifiedFastPaxos
`messages`, allocator `unsat`, EWD998ChanID
`EWD998Chan!EWD998`, TestGraphs `atoi`), temporal
PROPERTY shapes (CoffeeCan IF-then-eventually,
MCLiveWriteThroughCache, nbacg `P => []Q`), function-set
enumeration (MCBinarySearch), an action-extraction shape
(SDP_Attack_Spec), and timeouts at 60 s (GameOfLife
65,536 states, SlidingPuzzles, TransitiveClosure,
YoYoAllGraphs 26,731 states). No new intentional
deviation beyond the CausalOrder pick above; the corpus
900 batch stays 895/900.


## Examples residual clusters (slice 114)

The widened batch (recorded runtime at most 5 seconds,
120 models, 60-second per-model timeout) went from
**100/120 match** to **107/120**. The seven models that
moved, and the gaps behind them:

- EWD998ChanTrace now matches (661 explored states,
  55.0 s in the batch, inside the timeout but not by
  much). Three stacked causes: the VIEW
  `<<vars, TLCGet("level")>>` was evaluated at the wrong
  runtime level (the first initial state saw level 0,
  later initials level 1, a successor its source state's
  level), so the matching initial's stuttering successor
  merged with that initial and the trace search stopped
  after 5 states; the VIEW is now evaluated at the
  state's own level and the caller's level restored, so
  an action constraint still reads the source level.
  Then `TraceNextConstraint` crashed: its
  `IsInitiateToken`-style disjuncts contain
  `<<InitiateProbe>>_vars`, and a step predicate now
  converts `<<A>>_e` to A with e changed (and `[A]_e`
  to A or e unchanged) instead of leaving a temporal
  formula to crash evaluation. Finally,
  `ndJsonDeserialize` is memoised by path and exact file
  text (as is `JsonDeserialize`): the trace definition
  re-read and re-parsed all 654 lines on every
  action-constraint evaluation.
- MCLiveWriteThroughCache now matches (5,196 states).
  Its liveness shape is the expansion of weak fairness,
  `[]<>~Enabled \/ []<><<Do>>_vars`: the disjunction
  now classifies, with the predicate restricting the
  allowed states of the violating cycle. Behind it, a
  quantified conjunction of fairness
  (`\A p : /\ WF_vars(Rsp(p) \/ DoRd(p)) /\ SF_vars(...)`)
  expands to one entry per processor, and each entry's
  synthetic combined action was named after the same
  disjuncts, so the second entry reused the first
  entry's action and dropped its own instance's
  fairness entirely. Only an identical combined action
  (same parameters and paths) is reused now.
- Temporal PROPERTY shapes: CoffeeCan's
  `IF c THEN <>P ELSE <>Q` splits on the condition read
  in the initial state (CoffeeCan100Beans, 5,150
  states); nbacg's `P => []Q` (P initial only, not
  `[](P => []Q)`) and `([]P) => <>Q` (rewritten
  `<>(~P \/ Q)`) classify (nbacg_guer01, 24,922
  states). `[]<>P \/ []<>Q` and `<>P \/ <>Q` classify
  as the merged eventually forms along the way.
- Action extraction: SDP_Attack_Spec's
  `UNCHANGED user_vars` (a definition naming a tuple)
  now expands in the relational-action extraction, as
  it already did in `determinedVariables` (both SDP
  models match). A binder domain that reads state
  through a definition (`\E m \in p1aMessages`,
  SimplifiedFastPaxos; `\E sq \in PermSeqs(...)`,
  allocator) is collected transitively, so it is a
  relational constraint instead of an unknown name
  (AllocatorRefinement, 1,690 states; SimplifiedFastPaxos
  now parses and checks but times out at 60 s).
- LeastCircularSubstring matches (8,554 states):
  definable backslash infix operators (`\preceq` and
  kin) read as user operators even when the definition
  lives in an EXTENDed module the parser has not seen
  (lowering still rejects a use nothing defines), and
  the cfg's scoped standard-operator override
  `Nat <- [ZSequences]ZSeqNat` falls back to the
  unscoped override when the scoped module was merged
  by EXTENDS and no `!Nat` instantiation exists to
  replace. That fallback is broader than TLC's
  scoping; it is recorded here and in TLALowering.swift.
- Smaller unblockings that moved the failure point
  without yet matching: IOUtils' `atoi` is a builtin
  (TestGraphs now stops at an operator constant
  substituted through INSTANCE, `unknown operator
  'Constraint'`); `BY DEF **` cites an infix definition
  by symbol (MCQuicksort now stops at the subexpression
  instantiation `a!2!2!1!(I)`); WellFoundedInduction is
  bundled as a proof-only module (byzpaxos still stops
  at a `!` parse gap). The conjunction solver charges
  only the solutions each assignment added, not the
  cumulative count, so MCBinarySearch's Init (2,500
  initial states) no longer trips the candidate budget;
  it still stops at the function-set enumeration cap.

The remaining 13 mismatches: parse gaps (FiniteMonotonic
`\cdot` action composition, two models; MCQuicksort and
byzpaxos subexpression `!(args)`; NanoBlockchain's cfg
`= [Module]` scoped override form), unknown names
(EWD998ChanID's nested INSTANCE chain
`EWD998Chan!EWD998!TD!Safe`; TestGraphs' operator-constant
INSTANCE substitution), one function-set enumeration
(MCBinarySearch), and five 60 s timeouts (GameOfLife
65,536 states, SimplifiedFastPaxos, SlidingPuzzles,
TransitiveClosure, YoYoAllGraphs 26,731 states). No new
intentional deviation beyond the scoped-override
fallback above and the earlier CausalOrder pick; the
corpus 900 batch stays 895/900 (99.4%), failures still
the 5 verdict-differences.

Slice 115 (2026-12-25) took the batch from **107/120 to
112/120**. The parse and unknown-name clusters closed:
`\cdot` action composition (FiniteMonotonic parses and
checks; MCCRDT now times out at 60 s instead),
subexpression instantiation `!(args)` (MCQuicksort and
byzpaxos match), the cfg `= [Module]` scoped-override
form (NanoBlockchain matches), nested INSTANCE chains
`EWD998Chan!EWD998!TD!Safe` (EWD998ChanID matches,
14 states), operator-constant INSTANCE substitution
(TestGraphs now runs but times out in fairness-enabled
exploration), and lazy function-set enumeration
(MCBinarySearch matches). Along the way, constant
folding learned not to fold expressions that read a
binder-bound name free (a binder shadowing a model
value had folded Paxos invariants to FALSE and crashed
four models), and the predicate solver stopped
truncating partial assignments mid-search (it had
misjudged ACP's fairness-enabled predicate). The
remaining 8 mismatches are all 60 s timeouts:
FiniteMonotonic MCCRDT (25,000 states), GameOfLife
(65,536), SimplifiedFastPaxos (1,207), SlidingPuzzles,
TestGraphs (2,590), TransitiveClosure, YoYoAllGraphs
(26,731), and EWD998ChanTrace (661 states; it matched
in 55.0 s in slice 114 and now sits just over the
timeout — performance, not verdict). No new intentional
deviation; the corpus 900 batch stays 895/900 (99.4%),
failures still the 5 verdict-differences.

Slice 116 (2026-12-25) attacked the timeout cluster and
took the batch from **112/120 to 115/120**. Three small
models were slow for three different reasons, each
profiled with gprofng and fixed without changing verdicts
or state counts (same-session A/B against the previous
binary, release, 65 s cap): SimplifiedFastPaxos (1,207
states) canonicalised every successor over its
144-permutation symmetry group by building each permuted
candidate and sorting dictionary entries by valueOrderKey
strings per comparison — now candidate sort keys are
computed by a fused walk that never builds the candidate,
abandons a candidate once its key prefix is already
greater, probes a prepared lookup table only for node
kinds a permutation key can have, and sorts entries by
the scalar fast path (>65 s timeout to 46.4 s, 1,207
states). TestGraphs (2,590 states) re-evaluated its
IOEnv-derived Workers definition, rebuilding the whole
environment record per read — IOEnv is now a closed
constant for folding/memoisation and its record is built
once per process (>65 s to 16.8 s). EWD998ChanTrace (661
states) re-read its 654-line trace file per successor to
validate the deserialize cache by exact text — the cache
now validates by size+mtime stamp and only re-reads an
edited file (60.7 s to 16.8 s). The predicate solver's
enumeration also sorts by a precomputed variable index
map instead of firstIndex scans. The remaining 5
mismatches are all 60 s timeouts: FiniteMonotonic MCCRDT
(25,000 states), GameOfLife (65,536), SlidingPuzzles,
TransitiveClosure, and YoYoAllGraphs (26,731). No new
intentional deviation; the corpus 900 batch stays 895/900
(99.4%), failures still the 5 verdict-differences.
Slice 117 (2026-12-25/26) profiled the remaining five
timeouts and fixed their common bottlenecks without
changing any verdict or state count: the bundled
UndirectedGraphs `AreConnectedIn` / `ConnectedComponents`
are reachability closures (equivalent on finite graphs)
instead of path enumeration over `Seq(node)`-bounded
function sets and maximal-connected-subset search —
YoYoAllGraphs spent 98.7% of its profile in Init
(`IsStronglyConnected` over all 1,024 edge subsets) and
went from >45 s at a 100-state bound to 2.3 s (1,000
states in 9.4 s); set canonicalisation and comparability
validation memoise their results and take
already-canonical fast paths; structural value pairs
(edge sets, message records) skip the full comparability
walk when sound; name collection accumulates into one
set; and substitution scans names once, returning the
expression untouched when no assignment name appears,
instead of rebuilding the tree and re-scanning assignment
values at every binder. Same-session interleaved A/B
(release, bounded runs): SlidingPuzzles 1,000 states
7.3 s to 4.4 s, MCCRDT 1,000 states 2.07 s to 1.92 s,
GameOfLife 2,000 states 1.79 s to 1.95 s (no improvement
— evaluator retain/release and name interning dominate
there). The batch stays **115/120**: MCCRDT (25,000
states), GameOfLife (65,536), SlidingPuzzles,
TransitiveClosure, and YoYoAllGraphs (26,731, now
exploration-bound at ~9 ms/state) still exceed the 60 s
per-model cap. No new intentional deviation; the corpus
900 batch stays 895/900 (99.4%).
Slice 118 (2026-12-26) profiled the evaluator level
slice 117 named — retain/release, `Hasher` traffic in
`Value`'s synthesised `Hashable`, name interning on
captured binding installation, string-set name
collection per LET/operator argument, and sort-key
building for tuple sets and tuple-keyed dictionaries
— and removed the repeated work without changing any
verdict or state count: `Value.hash(into:)` is the
fast structural mix (one combine; set/dictionary
semantics pinned, including cross-representation
spellings staying distinct entries), captured
bindings are collected (`collectNameIDs`, mirroring
`collectNames`) and installed by interned id with no
string hashing or interner lock per invocation, and
scalar tuples order structurally, which is exactly
the sort-key order (pinned against built keys), so
tuple sets canonicalise and tuple-keyed dictionary
entries sort without sort keys. Same-session
interleaved A/B (release, bounded runs): GameOfLife
4,000 states 1.91 s to 1.34 s, SlidingPuzzles 1,000
states 4.56 s to 4.28 s, MCCRDT 1,000 states and
YoYoAllGraphs 1,000 states unchanged within noise.
Benchmarks: commit 282,251 states 33.9/31.6 s to
29.7/29.9 s (two pairs), philosophers 128,889 states
and queue 44,044 states unchanged within noise. The
batch stays **115/120**: the same five 60 s timeouts
(MCCRDT, GameOfLife, SlidingPuzzles,
TransitiveClosure, YoYoAllGraphs) still exceed the
per-model cap. No new intentional deviation; the
corpus 900 batch stays 895/900 (99.4%).
Slice 120 (2026-12-26) profiled TransitiveClosure's
ASSUME enumeration and found the cost was not the
relation enumeration but two memoisation refusals:
TC3 = TC4 alone was 74.5 s of the 76.5 s first ASSUME.
A call to a LET operator read as a caller-supplied
operator parameter, so TC1/TC4 could not memoise by
argument; and a parameterless LET value referencing a
sibling binding (TC4's `RR == TCR(T \ {r})` reads `r`)
counted as recursive, so RR re-evaluated TCR at every
read in the comprehension predicate, branching
exponentially down the recursion. LET operator calls
are now pure exactly when the binding body, checked in
definition scope, is (binder and parameter shadowing
still refuse), and a LET value referencing a sibling
may cache its first evaluation — only a self-read
stays uncached, and the cache is stored after success,
so a mutually recursive pair that never produces a
value caches nothing. Same-session interleaved A/B
(release): TransitiveClosure >70 s (timeout; 96.1 s
with the LET-operator fix alone) to 9.5/9.4 s, verdict
and 0 explored states unchanged; bounded 1,000-state
runs of the other four timeouts unchanged within
noise. The batch is now **116/120**: MCCRDT (25,000
states), GameOfLife (65,536), SlidingPuzzles, and
YoYoAllGraphs (26,731) still exceed the 60 s
per-model cap. No new intentional deviation; the
corpus 900 batch stays 895/900 (99.4%).
Slice 121 (2026-12-26) profiled the remaining four
timeouts and found substitution's entry scan dominating
YoYoAllGraphs (`substituting` 52% inclusive,
`collectAppearingNames` 35%, `Set<String>` insertion
19%) and SlidingPuzzles: every call built the full
appearing-name set plus a name set per assignment
value, and shadow-narrowed recursive calls omitted
`valueNames`, re-entering the scan over the whole
subtree at every binder body. The entry scan now
decides relevance, renaming, and binder presence in
one walk with no name set built, value name sets are
collected only when a binder could capture, narrowed
calls keep assignments and value names paired, and
name scans walk children through a visitor instead of
allocating a child array per node. Same-session
interleaved A/B (release, bounded runs, two pairs):
YoYoAllGraphs 1,000 states 9.89/9.73 s to 6.54/6.48 s,
SlidingPuzzles 1,000 states 4.14/4.20 s to 3.76/3.69 s,
MCCRDT 2,000 states and GameOfLife 8,000 states
unchanged within noise; philosophers and queue
benchmarks unchanged. The batch stays **116/120**:
MCCRDT (25,000 states), GameOfLife (65,536),
SlidingPuzzles, and YoYoAllGraphs (26,731) still
exceed the 60 s per-model cap. No new intentional
deviation; the corpus 900 batch stays 895/900 (99.4%).
Slice 122 (2026-12-26) profiled YoYoAllGraphs again:
`substituting` 34% inclusive, retain/release dominating,
because every relevant substitution rebuilt the whole
tree and target rewriting rebuilt definition bodies
whole per expansion. Expressions now carry a summary
computed at construction (a 56-bit bloom of names read
as identifier, operator call, or member-access base,
plus prime/binder/ENABLED flags); substitution, its
entry scan, and target rewriting prune subtrees the
summary proves unchanged, and `containsEnabled` is a
flag read. Same-session interleaved A/B (release,
bounded runs, two pairs): YoYoAllGraphs 1,000 states
6.67/6.63 s to 6.25/5.78 s, SlidingPuzzles 1,000 states
3.68/3.82 s to 3.33/3.49 s, MCCRDT 2,000 states and
GameOfLife 8,000 states unchanged within noise,
philosophers and queue benchmarks unchanged. The batch
stays **116/120**: MCCRDT (25,000 states), GameOfLife
(65,536), SlidingPuzzles, and YoYoAllGraphs (26,731)
still exceed the 60 s per-model cap. No new intentional
deviation; the corpus 900 batch stays 895/900 (99.4%).

Slice 123 (2026-12-26) profiled all four remaining
timeouts: retain/release everywhere, `substituting`
about a third of YoYoAllGraphs inclusive,
`mentionsTargets` re-expanding definitions (asked up
to four times per layer by
`expandCallsMentioningTargets`), identifier/call
construction hashing its name again for the bloom
summary, solver `operators[name]` interning per node,
and `internAwareSortKey` rebuilding dictionary key
sort keys per comparison. The bloom bit now derives
from the interned name id, solver lookups go by name
id, mentions are computed once per side, the mentions
walk is allocation-light, the substitution scan
tracks a remaining count, and the dictionary sort
key decorates once. Same-session interleaved A/B
(release, bounded runs, two pairs): YoYoAllGraphs
1,000 states 5.58/5.82 s to 5.14/5.21 s, MCCRDT 2,000
states 4.20/4.52 s to 4.09/3.91 s, SlidingPuzzles
1,000 states 3.63/3.52 s to 3.35/3.46 s, GameOfLife
8,000 states unchanged within noise. The batch stays
**116/120**: MCCRDT (25,000 states), GameOfLife
(65,536), SlidingPuzzles, and YoYoAllGraphs (26,731)
still exceed the 60 s per-model cap. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%).

Slice 126 (2026-12-26) profiled the four remaining
timeouts again: `substituting` about a third of
YoYoAllGraphs inclusive, `mentionsTargets` expanding
and substituting every definition call per ask,
`evaluateLeaf` re-expanding its expression per
candidate assignment, sort-key construction
allocating a digits array per integer, and the
canonical-set caches hashing every element of a
domain-sized set (GameOfLife's 65,536 functions from
`[Pos -> BOOLEAN]`) only to miss. Definition mentions
are now computed once per solver from the
target-rewritten body -- mentions plus the parameters
the body actually reads, so an unread parameter's
argument is not mentioned, exactly as substitution
dropping it decided -- and cached, with recursion
cycles, a parameter called as an operator, a nested
fallback, a binder shadowing a variable or a
referenced definition, and the depth guard all
keeping the expanding walk; the cache clears when
LET operators register or restore. Candidate loops
hoist the leaf expansion, sort-key digits are written
in place (key bytes unchanged), large-set
canonicalisation bypasses the caches whose lookups
hash every record only to miss, and binder copies
keep their interned id. Same-session interleaved A/B
(release, bounded runs, two pairs): SlidingPuzzles
1,000 states 3.53/3.38 s to 3.01/2.56 s, GameOfLife
8,000 states 1.65/1.56 s to 1.00/1.21 s,
YoYoAllGraphs 1,000 states and MCCRDT 2,000 states
unchanged within noise. The batch stays **116/120**:
MCCRDT (25,000 states), GameOfLife (65,536),
SlidingPuzzles, and YoYoAllGraphs (26,731) still
exceed the 60 s per-model cap. No new intentional
deviation; the corpus 900 batch stays 895/900
(99.4%).

Slice 127 (2026-12-26) profiled the four remaining
timeouts again (gprofng, bounded runs):
`substituting` 30% of YoYoAllGraphs inclusive with
alpha-renaming and captured-name unions prominent,
GameOfLife canonicalisation 47% building a sort key
per `[Pos -> BOOLEAN]` function, MCCRDT function
application/EXCEPT paying the generic
comparability/equality walk per entry, and
retain/release prominent throughout. Capture
avoidance now uses the substituted value's free
names: a name bound inside the value (YoYo's LET
`downMsgs == {msg \in mailbox[n] : ...}`) no longer
renames same-named binders in the target, and alpha
renaming prunes binder-free subtrees. Fixed-shape
dictionaries/arrays canonicalise by a structural
order mirroring the sort key exactly, without a key
per function. Scalar dictionary keys search by
direct comparison, preserving TLC's linear-search
failure order. Same-session interleaved A/B
(release, bounded runs, two pairs): YoYoAllGraphs
1,000 states 13.10/12.85 s to 11.86/11.62 s,
SlidingPuzzles 1,000 states 6.67/6.62 s to
6.44/6.41 s, GameOfLife 8,000 states 2.23/2.07 s
to 1.52/1.78 s, MCCRDT 2,000 states 9.39/9.40 s to
8.82/8.66 s. The batch this session measured
**115/120**: MCCRDT (25,000 states), GameOfLife
(65,536), SlidingPuzzles, and YoYoAllGraphs
(26,731) still exceed the 60 s per-model cap, plus
SimplifiedFastPaxos/Paxos, which also exceeds the
cap with the pre-slice binary this session
(88.14/87.64 s before, 89.04/89.94 s after, 1,207
states both) -- session load, not a slice
regression; the recorded 116/120 stands on the
earlier session. No new intentional deviation; the
corpus 900 batch stays 895/900 (99.4%).

Slice 128 (2026-12-26) profiled the four remaining
timeouts again (gprofng, bounded runs): fixed-shape
canonicalisation comparing GameOfLife's shared
domain keys entry by entry per function pair, tuple
binder component ids re-interned per binder
evaluation, EXCEPT repeating its linear key search
after a direct-index hit, and operator calls
collecting a memoisation argument array even when
already known ineligible. Identical value buffers
now decide equality, dictionary-key trivial
comparability, and fixed-shape sort order without a
structural walk; tuple binder ids are interned once;
EXCEPT trusts its direct-index hit; ineligible
operator calls collect no argument array, the
memoisation node cap stops at the cap, saved-binding
lookups build no id array per call, and environment
reads scan from the most recent binding.
Same-session interleaved A/B (release, bounded runs,
two pairs): GameOfLife 20,000 states 2.09/2.14 s to
1.98/1.92 s; YoYoAllGraphs 1,000 states,
SlidingPuzzles 1,000 states, and MCCRDT 2,000 states
unchanged within session noise. The batch this
session measured **115/120**, as in the previous
session under load; the recorded 116/120 stands on
the earlier session, and none of the four remaining
timeouts reaches the 60 s cap yet. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%).

Slice 129 (2026-12-26) profiled YoYoAllGraphs
(gprofng, bounded run): retain/release throughout,
`substituting` about 25% inclusive and
`forEachExpressionChild` about 14% inclusive, every
walk copying the `Expr` it visits, plus
`rewriteTargets` rebuilding the variable-name bloom
per call and definition expansion rebuilding the
target-rewritten body per successor. The
substitution, name-scan, alpha-renaming, rebuilding,
and child walks now take the expression `borrowing`,
as do the solver's mention walks;
`rebuildingExpression` preserves source columns it
used to drop; rewritten definition bodies and the
variable bloom are cached per solver; LET-binding
substitution and call expansion no longer pay
structural equality walks to learn nothing changed.
Same-session interleaved A/B (release, bounded runs,
two pairs): GameOfLife 8,000 states 1.73/1.77 s to
1.55/1.46 s; YoYoAllGraphs, SlidingPuzzles, and
MCCRDT unchanged within session noise. The batch
this session measured **115/120**, as in the previous
sessions under load; the recorded 116/120 stands on
the earlier session, and none of the four remaining
timeouts reaches the 60 s cap yet. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%).

Slice 130 (2026-12-26) profiled YoYoAllGraphs and
MCCRDT (gprofng, bounded runs): retain/release
throughout, `substituting` about 22% inclusive on
YoYo (its entry scan walking the whole tree even
after every candidate was found, because binder
presence was still undecided), `mentionsWalk` about
13% inclusive building and unioning a fresh set at
every node and copying the bound set at every
binder, and environment reads copying each scanned
entry. Binder presence now comes from the expression
summary flag, so the entry scan stops once every
candidate and renaming name is decided and a
bloom-disjoint substitution returns without a walk;
`mentionsWalk` accumulates into one set and trails
the bound set; environment reads index entries
instead of copying them. Same-session interleaved
A/B (release, bounded runs, two pairs):
YoYoAllGraphs 1,000 states 12.93/12.03 s to
12.21/11.81 s; SlidingPuzzles 1,000 states
6.29/6.79 s to 6.35/6.34 s; MCCRDT and GameOfLife
unchanged within session noise. The batch this
session measured **115/120**, as in the previous
sessions under load; the recorded 116/120 stands on
the earlier session, and none of the four remaining
timeouts reaches the 60 s cap yet. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%).

Slice 131 (2026-12-26) profiled the four remaining
timeouts: retain/release throughout, the operator
table's SipHash dictionary lookup on every operator
call, and GameOfLife canonicalising its function set
through two validation walks over every grid. The
operator table is now an open-addressing slot array
keyed by interned id, fixed-shape validation is one
fused walk (a fixed-shape element is key-faithful by
construction), and the fixed-shape and value-mixing
walks take values borrowing and index elements
instead of copying them. Same-session interleaved
A/B (release, bounded runs, two pairs): GameOfLife
8,000 states 1.70/1.48 s to 1.06/1.06 s;
YoYoAllGraphs 1,000 states 13.68/12.27 s to
12.38/12.04 s; MCCRDT 2,000 states 9.62/9.33 s to
9.11/9.17 s; SlidingPuzzles 1,000 states
6.48/6.64 s to 6.47/6.50 s. The batch this session
measured **115/120**, as in the previous sessions
under load; the recorded 116/120 stands on the
earlier session, and none of the four remaining
timeouts reaches the 60 s cap yet. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%).

Slice 132 (2026-12-26) profiled the four remaining
timeouts: retain/release throughout --
GameOfLife's TypeOK scanning its domain per entry
through copying comparisons, SlidingPuzzles'
CHOOSE building intern-aware sort keys for sets of
scalar tuples, YoYoAllGraphs' substitution and
name sets, MCCRDT's EXCEPT / constructor / binding
traffic. Binding tokens locate a binder's entries
once and install an operator call's bindings in
the saving pass, captured operators keep their
box, LET bindings carry interned ids, structured
comparisons borrow, scalar-container order is
decided structurally (CHOOSE and function-set
enumeration skip sort keys and canonicalisation),
function/record sets enumerate by backtracking,
and exact-domain function-set membership skips
the per-entry domain scan only where no
incomparable element can be skipped. Same-session
interleaved A/B (release, bounded runs, two
pairs): GameOfLife 8,000 states 1.16/1.08 s to
0.67/0.63 s, 40,000 states 2.17/2.09 s to
1.04/0.96 s; SlidingPuzzles 1,000 states
6.32/6.67 s to 4.43/4.17 s; MCCRDT 2,000 states
9.06/9.04 s to 7.99/8.07 s; YoYoAllGraphs 1,000
states 12.13/12.08 s to 11.65/11.64 s. The batch
this session measured **115/120** (the four
timeouts plus SimplifiedFastPaxos/Paxos under
load), as in the previous sessions; the recorded
116/120 stands on the earlier session, and none
of the four remaining timeouts reaches the 60 s
cap yet. No new intentional deviation; the corpus
900 batch stays 895/900 (99.4%), the same 5
verdict-differences.

Slice 133 (2026-12-26): substitution and the mention
walk compare interned ids end to end, and the mention
walk prunes by name bloom. Same-session interleaved
A/B: YoYoAllGraphs 1,000 states 12.50/11.80 s ->
11.84/11.67 s, SlidingPuzzles 1,000 states
4.41/4.22 s -> 4.27/4.18 s, MCCRDT and GameOfLife
within noise; verdicts and explored counts unchanged.
Examples batch this session 115/120; the recorded
116/120 stands on the earlier session, and none of
the four remaining timeouts reaches the 60 s cap yet.
No new intentional deviation; the corpus 900 batch
stays 895/900 (99.4%), the same 5 verdict-differences.

Slice 134 (2026-12-26): `Expr`'s payload is boxed once
at construction, so a copy is one retain instead of a
kind-payload copy, and the rebuild/substitution/target
walks keep the original node when no child changed.
Same-session interleaved A/B: YoYoAllGraphs 1,000
states 12.27/11.70 s -> 10.21/10.47 s, SlidingPuzzles
1,000 states 4.29/4.24 s -> 3.97/3.89 s, MCCRDT 2,000
states 8.13/8.28 s -> 7.55/7.54 s, GameOfLife within
noise; verdicts and explored counts unchanged, and
none of the four remaining timeouts reaches the 60 s
cap yet. The full suite caught a real regression on
the way: the boxed form's synthesized description
collapsed child expressions to one text, merging
distinct conditional terms in the prover's
fresh-variable keys and proving a theorem no variant
discharges; `Expr` carries its structural description
again, pinned by a test. No new intentional
deviation; the corpus 900 batch stays 895/900
(99.4%), the same 5 verdict-differences.
Examples batch this session 115/120 (the four
timeouts plus SimplifiedFastPaxos/Paxos under load);
the recorded 116/120 stands on the earlier session.

Slice 135 (2026-12-26): the predicate solver's
mention cache is shared on the operator table
instead of rebuilt per solver (one per successor),
keyed by definition box, variables fingerprint,
primed mode, and table fingerprint, so LET
registration no longer clears it; the mention walk
hoists its tables and reads definitions through
their box, and scalar key search reads entry keys
borrowed. Same-session interleaved A/B:
YoYoAllGraphs 1,000 states 10.22/10.01 s ->
10.23/10.06 s (no improvement), MCCRDT 2,000
states 7.37/7.66 s -> 7.39/7.49 s, SlidingPuzzles
1,000 states 4.02/3.87 s -> 3.94/3.77 s,
GameOfLife within noise; verdicts and explored
counts unchanged, and none of the four remaining
timeouts reaches the 60 s cap yet. No new
intentional deviation; the corpus 900 batch stays
895/900 (99.4%), the same 5 verdict-differences.
Examples batch this session 115/120 (the four
timeouts plus one under load), as in the previous
sessions; the recorded 116/120 stands on the
earlier session.

Slice 136 (2026-12-27): state-dependent operator
memoisation (a parameterised pure operator memoises
by arguments plus the environment values of every
free name its body transitively reads, 128-bit
fingerprint key, definition-box-checked against LET
shadows), solver expansion caches by expression
identity (target rewriting, LET folding, argument
substitution), and cached LET first-value
eligibility. Same-session interleaved A/B:
YoYoAllGraphs 1,000 states 3.56/3.44 s ->
2.44/2.40 s (about -31%), MCCRDT 2,000 states
3.12/3.28 s -> 3.09/3.02 s, SlidingPuzzles 1,000
states 1.40/1.32 s -> 1.33/1.26 s, GameOfLife
within noise; verdicts and explored counts
unchanged. No new intentional deviation beyond the
documented fingerprint collision risk the state
store already carries; the corpus 900 batch stays
895/900 (99.4%), the same 5 verdict-differences.
Examples batch this session 117/120 under far lower
load than the slice 127-135 sessions:
SlidingPuzzles is inside the 60 s cap both before
(36.2 s) and after (32.8 s) the slice, so that is a
load effect, not a slice gain; MCCRDT, GameOfLife,
and YoYoAllGraphs still time out.

Slice 137 (2026-12-27): a plain-binder CHOOSE
iterates its domain directly instead of
materialising binder combinations (GameOfLife's
Sum, about a fifth of the N=3 profile), removing
one scalar tuple from a canonical scalar-tuple set
is decided in place, scalar key search is one loop
per probe kind instead of a nested switch through
a throwing closure (MCCRDT's EXCEPT/lookups),
one-kind scalar and scalar-tuple domains validate
without the generic walk or cache hash, LET and
lazy-constructor capture name ids cache by
expression identity, and the scalar order walks
drop their two-element array of arrays per
comparison. Same-session interleaved A/B:
GameOfLife N=3 full 1.00/0.81 s -> 0.66/0.58 s
(about -30%), MCCRDT 2,000 states 3.30/3.40 s ->
3.04/3.09 s (about -9%), YoYoAllGraphs 1,000
states 2.33/2.27 s -> 2.22/2.24 s; verdicts and
explored counts unchanged. No new intentional
deviation; the corpus 900 batch stays 895/900
(99.4%), the same 5 verdict-differences. Examples
batch this session 117/120, as in slice 136's
session: SlidingPuzzles inside the 60 s cap is
the same load effect, not a slice gain, the
recorded 116/120 stands, and MCCRDT, GameOfLife,
and YoYoAllGraphs still time out.

Slice 138 (2026-12-27): whole-expression target
mentions cache by expression identity on the
shared mentions cache (the solver re-asked which
targets each conjunct mentions at every successor;
mentionsTargets was a quarter of the YoYoAllGraphs
profile inclusive), the operator table fingerprint
is maintained incrementally by XORing each
binding's entry mix in and out instead of
rescanning every slot at every solve, `Expr.kind`
is a borrowed read yielding the box's stored kind
instead of copying the payload at every evaluator
switch, and a solver resolves its variables
fingerprint and mention tables once. Same-session
interleaved A/B: YoYoAllGraphs 1,000 states
2.58/2.30 s -> 1.96/1.91 s (about -21%),
GameOfLife N=3 full 0.66/0.76 s -> 0.57/0.58 s,
MCCRDT 2,000 states within noise; verdicts and
explored counts unchanged. No new intentional
deviation beyond the documented fingerprint
collision risk; the corpus 900 batch stays
895/900 (99.4%), the same 5 verdict-differences.
Examples batch this session 117/120, as in slices
136-137: SlidingPuzzles inside the cap is the same
load effect, not a slice gain, the recorded
116/120 stands, and MCCRDT, GameOfLife, and
YoYoAllGraphs still time out.

Slice 139 (2026-12-27): the operator box decides
whether its definition is a function constructor
once, so the lazy-constructor argument check asks
by interned id instead of re-interning the name and
copying the operator per identifier argument; both
memoisation eligibility answers come under one lock
acquisition; an indexed plain identifier applies
borrowed in place instead of copying the bound
function out of the environment per lookup; EXCEPT
consumes its base, so multi-update results mutate
their entry buffer in place, and a no-op leaf keeps
the original buffer. Same-session interleaved A/B:
MCCRDT 6,000 states 11.18/11.26 s -> 10.28/10.43 s
(about -8%), YoYoAllGraphs 3,000 states flat,
GameOfLife 8,000 states within noise; verdicts and
explored counts unchanged. The corpus 900 batch
stays 895/900 (99.4%), the same 5
verdict-differences. Examples batch this session
117/120, as in slices 136-138: SlidingPuzzles
inside the cap is the same load effect, not a slice
gain, the recorded 116/120 stands, and MCCRDT,
GameOfLife, and YoYoAllGraphs still time out.

Slice 140 (2026-12-27): collectDomains no longer
rebuilds a singleton-substituted tree (and re-walks
its uncached target mentions) for target-free
conjunct expressions, a singleton equality records
the value already evaluated for that conjunct
instead of evaluating its right-hand side again,
assignment deduplication returns a lone assignment
without hashing it, and the interval-domain direct
index reads earlier keys borrowed by index.
Same-session interleaved A/B: YoYoAllGraphs 3,000
states 4.74/4.43 s -> 3.78/3.57 s (about -20%),
MCCRDT 6,000 states flat, GameOfLife 8,000 states
0.41/0.45 s -> 0.38/0.35 s; verdicts and explored
counts unchanged. YoYoAllGraphs full run, same
session: before binary over 75 s, after 55.8 s
exhausted (26,731 states) -- inside the 60 s cap as
a slice gain, not a load effect. The corpus 900
batch stays 895/900 (99.4%), the same 5
verdict-differences. Examples batch this session
118/120; SlidingPuzzles inside the cap remains the
load effect of slices 136-139, so the recorded
count rises to 117/120, and MCCRDT and GameOfLife
still time out.

Slice 141 (2026-12-27): a lazy function-constructor
argument box is marked at creation and passed
onward as-is instead of being re-captured at every
recursion level of GameOfLife's Sum(sc, points)
(which also re-resolved the constructor's free
names in the passing scope); captured bindings
install without tuple maps, capture collection
builds no concatenated/filtered arrays, and
environment/operator installs are single-scan.
Same-session interleaved A/B: GameOfLife full
(65,536 states) 123.90/128.07 s -> 108.45/109.21 s
(about -13%, under load), MCCRDT 6,000 states flat;
verdicts and explored counts unchanged. The corpus
900 batch stays 895/900 (99.4%), the same 5
verdict-differences. Examples batch this session
118/120, as in slice 140; SlidingPuzzles inside the
cap remains the load effect of slices 136-139, so
the recorded count stays 117/120, and MCCRDT and
GameOfLife still time out.

Slice 142 (2026-12-27): a closed-constant set
construction memoises its value on the expression
node (a hit requires every relevant name to still
resolve to the same definition box and read clean
in the environment, so a shadowing binder or LET
never reads it; domain-sized values are not
retained), scalar-tuple dictionary keys search by
one structural order walk per entry in function
application and EXCEPT (generic fallback per
non-tuple entry keeps TLC's linear failure order),
range membership decides from its bounds, and
operator bindings reserve capacity only when
captures exist. Same-session interleaved A/B:
GameOfLife full (65,536 states) 128.78/131.29 s ->
127.38/128.79 s (about -1.5%, under load), MCCRDT
6,000 states flat; verdicts and explored counts
unchanged. The corpus 900 batch stays 895/900
(99.4%), the same 5 verdict-differences. Examples
batch this session 117/120 (SlidingPuzzles timing
out under load as well), so the recorded count
stays 117/120, and MCCRDT and GameOfLife still
time out.

Slice 143 (2026-12-27): memoisation became
adaptive -- a box whose call or state cache
misses 512 times with no hit disables that
cache for good, a hit resetting the run, and a
straight-line cheap body (MCCRDT's LET
`Max(a, b)`, one IF) never call-memoises, since
GameOfLife's `score(p)` runs once per cell per
state and its state memo fingerprinted the
whole grid per call without ever hitting. Calls
with no captures, operator parameters, or
lazy-constructor arguments install parameters
through tokens directly; boolean chains of at
most 64 operands evaluate without an operand
array; single-binder set builders, function
constructors, and quantifiers iterate their
domain directly; and a lazy constructor
definition (`sc[point]`) applies through a
shared helper with captures installed as-is,
building no synthetic expression per neighbour
point. Same-session interleaved A/B: MCCRDT
6,000 states 13.47/13.10 s -> 12.60/12.25 s
(about -7%, two pairs), GameOfLife full
127.55 s -> 119.76 s (about -6%, one pair);
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 117/120, matching the recorded
count, and MCCRDT and GameOfLife still time
out.

Slice 144 (2026-12-27): the structural order
walks (scalarTupleOrder, scalarContainerOrder,
fixedSortKeyOrder, sameValueBuffer) borrow
their operands through nested cases instead of
copying arrays out of them per recursion level,
scalarTupleOrder validates and compares in one
fused walk (the nil shapes unchanged),
`isScalarTuple` replaces the
`scalarTupleOrder(x, x)` tests, set and
dictionary-entry sorts sort indices, and
chooseOrdered decides scalar-container and
adjacent order in one borrowed index pass.
OperatorBox caches parameters, captured
bindings, and cacheFirstValue beside the
slice-143 fields so the call, lazy-application,
and identifier paths stop copying the operator
struct through `box.value`, and LET evaluation
builds its binding-id list once. Same-session
interleaved A/B, with load variance recorded
honestly: GameOfLife full before-first pairs
99.07 -> 101.91 s and 100.44 -> 102.20 s, the
reversed pair 93.34 s (after) vs 100.04 s
(before), and GameOfLife N=3 (512 states, 10
runs per side, three rounds) about -5%;
MCCRDT 6,000 states flat in one session and
faster in the next (11.35/10.55 ->
10.25/10.04 s). Verdicts and explored counts
unchanged. The corpus 900 batch stays 895/900
(99.4%), the same 5 verdict-differences.
Examples batch this session 118/120
(SlidingPuzzles inside the cap is the load
effect of slices 140-141, so the recorded
117/120 stands), and MCCRDT and GameOfLife
still time out.

Slice 145 (2026-12-27): a capture-free LET
binding's operator box is kept on the LET
node and reused across evaluations when the
captured operator boxes and mentioned
sibling boxes are the very same boxes
(retained in the entry; identity alone is an
ABA hazard the full suite caught), so
GameOfLife's `nbrs` and MCCRDT's LET `Max`
stop rebuilding per cell / per Gossip
attempt, and a parameterless binding's
memoised value survives its scope. A binding
capturing environment values is not reused
(keying on the captures measured
flat-to-slower for GameOfLife's `points`).
LET installs go through tokens and the
saving replace, and the operator box's lock
is inline. Same-session interleaved A/B,
load variance recorded honestly: MCCRDT
6,000 states faster after in most pairs
across three sessions, GameOfLife flat
(full 94.53 -> 94.73 s; N=3 within noise);
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 118/120 (SlidingPuzzles inside
the cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 146 (2026-12-27): an already-ordered
scalar-tuple set's CHOOSE order is decided
by the one fused tuple walk instead of a
scalar-container walk plus an order walk,
strings / payload-free enumerations / model
values order by decorated intern rank
instead of built padded sort-key strings, a
body's collected call/identifier names cache
on the expression node instead of a locked
identity-keyed dictionary, operator-table
slot reads go through the buffer pointer,
and the fingerprint / LET-box hashes mix the
box address directly. The fingerprint test
caught a latent defect: swapping two names'
boxes left the table fingerprint unchanged,
so the box lane is now seeded with the id
lane. Same-session interleaved A/B, load
variance recorded honestly: GameOfLife N=3
x10 faster after in two pairs (4.23 ->
4.10 s; 4.44 -> 4.05 s) and flat reversed
(4.30 vs 4.32 s), MCCRDT 6,000 states flat;
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 118/120 (SlidingPuzzles inside
the cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

The 147th slice keeps the small-arity direct
operator call's argument values and binding
tokens in locals instead of two heap arrays
per call, answers memoisation eligibility
from an atomic both-caches-disabled flag
without the box lock once adaptive
memoisation has disabled both caches (a
plain Bool on WASI; the flag is only a hint),
borrows EXCEPT updates through the path
recursion, and searches an untyped
model-value probe by name comparison alone.
Same-session interleaved A/B, load variance
recorded honestly: MCCRDT 6,000 states
faster after in every pair (9.60/9.63/9.51
-> 9.02/9.16/9.05 s, about -5%), GameOfLife
N=3 x10 flat across four pairs; verdicts and
explored counts unchanged. The corpus 900
batch stays 895/900 (99.4%), the same 5
verdict-differences. Examples batch this
session 118/120 (SlidingPuzzles inside the
cap remains the load effect, so the recorded
117/120 stands), and MCCRDT and GameOfLife
still time out.

Slice 148 (2026-12-27): int-pair tuple keys
scan by equality alone in function lookup
(GameOfLife's `grid[<<x, y>>]` per neighbour
point; a non-pair entry keeps the general
per-entry decision, so the linear failure
order is unchanged), canonical / CHOOSE
order of int-pair sets reads each element's
leaves once, closed-constant candidates
answer from lock-free hints (a stored
ineligible plan -- GameOfLife's `points` set
builder per cell -- and a ready value whose
plan has no relevant names, such as `{2, 3}`;
plain Bools on WASI), an operator box that
never cached a value answers `cachedValue()`
without its lock, the operator-table slot
carries the box's packed shape so the
direct-call lazy-argument check retains no
box and reads a plain identifier's value
only where a lazy-constructor argument is
possible (`score(p)` per cell), the
LET-eligibility key drops the parameter
lists the guard already decided empty, and
the typed-model-value test reads its second
byte by index. Same-session interleaved A/B,
load variance recorded honestly: GameOfLife
N=3 x10 faster after in most pairs across
two sessions (4.14/4.26/4.16 ->
3.98/4.00/3.94 s; 4.18/4.08/4.16 ->
3.97/3.98/4.21 s), MCCRDT 6,000 states flat;
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 118/120 (SlidingPuzzles inside
the cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 149 (2026-12-27): the comparison walks
(`areTriviallyComparable`, `valuesEqual`)
switch the borrowed right value instead of
if-case matching a copy that retained its
buffer per candidate, as do the
identifier-binding classification and the
interval/sequence index probes; binder
domains decide an unbound Nat/Int/STRING by
interned id and an environment index probe
that copies no value; typed model values
compare by type byte instead of first
grapheme, the model-value comparison splits
only after an underscore byte test, and an
EXCEPT model-value probe skips the typed
test; a canonical int-pair domain decides
CHOOSE validation and order in one fused
pass, and removing one int pair from such a
set verifies order and finds the pair in the
same pass (GameOfLife's Sum recursion); a
nested index applies a constructor operator
lazily only where no plain or deferred
binding shadows it -- a binder shadowing the
operator previously read its body instead of
the bound function -- with the slot shape
deciding first so a plain state function
(MCCRDT's `counter[n][o]`) pays no
environment scan. Same-session interleaved
A/B, load variance recorded honestly: MCCRDT
6,000 states faster after in every pair
(10.31/9.04/8.94 -> 9.18/8.86/8.67 s, the
first before-run a load spike), GameOfLife
N=3 x10 faster after in every pair
(3.92/4.00/3.93 -> 3.90/3.83/3.90 s);
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 118/120 (SlidingPuzzles inside
the cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 150 (2026-12-27): a plain bound
function at a nested index applies borrowed
in place -- the inner lookup decides an entry
index in the borrowed bound value
(`tlaApplyIndex`, extracted from `tlaApply`)
and the outer key applies to that entry
without copying the inner function value out
(MCCRDT's `counter[n][o]` per successor),
keeping the generic evaluation order (inner
lookup fails before the outer key evaluates;
the outer key evaluates before a non-function
inner value fails) and a
reshaped-environment fallback. Identifier
reads classify the bound value borrowing
instead of if-case matching a copy of a bound
model value's name, the model-value key
search switches borrowed, and the interval
candidate key is read borrowed. Same-session
interleaved A/B, load variance recorded
honestly: MCCRDT 6,000 states flat
(9.04/9.01/8.72 -> 8.73/9.04/8.89 s; an
intermediate build measured about 1-3%
slower, reversed by the scalar revalidation
and borrowed identifier classification),
GameOfLife N=3 x10 flat (3.75/3.94/3.80 ->
4.06/3.88/3.87 s); verdicts and explored
counts unchanged. The corpus 900 batch stays
895/900 (99.4%), the same 5
verdict-differences. Examples batch this
session 118/120 (SlidingPuzzles inside the
cap remains the load effect, so the recorded
117/120 stands), and MCCRDT and GameOfLife
still time out.

Slice 151 (2026-12-27): two plain binders
iterate as nested loops over tokens located
once in the quantifier, set-builder, and
function-constructor forms (MCCRDT's
`\A n, o \in Node` and Min set-builder,
GameOfLife's `Pos`), instead of the general
multi-binder paths' domains array,
binding-token arrays per binder node, and
recursion through a capturing closure per
node; domains still evaluate up front in
binder order with the combination cap
decided after each, and tuple binders keep
the general path. Same-session interleaved
A/B, load variance recorded honestly: MCCRDT
6,000 states faster after in every pair
(9.09/9.16/9.94 -> 8.91/8.89/8.91 s, the
last before-run a load spike), GameOfLife
N=3 x10 flat (3.93/4.00/3.81 ->
3.90/3.95/3.95 s); verdicts and explored
counts unchanged. The corpus 900 batch stays
895/900 (99.4%), the same 5
verdict-differences. Examples batch this
session 118/120 (SlidingPuzzles inside the
cap remains the load effect, so the recorded
117/120 stands), and MCCRDT and GameOfLife
still time out.

Slice 152 (2026-12-27): the single-binder
set-builder and function constructor forms
(MCCRDT's gossip view and result constructors,
GameOfLife's neighbour points and next grid),
the single tuple-binder quantifier, and
applying a lazy constructor at a point
(GameOfLife's `sc[point]`) bind through token
locals instead of a token array -- and, for a
plain binder, the one-element id array behind
it -- per evaluation; tuple components past
the second keep tokens, and domain
evaluation, destructure failure order, domain
membership before binding, and shadowing
restore are unchanged. Same-session
interleaved A/B, load variance recorded
honestly: MCCRDT 6,000 states flat
(8.94/8.82/9.01 -> 9.30/8.88/8.85 s, the
first after-run a load spike), GameOfLife
N=3 x10 faster after in every pair
(4.06/3.97/3.97 -> 4.01/3.95/3.93 s);
verdicts and explored counts unchanged. The
corpus 900 batch stays 895/900 (99.4%), the
same 5 verdict-differences. Examples batch
this session 118/120 (SlidingPuzzles inside
the cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 153 (2026-12-27): the boolean-chain
spine length is decided on the node at
construction (capped at 31, packed into the
name bloom's free top bits -- growing the
expression box with fields for it regressed
MCCRDT in an intermediate build) instead of
re-walked copying every node before
evaluating, and a chain's right operand
binds only once the left has not decided; a
plain-binder CHOOSE with a literal Bool body
(GameOfLife's Sum per neighbour point)
returns the first candidate in CHOOSE order
after domain evaluation, validation, and
the cap, in that order; LET binding ids are
decided on the node instead of rebuilt per
evaluation; and a scalar declared return
type skips result normalisation, decided
once on the operator box. Same-session
interleaved A/B, load variance recorded
honestly: MCCRDT 6,000 states faster or
equal after in every pair (9.48/8.90/9.25
-> 9.10/8.90/9.01 s); GameOfLife N=3 x10
faster after in every pair (3.93/3.98/4.09
-> 3.83/3.70/3.72 s); verdicts and explored
counts unchanged. The corpus 900 batch
stays 895/900 (99.4%), the same 5
verdict-differences. Examples batch this
session 118/120 (SlidingPuzzles inside the
cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 154 (2026-12-27): scalar parameter
types skip argument normalisation on all
three operator call paths (all-scalar
decided once on the operator box); a plain
bound set binder domain reads its elements
from the environment entry instead of
evaluating the identifier generically
(MCCRDT's `Node`, GameOfLife's LET `nbrs`
and Sum's `S`), with a bound non-set
keeping the generic evaluation and its
exact failure; and a validated element
buffer of eight or more is memoised by
buffer address with the list retained, so
a copy-on-write mutation validates from
scratch. Same-session interleaved A/B, load
variance recorded honestly: MCCRDT 6,000
states flat within load (first three pairs
after slower, 9.12/8.78/8.87 ->
9.06/9.06/9.07 s; reverse-order three pairs
after faster, 9.01/9.20/8.92 ->
8.98/9.09/8.88 s), GameOfLife N=3 x10
faster after in every pair (3.66/3.77/3.75
-> 3.45/3.45/3.50 s, about -7%); verdicts
and explored counts unchanged. The corpus
900 batch stays 895/900 (99.4%), the same
5 verdict-differences. Examples batch this
session 118/120 (SlidingPuzzles inside the
cap remains the load effect, so the
recorded 117/120 stands), and MCCRDT and
GameOfLife still time out.

Slice 155 (2026-12-27) re-ran the real-TLC verification on
the current rolling v1.8.0 jar (rev 52a6ba2d, built
2026-12-27T01:43Z, sha256
660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8;
the slice-106 jar was 9b36e67c...): **70/70 models agree**,
liveness **46/46**. Record the jar revision and checksum
on every re-run -- v1.8.0 is rebuilt in place, so the tag
alone does not identify the tools. The same window's TLC
semantic fixes (BagIn by DOMAIN, a121004b; `\div` negative
divisor rejected, fb60cad5 / 52a6ba2d) are followed in the
checker, which moves the corpus 900 batch to 889/900
against the tla-ts corpus as fetched (c15c4251a): the 5
long-standing verdict-differences plus 6 files whose
recorded outcomes predate those TLC changes. tla-ts's one
corpus change in the window (RECURSIVE operator parameter,
5f61a42ed) is followed and its two files pass. Examples
batch 118/120 this session (recorded 117/120; MCCRDT and
GameOfLife still time out).

Slice 159 (2026-12-28) is performance-only borrowing on
the EXCEPT/constructor paths: corpus 900 batch
unchanged at 889/900 (98.8%), Examples batch 118/120
this session (SlidingPuzzles inside the cap is the
load effect; recorded 117/120 stands; MCCRDT and
GameOfLife still time out at the 60 s cap). The
interleaved A/B was flat (MCCRDT 6,000 states median
+0.3%, GameOfLife N=3 x10 median +0.2%); borrowed
child accessors on `Expr` were measured about +12% on
MCCRDT and reverted.

Slice 160 (2026-12-28) is performance-only
existential-disjunct memoisation in the predicate
solver: corpus 900 batch unchanged at 889/900
(98.8%), Examples batch 118/120 this session
(SlidingPuzzles inside the cap is the load effect;
recorded 117/120 stands; MCCRDT and GameOfLife
still time out at the 60 s cap). The interleaved
A/B was MCCRDT 6,000 states median -0.7% and
GameOfLife N=3 x10 median -1.3%, inside load noise;
captured-environment LET box reuse was re-measured
about +1% on GameOfLife and reverted.

Slice 161 (2026-12-28) is performance-only
env-first nested-index classification and
buffer-pointer key search: corpus 900 batch
unchanged at 889/900 (98.8%), Examples batch
117/120 this session (recorded 117/120 stands;
MCCRDT and GameOfLife still time out at the 60 s
cap). The interleaved A/B was MCCRDT 6,000
states median -2.1% (faster in all pairs) and
GameOfLife N=3 x10 median flat.
