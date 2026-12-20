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
difference. The largest known gaps, in rough order: standard
modules beyond the five built in (TLCExt, Json, Bags,
Randomization, Toolbox, Reals), `ENABLED`, relational `Next`
shapes the successor construction rejects, several initial states
and Init shapes the solver rejects, `TLCGet`/`TLCSet` registers,
`.cfg` `POSTCONDITION`/`ALIAS`/`VIEW`/`SYMMETRY`, recursive
function definitions `F[x \in S] == ...`, TLC's laziness and
32-bit overflow/value-ordering quirks, and `RandomElement`'s
nondeterministic semantics (a decision, not just code).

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
