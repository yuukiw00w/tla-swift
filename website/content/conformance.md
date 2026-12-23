# Conformance

The checker is measured against tla-ts's conformance corpus (not
vendored; the harness takes an external checkout) and against real
TLC.

## Corpus

| Batch | Match |
|---|---|
| 900 tests (expressions / standard / checker) | 895/900 (99.4%) |
| Full eligible corpus, 3280 tests | 3263/3280 (99.5%) |

The 17 remaining differences are all one recorded, intentional
deviation: the predicate solver uses logical semantics where TLC's
left-to-right evaluation order fails, and flagged TLC bugs are not
reproduced. The ranked gaps and every deviation are recorded in
`Conformance/README.md` in the repository, and the numbers on this
page are pinned against that record by a test.

## Benchmarks

The three models tla-ts benchmarks are imported under `Conformance/`
and reproduce the recorded distinct-state counts exactly, with no
violations:

| Model | Distinct states |
|---|---|
| Two-phase commit | 282,251 |
| Dining philosophers | 128,889 |
| Bounded queue | 44,044 |

Small variants pin their counts in the regular test run; the full
models are opt-in.

## Real TLC and SANY

Every generated module from the shipped Swift examples, and every
hand-written TLA+ example, is parsed by SANY and checked by TLC
(official tla2tools): 57/57 models agree on the verdict, and on
the distinct-state count wherever both exhaust the state space
(unbounded prover examples are cross-checked to a bounded depth). The three benchmark specs run under real TLC also
reproduce 282,251 / 128,889 / 44,044 exactly. The verification script
and the tool-acquisition steps are in `Conformance/`; the jar is not
vendored.

This process found real defects — for example, `@symmetric` cases
must be emitted as model-value `CONSTANTS`, because a TLC `SYMMETRY`
set must permute model values, not strings — which is why it stays in
the loop.
