# tla-swift

Formally verify Swift code with [TLA+](https://github.com/tlaplus/tlaplus).

tla-swift transpiles a Swift model to TLA+ and model checks it, in the
same spirit as [tla-ts](https://github.com/aidenybai/tla-ts) does for
TypeScript. The CLI is called `tla`, like the original. You write the
state, the actions that change it, and the invariants that must always
hold; the checker explores every reachable state within a bound and
either proves the invariants for the whole model or prints a
counterexample trace in Swift terms.

- [Quickstart](quickstart.html) — install and check the counter.
- [Playground](playground.html) — browse shipped examples with their
  generated TLA+ and check results, edit, and download to run.
- [Bug showcase](showcase.html) — classic bugs as broken/fixed model
  pairs, with the counterexample trace for each broken twin.
- [Frontends](frontends.html) — write models as plain Swift source, a
  result-builder DSL, or with Swift Macros.
- [Tags](tags.html) — temporal properties, fairness, views, symmetry,
  refinement.
- [CLI](cli.html) — `check`, `compile`, `lint`, `prove`, and checking
  `.tla` modules directly.
- [Conformance](conformance.html) — how closely the checker matches
  TLC, measured against the tla-ts corpus and real TLC.
- [Design](design.html) — one common IR under three frontends.

## Status

tla-swift is a working port built slice by slice, test-first. The
checker covers safety invariants, temporal properties with fairness,
deadlock detection, refinement, and induction proving over the linear
integer fragment. Against the tla-ts conformance corpus it matches the
declared outcome on 895/900 tests in the regular batch and 3263 of the
full eligible 3280 tests; see [Conformance](conformance.html) for the
numbers and the recorded deviations. Everything outside the supported
subset fails with an explicit error instead of being silently
miscompiled.

On macOS the floor is macOS 27; Linux is supported as the development
and CI platform. The only external dependency is swift-syntax, used by
the macro plugin alone.
