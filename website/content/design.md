# Design

## One IR, three frontends

The source of truth is a common IR: the analysed model plus its
action paths (guarded assignment sequences). Three
[frontends](frontends.html) lower into it:

1. **Source** — existing Swift code, parsed. This carries the
   original tla-ts value: verify the code you have, with zero setup.
2. **Result-builder DSL** — models as typed values. The Swift
   compiler type-checks assignments and comparisons, bounds narrow in
   the type, and model families parameterise and compose.
3. **Swift Macros** — annotated real declarations. `@Model`
   generates DSL construction code, so the generated code is
   type-checked; the macro itself sees syntax only, which is its
   recorded constraint.

The same model in multiple frontends must generate byte-identical
TLA+ and identical check results. That equivalence is the contract
that keeps the frontends honest, and it is tested per model.

## Checker

Breadth-first search over distinct states, with 128-bit fingerprints
for deduplication and explored state bodies dropped (traces are
reconstructed by replaying the parent chain). Temporal properties
are decided over the explored graph with stuttering self-loops and
SCC pruning; fairness is per argument instance. Parallel checking
(`-workers N`) commits results in exactly the serial BFS order, so
verdicts, counts, and counterexample traces are deterministic for any
worker count; order-dependent models stay serial.

The checker is bounded and says so: only an exhausted state space is
a proof. `tla prove` covers the complementary ground for safety
invariants — induction over the linear integer fragment, with no
state bound and no guessed proofs.

## Semantics decisions

Where Swift and TLA+ disagree, the decision is recorded in
`docs/modeling.md` in the repository: parameter bounds, guard
semantics, total dictionary functions, `nil` as the `Null` model
value, deterministic `RandomElement`, fingerprint collision risk,
and every intentional deviation from TLC (logical predicate solving
instead of TLC's evaluation order, flagged TLC bugs not reproduced).
Unsupported shapes are explicit errors, never silent miscompilation.

## Development

Work is TODO-driven and test-first, in the style of t_wada: keep
`TODO.md` current, turn the next item into a test list, write a
failing test, make it pass with the simplest implementation, then
refactor and check the item off. Undecided specifications stay in
`TODO.md` instead of being guessed.

Inspired by and modelled on
[tla-ts](https://github.com/aidenybai/tla-ts) by Aiden Bai and
contributors, which is MIT-licensed. tla-swift is an independent
Swift implementation, not a line-by-line port of its source. MIT.
