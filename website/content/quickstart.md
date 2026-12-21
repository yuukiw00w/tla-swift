# Quickstart

## Install

tla-swift is a Swift Package. Clone the repository and build the
`tla` executable, or add the package as a dependency and use the
`TLASwift` library (see [Frontends](frontends.html)).

```shell
git clone https://github.com/yuukiw00w/tla-swift
cd tla-swift
swift build -c release
.build/release/tla --help
```

Swift 6.4 is required (swift-tools-version 6.4, Swift 6 language
mode). On macOS the floor is macOS 27; Linux works as the development
and CI platform.

## The counter

A model is plain Swift: top-level `var` state, functions that mutate
it (actions), and `Bool` functions that must always hold
(invariants). This is `Examples/counter.swift` from the repository:

{{example:counter.swift}}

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

The exit code is 1. tla-swift transpiles the model to a TLA+ module,
prints it, and model checks it by breadth-first search.
`Examples/bounded-counter.swift` adds a `guard` so the invariant
holds in every reachable state; it exhausts the state space and exits
0.

## Parameters are explored exhaustively

Actions may take parameters, and the checker tries every value of
each parameter's type over the tla-ts bounds: `Int` from -3 to 3,
`Bool` both values, `String` one of `""`, `"a"`, `"b"`, and an enum
exactly its cases. That is how the bank transfer fails in one step —
a transfer of -3 overdraws the other account:

```shell
$ swift run tla Examples/bank-transfer.swift
Check: invariant "noOverdraft" violated (explored 2 states)
Counterexample trace:
  Init: alice = 2, bob = 2
  transfer(amount: -3): alice = 5, bob = -1
```

Adding `guard amount > 0` (and a balance check) makes the guarded
twin exhaust with no violation. The dictionary form,
`Examples/bank-transfer-dict-guarded.swift`, is the full tla-ts shape
with `balances[from] -= amount`.

## Bounded, and honest about it

The checker explores at most `--max-states` distinct states (default
10000). If the bound cuts the search off, the output says so
explicitly — "no violation within bound ... this is not a proof".
Only "state space exhausted" means the invariants hold for the whole
model. For an unbounded proof of a safety invariant, see
`tla prove` in the [CLI](cli.html) page.

Name a model that is separate from your app code `[name].tla.swift`,
such as `counter.tla.swift`; the module name is derived from the file
name either way.
