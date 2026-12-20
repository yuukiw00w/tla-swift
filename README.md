# tla-swift

Formally verify Swift code with [TLA+](https://github.com/tlaplus/tlaplus).

tla-swift transpiles a Swift model to TLA+ and model checks it, in the same
spirit as [tla-ts](https://github.com/aidenybai/tla-ts) does for TypeScript.
The CLI is called `tla`, like the original.

> **Status: first vertical slice.** This is the beginning of a port, not a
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

Name a model that is separate from your app code `[name].tla.swift`, such as
`counter.tla.swift`; the module name is derived from the file name either
way (`counter.swift` and `counter.tla.swift` both become `Counter`).

## CLI

```shell
swift run tla [--max-states N] <file.swift>
swift run tla --help
```

| Exit code | Meaning |
|---|---|
| 0 | No violation: the state space was exhausted, or none was found within the `--max-states` bound |
| 1 | An invariant is violated; a counterexample trace is printed |
| 2 | Usage, file, parse, or semantic error |

The checker is **bounded**: it explores at most `--max-states` distinct
states (default 10000). If the bound cuts the search off, the output says so
explicitly ("no violation within bound ... this is not a proof"). Only
"state space exhausted" means the invariants hold for the whole model.
Unlike tla-ts, there is no TLC/TLAPM reimplementation yet, so `.tla` input,
temporal properties, liveness, and proofs are not supported.

## Supported Swift subset

- State: top-level `var count = 0` with an `Int`, `Bool`, or `String`
  initial value (optional type annotation, e.g. `var count: Int = 0`).
- Constants: top-level `let limit = 3`.
- Actions: parameterless `func increment() { ... }` whose body assigns to
  state variables with `=`, `+=`, or `-=`. Several statements run with
  normal sequential Swift semantics. `if` / `else` act as enabling
  conditions: `if count < 3 { count += 1 }` is an action that is disabled
  at `count == 3`, not a stuttering step. Variables an action does not
  assign become `UNCHANGED` in the generated TLA+.
- Invariants: `func small() -> Bool { count < 3 }` (a single expression,
  with or without `return`).
- Expressions: identifiers, `Int` / `Bool` / `String` literals, `+ - *`
  (`+` also concatenates strings), `< <= > >= == !=`, `&& || !`,
  parentheses, and unary minus.
- `//` and nested `/* */` comments; semicolons are optional.

Not supported yet (each is a clear parse or semantic error, and a TODO
item): parameters and nondeterministic inputs, `guard` / `switch` / loops,
enums, optionals, arrays / dictionaries / sets, helper functions and
closures, multiple files and imports, `/` and `%`, string interpolation,
temporal property tags, and checking real app code in place. Type checking
is lightweight inference over the subset, not the Swift type checker.

## API

```swift
import TLASwift

let tla = try compile(source: source, moduleName: "Counter")

let result = try check(source: source, moduleName: "Counter", maxStates: 10_000)
switch result {
case .violated(let violation):
    print(violation.invariant, violation.actions) // e.g. "small", ["increment", ...]
case .noViolationWithinBound(let explored, let bound):
    print("no violation within \(bound) states (\(explored) explored)")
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

Swift 6 language mode, warnings treated as errors, no external
dependencies.

## Credit and license

Inspired by and modelled on [tla-ts](https://github.com/aidenybai/tla-ts)
by Aiden Bai and contributors, which is MIT-licensed; the counter example
and module shape follow its README. tla-swift is an independent Swift
implementation, not a line-by-line port of its source.

MIT. See [LICENSE](LICENSE).
