# Modelling surface

Design notes for how a Swift model maps to TLA+. The reference is
[tla-ts](https://github.com/aidenybai/tla-ts); where this document says
"tla-ts does X", that was read from its documentation
(`packages/website/docs/`) rather than guessed. Deviations forced by Swift
are called out explicitly.

## Top-level declarations are the canonical form

A model is a file of top-level declarations:

| Swift | Meaning | tla-ts equivalent |
|---|---|---|
| `var count = 0` | a state variable | `let count = 0;` |
| `let limit = 3` | a constant | a `const` |
| `func increment() { count += 1 }` | an action | `export const increment = () => { count += 1; }` |
| `func small() -> Bool { count < 3 }` | an invariant | `export const small = () => count < 3;` |

This is the form the transpiler and checker understand, and it keeps the
correspondence with tla-ts one-to-one: state, constants, actions, and
invariants are all top-level, and an action is exactly a function that
assigns to state variables.

A `struct` that holds state and actions as stored properties and methods is
**not** supported yet. If it is added later, it will be syntactic sugar that
desugars into the top-level form above, not a second core representation.
Reasons for doing it in that order:

- The desugaring target has to exist and be stable first; the top-level form
  is that target.
- Parity work against tla-ts (examples, bounds, trace shape) maps directly
  onto top-level declarations. A struct form would need its own mapping for
  every one of those.
- Nothing is lost by waiting: any struct model can be written in the
  top-level form today, just less encapsulated.

## Action parameters and bounds

An action may take parameters:

```swift
var balance = 0

func deposit(amount: Int) {
    balance += amount
}
```

The checker calls the action with every value of each parameter's type,
nondeterministically, exactly as tla-ts does. The finite domain comes from
the type; there is no CLI flag that changes it. The bounds are the tla-ts
bounds:

| Swift type | Values tried | TLA+ domain in `Next` |
|---|---|---|
| `Bool` | `true`, `false` | `BOOLEAN` |
| `Int` | the integers -3 to 3 | `-3..3` |
| `String` | `""`, `"a"`, `"b"` | `{"", "a", "b"}` |

So `deposit` above compiles to an operator with a parameter, and `Next`
quantifies over the domain:

```tla
deposit(amount) == balance' = balance + amount
Next == \E amount \in -3..3 : deposit(amount)
```

With several parameters the checker tries every combination, and `Next`
quantifies over each domain. Counterexample traces name the call with its
argument values, using Swift argument labels: `deposit(amount: -3)`. The
Swift label forms `func deposit(amount: Int)`, `func deposit(_ amount: Int)`,
and `func deposit(by amount: Int)` are all accepted; the trace shows
`deposit(amount: -3)`, `deposit(-3)`, and `deposit(by: -3)` respectively.

Parameter naming rules:

- A parameter name must not collide with a state variable, a constant, a
  function, or another parameter of the same action. That is a semantic
  error, not shadowing: in the generated TLA+ the parameter and the state
  variable would be the same identifier, and silently picking one would
  miscompile the model.
- The same parameter name in *different* actions is fine and is kept as-is.
  Each action definition and each `\E` in `Next` binds its own name, so
  there is nothing to uniquify. (tla-ts renames bound variables in its
  printed frame, e.g. `value_1`; the meaning is the same.)
- Parameters are read-only, like Swift parameters: assigning to one is a
  semantic error.
- Invariants take no parameters.
- Default parameter values are not supported; the domain already says which
  values a caller may pass.

### Narrowing a domain

In tla-ts you narrow a parameter by writing a union of literals, e.g.
`amount: 1 | 2`, and that is also how you reach values outside the bounds
(`amount: 0 | 5 | 100`). Swift has no literal union types, so there is no
direct spelling of that yet. The Swift-native candidate is an `enum` with
raw values (or a future bounds annotation); that decision belongs to the
enum slice and is tracked in TODO.md. Until then, the way to exclude values
is a guard (below), which says something different: "any caller may pass
this, and the action refuses it", rather than "callers only ever pass
these". The bank-transfer example shows why the distinction matters.

## Guards and early return

A guard is an enabling condition: when it does not hold, the action does
not fire for that state and those arguments. It is not a stuttering step
that leaves the state unchanged. Both Swift spellings mean the same thing:

```swift
func deposit(amount: Int) {
    guard amount > 0 else { return }
    balance += amount
}
```

```swift
func deposit(amount: Int) {
    if amount <= 0 { return }
    balance += amount
}
```

Both compile to a conjunct on the action (`amount > 0` in the first case,
`~(amount <= 0)` in the second) and the checker simply produces no
successor when the condition fails. Several guards compose by conjunction.
This matches tla-ts, where an early `return` at the top of an action is the
guard idiom: "a call that returns without changing state isn't a step."

Rules of the subset:

- `guard`'s `else` block must be exactly `return`. Anything else is a
  semantic error; write the condition the other way around instead.
- A bare `return` may appear anywhere in an action. Statements after it on
  the same path do not run, so `if c { count += 1; return }` followed by
  `count += 10` is a choice between `+1` and `+10`, not `+11`.
- `return` with a value in an action is an error (actions return nothing;
  invariants return their Bool expression).
- A path that returns without assigning anything is a disabled action, not
  a self-loop. Only an action in which *every* path assigns nothing is a
  genuine no-op (`UNCHANGED vars`).
