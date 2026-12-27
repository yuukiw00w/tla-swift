# Modelling surface

Design notes for how a Swift model maps to TLA+. The reference is
[tla-ts](https://github.com/aidenybai/tla-ts); where this document says
"tla-ts does X", that was read from its documentation
(`packages/website/docs/`) rather than guessed. Deviations forced by Swift
are called out explicitly.

## The common IR is canonical; there are three frontends

The canonical form of a model is neither Swift syntax nor a DSL: it is the
common intermediate representation (IR) that both frontends lower to, and
that the TLA+ generator and the checker consume. Today that IR is the
analysed model in `Semantics.swift` — state variables, constants, actions
(parameters, guard conditions, and pre-state assignments per execution
path), and invariants. Everything below this section (bounds, guards,
traces) is a statement about the IR, whichever frontend produced it.

There are three frontends, because they serve different purposes:

1. **Source frontend** (implemented): parse existing Swift code — top-level
   declarations in the supported subset — and lower it to the IR.

   | Swift | Meaning | tla-ts equivalent |
   |---|---|---|
   | `var count = 0` | a state variable | `let count = 0;` |
   | `let limit = 3` | a constant | a `const` |
   | `func increment() { count += 1 }` | an action | `export const increment = () => { count += 1; }` |
   | `func small() -> Bool { count < 3 }` | an invariant | `export const small = () => count < 3;` |

   This is where tla-ts's core value lives: verifying code that already
   exists, written as ordinary host-language code, rather than a separate
   specification. It also keeps the correspondence with tla-ts one-to-one,
   which is what parity work (examples, bounds, trace shape) maps onto.

2. **Result-builder DSL frontend** (implemented, twenty-fourth slice):
   declare the model with Swift result builders and typed symbolic
   expressions (`Term<T>`, `Var<T>`, `Param<T>`), lowered to the same
   `Model` AST the source frontend produces and analysed by the same
   `analyze`. What this buys that parsing source cannot:

   - The Swift type checker checks the model: a `Term<Bool>` cannot be
     assigned to a `Var<Int>`, a dictionary subscript reads the value
     type, `count` exists only on arrays and sets, and mistakes are
     compile errors in the editor instead of semantic errors from our
     parser.
   - Models become values, so they can be parameterised and composed: a
     function can return a model family member (the same counter at a
     different limit, passed through a `Constant`) or a fragment (an
     array of components) that a larger model splices in several times.
     The source frontend, reading one file of declarations, cannot do this.
   - Bounds can be expressed in types and values. A `ModelEnum`'s cases
     are its finite domain (`allCases`; a `ModelPayloadEnum`'s domain
     is every case/payload combination), the Swift-native analogue of
     tla-ts's literal unions for narrowing a parameter (see "Narrowing a
     domain" below), and `Param<Int>("amount", in: 1...2)` narrows a
     parameter to an explicit finite domain (the source frontend's
     `@bounded` tag); `Next` quantifies over the set it ranges over.

   The DSL surface: `Var` / `Constant` handles (each also in a
   term form, `Var("count", initialTerm: limit.term)` and
   `Constant("limit", term: Term(1) + Term(1))`, for the source
   frontend's expression initial values); `Action` (any number
   of `Param`s, optional fairness) with a statement builder
   (`Guard`, `Assign` including dictionary/array subscript
   assignment and optional promotion, `Append` / `RemoveFirst` /
   `Insert` / `Remove`, `If`, `IfLet`, `Local`, `Switch`,
   bounded `ForEach`, `While` / `WhileLet` / `RepeatWhile`,
   `Return`); `Invariant`, `Constraint`,
   `Eventually` / `AlwaysEventually` / `EventuallyAlways` /
   `LeadsTo` (each also over a `Derived<Bool>` handle, so the
   derived operator itself carries the tag, as a tagged computed
   property does), step predicates `Always` / `ActionConstraint`,
   `Helper` handles (any parameter count), `Computed`,
   `Derived`, `View` (a term, or record fields), `Symmetric`,
   `Refines`, and `Declare` to pin a declaration's place.
   Expressions are the operators (`+ - * / %`, comparisons,
   `&& || !`, string `+`), collection members (`count`,
   `isEmpty`, `first`, `contains`, subscripts, element sums,
   `allSatisfy`), collection literal terms (`Term([a, b])`,
   `Term(setElements:)`, `Term(dictionaryEntries:)`), `AllCases`,
   `??`, and `Conditional` for the ternary. Declarations travel
   with the terms that reference them and are collected in
   first-reference order, so declaration order in the generated
   module is the order components first mention each variable
   unless `Declare` pins it. `lint(model, moduleName:)` runs the
   same lint rules over a DSL model as over a source file.

   What the type checker does not buy: names are strings, so a
   duplicate, reserved, or unknown name (a `LeadsTo` target) is
   still a semantic error from `analyze`, with the component's
   `#line`.

All three frontends lower to the same IR and therefore to the same TLA+ module
and the same check result. The equivalence test for the DSL slice is
exactly that: write the same model both ways and require identical
generated TLA+ (and identical check outcomes). Neither frontend is "the
real one" that the other imitates; the IR is the contract, and a feature
that only one frontend can express is a gap to close or document, not a
reason to fork the semantics.

The equivalence tests are the contract, and they hold as written:
counter, the guarded dictionary bank transfer, the bounded queue,
the fair job (with `LeadsTo`), the view example, and the symmetric
users generate byte-identical TLA+ and identical check results from
both frontends (`Tests/TLASwiftTests/DSLTests.swift`).

3. **Swift Macros frontend** (implemented, twenty-fifth slice):
   `@Model` on a real struct, generating the DSL construction code
   for the same model as a `tlaModel` member, and `@ModelEnum` on
   an enum, generating its `ModelEnum` conformance (or
   `ModelPayloadEnum` for associated values). The
   classification is the source frontend's struct sugar — stored
   `var` properties are state (an initial value is required),
   stored `let` properties are constants, computed properties are
   derived operators, `mutating` methods are actions, and
   non-mutating `-> Bool` methods are invariants — with type-safe
   tag attributes replacing the comment tags: `@Action` /
   `@Invariant` to force a classification, `@Fair` / `@StrongFair`,
   `@Eventually` / `@AlwaysEventually` / `@EventuallyAlways` /
   `@LeadsTo("target")`, `@Constraint`, `@View` on a computed
   property (including the record form returning
   `[String: Any]`), `@Bounded("amount", 1...2)` or
   `@Bounded("amount", [1, 3])` to narrow a parameter domain,
   `@Always` / `@ActionConstraint` step predicates taking
   `before: BeforeState`, `@Variant` / `@Via` beside a temporal
   tag, `@Refines`, and `@Model(symmetric: User.self)` for
   interchangeable enum cases (a nested enum takes `@Symmetric`
   beside its `@ModelEnum` instead, since the attribute argument
   cannot name a type nested in the struct it annotates).
   Predicate tags also go on a
   computed `Bool` property (`@Invariant`, `@Eventually`,
   `@Constraint`, ...), where the derived operator carries the
   tag, as the source frontend's doc-comment tag on the same
   property does; a tag in a place it cannot mean anything (on
   a stored property, `@Always` on a computed property) is a
   macro diagnostic naming the placement, never silently
   ignored. A stored property's initial expression in the model
   subset is the model's (`let limit = 1 + 1` is
   `limit == 1 + 1`); one outside it (a global constant, string
   interpolation) keeps its concrete Swift value, which is
   fixed before the model runs.

   Generating DSL code rather than IR directly is deliberate: the
   Swift compiler type-checks the generated construction, so a
   model that does not type-check as a DSL model does not compile,
   and the checker/codegen path is shared unchanged. Declaration
   order is passed as the components' `line:`, because generated
   code shares one `#line` and analysis orders operators by line;
   without it, operator order in the generated TLA+ would be
   nondeterministic. The equivalence tests are the same contract
   as the DSL's: counter, the struct counter with a computed
   property, the dictionary bank, the fair job, the view, the
   symmetric users, a bounded deposit, and a queue with locals
   and branches generate byte-identical TLA+ and identical check
   results to the source frontend (`Tests/TLASwiftTests/MacroTests.swift`),
   plus macro-expansion and diagnostic tests.

   Its constraints differ in kind from the other two. A macro
   sees syntax only, with no type information beyond annotation
   spellings, so the supported syntax is the model subset and
   anything outside it — value-binding switch
   patterns, recursive helpers, force unwrap, string
   interpolation — is a macro diagnostic at the
   offending syntax, never a silent misreading. Annotated code
   must be valid Swift, which forces one spelling difference: a
   dictionary read carries the `default:` Swift requires
   (`balances[from, default: 0]`), and the macro drops the
   default because the model dictionary is total over its key
   domain; the source frontend, parsing its own subset, accepts
   the bare spelling. The target code must import
   TLASwiftMacros (the declaration product, which re-exports
   the TLASwift core) and carry the annotations. Importing it
   is what pulls the SwiftSyntax macro plugin (604.0.0, the
   toolchain's major version; the first plugin build is
   minutes on a small VM) into a build: since the
   eighty-seventh slice the declarations live in their own
   target and the core library, the DSL, and the CLI have no
   macro dependency, so source/DSL-only consumers never build
   SwiftSyntax. Since the eighty-eighth slice the core
   also has no Foundation dependency on WASI (locks, path
   and string trimming, environment/executable lookup, and
   the JSON/Toolbox file corners are stdlib/POSIX
   equivalents in `Platform.swift`; worker threads and
   the SMT subprocess import Foundation only off WASI),
   which shrank the stripped Wasm spike module from
   ~58 MB to ~12 MB (~3.5 MB gzipped). This is a
   library-integration story rather
   than the zero-setup
   `tla file.swift` CLI story. The priority decided on
   2026-12-20 was source-frontend parity first, then the DSL,
   then macros, all over the same IR.

### Frontend parity (audited in the seventy-eighth slice)

The three frontends cover the same model subset; the audit
closed the remaining one-sided spellings (collection literal
terms and optional promotion in the DSL, record views and
computed-property predicate tags in the DSL and macros,
`@Bounded` list domains, `allCases` as a value, constant and
initial expressions in the macros, DSL lint, and the source
frontend's explicit `@invariant` tag, which the macros'
`@Invariant` and the DSL's `Invariant(derived)` already
spelled). What still differs, and why:

| Difference | Reason |
|---|---|
| A macro stored property's initial value cannot read another member (`var count = limit`) | Real Swift forbids it; source and DSL spell it. |
| Dictionary reads in macros need `default:` | Real Swift requires it; the model dictionary is total, so the macro drops the default. |
| Multiple `if` / `guard` conditions: source/macros spell them (`if open, let value = pending, value > 0`), the DSL writes nested `If` / `IfLet` and several `Guard`s | Statement-builder shape, not semantics; the nested form is what the spelling lowers to. |
| Statement bodies in predicates/helpers: source/macros write `return` in branches, the DSL writes `Return(value)` and a `Guard` else that returns | Statement-builder shape, not semantics; analysis desugars both to the same conditional expression. |
| Dictionary parameters, floating point | Outside the model subset in every frontend, each a clear error. |
| Tuples wider than four elements: source spells them, DSL/macros diagnose them | The DSL wrapper types (`Tuple1`...`Tuple4`) bound the arity; the source record lowering does not. |

A `struct` that holds state and actions as stored properties and methods
is an extension of the source frontend that desugars into the IR — not a
third representation (see "Locals, helpers, computed properties, for-in,
and struct sugar" below). The same goes for any other surface syntax:
new spellings lower to the IR, they do not grow parallel semantics.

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
| an `enum` | every case | `{"alice", "bob"}` |
| `T?` | nil, plus `T`'s values | `{Null} \cup -3..3` for `Int?` |
| `[T]` | every array up to 3 long (15 for `[Bool]`, 400 for `[Int]`) | `UNION {[1..length_xs -> (BOOLEAN)] : length_xs \in 0..3}` for `[Bool]` |
| `Set<T>` | every subset, when that is at most 1024 subsets | `SUBSET {"alice", "bob"}` |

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
(`amount: 0 | 5 | 100`). Swift has no literal union types; the source
frontend's spelling is an `enum`:

```swift
enum Account { case alice, bob }

func transfer(from: Account, to: Account, amount: Int) { ... }
```

A parameter of enum type ranges over exactly the cases — no more, unlike
a `String` parameter, which also tries `""`, `"a"`, and `"b"`. That is
the distinction a guard (below) cannot make: a guard says "any caller
may pass this, and the action refuses it", while the enum says "callers
only ever pass these". The bank-transfer examples show why it matters.

Cases are strings in TLA+, as tla-ts prints a literal union:
`\E from \in {"alice", "bob"} : transfer(from, ...)`, and a case literal
prints as `"alice"`. Traces stay Swift-like: `transfer(from: .alice,
amount: -3)`. Enum state variables and constants work the same way
(`var owner: Account = .alice`); `.alice` needs an expected type, as in
Swift, and `Account.alice` is always available. Raw values are a
semantic error. (In the DSL frontend the same narrowing is a
`ModelEnum` conformance — an enum's `allCases` are the domain —
over the same IR.)

Associated values are part of the domain too (slice 94):

```swift
enum Status { case idle; case failed(code: Int) }

var status: Status = .idle
func fail(code: Int) {
    if status == .idle { status = .failed(code: code) }
}
func recover() {
    switch status {
    case .idle: lastCode = 0
    case .failed(let code):
        lastCode = code
        status = .idle
    }
}
func report(next: Status) { status = next }
```

A payload ranges over its type's bounds-table domain (an `Int`
payload over `-3...3`), so a parameter of the enum type ranges
over every case/payload combination, and `@bounded` / `Param(in:)`
narrow that as usual (`@bounded next [.idle, .failed(code: 5)]`).
In TLA+ every case of a payload enum is a record carrying the
tag and the payload fields (`[tag |-> "failed", code |-> 3]`,
`[tag |-> "idle"]` for a plain case; an unlabeled payload's
field is `arg1`, `arg2`, ...), so the parameter domain prints
as the union of the plain cases' tag record set and each
payload case's record set
(`[tag: {"idle"}] \cup [tag: {"failed"}, code: -3..3]`). The
plain cases were strings until the hundred-sixth slice's real
TLC run showed TLC has no total test separating the shapes:
record-set membership errors on the string, STRING membership
errors on the record, and cross-shape equality errors, so one
enum prints in one shape family. (A plain-only enum's cases
stay strings.) Equality
distinguishes payloads. Switch binds payloads
(`case .failed(let code)`, `case let .failed(code)`,
`case .failed(_)`, literal payloads `case .failed(2)` matching
only that payload and not covering the case for
exhaustiveness); the binding guard is record-set membership
over the payload type's full set, so a state payload outside
the parameter bounds still matches, and the payload read is
guarded the same way so the untaken branch cannot error in
TLC. A payload that reaches its own enum (directly, through
another enum, or through a collection) would make the domain
infinite and is a semantic error, as are a payload labelled
`tag` (the record's tag field), a dictionary payload, a
payload case used without its payload, and `allCases` on a
payload enum (it is not `CaseIterable`, as in Swift).
`@symmetric` on a payload enum is a semantic error: a SYMMETRY
set permutes model values, and a record is not one; a payload
holding a symmetric enum's case permutes inside the payload.
The DSL spelling is `ModelPayloadEnum` (the case declaration
is written out, or generated by `@ModelEnum` in the macros
frontend, where the enum must be `Hashable`), construction is
`Term<Status>.case("failed", payloads: [EnumPayloadTerm("code", code)])`,
and a binding switch case is
`Case("failed", binding: "code", payload: status.term.payload("code", as: Int.self))`.
See `Examples/payload-enum.swift`.

An explicit domain is also spelled directly, as the DSL's
`Param(..., in:)` and the macros' `@Bounded` spell it: a
`@bounded` doc-comment tag above the action, once per parameter,
combinable with `@fair` / `@strongFair`:

```swift
/// @bounded amount 1...2
func deposit(amount: Int) { ... }

/// @bounded amount [0, 5, 100]
func deposit(amount: Int) { ... }
```

The domain is a closed integer range (an `Int` parameter only)
or a list of values of the parameter's type -- enum cases,
strings, collections -- either reading the model's constants
(`1...limit + 1`), never its state. It lands on the same
explicit domain in the IR, so `Next` and the fairness
quantification range over exactly the values written
(`\E amount \in {0, 5, 100} : deposit(amount)`), reaching
outside the Int bounds as tla-ts's `0 | 5 | 100` does. The
default bounds table is untouched: no tag, no narrowing, so
the tla-ts contract is the default and the tag is the opt-in
the other frontends already had. A tag naming no parameter,
bounding one twice, holding a value of the wrong type, a
reversed or half-open range, or sitting above anything but an
action is a semantic error. An explicit domain also narrows a
wide `Set<T>` parameter past the subset cap, which counts the
written domain instead. `Examples/bounded-deposit.swift`
exhausts 4 states.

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

## Switch

A `switch` in an action is a choice of execution paths, exactly like
`if` / `else`: each case becomes a path whose enabling condition is
`subject = pattern` (several patterns disjoin), and `default` is the
negation of every other pattern. Guards before the switch and inside a
case compose with the case condition by conjunction, and a bare `return`
in a case ends that path.

```swift
switch from {
case .alice:
    guard amount <= alice else { return }
    alice -= amount
case .bob:
    guard amount <= bob else { return }
    bob -= amount
}
```

Exhaustiveness follows the Swift compiler: an enum or Bool switch must
cover every value or have a `default`; an Int or String switch requires
a `default`. Patterns are literals, enum cases, and constants.
`fallthrough`, `where` clauses, and value-binding patterns
(`case let value`) are clear errors, not silent miscompilations.

## Dictionaries

A dictionary state variable is a total function over a finite key
domain:

```swift
enum Account { case alice, bob }
var balances: [Account: Int] = [.alice: 2, .bob: 2]

func transfer(from: Account, to: Account, amount: Int) {
    if balances[from] < amount { return }
    balances[from] -= amount
    balances[to] += amount
}
```

The key domain is the enum's cases, or — for String keys — the keys of
the initial value. An enum-keyed dictionary must initialise every case
exactly once; an unknown literal key, and a dynamic String key (whose
domain `{"", "a", "b"}` is not a subset of the dictionary's keys), are
semantic errors. That totality is what makes the checker sound here:
every read has a value, in every state, for every argument.

Deviation from Swift, deliberate: subscript reads the value type, not
an Optional, and `balances[from] -= amount` is accepted. Real Swift
would require `balances[from, default: 0] -= amount`, because a Swift
dictionary may not contain the key. A model dictionary always does —
that is the point of the key domain — and the spelling matches tla-ts's
`balances[from]`. If this deviation ever misleads, the fix is a
`default:` spelling in the subset, not partial functions in the IR.

In TLA+ a dictionary is a function, printed as a record when the keys
are identifier-like, exactly as tla-ts prints a TypeScript object:
`Init == balances = [alice |-> 2, bob |-> 2]`. An update is `EXCEPT`:
`balances' = [balances EXCEPT ![from] = balances[from] - amount]`.
Sequential writes nest (`balances[to] += amount` after the first write
reads the updated dictionary, which matters when `from == to`).
Non-identifier String keys print as a `CASE` function over the key set,
since they cannot be record fields. Traces stay Swift-like:
`balances = [.alice: 5, .bob: -1]`.

Dictionary parameters are not supported yet: their domain would be
every combination of values, which explodes exactly as tla-ts's
1,000,000-argument-list cap guards against. Nested dictionaries and
dictionary iteration are likewise TODO items, not silent gaps.

## Optionals

An optional is nil plus a wrapped value, as tla-ts's `number | null`:

```swift
var pending: Int? = nil

func submit(amount: Int) {
    guard pending == nil else { return }
    pending = amount
}

func process() {
    guard let value = pending else { return }
    processed = value
    pending = nil
}
```

In TLA+, nil is the model value `Null` — the same representation
tla-ts uses (`null` prints as `Null` in its traces) — and a module that
uses optionals declares `CONSTANTS Null`; a TLC `.cfg` assigns
`CONSTANTS Null = Null`. A parameter `amount: Int?` ranges over nil
plus the Int bounds (`\E amount \in {Null} \cup -3..3`), because a
union with null adds null to the domain. Assignment promotes
(`pending = 3`), comparison promotes (`pending == 3`, `pending == nil`),
and `if let` / `guard let` bind the unwrapped value as an enabling
condition plus a substitution, so no new IR concept was needed.
`pending ?? 0` prints as `IF pending = Null THEN 0 ELSE pending`.

Force unwrap `pending!` is a parse error. A model that can crash is a
model whose crash the checker would have to report as a state; refusing
the spelling keeps every reachable state a value. Arithmetic on an
optional without unwrapping is a semantic error, as in Swift.

## Arrays and sets

An array is a TLA+ sequence and a set is a TLA+ set:

```swift
enum Item { case a, b }
var queue: [Item] = []
var received: [Item] = []

func produce(item: Item) {
    guard queue.count < 2 else { return }
    queue.append(item)
}

func consume() {
    guard let head = queue.first else { return }
    received.append(head)
    queue.removeFirst()
}
```

`append` is `Append`, `removeFirst()` is `Tail`, an unwrapped
`queue.first` is `Head`, `queue.count` is `Len`, `queue.isEmpty` is
`queue = <<>>`, and a subscript `queue[i]` is `queue[i + 1]` (TLA+
sequences are 1-based); a subscript write is `EXCEPT` as with
dictionaries. A set literal is written as Swift writes it (`[.a, .b]`,
`[]` for empty) and prints as a TLA+ set; `insert` is `\cup {x}`,
`remove` is `\ {x}`, `contains` is `\in`, `count` is `Cardinality`.
Set values are kept in canonical order, so states that differ only in
insertion order are the same state. The mutating calls are statements
only: `removeFirst()`'s return value is not supported (read
`queue.first` first, as above), and neither are nested collections.

An array parameter ranges over every array up to 3 long — the tla-ts
bound for `T[]`, printed in `Next` in its frame shape
(`UNION {[1..length_xs -> (BOOLEAN)] : length_xs \in 0..3}`) — and a
set parameter over every subset when that is at most 1024 subsets.
An action whose argument combinations exceed 1,000,000 is a semantic
error; tla-ts skips such a function and reports the skip, and matching
that report (instead of refusing) is a TODO item.

## Locals, helpers, computed properties, for-in, and struct sugar

Ordinary Swift model code factors values out, and the source frontend
follows it without growing the IR:

- **Local bindings** (`let fee = amount + 1`, `var running = amount`)
  are substituted into the path's guards and assignments, so sequential
  semantics hold and no local ever reaches the IR. A local must not
  shadow a top-level declaration, a parameter, or an earlier local —
  the same rule as parameters and `if let` bindings, for the same
  reason: after substitution there is no scope for a shadow to live
  in. A binding declared in a branch is out of scope after it.
- **Pure helpers** (`func fee(for amount: Int) -> Int`) read only their
  arguments and constants. In tla-ts a non-exported function is a
  helper that runs only when an exported function calls it; here the
  helper is emitted as a TLA+ operator (`fee(amount) == ...`) rather
  than inlined, which keeps the module readable and the meaning the
  same. Helpers may call helpers (mutual calls included); recursion,
  direct or mutual, is a semantic error, because a TLA+ operator
  cannot call itself and an unbounded recursion has no finite model
  meaning. A `-> Bool` function *with* parameters is a helper; without
  parameters it remains an invariant, as before. Argument labels are
  checked against the declaration.
- **Computed properties** (`var total: Int { balances[.alice] +
  balances[.bob] }`) are derived operators that read state, referenced
  from actions, invariants, and other computed properties; cycles are
  an error. A computed `Bool` is not an invariant by itself: declaring
  `var small: Bool { count < 3 }` states a derived value, and an
  invariant function referencing it is what asserts it. Silently
  promoting it to a proof obligation would check something the Swift
  code never stated. (An invariant that something else references is
  emitted before `Init` so every use follows its definition; an
  unreferenced invariant keeps its place after `Spec`, as in the
  tla-ts README shape.)
- **Branching in a pure body** is the ternary operator
  (`amount > 0 ? 1 : 0`, printed `IF amount > 0 THEN 1 ELSE 0`).
  `if` / `switch` / `for` statements in a helper, computed property,
  or invariant are not supported yet; local bindings plus one
  returned expression is the shape.
- **`for` loops** unroll over a finite sequence evaluated once, before
  the body runs, as in Swift: `Account.allCases`, an array or set
  literal, or a static range. Iterating a *dynamic set* branches over
  every iteration order, with the set snapshotted at loop entry:
  Swift leaves set iteration order unspecified, so checking one order
  could miss a violation another order reaches, and a model checker
  must not silently pick the convenient order. That branching is only
  feasible for a small element domain (at most 4 values), so larger
  domains are a clear error. Iterating a *dynamic array* unrolls by
  index against the entry snapshot, capped at 100 iterations as a
  `while` loop is (ninety-third slice below): a longer array traps
  instead of silently truncating. Dictionary iteration still waits
  (iterate the key enum's `allCases` and subscript instead).
- **Struct sugar**: one top-level `struct`, plus enum declarations,
  desugars to exactly the declarations the top-level spelling would
  produce — stored properties are state (initial values are `Init`),
  `mutating` methods are actions, computed properties and `-> Bool`
  methods are as above, `self.` is accepted, and access control is
  accepted and ignored. An enum may be nested in the struct
  (`enum Phase { ... }` inside `struct Job`), spelled plainly
  (`Phase`, `Phase.running`) or qualified (`Job.Phase`,
  `Job.Phase.running`, `Job.Phase.allCases`) wherever a top-level
  enum is; the IR names enums flatly, so a nested enum and a
  top-level enum of the same name are one name declared twice,
  and the generated module is the top-level spelling's. A struct
  may likewise be nested in the model struct (or in another nested
  struct) and held as state through a stored property of that type;
  the eighty-fifth slice below is the full account. A method that assigns to a stored property
  without `mutating` is an error, as the Swift compiler would insist.
  Several top-level structs and mixing a struct with top-level
  state or functions are clear errors: several model objects are a
  composition story the IR does not have yet. The equivalence test is
  literal: the struct counter and the top-level counter generate
  byte-identical TLA+.

## Crashes

A trap is a check failure, not a disabled action. An out-of-bounds
subscript, `removeFirst()` on an empty array, and integer overflow
fail the check with the trace to the crashing call, mirroring tla-ts,
where an engine-raised error (`TypeError`, `RangeError`, ...) fails
the run and shows how it was reached. The alternative — treating the
action as disabled where it would trap — would silently let a buggy
model pass, which is exactly what the checker exists to prevent.
Writing the safe version is the guard idiom: `guard !queue.isEmpty
else { return }`, or a short-circuit condition
(`!queue.isEmpty && queue[0] == 1` reads the subscript only when it is
in bounds, in the checker and in TLC's left-to-right `/\`).

The generated TLA+ does not encode the trap: `Tail(<<>>)` and
`queue[1]` on an empty sequence are errors in TLC too, so the module
and the checker agree that the model is wrong there, and the checker
reports it first with a Swift-level message and trace.

Division and remainder follow Swift, not TLA+: `/` truncates toward
zero and `%` takes the dividend's sign (`-7 / 2` is `-3`, `-7 % 2`
is `-1`), and a zero divisor is a crash like any other trap. TLA+'s
`\div` and `%` floor, so generation emits a correction — when the
flooring remainder is nonzero and the signs disagree, the
truncating quotient is one more and the truncating remainder is the
flooring remainder minus the divisor. The generated module does not
encode the zero-divisor trap (`\div` by zero is undefined in TLA+),
so there the checker is the only guard. `Double` / `Float` and
floating-point literals are clear errors: tla-ts's `number` is
bounded integers, and mapping to TLA+ Reals is a later decision.

## Temporal properties, fairness, constraints, deadlock

Tags are doc comments, the Swift spelling of tla-ts's JSDoc tags:
`/// @eventually` immediately above the declaration it annotates
(block doc comments work too). The attribute spelling is left to the
macros frontend, where `@Fair` can be checked by the compiler. An
unknown tag, a tag in the wrong place, or a tag detached from its
declaration by a blank line is a semantic error: a typo must not
silently become prose. Ordinary `//` comments are always prose.

- `@eventually`, `@alwaysEventually`, `@eventuallyAlways`, and
  `@leadsTo other` annotate a Bool predicate without parameters (a
  function or a computed property). The predicate is an operator in
  the IR and in TLA+ (`finishes == status = "done"`); the property is
  a separate definition over it (`finishesProperty == <>finishes`,
  `[]<>P`, `<>[]P`, `P ~> Q`). It is not also an invariant. The
  `@leadsTo` target is another parameterless Bool predicate — a
  computed property is the spelling for a predicate that is neither
  an invariant nor a property of its own, where tla-ts uses a
  non-exported helper.
- `@fair` / `@strongFair` annotate an action and become
  `WF_vars` / `SF_vars` conjuncts in `Spec`. Fairness is per argument
  instance, as tla-ts prints it
  (`\A amount \in -3..3 : WF_vars(deposit(amount))`): each call shape
  is fair on its own, so `set(to: 2)` cannot be skipped forever while
  it stays enabled. Only steps that change a variable count as
  enabled or taken, as in `WF_vars` / `SF_vars` — an action that
  assigns a variable its current value is a stuttering step and
  fairness does not force progress through it.
- `@constraint` annotates a Bool predicate and cuts the search, as
  in tla-ts: a state where it is false is not explored and
  invariants are not checked there, so a bug past the constraint is
  outside the search. The initial state is explored and checked even
  if the constraint fails there, but the search does not go past it.
  In TLA+ it is recorded as a `\* CONSTRAINT name` comment: in TLC it
  is a `.cfg` entry, and the TLA+ frontend reads the comment back as
  one (see "The TLA+ frontend" below). Combining
  `@constraint` with liveness cuts executions at the boundary, which
  can make a property pass vacuously; that is the model's promise to
  keep, as it is in TLC.
- `@always` is a rule about steps, and `@actionConstraint` prunes
  transitions. Both take the state before the step as one parameter
  whose type is a labelled tuple of state variables —
  `func neverDecreases(before: (count: Int)) -> Bool { count >= before.count }`
  — mirroring tla-ts's `(before: { count: number }) => ...`. The
  tuple spelling is real Swift, so the compiler type-checks a model
  file that is also compiled; the fields listed are exactly the
  variables read (a subset is fine, as in tla-ts), each spelled with
  its type, which analysis checks against the variable. Plain names
  read the after state. `@always` requires the parameter (without
  it, tla-ts says to remove the tag: a parameterless predicate is
  already checked in every state); `@actionConstraint` may omit it
  and read only the after state. Neither combines with another tag,
  and neither can be referenced as a state predicate.
  `@always` is the TLA+ action property `[][P]_vars` (tla-ts's frame
  shape; `P` primes the after-state variables, expanding computed
  properties, since `total'` is not an operator), so a step that
  changes no variable is exempt, stuttering included. It is safety:
  checked on each transition during the search, reported as its own
  result case before deadlock and liveness, and a bound that cuts
  the search is the ordinary bounded result. A transition pruned by
  `@actionConstraint`, or cut by `@constraint`, is not checked: it
  is not a step of the searched model, the same promise
  `@constraint` already makes for invariants.
  `@actionConstraint` is TLC's `ACTION_CONSTRAINT`, recorded as a
  comment like `@constraint` and read back by the TLA+ frontend. A pruned
  transition is not enabled — it does not count against deadlock,
  and fairness does not force it — which is the difference from
  `@constraint`, whose cut successors still leave the action
  enabled.
- Deadlock — a state where no action can run — is not reported by
  default, matching tla-ts for a source file (`-checkDeadlock` opts
  in; the API is `checkDeadlock: true`). A job that reaches `done`
  terminates intentionally and relies on that default; there is no
  separate "allowed to stop" marker to write. A state whose only
  successors are cut by a constraint is not a deadlock: the action
  is still enabled in the model. The CLI exit code for deadlock and
  for a temporal violation is 1, in this CLI's small exit-code
  scheme; tla-ts/TLC's distinct codes (11 deadlock, 13 liveness) are
  a CLI-parity TODO item.

Checking is over the explored graph, stuttering included: an
execution may stay in one state forever unless fairness rules that
out. A violated property returns a lasso — a prefix trace, then
`Back to state N` with the loop-closing call, or a `Stuttering`
step. The choice among counterexamples is search order, not
semantics (for the stalled job, tla-ts reports stuttering in
`running`; tla-swift reports the shorter stuttering in `queued`).
Order of reporting is fixed: an invariant violation or crash found
during the search first, then deadlock (when asked for, as tla-ts
reports it before liveness), then temporal properties in tag order.
If the state bound cuts the search off, liveness is undecided —
reported as its own result case, never as a proof — because a
partial graph says nothing about whole executions.

## The TLA+ frontend

The third frontend is TLA+ itself: a `.tla` module (plus its `.cfg`)
is parsed and lowered to the same common IR, so the checker, liveness
analysis, and traces are shared with the Swift source frontend. This
is the SANY/TLC entry point, scoped to the generated module shape
plus typical hand-written specs; everything outside the scope is a
clear error with a line number, recorded in TODO.md.

Design decisions:

- **One predicate solver serves `ENABLED`, `Init`, and relational
  `Next`** (`PredicateSolver.swift`). A predicate is solved for
  target variables — the primed variables of an action, or the
  plain variables of `Init` — by enumerating candidate values from
  the finite domains its constraints determine and testing the
  whole predicate on each candidate. The semantics is the logical
  one: `ENABLED A` is the existential over primed variables, so
  conjunct order does not matter (`ENABLED (x' > 0 /\\ x' = 1)` is
  true here where TLC's left-to-right evaluation fails reading
  `x'` before its assignment; that evaluation-order quirk is a
  documented deviation, not copied). Domains are inferred from the
  conjunction spine and from generators reached through
  disjunction, existential quantification, `IF`/`CASE`, and
  `<<A>>_vars` / `[A]_vars`:
  - an equality `x' = e` (or `x = e` in `Init`) where `e` reads no
    target, or reads targets already fixed by other conjuncts
    (`x' = x + 1 /\\ y' >= x' /\\ y' <= x' + 1` bounds `y'`);
  - a membership `x' \\in S` / subset `x' \\subseteq S` for a finite
    `S` (`S` may itself read other primed variables:
    `y' \\in 1..2 /\\ x' \\in 1..y'`), with `SUBSET` capped at 20
    elements;
  - two-sided integer bounds (`x' > x /\\ x' <= 3`, either
    spelling, bounds may read the current state);
  - `UNCHANGED x` / `UNCHANGED vars`, including through an
    operator parameter (`Op(p) == UNCHANGED p`, `Next == Op(x)`).
  Prime distributes over expressions: `<<x, y>>'`, `C'` for a
  constant `C`, and `Inc(x)'` read next-state values. Candidate
  enumeration is capped at 1,000,000 combinations. A variable no
  constraint determines finitely — unconstrained, one-sided bounds
  only, or ranging over `Nat` / `Int` / `STRING` / `Seq(S)` — is a
  clear error naming the variable, never a guess or an unbounded
  search. A membership in an infinite set is only an error when
  enumeration actually needs it: `x' = 1 /\\ x' \\in Nat` is true.
- **`ENABLED A` is an expression**: usable in invariants,
  properties, and action guards (`Next == A \\/ (~ENABLED A /\\
  x' = x)`), including `ENABLED [Next]_vars` and
  `ENABLED <<Next>>_vars` (the diamond additionally requires the
  subscript to change; `[FALSE]_x` is enabled by stuttering). A
  non-Boolean operand crashes, as in TLC. Inside a step predicate
  (`@always` / action property), plain variables in `ENABLED` read
  the before state.
- **Transitions are constructed, then solved where relational.**
  `Next` is a disjunction of actions (named operators, calls, or
  inline conjunctions), an action may sit under an existential
  over a finite constant domain (`\\E r \\in RM : Prepare(r)`), and
  each path through an action is a conjunction of guards, primed
  equalities `x' = e`, `UNCHANGED`, and relational conjuncts
  constraining primed variables (`x' > x /\\ x' <= 3`,
  `x' \\in S`, `<<A>>_x` as a whole `Next`). Disjunctions and `IF`
  inside an action split into paths; the relational conjuncts of a
  path are handed to the predicate solver with the assignments and
  `UNCHANGED` list, and every complete solution is a successor. A
  variable neither assigned, `UNCHANGED`, nor finitely determined
  by the constraints is an error naming the variable, checked at
  lowering time where the shape allows. A state-dependent binder
  domain is still an error: the checker needs the action's
  argument domain up front, as it does for Swift parameters. A
  binder domain may depend on an earlier binder (`\\E fork \\in
  {Left(seat), Right(seat)}` under `\\E seat \\in Seats`): the
  parameter ranges over the union of its domains and a membership
  guard restores the exact domain per combination, and a
  disjunction under `Next`'s binders distributes into separate
  actions.
- **`Init` enumerates every initial state it determines**:
  disjunction, quantification, `CASE`, implication, membership
  (`x \\in 1..3`), dependent variables (`x \\in 1..3 /\\ y = 2*x`),
  and two-sided bounds all enumerate, in domain order, deduplicated.
  Each initial state is checked as it is generated, so a violation
  in a later initial state reports that state. An unconstrained or
  infinitely-ranging variable, and an `Init` no state satisfies,
  are clear semantic errors. Primed variables in `Init` (outside
  `ENABLED`) are rejected.
- **The `.cfg` is TLC's**, scoped: `SPECIFICATION` or `INIT`/`NEXT`,
  `INVARIANT(S)`, `PROPERTY`/`PROPERTIES`, `CONSTRAINT(S)`,
  `ACTION_CONSTRAINT(S)`, `CONSTANTS` assignments, `CHECK_DEADLOCK`.
  Undeclared names in a `CONSTANTS` value are model values, as in TLC.
  `POSTCONDITION` runs after the search with no state, whatever
  the outcome: a false postcondition is its own result only when
  the search found nothing worse, an evaluation failure (reading
  a variable, dividing by zero) is a crash, and `CounterExample`
  is readable there. `SYMMETRY` and `VIEW` are state-identity
  reduction (seventeenth slice); `ALIAS` is display-only
  (nineteenth slice, below); constant overrides (`<-`) are a
  clear error. With a `.cfg`, every declared
  constant must be assigned.
- **Without a `.cfg`, checks are inferred** — a deliberate deviation
  from TLC, which checks nothing, so that generated modules
  round-trip and `tla Counter.tla` does something useful: the
  specification comes from `Spec` or `Init`/`Next`, fairness and
  temporal conjuncts of `Spec` are honoured, the generated
  `\* PROPERTY` / `\* CONSTRAINT` / `\* ACTION_CONSTRAINT` /
  `\* VIEW` / `\* SYMMETRY` comments and temporal definitions
  become properties and
  constraints, and unreferenced parameterless Bool definitions that
  evaluate to a Bool in the initial state become invariants.
  Constants become model values of their own name (the generated
  `CONSTANTS Null`); a constant used as a binder domain needs a
  `.cfg` assignment and says so. Deadlock stays off unless
  `-checkDeadlock` or `CHECK_DEADLOCK TRUE`, matching the Swift
  input default rather than TLC's on-by-default.
- **Properties** are recognised in the shapes the checker knows:
  `<>P`, `[]<>P`, `<>[]P`, `P ~> Q`, `[][A]_vars` action properties,
  and `[]P` / a bare state predicate as an invariant. Fairness
  `WF_vars(A)` / `SF_vars(A)`, optionally quantified over the
  action's argument domain, maps to the extracted action of that
  name; fairness for a single argument instance is an error.
- **Standard modules** Integers, Naturals, Sequences, FiniteSets,
  and TLC are built in (`Len`, `Head`, `Tail`, `Append`, `SubSeq`,
  `Cardinality`, `IsFiniteSet`, `PrintT`, `Assert`, `BOOLEAN`).
  `Nat`, `Int`, `STRING`, and `Seq(S)` are values (sixteenth
  slice, below); enumerating them is a clear error. `INSTANCE`
  of a standard or inner module expands in place (nineteenth
  slice); other `EXTENDS` and theorems/proofs are errors.
  There is no level
  checking: a primed variable in an invariant evaluates against the
  same state instead of being rejected, which is a known gap.
- **Diagnostics differ from SANY**: errors carry a 1-based line
  number and tla-swift's own wording, with no column, source snippet,
  or error code. The scope/arity validation is a small substitute
  for SANY's semantic analysis, not a replica.
- **Round-trip is the contract**: every Swift example, compiled and
  parsed back, checks with the same verdict and explored-state count
  as the direct Swift check. The generated comments for properties
  and constraints exist precisely so this holds without a `.cfg`.


## Standard modules beyond the core five (thirteenth slice)

`TLCExt`, `Json`, `Bags`, `Randomization` (and the internal
`_Possible` / `_JsonTrace`) are built in, scoped to the operators
the corpus uses. Decisions worth recording:

- **Registers are run-global**, as in TLC: `TLCGet`/`TLCSet`
  (numbered and `s:` named), the statistic keys (`level`,
  `distinct`, `generated`, `initial`, `diameter`, `queue`,
  `worker`, `stats`, `all:named`), `Trace`, and `CounterExample`
  describe the current run, and checks are serialized so
  concurrent runs cannot corrupt each other. `level` is 1 in an
  initial state, +1 per step, 0 in a postcondition.
- **`AssertError` matches TLC's exact messages** where the corpus
  pins them (`The second argument of \\div is 0.`); the
  `TLCGet(99)` failure keeps TLC's wrapped wording, so the bare
  message does not match, as in TLC.
- **`TLCFP` is a value-only fingerprint** (a tuple and the equal
  function, a range and the equal set, share one), but TLC's
  exact polynomial and pinned values are not reproduced.
- **Typed model values** (`T_a` vs `U_a`) cannot be compared
  across types; the comparison is an evaluation failure.
- **Json** follows Json.tla: a function on `1..n` is an array,
  any other function an object (string keys bare, other keys via
  `ToString`), a set an array in canonical order, a record an
  object, a model value its name. Infinite sets fail instead of
  enumerating. Serialize writes real files (creating parent
  directories); deserialize yields records/tuples, 32-bit
  integers only, and `null` fails.
- **Randomization is deterministic**: `RandomSubset`,
  `RandomSetOfSubsets`, and `RandomElement` pick the canonical
  first choice instead of TLC's seeded RNG. A model may only
  rely on properties that hold for every choice; the validation
  failures (negative, too large, infinite) match TLC's.
- **`PickSuccessor`** skips its guard for an already-seen
  successor, as in TLC; a false guard would prompt on stdin,
  which a checker run does not have, so it fails.
- The `BagOfAll` TLC bug the corpus itself flags as wrong
  (a literal-only mapping body) is **not** reproduced; the
  correct behavior counts as a verdict difference there.

## Execution stack

Parsing, lowering, and evaluation recurse over expression depth
with large debug frames; on macOS a few dozen nested
`evaluate`/`validate` frames overflowed the small
cooperative-thread stack (SIGBUS in Swift Testing, and the same
crash reproduces on Linux at a few thousand conjuncts). Rather
than rewriting every recursive walk iteratively — and waiting for
the next recursive path to reintroduce the crash — the public
entry points (`compile`, `check`, `checkTLA`) run their whole
pipeline on a dedicated thread with a 512 MiB stack (virtual,
committed as touched). The API stays synchronous, errors
propagate unchanged, and the run-global TLC lock is taken inside
the worker, so concurrent checks serialise as before. Regression
tests (`StackTests`) pin depths that crashed the old code.

## Infinite sets as values; invariant/constraint order (sixteenth slice)

`Nat`, `Int`, `STRING`, `Seq(S)`, and structural sets over them
(`SUBSET S`, `[S -> T]`, record sets, `\X`, `\cup`, `\cap`, `\`,
`UNION`) are symbolic values (`Value.infiniteSet`), following TLC's
overridden-value semantics as the corpus pins it:

- **Equality only within a kind.** `Nat = Nat`, `Nat # Int`,
  `Seq({1}) = Seq({1})`, and `[Nat -> Nat] = [Nat -> Nat]` decide
  by parts; `Seq({1}) = Nat`, `Seq({1}) = {}`, and `Nat = 1` are
  evaluation failures. `Seq({})` is the finite `{<<>>}`; `[{} -> T]`
  is the singleton empty function and `[S -> {}]` is empty, even
  over `Nat`. In canonical set order `Nat` sorts before `Int`
  (`CHOOSE s \in {Int, Nat} : TRUE` is `Nat`).
- **Membership and inclusion without enumeration**, including
  through a variable holding an infinite set. A wrong-typed element
  (`"a" \in Nat`, `TRUE \in Int`, `1 \in STRING`) is an evaluation
  failure, as in TLC; a model value is simply not a member. Union
  membership consults an enumerated side first, so
  `1 \in Nat \cup {"a"}` fails on the string. Intersection and
  difference with a finite side enumerate that side
  (`Nat \cap {1, 2}` is `{1, 2}`, `Nat \ Nat` is `{}`).
  `Cardinality` of an infinite set fails; `IsFiniteSet` decides by
  value. Inclusion shapes TLC does not decide structurally are
  reported as not included rather than guessed — a deviation risk
  the corpus batch measures.
- **A state containing an infinite set cannot be fingerprinted**:
  `Init == x = Nat` and `Next == x' = Nat` are evaluation
  failures, as in TLC, including nested (`x = {Nat}`).

Checker evaluation order now matches TLC's, which the corpus
constraint cases pin down:

- **Invariants are checked on every generated state**, initial or
  successor, *before* state/action constraints exclude it. A
  constraint therefore does not shield an invariant: with
  `CONSTRAINT count < 3` and invariant `count # 3`, the generated
  `count = 3` successor violates. (This changed three earlier
  tests that encoded the opposite order.)
- **Excluded states are not distinct states**: an initial state a
  constraint excludes is invariant-checked but never added or
  counted; if all are excluded the search ends with 0 distinct.
- **State constraint before action constraint**: a false state
  constraint means the action constraint is not evaluated.
- **Excluded successors are not deadlock**: generating a successor
  that a constraint then excludes still counts as an enabled step
  for deadlock (but not for fairness or `@always`, which see only
  steps of the searched model).
- An invariant reading `TLCGet("level")` sees the generated
  state's level. One deliberate deviation: a successor already in
  the graph is not invariant-rechecked (it passed when first
  generated), where TLC rechecks excluded states it regenerates —
  observable only through side effects such as `PrintT`, and kept
  for benchmark performance.

## VIEW and SYMMETRY (seventeenth slice)

State identity — what "distinct state" means — is configurable,
exactly as in TLC:

- **VIEW** (`.cfg VIEW name`, Swift `/// @view`): states are
  deduplicated by the view operator's value, not the concrete
  state. Invariants, actions, and constraints still evaluate on
  concrete states; only the first representative of each view
  value is admitted and explored. A generated successor (or
  initial state) whose view value was already seen counts as seen:
  its invariant and state constraint are *not* checked and it is
  not explored — the corpus `view` cases pin this (a successor
  violating the invariant but sharing the initial view value is a
  success with one distinct state). The transition still counts
  for deadlock, action constraints, `@always` step properties,
  fairness, and liveness edges, which run over the representative
  graph. A view that traps on a generated state is an evaluation
  failure with the behavior trace; a view holding an infinite set
  cannot be fingerprinted. Undefined view, view with parameters,
  and view naming a constant are config errors, in TLC's shapes.
- **SYMMETRY** (`.cfg SYMMETRY name`, Swift `/// @symmetric` on an
  enum): the named operator must evaluate to a set of permutation
  functions over model values. A state's identity is the least of
  its permuted forms under a structural value order; permutation
  applies recursively through records, tuples/sequences, function
  domains and ranges, and sets, and leaves non-model values
  untouched. The permutations are applied *as given*, never
  composed: `Permutations({A,B}) \cup Permutations({C,D})` keeps
  two orbits, as the corpus pins. Merged successors behave as
  under VIEW (seen, unchecked, unexplored). Errors follow TLC:
  non-set symmetry, non-function elements, and permutations over
  integers are config errors. One deviation: string-valued
  permutations are accepted, because generated Swift enum cases
  print as strings and the generated module must round-trip; a
  hand-written `.cfg` over strings therefore also works here
  where TLC would reject it.
- **Both together**: the view value is canonicalized under the
  permutations (corpus `view_with_symmetry`).
- **Swift tags**: `@view` annotates a parameterless function or
  computed property of any return type (tla-ts requires non-Bool;
  a Bool view is a two-state projection and is allowed here), at
  most one per model. `@symmetric` annotates an enum declaration —
  the Swift analogue of tla-ts tagging a literal-union type alias —
  and several symmetric enums compose (their cases are disjoint,
  so the product group is the symmetry group). Misplaced or
  duplicate tags are semantic errors. Generated TLA+ prints the
  view definition with a `\* VIEW name` comment and, per symmetric
  enum, `<Enum>Symmetry == Permutations({u1, ...})` over
  model-value `CONSTANTS` (slice 27: real TLC rejects a
  `SYMMETRY` set over strings) with a
  `\* SYMMETRY <Enum>Symmetry` comment; the TLA+ frontend honours
  those comments only when no `.cfg` is present (with a `.cfg`,
  the cfg is authoritative, as in TLC).
- **Cost cap**: canonicalization is one permutation application
  per listed permutation per generated state, so the permutation
  count is capped at 10,000 (a symmetric enum of 8 cases is
  40,320 and is a clear error, not a slow search). `Permutations(S)`
  itself returns the set of permutation *functions* on `S`, as in
  TLC; an earlier slice returned sequences and a corpus-derived
  test pinned that — corrected in this slice.

## Verdict-difference sweep (eighteenth slice)

The 900-test corpus batch's 74 verdict differences were classified
by shape and the frequent patterns fixed with TLC's semantics
(Conformance/README.md has the table and the before/after rates;
62 tests gained, none regressed, 11 verdict differences remain).
What changed semantically:

- **32-bit integers**: TLC's checker arithmetic is signed 32-bit.
  Literals above 2^31-1 are rejected, and `+`, `-`, `*`, unary
  negation, `\div`/`%` at the boundary, and oversize `Cardinality`
  are evaluation failures (crashes with a trace), matching tla-ts.
  Deviation: TLC wraps `(-2^31) \div -1` (a flagged corpus bug);
  we report overflow instead of reproducing the wrap.
- **Incomparable values**: equality, membership search, and set
  normalization compare values as TLC's `compareTo` does, so
  `TRUE # 1`, `"a" \in {1, 2}`, and `Cardinality({1, "a"})` fail
  rather than returning FALSE. Comparison stops at the first
  difference (domains before values, tuple components in order),
  set enumerations search in source order, `UNION` tries smaller
  member sets first, and only `x_rest` model values are typed.
  Canonical order now compares sets/tuples/records by size first,
  which is also CHOOSE's order.
- **Laziness**: `EXCEPT` on a lazy function applies at the indexed
  key only, and an update outside the domain leaves the value
  unchanged (TLC warns); `DOMAIN` of a function constructor is
  its binder domain without evaluating the body; `\subseteq`
  decides per element and stops at the first miss; huge intervals
  (`1..2147483647`) are held by their bounds; operator arguments
  that fail only fail if the parameter is used (side effects such
  as `PrintT` in an unused argument still happen — a known
  approximation); a LET-bound or operator-defined function
  constructor applied at a point stays lazy.
- **Registers and standard edges**: `TLCGet("spec")` (variables
  and actions as sets of name records), `TLCGet("action")`, and
  unset `-D...` properties reading as their own text;
  `RandomSubset(1, {}) = {}`, strings as sequences for
  `Len`/`SubSeq` (with TLC's start checks), `Assert` evaluating
  its message eagerly, products flattening (`S \X T \X U` is a
  set of triples), and SANY semantic rejections (LAMBDA arity,
  expression for an operator parameter, RECURSIVE arity mismatch,
  `ENABLED` of a temporal formula). Prefix negation now has
  TLA+'s precedence 12: `-7 \div 2` is `-(7 \div 2) = -3`.
- **Remaining verdict differences (11)** are the recorded
  deliberate deviations (logical solver semantics vs TLC's
  conjunct order, four cases), flagged TLC bugs we do not
  reproduce (BagOfAll, div-wrap, tuple-filter extra components,
  ENABLED UNCHANGED operator), runtime-string CHOOSE ordering
  (needs string provenance), and two classification edges
  (implied-action error reporting, PrintT of an unassigned
  variable during Init generation).


## Nineteenth slice: parser/semantic gaps and unsupported shapes

The 900-batch failure list after the eighteenth slice was 59
parser/semantic gap, 25 unsupported feature, 11 verdict
difference, 1 timeout, 106 harness skips. Classified by shape
(Conformance/README.md has the table), the frequent ones were
INSTANCE (7), `Any` (8), `.cfg ALIAS` (8), unsatisfiable Init
(7), UNCHANGED of a general expression (6), recursive function
definitions (7), TLCEval (5), and the Bags/exponent infix
operators (8). All of those now work, with TLC semantics taken
from the corpus cases:

- **INSTANCE** of a standard module (named `M == INSTANCE Bags`,
  referenced `M!BagIn`; bare or `LOCAL`, brought into scope like
  EXTENDS) and of an inner module (`---- MODULE inner ----`
  inside the outer module), with `WITH` substitutions. Inner
  definitions are generated qualified (`I!Stay`), inner
  references rewritten, and priming a substituted expression
  (`v <- x + 1`, body `v' = 1`) is an evaluation failure, as in
  TLC. Instantiating anything else is a clear error: there is
  still no module loading.
- **`Any`** is the set of all values as a symbolic infinite set:
  everything is a member, `Any \ S` excludes S, `SUBSET Any`
  contains every finite set, `DOMAIN [x \in Any |-> 1]` is Any.
  Comparing Any (even `Any = Any`) is an evaluation failure, and
  `[Any -> {}]` is refused, as in TLC.
- **`TLCEval`** materialises a lazy value; our evaluator already
  materialises finite values and keeps infinite ones symbolic,
  so it is the identity on values and evaluating the argument
  is the observable part.
- **Exponent and Bags infix**: `a ^ b` (right-associative,
  `0 ^ 0` undefined, 32-bit overflow crashes), `(+)` / `\oplus`,
  `(-)` / `\ominus`, `\sqsubseteq`, and `SubBag`. `(+)` requires
  bags (positive integer counts) and crashes on overflow; `(-)`
  requires functions, wraps on overflow, and drops
  non-positive results; `\sqsubseteq` requires functions with
  integer counts. `BagIn` requires a positive count.
- **Unsatisfiable Init succeeds with zero states**, as in TLC
  (`Init == x = 1 /\ FALSE`, `x \in {}`): not an error. An
  undetermined or unbounded Init is still a semantic error.
- **UNCHANGED of a general expression** is `e' = e`, a
  relational constraint: `UNCHANGED 1` is vacuous,
  `UNCHANGED Id(x)` filters successors, `UNCHANGED <<x, x + 1>>`
  splits per element, definition chains expand
  (`UNCHANGED c` where `c == <<a, y>>`, `a == x`), and assigning
  plus leaving UNCHANGED the same variable filters instead of
  erroring (TLC warns). A universal conjunct over a finite
  domain expands to its instances, and assigning one variable
  twice with different values filters (deadlock when
  unsatisfiable) instead of erroring.
- **ALIAS** is display-only: a record alias's fields replace the
  state in counterexample traces (a `_format` field formats the
  others with `%s`), a non-record alias is ignored, and an
  alias that fails to evaluate (including one naming a
  constant) leaves the state plus `_ALIASEvalError`.
- **Recursive function definitions** `F[x \in S] == body` bind a
  function constructor to F; applying it at a point stays lazy
  over infinite domains. `LET RECURSIVE` declarations parse and
  LET operators are callable in each other's values.
- **Labels and subexpressions**: `lab:: expr` is transparent,
  `A!1` selects the 1-based conjunct/disjunct of a definition,
  `A!lab` the labelled part, in Init, Next, and ENABLED.
- **Operator arguments by name**: a builtin or user infix
  operator passed bare (`Fold(\cup, {}, s)`, `SortSeq(s, <)`)
  desugars to a LAMBDA. User infix/prefix definitions
  (`a \oplus b == ...`, `-. a == ...`) register with the parser
  as they are read; a user infix operator's precedence is
  fixed at the additive level and interleaving with builtin
  operators of other precedences is approximate (parenthesise
  to be exact).
- **Unbounded forms parse and fail only when evaluated**:
  `\E x : P`, `CHOOSE v : P` (domain Any), so a short-circuited
  or unused one is harmless, as in TLC. `EXCEPT ![1, 2] = v`
  updates a two-argument function. Strings are sequences for
  `Head`/`Tail` as well as `Len`/`SubSeq`, and `\o` accepts a
  function-form sequence.

## Twentieth slice: harness args/includes and CLI modes

The corpus harness now passes `args:` through to the `tla` CLI,
copies `includes:` beside the module, requires `files:` outputs,
and honours a `correct:` recording over the declared outcome
where TLC has a flagged bug. That exposed the modes the args
name, now implemented in `CheckOptions` and the CLI:

- **Module loading**: `EXTENDS` / `INSTANCE` of a sibling `.tla`
  file (the CLI reads the directory; the API takes
  `modules: [name: source]`, parsed on demand). Extended
  declarations come into scope recursively; a name the main
  module also declares wins. The corpus's override stubs are
  standard modules instead: TransitiveClosure (`Warshall`),
  IOUtils (`Serialize` / `Deserialize`, NDJSON only, other
  formats fall back to the definition's `<<"fallback">>`), and
  AnySet (`ANY`). `RandomSubsetSet(k, p, S)` is deterministic
  like `RandomSubset`: p = 0 keeps nothing, p = 1 everything,
  anything between (NaN included, which passes TLC's range
  check) keeps the canonical first element.
- **`-continue`** keeps searching after a violation or crash;
  the first is still the reported outcome and a deadlock still
  stops the search. Deviation from TLC: TLC prints continued
  violations but never records them, exiting 0.
- **`-dfid N`** bounds the search at level N. Exhausting the
  graph above the limit is a proof; reaching it reports no
  violation within the bound. Deviation from TLC: `-dfid 1`
  checks the initial states and reports the bound, where TLC
  enters no iteration and exits 255.
- **`-simulate` / `-generate`** run seeded random traces
  (deterministic LCG over enabled successors), checking
  invariants before a constraint can remove a successor, action
  properties (a failure is a temporal violation, TLC exit 13),
  and deadlock when asked. No initial state is an evaluation
  failure, as in TLC's simulator. `stats=` writes the
  `<module>_actions.dot` file; `sched=rl` evaluates the `.cfg`
  `_RL_REWARD` operator per state. In simulation the search
  statistics registers (`generated`, `distinct`, ...) are
  undefined, as in TLC; `TLCGet("config")` / `TLCGet("all")`
  read the mode record / per-worker register tuples.
- **`.cfg _POSSIBLE`** predicates must hold in some generated
  state (a constant predicate is a config error, as in TLC);
  unwitnessed at the end is a postcondition-style failure.
- A **state-level `.cfg PROPERTY`** is checked only in the
  initial state and reported as a temporal violation, as TLC
  does; `[]P` is checked in every state.
- `PickSuccessor` in Next defers until the finished successor
  is known: a seen successor skips the guard, a new one
  evaluates it. A tuple binder destructures a function over
  `1..n`, which equals the tuple (TLC rejects it; flagged bug).


## Twenty-first slice (3000-test corpus batch)

- The harness runs non-invariant expression contexts
  (assume/init/next/property) with the original wrappers; a test
  that also declares the invariant context still runs there, so
  the 900 batch stays comparable. Skips are 0.
- Reals / RealTime / Toolbox / _TLCTrace are bundled module
  sources merged on EXTENDS. Real is the model-value-like string
  TLC uses; decimal literals are a parse error anywhere (TLC
  rejects reals at startup, even short-circuited). RTBound/RTnow
  fail when evaluated as properties. Toolbox's _TETrace family
  follows the TLC definitions, and `.cfg` `name <- expr`
  overrides replace a definition body (a declared constant's
  override is a constant assignment).
- TLCGet("config") mirrors TLC's mode-specific record (seed and
  fingerprint as strings; simulation adds traces/depth/aril/
  sched); install/fingerprint values are our own. "revision" is a
  five-field record; simulation "diameter" is the trace number;
  stats.retries is -1. TLCGetAndSet, TestRandomSetOfSubsets and
  _PrintCounts are implemented. RandomSubset(k > |S|) is S;
  RandomSetOfSubsets checks k <= 2^|S| before n <= |S|, and
  n = 0 / n = |S| collapse every draw.
- Lexer spellings: \h/\H/\o/\b numerals (\o only before a
  digit), =<, \circ, \f. `-.`, `/\`, `\/` pass as operator
  arguments; user infix definitions may reuse builtin symbols
  (inheriting precedence) and postfix definitions exist. LET
  recursive functions work. `-inv EXPR` adds a runtime invariant.
- Action extraction: a CASE with no true guard crashes at that
  state (trace included) instead of disabling; existential bounds
  that read state or primed variables become relational prime
  constraints for the predicate solver; variable alias chains
  (V == x) resolve in Init and Next; a function-constructor body
  can be the action (F[2]), with out-of-domain keys rejected.
  ASSUME-only modules, INIT-only/NEXT-only configs, and no-box
  Specs follow TLC's order: initial states first (none is
  success), then the missing next relation is a config error;
  [](primed) in a Spec is rejected.
- Lazy evaluation: membership in an operator-defined set builder
  substitutes instead of enumerating; intersect/difference
  membership short-circuits (union keeps TLC's enumerated-side
  order); nested and parameter function constructors apply at a
  point; DOMAIN of a constructor is its binder domain (multi-
  binder finite domains are tuple sets and still evaluate the
  body eagerly, as TLC does); Cardinality of ranges and products
  does not enumerate, with Int32 overflow checked. JSON parsing
  is Gson-lenient (comments, single quotes, unquoted names,
  duplicate keys last-wins).

## Twenty-second slice (6000-test corpus batch)

- The 6000 batch is the whole corpus: 3280 tests of at most
  8 KiB in expressions/standard/checker, a superset of the 3000
  batch. The harness resolves `correct:` for the context it
  actually ran and classifies a temporal violation before an
  invariant one.
- Checker modes follow TLC: `-continue` records invariant and
  action violations but stops on a crash, and deadlock, an
  unwitnessed `_POSSIBLE`, a liveness failure, or a false
  postcondition is reported before the recorded violation (the
  recorded violation itself is still reported when nothing else
  fires; TLC exits 0 there, a kept deviation). `-dfid` reaching
  its depth is success, not a bound report; `-dfid 1` is a
  semantic error (reversing the slice-20 deviation) and dfid
  with a temporal property is rejected up front. `-invlevel N`
  fails at the first state generated at level N. An ASSUME-only
  module explores 0 states, and a definition an ASSUME
  references is not inferred as an invariant. `-tool` makes
  AssertError's exact-message match fail, as TLC's tool markup
  does.
- Simulation filters initial states and successors by the
  state/action constraints (an empty initial pool crashes; all
  successors filtered is deadlock, unlike BFS), checks temporal
  properties on the trace plus its stuttering extension (fair
  actions that could still move excuse the extension), evaluates
  the `sched=rl` reward per candidate successor with primed
  reads bound to the candidate, writes `file=<prefix>` trace
  modules (`num=` required), and reports stats
  behavior/distinctvalues (-1)/levelmean/levelvariance and the
  spec record's inits/invariants/constraints/properties.
- AssertError's first argument must be a literal string node;
  its messages and Head/Len's match TLC exactly. Trace with an
  unassigned variable fails. A primed expression evaluates in
  the successor state, and TLCGet("level")' is level+1.
  TLCCache keys include the state values. TLCSet("-Dname", v)
  stores a system property, merged over the CLI's `-D` defines.
  A constant-level POSTCONDITION is a config error (state-level
  builtins exempt). TLCGet("worker") is 0 in ASSUME/postcondition
  evaluation and 1 in the search.
- Membership in Seq(S), record sets, and function sets throws
  on a wrong-typed element; an untyped model value is simply
  not a member, including of a product. A set-builder tuple
  binder checks the domain before destructuring. SANY rejects
  LAMBDA as a value, a RECURSIVE operator whose last parameter
  is an operator parameter (earlier ones are accepted, as SANY
  checks only the last), undeclared recursion (function
  constructors exempt), duplicate record fields, LET forward
  references, a same-quantifier binder domain using an earlier
  binder, an operator passed for a value parameter, ENABLED in
  an ASSUME, and unary minus without Integers. Config
  validation rejects a constant FALSE invariant, constraint, or
  Init, a duplicate CHECK_DEADLOCK, a parameterized
  ACTION_CONSTRAINT, and a temporal _POSSIBLE predicate; an
  action-level _POSSIBLE is witnessed by a transition.
- Bags merge unchecked (a singleton BagUnion returns its
  element as-is; a non-integer count passes through until it
  collides), with Int32-checked addition; BagCardinality
  requires positive counts and checks overflow. The `(-)` 32-bit
  wrap is a flagged TLC bug and is now checked subtraction.
  IsFiniteSet: a function/record/tuple value is finite, Seq({})
  is finite but not enumerable (Cardinality fails), [Nat -> {1}]
  is finite, [Nat -> {}] is empty, and an intersection or
  difference of two infinite sets is undecidable. Nat, Int, and
  STRING order among themselves in a set; any other overridden
  value mixed with other elements cannot normalize, and Any
  does not compare with itself. A tuple is not a set.
  `Nat \subseteq Int` fails (the left side cannot enumerate).
- Json: the empty function is `[]`, a mixed set fails to
  convert, a record literal is no array (the equal singleton
  function is an object), a trailing comment is rejected, and
  Serialize honors charset and openOptions (APPEND, WRITE
  without CREATE). CHOOSE normalizes its domain and enumerates
  SUBSET lazily by size. SubSeq's empty range is empty anywhere
  and a non-empty range must lie inside the sequence; Head has
  no string case. A parenthesized product nests instead of
  flattening. Set dedup is by TLA+ equality across
  representations. `a ++ b` definitions and passing `++` by
  name work; operator recursion depth is 10000.
  RandomSetOfSubsets generates combinations lazily;
  RandomSubsetSet checks k <= 2^|S| and accepts a `d`/`f`
  probability suffix. EXTENDS AnySet and naming RandomSubsetSet
  need a stub beside the module, as in TLC. A named INSTANCE's
  arithmetic operators apply as functions (`N!+(1, 2)`).
- Kept deviations: the predicate solver's logical semantics
  (16 corpus tests where TLC fails on evaluation order), CHOOSE
  over strings/model values in canonical rather than intern
  order (4 tests), deterministic Randomization, deadlock off
  by default, and `-continue` reporting the recorded violation.


## Refinement: `@refines` (twenty-sixth slice)

The last tla-ts tag. A concrete model declares that it refines an
abstract contract — a hand-written `.tla` module or another Swift
model — by giving a *refinement mapping*: an expression for each
abstract variable in terms of the concrete state. tla-ts writes
the mapping as a function returning an object; Swift has no
single-field labelled tuple, so the mapping returns a
`[String: Any]` dictionary literal keyed by the abstract variable
names (a computed property works too, and local `let` bindings
before the return are substituted):

```swift
/// @refines ./AbstractBank.tla
func refinesBank() -> [String: Any] {
    ["balances": ledger]
}
```

`/// @refines <path> [Spec]` — the path is relative to the model
file (the CLI loads sibling `.tla` / `.cfg` / `.swift` files; the
library API takes them as `files: [String: String]`), and the
optional second word names the abstract specification operator.
The DSL spelling is `Refines("refinesBank", "./AbstractBank.tla",
fields: [MappingField("balances", ledger)])` (with `spec:`), the
macro spelling `@Refines("./AbstractBank.tla")` on the mapping
method or computed property inside `@Model`. All three lower to
the same IR and emit byte-identical TLA+.

Semantics, mirroring tla-ts: every concrete state is projected
through the mapping; the projected initial states must satisfy
the abstract `Init`, and every concrete step must project to
either a stuttering step (the mapping does not move — preparing a
transfer, say) or an abstract `Next` step. Abstract invariants
and state constraints must hold on every projected state,
abstract action properties on every projected step. A violation
is reported as a temporal violation of kind `refines` named by
the mapping, with the concrete trace (plus a closing `Stuttering`
step for a step violation), exactly as tla-ts reports it as a
liveness violation. The safety half is also checked along
simulated traces; `-dfid` refuses models whose refinement carries
abstract temporal obligations, as it does for temporal
properties.

Abstract `.tla` targets: with a Spec name (from the tag, or from a
sibling `.cfg` `SPECIFICATION` with no `INIT`/`NEXT`), the Spec's
fairness and temporal conjuncts transfer to the concrete graph —
fairness as an assumption on the projected behavior (a concrete
model that merely can stall still refines a weakly-fair abstract
Spec; one that cycles fairly without reaching the abstract goal
does not). Without a Spec name, the `Init`/`Next` pair is used,
as in tla-ts even when a Spec exists. A sibling `.cfg` contributes
its `CONSTANTS` (and `SPECIFICATION`); its invariants, properties,
and constraints do not transfer, and a constant with no cfg value
is a semantic error. Mapping values are normalized to the TLA+
representation (enum cases to strings, `nil` to the `Null` model
value, recursively), so a Swift dictionary of enum keys projects
onto the abstract function over strings.

Abstract `.swift` targets: the abstract model is checked on its
own first (a failure, or an unproven bound, is a semantic error —
refining a broken contract proves nothing), then its reachable
state graph is the abstract transition relation; its temporal
properties and fairness are *not* transferred, as in tla-ts. If
the abstract model has a `@view`, the view record's fields are
the abstract variables and the explored view-state graph is the
relation — which is why `@view` now also accepts the
`[String: Any]` dictionary-literal form (the projected record),
in the source frontend. The Spec name for a `.swift` target may
only be omitted or `Spec`. Cyclic refinements are semantic
errors, as are unknown or missing mapping fields (the error names
both sides).

Generated TLA+ prints the mapping as a record operator, an
`INSTANCE ... WITH` substitution (constants included), and the
refinement property — `RefinementInstance1!Spec`, or
`RefinementInstance1!Init /\ [][RefinementInstance1!Next]_<<...>>`
over the mapping fields — followed by a `\* REFINES <name> <path>
[Spec]` comment. Under TLC the property name goes in the `.cfg`
`PROPERTIES`; here the comment lets the generated module
round-trip through the TLA+ frontend (which also accepts the
general `[][A]_e` subscript form the INSTANCE property uses).
With this slice every tla-ts tag is supported:
`@eventually`, `@alwaysEventually`, `@eventuallyAlways`,
`@leadsTo`, `@fair`, `@strongFair`, `@constraint`, `@always`,
`@actionConstraint`, `@view`, `@symmetric`, and `@refines`.

Known limits: abstract fairness in a named Spec is evaluated per
argument instance of the abstract action, as concrete fairness
is; a `WF_e(A)` whose subscript `e` is not the abstract `vars`
(or a general expression in a hand-written property) is a clear
error rather than a silent approximation. The abstract `.swift`
check runs at the concrete `maxStates` bound. Generated
refinement modules have not been run through real TLC/SANY (the
same standing caveat as all generated TLA+).

## Real TLC / SANY verification (twenty-seventh slice)

Generated TLA+ is verified against the official tools
(`Conformance/verify_with_tlc.py`): every source-frontend example
module is parsed by SANY and model-checked by TLC under a `.cfg`
derived from the generated module, and TLC's verdict (and distinct
state count, when both exhaust) is compared with this checker.
24/24 models agree, including the hand-written two-phase commit;
the three benchmark specs' TLC distinct counts (44,044 / 282,251 /
128,889) match this checker's exactly. Re-run in the sixty-second
slice over every example added since (temporal, variant/via,
synthesized lemmas, element-sum, allSatisfy): 42/42 models agree
(35 generated + 7 hand-written, the latter with THEOREM statements
checked by TLC as PROPERTY definitions), liveness still 46/46.
Re-run again in the seventy-seventh slice over all Examples,
including every prover module added since (BY facts, USE/HIDE,
nested ASSUME, step structure, tuple binders, library lemmas,
div/mod, subset/product, Seq closure/elements/decomposition):
57/57 models agree (39 generated + 18 hand-written), liveness
still 46/46, no generated-TLA+ defect. Re-run again in the
ninety-first slice over all Examples, including the six generated
models added since (nested enum, bounded deposit, multi-condition
`if`, predicate statements, record view, nested struct): 63/63
models agree (45 generated + 18 hand-written), liveness still
46/46, no defect in the generated TLA+ or the harness. Re-run
again in the hundred-sixth slice over all Examples, including
while loops, dynamic-array iteration, payload enums, string
operations, raw enums/tuples, break/continue, and the multi-file
example as one model: 70/70 models agree (52 generated + 18
hand-written), liveness still 46/46. That run found two
generated-TLA+ defects (a payload enum's plain cases as strings
beside payload records, which TLC cannot test across; string
case helpers reading with Head/Tail, which TLC rejects on
strings), both fixed test-first, and the harness now names a
4 GB heap for SANY/TLC, which the 4.3 MB break-continue module
needs for SANY's level check. Unbounded prover examples
are cross-checked depth-bounded (`-dfid 8`) rather than exhausted.
Three proof-syntax extensions are unknown to SANY and accepted
only as documented extensions: `BY SMTT`, bare library-lemma
citations (names read from the registry; TLC then runs a
proof-stripped copy), and an ASSUME/PROVE statement as a BY/USE
fact. `prove-seq-closure.tla` crashes both checkers identically
(`Tail` of the empty queue), which the harness records as a
crash-verdict agreement. Two findings were fixed:
a `@symmetric` enum's cases now print as model-value `CONSTANTS`
(TLC rejects a `SYMMETRY` set over strings; dictionaries over a
symmetric enum print in CASE-function form, and a case name
colliding with a declaration is a semantic error), and
`Examples/TwoPhaseCommit.cfg` gained `CHECK_DEADLOCK FALSE` (the
committed/aborted states have no successor; TLC's default deadlock
check flagged what this checker's default-off setting did not).

## Parallel checking (twenty-eighth slice)

`-workers N` / `CheckOptions.workers` (default 1, clamped to 64
threads) expands each BFS level in parallel while keeping the
result bit-for-bit the serial result. The design splits each
level into evaluation and commit:

- Phase A (workers): successor generation for every state in
  the level, plus each successor's identity (VIEW value and/or
  SYMMETRY canonical form) and its hash.
- A serial candidate scan marks the successors the serial
  search would evaluate invariants and constraints for: the
  first occurrence of an identity in commit order that is not
  already in the graph. (A later occurrence that becomes new
  because the first was pruned or constraint-excluded is
  evaluated serially at commit, exactly as the serial search
  evaluates it when reached.)
- Phase B (workers): the pure per-successor evaluations —
  invariant, state constraint, and state `_POSSIBLE` witnesses
  for candidate-new successors; action constraints, action
  properties, and transition `_POSSIBLE` witnesses for every
  successor, matching what the serial search evaluates.
- Commit (serial): successors are reported, deduplicated,
  inserted, and edged in exactly the serial order (state index,
  action, argument combination), replicating the serial loop's
  outcome precedence, `exploredStates` counts, bound behavior,
  deadlock recording, and search statistics. The first
  violation or crash in serial order is therefore the reported
  one, with the serial trace and parents, for any worker count.

Parallel evaluation is only sound for pure models, so eligibility
is a conservative syntactic scan: a model mentioning a name that
can observe or mutate the run-global TLC runtime, print, or
touch the file system — `TLCGet`, `TLCSet`, `TLCGetOrDefault`,
`TLCGetAndSet`, `TLCCache`, `Trace`, `PickSuccessor`,
`CounterExample`, `ToTrace`, `_Counts`, `_PrintCounts`, `_Track`,
`_CheckName`, `_JsonTrace`, `Print`, `PrintT`, `JsonSerialize`,
`ndJsonSerialize`, `JsonDeserialize`, `ndJsonDeserialize`,
`Serialize`, `Deserialize` — in any operator, invariant, action,
or alias expression (reachable or not; a user operator shadowing
one of these names also falls back) runs the serial search
unchanged. So do models with an `@refines` mapping (the abstract
check is order-dependent through the same runtime) and
simulation runs (a random trace is inherently sequential).
`-continue`, `-dfid`, deadlock checking, temporal properties,
VIEW/SYMMETRY, constraints, `_POSSIBLE`, and POSTCONDITIONs
(evaluated serially after the search, over statistics the commit
maintains in serial order) all compose with workers.

Worker threads are pooled for the whole search, carry the same
512 MiB stack as the public entry points (evaluation recursion
depth is a property of the model), and grab level states in
chunks for load balance; results are stored by index, so
completion order cannot leak into the result. The run-global
runtime lock still serialises whole checks against each other;
parallelism is within one check only. `TLCGet("worker")` and the
`config` record's worker field stay 1: a model that could read
them is impure and runs serially anyway.

## Thirtieth slice: prepared model and evaluator speed

Checking now runs over a prepared copy of the analysed model
(`PreparedModel.swift`); code generation and lint still see the
model as written, so generated TLA+ is unchanged. Preparation
folds constant operators and closed subexpressions to literals
once — `Messages` is built a single time instead of at every
membership test — and inlines small scalar operators at
identifier/literal arguments (`Right(seat)` becomes its body).
Every exclusion is a place where the written shape is part of
the semantics: a binder or parameter shadowing a constant, a
binder that would capture a name in an inlined body,
side-effecting names (`PrintT`, `TLCGet`, `Assert`, ...),
constants that fail, are infinite, or are lazy (an unused
`Boom == 1 \div 0` must not fail the check), product /
intersection / set-minus expressions whose membership is
structured rather than value-based, set literals of mixed
kinds whose membership search order is observable, and
shape-sensitive builtins (`AssertError` requires a literal
string node, `ToJsonArray` rejects a record literal, operator
arguments must stay names or LAMBDA). The predicate solver's
prime constraints are not rewritten; it pattern-matches their
shape. Postconditions evaluate over the original model, as
before.

The rest is representation: `Value` and `Expr.Kind` are
unboxed except for their recursive cases, state identity is a
structural fast hash with bucketed equality rather than a
`[[Value]: Int]` dictionary, scalar sets canonicalise without
building sort-key strings, binder and successor evaluation
reuse one environment instead of copying the dictionary per
binding, and interval-domain functions index directly where
TLC's linear-search failure semantics allow. The profile that
motivated this, the before/after timings, and the memory
trade-off of the wider unboxed `Value` are recorded in
Conformance/README ("Timings"). Full name interning —
integer-keyed environments — was deliberately not done: the
profile put retain/release and repeated constant work first.

## Thirty-first slice: state-fingerprint store

The search no longer retains every state. Identity
deduplication is by 128-bit fingerprint
(`FingerprintStore.swift`): two independent 64-bit structural
mixes of the identity key — the concrete state, its VIEW
value, and/or its SYMMETRY canonical form — in one traversal,
the high half being the slice-30 fast hash. A flat
open-addressing table maps fingerprint to state index (20
bytes a state, no per-state allocation), replacing the
retained identity keys, which duplicated every state when no
VIEW or SYMMETRY applied. Fingerprint equality is identity
equality, as with TLC's 64-bit fingerprints: two distinct
identities sharing a 128-bit fingerprint would merge and one
go unexplored. By the birthday bound that is a ~10^-28
probability at the benchmark scale (282,251 states) and
~10^-21 at a billion states — the documented price of the
store, recorded on `StateFingerprint`.

In a pure model (the parallel search's purity scan) with no
`@refines`, concrete bodies are also dropped once expanded:
what stays per state is the parent link (parent, action, and
argument-combination indices — arguments always come from the
action's combinations, so neither call strings nor argument
arrays are kept), the depth, and the concrete state's
fingerprint. Initial-state bodies and the unexpanded BFS
frontier stay. A counterexample trace is reconstructed by
replaying the parent chain from the initial state, at each
step generating the parent instance's successors and taking
the one whose concrete fingerprint is the child's — exact
even when one instance has several successors (a relational
`Next`) or a VIEW / SYMMETRY merge kept a particular concrete
representative, and identical at any worker count because
insertion order is the serial commit order either way.
Reconstructed bodies are cached (bounded) across trace
builds. Replay re-evaluates guards and assignments, so impure
models — anything that can observe the run-global runtime,
print, or do file IO, `Trace` / `PickSuccessor` included —
and `@refines` models, whose mapped states are evaluated
over the whole graph, retain every body as before; they still
get fingerprint deduplication.

Liveness composes with the store: the SCC pruning needs only
the graph structure (edges, enabled fair instances, fairness
by instance), and temporal predicate values are evaluated at
insertion in a pure model and stored per state instead of
being evaluated over retained bodies afterwards. A predicate
crash is recorded with its first state and reported from the
liveness phase with the finished search's explored count, as
before; a leadsTo target is precomputed alongside its source.
POSTCONDITION and `CounterExample` read the reported trace,
which replay reconstructs before they run, so they are
unaffected. Simulation does not use the graph and is
unchanged.

## Thirty-second slice: name interning; macOS 27 floor

The evaluator's hot path no longer hashes names. A
process-global interner (`Interning.swift`) maps each name to
a small integer id once; ids are monotonic and never reused,
so an identifier or function-call `Expr` caches its name id
at construction without knowing which model it will be
checked in, and equal names always intern to equal ids
(expression equality is unaffected). `evaluate` takes an
`Environment` — a flat list of `(id, value)` entries scanned
linearly, which suits the handful of names in scope
(variables, constants, parameters, binders) and copies
cheaply for binder and operator-call scopes — and an
`OperatorTable`, an integer-keyed dictionary. Writes use
ids cached on binder, parameter, variable, and operator
declarations; the constant environment is built once when a
model is analysed and carried by model copies (the prepared
model included), instead of being rebuilt and re-interned
for every state.

The scope is deliberately the hot path only, decided from
the profile (string hashing and dictionary finds were
roughly a fifth of philosophers CPU, behind
retain/release): predicate-solver assignments and solutions,
refinement mappings, constant tables, code generation, and
lint keep string-keyed dictionaries and convert at the
evaluation boundary. Semantics, the parallel search's
commit order and serial-fallback conditions, the
fingerprint store, and trace replay are unchanged; the
900-test corpus batch and all benchmark state counts are
unchanged, and philosophers runs about 1.2x faster
same-session.

The package floor is macOS 27 (user decision, 2026-12-21):
`platforms: [.macOS(.v27)]`, which swift-tools 6.4 accepts
directly. Availability workarounds for the old macOS 12
floor (the `String.contains` replacements) are reverted;
older macOS releases are not a target. Linux is unaffected.

## Thirty-third slice: trail-based evaluator scoping

Retain/release was the dominant evaluator cost after name
interning (roughly a third of philosophers CPU in a gprofng
profile, plus the `Value` witness copy/destroy routines):
every operator call and binder scope copied the environment
and operator table, a copy retains every entry's value, and
the first write copy-on-writes the backing store; every
operator lookup also copied the `AnalyzedOperator` — strings,
parameter array, expression tree — out of the table.
`borrowing` parameters on the evaluator family measured flat
on their own (the compiler already borrowed), so scoping
became trail-based: one environment and operator table thread
through evaluation by `inout`, and parameters, binders, LET
bindings, EXCEPT's `@`, and builtin operator arguments bind
in place and restore on scope exit, including when evaluation
throws. The observable order is unchanged — call arguments
evaluate in the caller's bindings before any parameter binds,
binder domains evaluate unbound, deferred and lazy argument
markers behave as before — and shadowing restores the outer
binding exactly, which Slice33Tests pins for parameters,
binders, LET, operator arguments, nested same-name
parameters, and a throw inside an operator body. Non-hot
callers (the predicate solver, lowering, liveness, analysis)
keep value semantics through owned convenience overloads.
Parallel BFS workers each trail on their own operator-table
copy, so no trail mutation is shared; commit order, the
serial-fallback conditions, the fingerprint store, and trace
replay are untouched, and workers=1/2 results agree.

Operators are boxed in the table, so a lookup retains a
single reference and reads fields through the box; presence
checks do not copy the operator out either. A table copy
shares the immutable boxes and rebinding a name installs a
fresh box, so prepared-model rewriting and LET/operator-
argument rebinding never alias another copy's operator.

Measured same-session with interleaved before/after release
runs on a loaded VM (absolute times inflated; the
interleaving is the comparison): philosophers and commit
medians improved by roughly an eighth, queue was flat, peak
memory and all state counts were unchanged, and the 900-test
corpus batch stayed at 893/900. In the philosophers profile,
retain+release fell from roughly 31% of CPU to roughly 12%;
the remaining cost is spread across the evaluator proper
(`successors`, `evaluatePrimary`, `evaluateBinary`,
`isMember`) and `Value` witness traffic, with no single
dominant routine.


## Thirty-fourth slice: DSL/macros gaps (step predicates, helpers, switch, for-in)

The DSL and macros frontends caught up with the source frontend's
remaining surface, each addition pinned by equivalence tests
(Slice34Tests): identical generated TLA+ and identical check
results for the same model written each way.

Step predicates are `Always` / `ActionConstraint` components
taking a `BeforeTerms` reader: `before.count` (dynamic member,
typed by the comparison it appears in) or `before(count)` through
the variable's handle, which also carries the declaration. The
component records the fields read, in first-read order, as the
labelled-tuple parameter the source frontend spells
`(before: (count: Int))`, so analysis, checking, and code
generation are the shared path unchanged. An action constraint
reading only the after state keeps the no-`before` spelling. In
the macros frontend the parameter is spelled
`before: BeforeState`: a single-field labelled tuple is not valid
Swift, so the before state is a dynamic-member annotation type
whose each `before.<variable>` read has that variable's type;
`@Model` generates the DSL component with `before(<variable>)`
reads. The annotated method body is a model, not code to call; a
read traps if called.

Helpers are `Helper` handles (one to four parameters) whose
declaration travels with the call terms, as a `Derived`'s does.
Purity and state-reading are the analyser's existing semantic
errors; recursion cannot be spelled in the DSL (the handle does
not exist inside its own body), which is the source rule by
construction. In the macros frontend a non-mutating method
returning a value from its parameters is a helper (a
parameterless one is a derived operator, as a computed property
is); `@Model` pre-scans member names so a helper, computed
property, or variable may be read above its declaration, orders
derived and helper handles by dependency, and diagnoses
recursion at the call. Helper calls in any body translate by
name, labels dropped (the DSL call carries the declared labels
into the IR, where analysis checks them as in the source
frontend).

Actions take up to eight parameters in both frontends (the
analyser's argument-combination limit still applies). `Switch` /
`Case` / `DefaultCase` and bounded `ForEach` (over `AllCases`, a
range, or an array/set term) lower to the same statement AST the
source parser builds, so exhaustiveness, expansion, and their
limits are analysis's. In the macros frontend a switch's implicit
case patterns need the subject's type, taken from its written
annotation; without one the macro diagnoses and asks for the
annotation or the qualified case. A for-loop literal with
implicit enum cases is likewise diagnosed. Remaining diagnostics
by design: `while` loops, value-binding switch patterns,
`where` clauses, helpers over four parameters, actions over
eight, and nested types.

## Thirty-fifth slice: inductive invariant proving

`tla prove` / `prove(...)` is the minimal TLAPM analogue. The
original's TLAPM surface is proof syntax (`THEOREM`/`PROOF`
steps), obligation generation, and backends (SMT, Isabelle,
Zenon, PTL) over the whole TLA+ language; none of that is
attempted. What lands is the safety core: discharge
`Init => Inv` and `Inv /\ Next => Inv'` for the analysed
model's invariants, where the induction hypothesis is the
conjunction of the selected invariants plus any named lemmas
(Bool computed properties conjoined for the proof only).
Strengthening is therefore spelled either as another invariant
(all are conjoined by default) or as `--lemma NAME`.

The step obligation is a counterexample search over every state
satisfying the hypothesis, not just reachable ones, so a
refutation may be an unreachable state (the invariant is true
but not inductive) and a proof needs no state bound. Each
action path and parameter combination (parameters keep their
exact bounded domains) and each disjunctive branch of
`Inv /\ guards /\ ~Inv'` becomes a system of linear integer
constraints: operator calls are inlined, assignments are
substituted into `Inv'` (relational paths prime the variables
and add assignment/UNCHANGED equalities), dictionary entries
with literal keys are scalar variables, and Bool/enum variables
are enumerated exactly. The fragment also carries abstract
length/cardinality variables for arrays and sets (`queue.count`,
`Len(queue)`, `Cardinality(active)`, `isEmpty`, `first != nil`):
nonnegative, shifted exactly by append/tail, bounded between
the old cardinality and one more or less by insert/remove and
by the usual union/intersection/difference bounds, with
relational collection equalities (`queue' = Append(queue, 1)`)
and dictionary equalities (`balances' = [balances EXCEPT ...]`)
read entry- and length-wise. Dictionary totals written as entry
sums (a computed property the expansion inlines) and quantified
facts over enumerable domains (`\A a \in DOMAIN balances`,
enum `allCases`, set literals, constant ranges) enter the same
way. Division and remainder by a constant go through fresh
quotient/remainder variables with the operator's remainder
range (flooring for `\div`, truncating sign cases for Swift
`/`). Nonlinear terms are deliberately limited: a square gets
its tangent bundle (`p >= 2a*x - a^2`, sound by `(x - a)^2 >= 0`),
which proves lower bounds but never upper ones, and a product
of two lengths is merely nonnegative; the rest stays undecided.
Witnesses reconstruct arrays and sets of the witnessed
length/cardinality (capped; beyond the cap exact verification
fails and the branch is undecided). Fourier–Motzkin elimination decides
the system; rational infeasibility is integer infeasibility,
so an infeasible branch is proved. A feasible branch gives a
witness by back-substitution, reported only after exact
verification (hypothesis holds before, the action really steps,
the hypothesis breaks after), so refutations are always real
steps. Conjuncts outside the fragment are dropped from the
system, which only enlarges it: infeasibility stays a proof,
and a witness the dropped conjuncts reject is `undecided`,
never a proof. The same goes for relevant array/set/string
variables (fixed at their initial value in a witness),
evaluation traps during verification (crash-freedom is not
part of the obligation), branch/constraint caps, and models
that read the TLC runtime.

Deliberate scope limits, all reported rather than hidden:
no proof syntax or temporal/liveness proving, no backends, no
library lemmas, and no use of the checker's pruning
(`@constraint`, `@actionConstraint`, VIEW, SYMMETRY are not
assumed, so a proof implies the checker invariant while a
refuting step might be pruned there). Exit codes: 0 proved,
1 refuted, 3 undecided, 2 error. Examples:
`bank-transfer-dict-guarded.swift` proves `noOverdraft`,
`bank-transfer-accounts.swift` is refuted in one step, and
`prove-strengthening.swift` needs `--lemma inSync`, and
`prove-queue.swift` needs `--lemma totalBounded`.

On a step refutation the prover searches for that strengthening
itself: Bool computed properties and unselected invariants are
tried conjoined with the hypothesis, singles first and then
pairs (candidates capped at twelve), and a candidate is
suggested only when the conjoined proof succeeds, initial
obligation included. `proveWithSuggestions` /
`proveTLAWithSuggestions` / the DSL variant return a
`ProofAttempt` (`result` plus `suggestedLemmas`); the CLI
prints the candidate as a rerunnable `--lemma` line. An
initial-state refutation is never suggested around (no lemma
repairs a false invariant), and a candidate that merely
restates the invariant proves nothing new.

## Fortieth slice: queue sequence-operation speed

The bounded queue benchmark had barely moved under the
earlier optimisation rounds. A `gprofng` profile (release)
put retain/release at ~25%, the sequence-builtin dispatch
(`String.split` on the operator name plus an arguments-array
map per `Len`/`Head`/`Tail`/`Append` call) at ~9% inclusive,
`Seq(S)` membership re-deciding each element against the
range expression, and `checkComparable` paid per
model-value candidate when searching `Items = {a, b, c}`.

The cuts are dispatch and allocation only, semantics
unchanged (pinned by Slice40Tests):

- `Len`/`Head`/`Tail`/`Append` dispatch by interned id at
  the right arity, with the general builtin path — qualified
  `M!Append`, wrong argument counts, and its error messages
  — as fallback. `Tail` in the general path evaluates its
  argument twice (the string check, then the sequence), so
  the fast path takes it only for a side-effect-free
  argument (identifier or literal).
- A `Seq(S)` range bound in the environment (a constant
  such as `Items`) is decided once per sequence; other range
  shapes keep the per-element path, whose source-order
  search decides failure shapes (a set literal of typed
  model values, a builder range). The empty sequence is a
  member without evaluating the range, as before.
- Model-value pairs are trivially comparable unless both
  are typed values of different types — the one case
  `checkComparable` rejects — so set membership and
  function application no longer pay the full comparison
  walk per candidate. `isTypedModelValue` is a byte test
  with the grapheme reading as fallback.
- The identifier marker test (deferred error / lazy
  function) is a single byte test instead of a prefix check
  plus a constructed-value comparison per identifier read.
- The per-state environment is built in one entry-array
  pass from the constant environment and the model's cached
  variable ids, instead of rescanning and copy-on-writing
  per variable.
- Successor generation builds the PickSuccessor guard
  arrays only when a guard mentions PickSuccessor.

Same-session interleaved release A/B, single worker: queue
1.07 s -> 0.58 s, philosophers 8.53 s -> 8.08 s, commit
70.5 s -> 61.9 s; state counts and peak RSS unchanged, the
900-test corpus batch stayed at 895/900 (99.4%), and
workers=1/2 agree on the queue. What remains is
retain/release traffic around `Value` copies in evaluation
proper; the next step would be a smaller `Value` or
borrowing state bodies through successor generation.

## Forty-first slice: smaller Value

`Value` copies are the evaluator's remaining traffic, and the
enum's stride was set by its widest case:
`.enumeration(typeName:caseName:)` held two inline `String`s,
so `Value` measured 33 bytes with a 40-byte stride and
`DictionaryEntry` an 80-byte stride — every scalar, array
element, environment entry, and state body paid for that width.
The slice boxes only that payload (`indirect case
enumeration`). The remaining widest payloads are the 16-byte
`String`/array cases, so `Value` is 17 bytes with a 24-byte
stride and `DictionaryEntry` 41 bytes with a 48-byte stride.

The alternatives were rejected on trade-offs, not size alone.
Interned type/case ids and a single encoded string also reach a
24-byte stride, but both change the public case shape;
interning additionally needs a process-wide registry and name
lookups wherever ordering, hashing, or printing needs the
strings. Boxing every reference payload (string, dictionary,
array, set, model value) reaches a 16-byte stride, but only by
allocating a box for each such value and adding that box's
retain/release to every copy — the traffic this slice exists to
cut. A hand-tagged unsafe representation could pack scalars
further, at the cost of the public enum API and memory safety.

Semantics are unchanged: construction and pattern matching keep
their shape, and equality, hashing, canonical ordering, and the
structural state fingerprint read the same two strings
(Slice41Tests). Same-session interleaved release A/B, single
worker (queue median of seven, philosophers median of three,
commit median of two): queue 0.60 s -> 0.50 s, philosophers
7.96 s -> 6.92 s, commit 61.44 s -> 54.74 s, with peak RSS
down on all three (~35.8 -> ~32.3 MB, ~44.6 -> ~41.0 MB,
~91.8 -> ~78.7 MB); state counts and the 900-test corpus batch
(895/900) are unchanged, and workers=1/2 agree. What remains
is evaluator retain/release around the reference payloads
themselves; borrowing state bodies through successor
generation is the next candidate.

## Forty-second slice: borrowing through successor generation

The philosophers profile put `swift_retain`/`swift_release` at
roughly 38% of CPU, and the attributed callers were mostly
inside successor generation itself: copying each
`AnalyzedParameter` out of a `zip` over the action's
parameters and each `ActionPath` out of `enumerated()` — per
argument combination, retaining their strings and arrays —
plus the state, action, model, combinations, and base
environment passed by value, the argument array copied into
every result, and `identity(of:)` copying the state even when
no VIEW/SYMMETRY transform applies.

`successors` now borrows the state body, action, model,
combinations, and name tables, and threads the caller's
environment `inout`: parameter bindings are trail-scoped and
restored on exit, so one environment serves every action of a
state expansion (serial, parallel phase A, simulation,
refinement, prover, and trace replay all share the shape).
Parameters, paths, guards, and assignments are indexed in
place. Results carry the combination index; the argument
array is derived from the combinations table only where a
trace, a fairness instance, or a graph edge needs it, and the
parent-link combination index no longer needs a linear search
by argument equality. `identity(of:)` reports a nil key for
the concrete state, and the per-successor helpers
(invariant/constraint/step predicates, `environment(for:)`,
`Environment.withState`, fingerprint and hash walks,
`callDescription`) borrow their arrays.

Semantics are unchanged (Slice42Tests pins cross-action
parameter bindings, crash-trace call names, and workers=1/2
agreement on a dictionary-state model). Same-session
interleaved release A/B, single worker (queue median of
seven, philosophers median of three, commit median of two;
commit runs noisy): queue 0.53 s -> 0.46 s, philosophers
6.89 s -> 4.70 s, commit 52.19 s -> 51.45 s, peak RSS
unchanged, state counts and the 900-test corpus batch
(895/900) unchanged. Philosophers retain+release fell to
roughly 23% of CPU; what remains is identifier reads
returning `Value` copies out of the environment and the
successor body copy itself.

## Forty-third slice: THEOREM/PROOF proof syntax

The TLAPM surface lands, scoped to the prover that exists.
The parser accepts `THEOREM` / `LEMMA` / `PROPOSITION` /
`COROLLARY` (named `Name == statement` or bare), statements
that are plain expressions or `ASSUME ... PROVE ...` (with
`NEW [CONSTANT|VARIABLE|...] name` introductions), and proofs:
`PROOF OBVIOUS`, `PROOF OMITTED`, `PROOF BY [ONLY] facts
[DEF defs]` (facts are step references, definition or
earlier-theorem names, or backend invocations kept verbatim),
and structured step proofs `<1>1. ... <1> QED` with nested
proofs and the `SUFFICES` / `CASE` / `HAVE` / `PICK` /
`TAKE` / `WITNESS` / `DEFINE` step forms. Duplicate labels,
steps after QED, a missing step period, an empty BY, mixed
levels without nesting, and a stray PROOF are parse errors.
The checker ignores theorems, as TLC does, and a
THEOREM-only module lowers like an ASSUME-only one (no state
graph), so arithmetic theorems need no Spec.

`proveTheoremsTLA` decomposes each proof into obligations
and discharges them with the existing prover, nothing else:
`Spec => []Inv` by induction, but only when the antecedent
unfolds through definitions to a conjunction containing
`[][Next]_...` and a state-predicate (Init) conjunct --
fairness conjuncts only strengthen it, and any other
antecedent is an unproven obligation, because induction
over the module's Init/Next would not prove the stated
implication. `Inv /\ [Next]_vars => Inv'` (or `Inv /\ Next`)
is the step half alone. Other state-predicate goals are
linear implications `context => goal` over the same
fragment as invariant proving: context is the ASSUME items
and the discharged steps before, proof-introduced names
(`NEW`, PICK/TAKE binders) are integer variables, dropped
conjuncts only enlarge the system, and a witness refutes
only after exact verification. A QED step closes from
discharged Init and preservation steps, a SUFFICES step
must imply the goal and then replaces it, CASE adds its
assumption for its subproof only, and BY facts must name
discharged steps, earlier proved theorems, or definitions.
`OMITTED` is an unproven obligation with that reason,
never proved; so are liveness and other temporal goals,
PICK/WITNESS steps, unknown BY facts, and backend
invocations (`BY SMTT(...)` -- there is no backend to run).
`tla prove` on a module with theorems prints the
obligations and exits 0 (all proved), 1 (one refuted), or
3 (some unproven). `Examples/prove-theorem.tla` is the
invariant shape.

The TLAPM gap that remains, stated plainly: no backends
(SMT, Isabelle, Zenon, PTL), no library lemmas, no temporal
reasoning beyond invariant induction, no ASSUME/PROVE in
nested expression position, BY facts are names rather than
arbitrary expressions, and step-structure checking goes no
further than the obligations each step generates (a TAKE
step, for instance, introduces its names without checking
the goal is universally quantified). VM 615 tests pass,
corpus 900 batch 895/900 (99.4%) unchanged.

## Forty-fourth slice: SMT backend

The first TLAPM backend. Obligations the linear fragment
cannot decide -- a step branch of `Inv /\ guards /\ ~Inv'`
or a state-predicate implication branch -- can fall back
to an external SMT solver. The branch conjunction is
translated to SMT-LIB (`Sources/TLASwift/SMTBackend.swift`)
and the solver runs as a subprocess with a per-obligation
timeout (default 10 s). No solver is bundled or committed:
install z3 (https://github.com/Z3Prover/z3/releases) or
cvc5, put it on `PATH`, or set `$TLA_SMT_SOLVER` to its
path. Discovery is `$TLA_SMT_SOLVER`, then `z3`, then
`cvc5` on `PATH`; only executable paths count, so an
absent solver is a named unproven reason, never a failure.

Entry points: `tla prove --smt` (or `--smt=PATH`,
`--smt-timeout SECONDS`) enables the fallback for ordinary
proving; the library entry points (`prove`, `proveTLA`,
`proveTheoremsTLA`, and the DSL forms) take an `smt:`
option. A `BY SMTT(...)` proof step requests the backend
explicitly and discovers a solver even when no option was
given; other backend names (`Isabelle`, `Zenon`, ...)
stay unproven obligations. In tests without a solver the
real-solver cases skip (`SMTBackendOptions
.discoverExecutable()` gates them) and fake-solver scripts
pin the contract deterministically.

Translation covers integer/Bool arithmetic including
nonlinear terms and literal-exponent powers, division and
remainder with a nonzero literal divisor (TLA+ floor and
Swift truncating semantics both encoded exactly),
comparisons and equality at Int/Bool, conditionals,
membership in `Int`/`Nat`/`BOOLEAN`/ranges/finite literal
sets, quantification over those domains (native SMT
quantifiers with the domain as a restriction; finite
domains expanded), integer dictionary entries and
array/set lengths as variables (append shifts a length
exactly), primed variables, and `UNCHANGED`. Conjuncts
outside the fragment are dropped, which only enlarges the
system -- the linear fragment's stance -- so the
soundness contract is: `unsat` is a proof; `sat` refutes
only after the solver's model verifies by exact
evaluation through the same witness verification as the
linear fragment (a bogus or partial model stays
unproven); `unknown`, a timeout, a missing solver, a sort
conflict (a name read at two sorts), and an obligation
with nothing translatable stay unproven with the reason
named. Integers are mathematical, as in the linear
fragment; an untyped TLA+ variable read arithmetically is
declared `Int`, the same assumption the linear fragment
makes. Examples: `Examples/prove-smt.tla`
(`\A i \in Int : i * i >= 0` and `n*n + m*m >= 2*n*m` by
`BY SMTT`) and `Examples/prove-nonlinear.swift`
(`y >= x * x` preserved by `x += 1, y += 2 * x + 1`:
undecided without `--smt`, proved with it).

## Forty-fifth slice: robust solver-script launching

The fake-solver tests failed on macOS while the identical
shebang scripts, written to a temporary directory and
spawned directly through `Process.executableURL`, passed
on Linux. Direct script launching depends on too much of
the hosting environment: the execute bit surviving the
temporary directory, the test runner's restrictions, and
`PATH` resolution for the commands the script calls. The
backend now decides a launch plan
(`solverLaunchPlan` in `Sources/TLASwift/SMTBackend.swift`):
a shell script -- a `.sh` file, or a file whose shebang
names a shell, options included -- runs through that
shell with the standard directories guaranteed on `PATH`,
so a readable script runs even without its execute bit.
A real solver binary (z3/cvc5) and a script whose
shebang names a non-shell interpreter launch directly
with the inherited environment, exactly as before; a
wrapper script named `z3` still receives z3's stdin
arguments. Slice45Tests pin the plan and the
non-executable-script behavior.

## Forty-sixth slice: temporal proof

Leads-to, eventually, always-eventually, and
eventually-always are proved by obligations
(`Sources/TLASwift/TemporalProver.swift`), not by exploring
the state graph. The rules are Lamport's WF1 and its
well-founded generalisation, for one designated fair
action instance `A` (a parameterized fair action
contributes one candidate per argument combination, since
WF1 needs one instance continuously enabled; rotating
enabledness across instances is exactly what weak fairness
does not rule out):

    Inv /\ R /\ ~S => ENABLED <<A>>_vars
    Inv /\ R /\ ~S /\ [Next]_vars => S' \/ R'
    Inv /\ R /\ ~S /\ <<A>>_vars => S'

With a variant `v`, the last two weaken to
`S' \/ (R' /\ v' <= v)` and `S' \/ v' < v`, plus
`Inv /\ R /\ ~S => v >= 0`; the before value enters the
step goal through a fresh bound name, so the existing step
machinery discharges it. Every `A` step must reach or
decrease, including stuttering ones: stronger than WF1
needs, and sound. `Inv` is the invariant conjunction only
once induction has proved it. `ENABLED <<A>>` is written
as a state predicate (some path's guards hold and its
assignments change a variable); relational or trapping
actions cannot be written that way and stay unproven.

One step rarely spans a property, so a breadth-first
search chains steps through intermediate predicates: Bool
operators (state predicates only -- a TLA+ definition
carrying prime or temporal content is not a candidate),
variable/literal equalities and inequalities, each also
disjoined with the target. Variants come from integer
variables and computed properties and their negations,
enum ordinals both ways, Bool variables as 0/1, and
collection counts. `<>Q` is `Init ~> Q` over the exact
initial states written as one predicate, `[]<>Q` is
`Inv ~> Q` (TRUE without a proved invariant), and
`<>[]Q` reaches a candidate that implies `Q` and every
step preserves. Without fairness only an already-true
target proves. Strong fairness is used only as weak.

Obligations are state/step implications for the existing
fragment, generalised in `Prover.swift`: a step goal
distinct from the before assumptions, fresh bound names
for before values, and exact enumeration when every
variable read has an exact finite domain (Bool/enum, or a
string variable read only in equality comparisons against
literals, enumerated as those literals plus a sentinel).
That last case is what makes TLA+ string-state models
(`status = "queued"`) dischargeable at all.

When the obligations cannot discharge a property, the
finite checker is the fallback: a lasso refutes, an
exhausted graph proves for this finite model and is
labelled exhaustive. The fallback is skipped under VIEW,
SYMMETRY, or refinements, and exhaustion does not count
under constraints, where the explored behaviors are not
the behaviors the proof is about.

THEOREM form: `Spec => P ~> Q`, `Spec => <>Q`,
`Spec => []<>Q`, and `Spec => <>[]Q` discharge through
the same engine, and the fairness the proof relied on
must be assumed by the antecedent's own conjuncts --
fairness elsewhere in the module is not borrowed, and
`WF_vars(Next)` does not count, since it guarantees no
single action. Source tags and `.cfg` PROPERTYs go
through `proveTemporal` / `proveTemporalTLA`; `tla prove`
reports them beside the invariant attempt.

Against TLAPM/PTL this is a fixed rule set with searched
intermediates and variants, not a temporal calculus: no
liveness proof scripts, no user-supplied variant or
intermediate predicate, no fairness beyond the weak form
of one designated instance. Slice46Tests pin the fair job
(WF1 chain), the unfair job (refuted by lasso), the
countdown (variant, and unproven/refuted without
fairness), a false leads-to on an unbounded model
(unproven, never proved), the signal (`[]<>` proved,
`<>[]` refuted), and the THEOREM forms with and without
fairness in Spec.

## Forty-seventh slice: SF1 and user-supplied variants

The forty-sixth slice used strong fairness only as weak and
searched variants from a fixed candidate set. Both limits
are lifted.

SF1: for a strongly fair instance `A`, WF1's enabledness
obligation `Inv /\ R /\ ~S => ENABLED <<A>>_vars` is
replaced by the premise `R /\ ~S ~> ENABLED <<A>>_vars \/ S`
-- enabled infinitely often, or the target already reached.
The preservation/variant obligations are unchanged. The
argument: if `S` never held, preservation keeps `R`, the
variant never increases and is bounded below, so `A` steps
(which reach `S` or decrease the variant) happen finitely
often; but the premise then gives `ENABLED <<A>>` infinitely
often, and strong fairness makes `A` happen infinitely
often -- contradiction. The premise is proved by the same
chain search with SF1 disabled inside it (strong fairness
usable there only as weak), so the proof cannot circle
through its own premise. `LeadsToProof` records which
actions an SF1 step relied on as strongly fair, and a
THEOREM antecedent assuming only `WF_vars(A)` does not
cover it. The theorem engine is also built per antecedent
fairness now: two specs in one module assuming WF and SF
on the same action no longer share an engine that borrows
the stronger assumption. The flap model pins the
distinction: `send` is enabled only while the server is up,
`flap` keeps switching it off, so weak fairness refutes
`<>isSent` and SF1 proves it (source, macro, and THEOREM
forms; Examples/flap-strong-fair.swift).

User-supplied variants: a ranking expression can be named
where the automatic candidates cannot spell one (a weighted
sum of two variables is the shape). Spellings, all carrying
the same `Expr` into `AnalyzedTemporalProperty` as
proof-only data the checker and codegen ignore:

- source: `/// @variant 3 * a + b` beside a temporal tag;
  without one, or on an action, it is a semantic error;
- API: `proveTemporal(..., variant: "3 * a + b")` (Swift
  expression) and `proveTemporalTLA(..., variant: ...)`
  (TLA+ expression), overriding a property's own variant;
- CLI: `tla prove --variant EXPR`;
- DSL: `Eventually("drained", ..., variant: Term(3) * a.term
  + b.term)` and kin, with a new temporal-proof entry point
  `proveTemporal(_:moduleName:...)` for DSL models;
- macros: `@Variant("3 * a + b")` beside `@Eventually` and
  kin. The string form is deliberate: a peer macro's
  argument is type-checked in place, where `a` and `b` are
  instance members and do not resolve; the generated DSL
  term is type-checked as usual, so the string is spelling
  only. The macro re-reads it with SwiftParser (a new
  product dependency of the macro target, from the existing
  swift-syntax package).

Every spelling is resolved and type-checked as `Int`
against the model (unknown names and non-`Int` expressions
are errors), and a supplied variant is tried ahead of the
automatic candidates, named `user variant \`3 * a + b\`` in
the method. The transfer counter pins necessity: draining
`b` leaves `a` put and refilling `b` raises it, so no
single-variable candidate or chain discharges it -- without
the supplied variant only the labelled finite exhaustion
proves it (Examples/prove-variant.swift).

Two finite-domain generalisations fell out of making the
TLA+ flap dischargeable, both in `Prover.swift`'s exact
enumeration: literal-equality domains now cover Bool, Int,
and enum literals (with a sentinel that compares unequal
without trapping), bare reads in value position
(`server' = server`), and equality against a conditional
whose branch literals join the domain (the enabledness
change term `server # IF server = "up" ...`); and an
untyped variable read as a Bool (`~isSent`, Bool-literal
comparisons) enumerates as both Bool values plus a
sentinel model value, which traps exactly where a non-Bool
value would. Reads that could tell an omitted value from
the sentinel (arithmetic, membership, call arguments,
comparison against a non-literal) still reject the domain.
Enabledness predicates also drop unchanged assignments'
`x # x` change terms. Intermediate predicates remain
searched, not supplied; there is still no PTL calculus.
Slice47Tests (11 tests) pin SF1 against WF, the THEOREM
fairness split, and every variant spelling.

## Forty-eighth slice: user-supplied intermediates

The leads-to chain's intermediate predicates can be named
where the automatic candidates (Bool operators and
variable/literal comparisons, capped) cannot spell the
staging predicate -- over a dictionary subscript, say.
Spellings mirror `@variant`, all carrying proof-only
`Expr`s into `AnalyzedTemporalProperty.viaPredicates` in
chain order, ignored by the checker and code generation:

- source: repeatable `/// @via aliceBalance == 0` beside a
  temporal tag, in chain order; without one, or on an
  action, it is a semantic error;
- API: `proveTemporal(..., via: ["aliceBalance == 0"])`
  (Swift expressions) and `proveTemporalTLA(..., via: ...)`
  (TLA+ expressions), overriding a property's own `@via`
  tags when non-empty;
- CLI: repeatable `tla prove --via EXPR`;
- DSL: `Eventually("drained", ..., via: [balances[.alice]
  == 0])` and kin, plus `via:` terms on the DSL
  `proveTemporal(_:moduleName:...)` entry point;
- macros: repeatable `@Via("aliceBalance == 0")` beside
  `@Eventually` and kin, string-spelled for the same reason
  as `@Variant`.

Every spelling is resolved and type-checked as a Bool
state predicate (unknown names and non-Bool expressions
are errors; a predicate with prime, temporal, or impure
content is reported unproven, not dropped). The prover
tries the named chain first, in the order given -- each
leg by implication or one WF1/SF1/variant edge -- and
only when a leg does not discharge does the candidate
search run, with the named predicates (and each disjoined
with the target) heading its nodes ahead of every
automatic candidate; the search may then use a subset or
a different order, with the method naming each user
intermediate it actually visits. For `<>[]Q` the named
predicates also head the preserved-predicate candidates.
Naming a predicate proves nothing by itself: every leg
still discharges its obligations, so a wrong intermediate
(`bobBalance == 0` in the sequential bank, refilled by
transfers) leaves the property unproven once the
exhaustion fallback is off. The sequential bank pins
necessity: Alice settles into Bob before Bob drains, the
staging predicate is over a dictionary subscript, and
without `@via` only the labelled finite exhaustion proves
it (Examples/prove-via.swift). Making that dischargeable
also taught `enabledExpression` that a subscript into a
model dictionary at a key of its total domain (including
through in-place updates from sequential subscript
assignments) cannot trap, so `ENABLED <<settle>>` is
writable. Slice48Tests (9 tests) pin every
spelling, the ordered chain, and the wrong-intermediate
case.

## Forty-ninth slice: hints for THEOREM temporal obligations

THEOREM temporal obligations (`Spec => P ~> Q` and kin)
now take the same supplied rankings and intermediates as
`.cfg` PROPERTY obligations, spelled where the proof
stands. A `\* @variant EXPR` or repeatable `\* @via EXPR`
annotation in the comment block immediately above a
THEOREM applies to that theorem's temporal obligations;
the same annotation above one proof step applies to that
step's subtree and overrides the theorem's (the nearest
variant wins; the nearest non-empty via list wins). An
annotation may name a module operator or a local `DEFINE`
(the define is substituted before resolution, so `BY DEF`
and the annotation agree on the name). The
`variant:`/`via:` arguments of `proveTheoremsTLA` -- and
so `tla prove --variant/--via`, which previously stopped
at the PROPERTY path -- apply to every theorem and
override annotations, mirroring how the API overrides
source tags. A malformed annotation (unknown name,
non-integer ranking, non-Bool intermediate) is an
unproven obligation naming the annotation, never a
silent drop; a malformed API hint throws. Hints are
proof-only: the checker and code generation ignore them,
as TLC ignores the theorems themselves.

A structured proof may also stage explicitly: steps
`Spec => P ~> Stage` and `Spec => Stage ~> Q` close
`Spec => P ~> Q` at QED by leads-to transitivity over
the discharged steps (likewise `<>Q` from a discharged
`Spec => <>R` plus `R ~> Q` legs, and `[]<>Q` from
`Spec => []<>R`); the legs share the antecedent, so the
fairness they rely on is the fairness the antecedent
assumes. At least one leg must be consumed -- a step
restating the goal does not close it by itself.

Discharging the record-field bank and the conditional
drain taught the fragment four things. Record selection
`balances.alice` linearises as the dictionary entry it
reads (the same proof key as `balances["alice"]`), an
EXCEPT field update (`!.alice = @ - 1`) linearises with
`@` substituted by the old entry, and a literal
dictionary value (the initial predicate's spelling of a
record-valued variable) contributes its entries as
constraints. A conditional in a linear form case-splits:
a fresh variable stands for the conditional, with side
alternatives tying it to each branch under the
condition's constraints, so two conditionals on the same
condition (the drain's `a'` and `b'`) stay correlated
and the mixed alternatives are infeasible; a condition
outside the fragment weakens to "one of the branches",
which stays sound. And an assignment that changes its
variable in every state (a non-zero offset, conditional
offsets non-zero on every branch, an EXCEPT `@` offset)
drops the change conjunct from `ENABLED <<A>>`, which
otherwise puts the enabledness predicate outside the
fragment. Candidate selection now reads expression shape
rather than declared type -- a TLA+ definition carries a
placeholder return type, so `Inv == ...` was invisible as
a staging predicate and `AliceBalance == balances.alice`
as a ranking; predicate-shaped operators are intermediate
candidates, non-predicate-shaped ones variant candidates,
pruned to rankings the fragment can read. The search
also tries the goal edge from every frontier node before
spending a level's other edges, and invariant-shaped
candidates head the node list. Examples/
prove-theorem-variant.tla (the drain, `@variant 3 * a +
b`) and Examples/prove-theorem-via.tla (the bank, `@via
balances.alice = 0`) are the shapes; deleting either
annotation leaves its theorem unproven, as the theorem
engine has no exhaustion fallback. Slice49Tests
(14 tests) pin the annotations, the API/CLI override,
structured staging, DEFINE naming, and the malformed
cases.

## Fiftieth slice: temporal proof search speed

The temporal chain search's cost was repetition, not
search size: identical obligations re-asked per fair
instance, per SF1 premise, and per sibling property;
variant obligations asked expensive-first; branch
alternatives built by copying constraint arrays through
a product; DNF and constraint extraction recomputed per
action, path, and branch combination; and
Fourier-Motzkin variable selection recounting
occurrences inside its comparison. Obligation outcomes
are now cached per engine by exact statement, the
decreasing step is asked before the non-increasing one,
duplicate conjuncts extract once, and the shared work
is computed once. No outcome changes: the same
properties prove, stay unproven with the same reason,
or refute, by the same methods.

## Fifty-first slice: syntactic fast paths

Many obligations the temporal search asks are settled
by their own statement: the goal is a conjunct of the
assumptions, or a weaker bound on the same linear form
(monotonicity), or a disjunction one case split
settles (the ENABLED shape `b > 0 \/ (b <= 0 /\ a > 0)`
under `a > 0`). Those now discharge syntactically:
assumption conjuncts that are side-constraint-free
linear comparisons normalise to interval facts on
primitive forms, and a goal is read against them
(conjunction, disjunction with a bounded case split,
implication, conditional). Step branches take the same
path when the after-state predicate follows from the
invariant/guard conjuncts, extracted constraints that
contradict each other on one form are infeasible
without elimination, and variant candidates the
pending assumptions force below zero are pruned before
their bounded obligation. The recognised shapes are
exactly ones the linear fragment would also decide, so
no outcome, reason, or method string changes; an
identical nonlinear conjunct, which the fragment drops
and leaves unproven, is not taken either.

## Fifty-second slice: early termination of refuted obligations

An obligation the temporal search asks is read only
for provedness, so once a branch, alternative, path,
or action leaves it undecided, the rest of the search
-- which could only upgrade unproven to refuted --
is skipped (`provedOnly` in the obligation drivers).
The one caller that reports a counterexample state
(the weak-fairness enabledness reason) keeps the full
search, and the obligation caches key the two modes
apart. At the edge level, a refuted preservation step
(a step leaving both the source and the target)
refutes every variant's non-increasing step with the
same witness, so the variant loop does not run; an
SF1 edge whose enabledness premise has already failed
likewise stops, since no remaining variant could
discharge it. Fourier-Motzkin returns infeasible the
moment a constant contradiction is derived instead of
eliminating the remaining variables. No outcome,
reason, or method string changes: a refutation found
before any undecided branch is still returned as one,
and the full obligations behind `tla prove` and
THEOREM/PROOF still refute exactly as before.

## Fifty-third slice: dominated-node pruning in the chain search

The leads-to chain search expands every frontier node
against every unreached candidate, and many candidates
are weaker forms of one already expanded: each candidate
also appears disjoined with the target, and the literal
comparisons form implication chains (`a = 3`, `a >= 3`,
`a > 0`, `a >= 0`, ...). A frontier node B is dominated
for a target node S by an earlier-expanded node A --
an earlier BFS level, or earlier in the same frontier --
when A implies B and B implies A or S. Both implications
are syntactic (interval facts over boolean combinations
of linear comparisons, a disjunctive B split into its
disjuncts), the shapes the linear fragment would also
decide. Under those two implications the edge
obligations agree: the pending assumptions B /\ ~S and
A /\ ~S coincide under the invariant, the preservation
goals S \/ B and S \/ A coincide, and so do the variant
non-increasing goals, while enabledness, boundedness,
the fair step, and the decreasing step read only the
pending assumptions and S. So B ~> S discharges exactly
when A ~> S does, and A was already tried first,
reaching S itself when it proved. Pruning B's edge,
goal edge included, therefore cannot change the
outcome, the chain found (a pruned edge would have
failed, or its target was already reached through A),
or the closest reason (a pruned failure is never the
first recorded). Two stand-downs keep that argument
tight: while a strong-fair instance can discharge an
edge by SF1, whose premise search is shape-sensitive
and whose reason is preferred over a generic one, and
when a name in the model contains "SF1", which the
reason preference reads as a substring. The converse
pruning is deliberately not taken: a merely weaker node
that a stronger reached node implies, without implying
the stronger node or S back, has a weaker preservation
goal and can be the essential staging predicate (the
source `count = 5` cannot step to `count = 0`, but
`count <= 5` variants down to it), so it still expands.

## Fifty-fourth slice: obligation-level normalisation cache

The obligation caches keyed on the exact statement, but
the chain search asks one obligation in several boolean
shapes. The pending assumptions of a candidate-or-target
node, `(C \/ T) /\ ~T`, are the candidate's own,
`C /\ ~T`, by absorption; its preservation goal
`T \/ (C \/ T)` is `T \/ C`, and its variant
non-increasing goal `T \/ ((C \/ T) /\ v <= before)` is
`T \/ (C /\ v <= before)`. Obligations are therefore
normalised before they are keyed and solved: assumption
conjunctions flatten and deduplicate, a negated
disjunction splits (`~(D \/ T)` is `~D /\ ~T`), double
negation cancels, negated comparisons flip to the direct
comparison the candidate set spells (`~(a = 0)` is
`a != 0`), disjunctive conjuncts absorb against the
conjuncts around them, comparison conjuncts the rest
already imply by interval facts drop (`a >= 0` beside
`a > 0` -- never on the strength of a contradiction
among the rest, which would dismantle the contradiction
one conjunct at a time), and goal disjunctions and
conjunctions absorb against their own parts. The step
cache key drops the goal name, which only labels a
counterexample no caller reads, and the variant-pruning
check is cached by canonical pending assumptions. An
exact-statement key is tried before normalising, so a
repeat in one shape stays a plain lookup, with the
outcome held under both keys.

The line is drawn where a rewrite stops being one whose
DNF branches the solver already enumerates alike.
Dropping a goal disjunct another disjunct implies
(`count > 0` beside `count >= 0`) looks like the same
kind of redundancy, but it was observed to discharge an
edge the unnormalised statement left unproven -- the
disjunct still shapes the solver's case splits -- and
with it to change the chain found and the method
string, so implied disjuncts stand. The measured effect
is honestly thin: the two-counter model is unchanged
(about 0.6 s through `tla prove` either way), because
dominated-node pruning already removes most duplicate
edges there; the shared entries are the ones pruning
stands down for, strong fairness and non-comparison
candidates, plus the pending shapes sibling properties
and SF1 premises re-ask.

## Fifty-fifth slice: Fourier-Motzkin elimination speed

Elimination ran over string-keyed coefficient
dictionaries, so every round hashed every variable name
it touched: recounting occurrences over the whole
system, looking the eliminated variable up in each
constraint to partition it and again in each pair to
combine, inserting each combined coefficient by name,
and rescanning each stage's whole retained system to
back-substitute. A profile of a dense model (fourteen
counters with pairwise difference bounds, whose step
obligation generates constraints past the cap and stays
undecided) put `solveLinear` at about a third of the
run, the combination closure and dictionary work most
of it.

Constraints now convert once, on entry, to indexed
form: variables are indices into a name table (the
listed variables first, in listed order; a name a
constraint mentions that was not listed is appended and
never eliminated, exactly as before), and each
constraint is its terms sorted by variable. The rounds
are then array scans and merges. Occurrence counts are
taken during conversion -- zero coefficients, which
normalisation drops, are not counted -- and maintained
incrementally, subtracting the constraints a round
removes and adding the ones it generates, so the rest
of the system is never recounted. The partition carries
the eliminated variable's coefficient with each
constraint, so combining a pair does not look it up
again. A stage retains only the positive and negative
constraints that mention its variable, which are the
only ones that can bound it in back-substitution,
instead of the whole system at that round. A combined
constraint is merged from the two sorted term lists and
scanned once for the magnitude cap, the normalisation
gcd, and zero coefficients.

Nothing observable moves: the elimination order
(sparsely-occurring first, ties to the earliest listed
variable), the generated constraints and their order,
the constraint and magnitude caps and where they trip,
and the back-substitution choices are all as before, so
proved/unproven/refuted, the undecided reasons, the
temporal method strings that depend on which
obligations discharge, and the counterexample witness
are unchanged. The dense model still hits the cap and
stays undecided with the same reason -- pruning
redundant constraints down to a decidable system would
change that outcome, so redundant-constraint removal
stays out, as do floor-division coefficient
normalisation (`2x <= 3` to `x <= 1`, exact over the
integers but measured no gain and able to move a cap
undecided to decided) and choosing the variable by
smallest positive-times-negative count (no gain, and it
changes order, witnesses, and cap outcomes). Binary
search for the partition coefficient was also measured
and reverted: term lists are short, and the early-exit
scan wins. One crash is fixed along the way: a
combination whose right-hand-side product overflowed
`Int` trapped instead of reporting the
coefficients-grew-too-large undecided; `Int.min`
coefficients in normalisation and back-substitution
bounds take the same undecided path.

Measured interleaved against the pre-slice binary
through `tla prove`, ten runs each: the dense model at
eight counters 0.299 s -> 0.196 s, at fourteen
0.951 s -> 0.810 s, with `solveLinear` falling from
32.6% to 19.8% of the fourteen-counter profile. The
two-counter model is unchanged within noise around
0.62 s -- most of its obligations discharge before
elimination, so there is little left for this slice to
win there -- and the full suite's test run is 59.5 s
before and after, dominated by checker tests
elimination does not touch.

## Fifty-sixth slice: synthesised strengthening lemmas

The strengthening search only had the model's own Bool
computed properties and unselected invariants to offer; a
model without the needed fact written down got a bare
refutation. Now, when the named search finds nothing, linear
predicates are synthesised from the refuting step and searched
the same way. Candidates are generated over the integer
variables (declaration order, capped at ten): pair differences
and pair sums pinned to their initial values (`x == y`,
`a + b == 6`), the same relations one-sided (`x <= y`), and
single-variable bounds from the initial and counterexample
values (`x <= 3`, `x < 3`). Every candidate is checked to hold
in every initial state exactly, so the initial obligation
cannot fail for a generated lemma; the rest -- preservation
and strength -- is decided by running the proof with the
candidate conjoined, never assumed from the generation
heuristics. A suggestion therefore carries the same guarantee
as a named one, and a genuinely false invariant (an unbounded
counter against `x <= 3`) gets no suggestion: every candidate
either holds in the counterexample, fails initially, or is not
preserved.

Singles are drawn from candidates that fail in the
counterexample before-state -- one that holds there cannot
prove, since the refuting step still breaks the invariant
under it. Pairs come from a capped pool of all candidates
(only one of the two need exclude the counterexample; the
other may guard a different action), with the attempt count
capped like the named search. Named lemmas stay preferred:
synthesis runs only when the named search found nothing.
Results render in the frontend's syntax -- `x == y` for Swift
and DSL models, `x = y` for a TLA+ module -- in
`ProofAttempt.synthesizedLemmas` and as a CLI
`Synthesized strengthening lemma:` line, distinct from the
rerunnable `--lemma` candidate line since the lemma is not in
the model yet. `Examples/prove-synthesized.swift` is the
shape: a transfer whose total `a + b == 6` is synthesised,
verified, and printed. Slice56Tests (6 tests, plus an example
test) pin the equality, sum, and pair cases, the false
invariant getting nothing, named-lemma preference, and the
TLA+ rendering. VM full suite 718 tests pass (test run
61.5 s); corpus 900 batch 895/900 (99.4%) unchanged. macOS
verification stays pending (Mac permission not obtained).

## Fifty-seventh slice: synthesised lemma atoms widened

Synthesis previously only mentioned plain integer
variables, so the dictionary bank, the queue, and any
flag-guarded model got a bare refutation even when the
missing fact was a total or a guard. Candidates now run
over atoms -- integer variables, dictionary entries,
array lengths, set cardinalities -- plus Bool variables.
The shapes widen with them: pair sums and differences get
the weakest bound that still excludes the counterexample
(the queue's `queue.count + received.count <= 3`, where
the initial total is 0 and only `== 0` / `<= 0` were
offered before), Bool candidates pin a flag to its
initial value, equate or disequate a pair, and guard an
atom bound (`!open || x <= 2`), and coefficient forms
(`a == 2 * b`) join the unit forms. Rendering follows the
frontend, down to `balances["alice"] + balances["bob"] = 6`
and `~open \/ x <= 2` for a TLA+ module. The guarantee is
the same as before: holding in every initial state is
checked exactly, and nothing is suggested until the
conjoined proof succeeds.

The Bool shapes need fragment support, which landed with
them: a typed Bool variable is a 0/1 proof variable, so
guards, negations, and flag (dis)equalities extract as
linear constraints. Untyped TLA+ variables read as Bools
deliberately do not encode this way -- `flag # TRUE` with
`flag = 5` is satisfiable, and a 0/1 key would invent a
contradiction -- they stay with the finite-domain
enumeration. A literal `false` conjunct (an assignment
substituted into the after-state predicate) now makes
its branch infeasible instead of merely undecided, and
`pending.contains(item)` / `item \in pending` witnesses
cardinality at least one. Slice57Tests (8 tests, plus an
example test over `Examples/prove-synthesized-dict.swift`)
pin the dictionary, length, cardinality, guarded, pinned,
and coefficient cases and the TLA+ rendering. VM full
suite 727 tests pass (test run 80.9 s); corpus 900 batch
895/900 (99.4%) unchanged. macOS verification stays
pending (Mac permission not obtained).

## Fifty-eighth slice: counterexample-guided lemma synthesis

Singles and pairs of synthesised candidates cannot reach a
model whose missing facts are three or more -- three synced
counter pairs each need their own relation, and any two
lemmas leave the third pair's counterexample standing. The
search now iterates CEGIS-style when singles and pairs fail:
conjoin a candidate that excludes the current
counterexample, prove again in full (not proved-only, so a
refutation yields the next counterexample), and let that
counterexample drive the next candidate, backtracking over
candidate choices when a branch dead-ends. A candidate that
is not preserved, or too weak, is refuted by a step the next
candidate must exclude, so the iteration also repairs a
first guess instead of only accumulating independent facts.
The search is bounded -- at most five lemmas in a
conjunction, twelve candidate choices per counterexample,
48 proof attempts in all -- conjunctions already tried are
not retried under a different addition order, and an
undecided child is a dead end, since it yields no
counterexample to guide the search. The guarantee is
unchanged: nothing is suggested until the conjoined proof
succeeds, and a genuinely false invariant exhausts the
budget and gets no suggestion.

`Examples/prove-synthesized-cegis.swift` is the shape: three
synced pairs synthesise `a == b, c == d, e == f` by
iteration. Slice58Tests (3 tests, plus an example test) pin
the three- and four-lemma conjunctions and the false
invariant still getting nothing. VM full suite 731 tests
pass (test run 59.6 s); corpus 900 batch 895/900 (99.4%)
unchanged. macOS verification stays pending (Mac permission
not obtained).

## Fifty-ninth slice: quantified synthesised lemmas

Pair candidates cannot express a fact about all of a
dictionary's entries once there are three or more: in a
three-account transfer no pair sum is preserved, because
the third account can pay into either side of the pair.
Synthesis now also generates quantified aggregate
candidates over such a dictionary, strongest first: the
pinned total (`balances.values.reduce(0, +) == 9`), the
sign facts (`balances.values.allSatisfy { $0 >= 0 }`),
all-entries bounds at the initial extremes and a few
steps toward the counterexample extreme, and the weakest,
one-sided, and stepped total bounds. Internally each is
the expanded sum or conjunction over the entry atoms --
exactly the shape the linear fragment already decides --
and the quantified Swift rendering is used only when the
dictionary type fixes the key domain to exactly those
entries, so the rendered predicate is the expanded one in
every state; an untyped TLA+ variable, whose domain could
grow, renders expanded instead. Entries are capped at
sixteen, and the pair pool widens when aggregates are
present so they do not crowd out the pair shapes behind
them. Array and set element aggregates stay ungenerated:
their length and domain vary and the fragment has no
element-sum proof variable to decide them with.

`Examples/prove-synthesized-total.swift` is the shape:
three accounts synthesise the total and the nonnegative
all-entries bound together, neither proving alone.
Slice59Tests (5 tests, plus an example test) pin the
total pair, an all-entries bound alone, a total bound
with the sign fact, the TLA+ expanded rendering, and a
false invariant still getting nothing. VM full suite 737
tests pass (test run 62.2 s); corpus 900 batch 895/900
(99.4%) unchanged. macOS verification stays pending (Mac
permission not obtained).

## Sixtieth slice: element-sum proof variables

The element sum of an integer collection is now model
syntax and a proof variable: `queue.reduce(0, +)` on
`[Int]`, `pending.reduce(0, +)` on `Set<Int>`, and
`balances.values.reduce(0, +)` on an Int-valued
dictionary (the DSL spells the first two `queue.sum` /
`pending.sum`; the generated TLA+ reads them through
recursive `ElementSumSeq` / `ElementSumSet` /
`ElementSumValues` operators, emitted only for the
shapes a model reads, and the generated module
round-trips through the TLA+ frontend). Overflow traps,
as Swift's `reduce(0, +)` does. This also makes the
quantified total slice 59 synthesises ordinary syntax a
user can add as an invariant.

In the fragment, a state variable's element sum is an
element-sum proof variable, related through updates
exactly where the relation is linear: append adds the
element, tail subtracts the head -- the same element
variable a `queue.first` read (or the unwrapped
`guard let` binding) and a `queue[0]` subscript produce,
so a consume step's `received += head` cancels it --
insert and remove split on membership (already present
keeps the sum, absent adds or subtracts the element),
an array update subtracts the old element (shared with
a subscript read) and adds the value, concatenation
adds, a conditional collection splits by its condition,
and a dictionary total is the expanded entry sum
through updates. A relational step constraint between
collections links element sums as well as lengths.
Shapes whose sum cannot be related -- a set literal
with a repeated non-literal element (it collapses, so
its sum is not the sum of the spellings), a union,
intersection, or difference -- stay outside the
fragment: the obligation is undecided, never guessed.
Witness reconstruction rebuilds a collection to the
witnessed length, element sum, and elements together,
so a refutation still verifies exactly.

Lemma synthesis gains element-sum atoms beside the
count atoms, so a missing total over a queue or a set
(`queue.reduce(0, +) + received <= 10`) can be
suggested; the search budgets widen for element-sum
forms as they do for quantified aggregates, since the
sum atom sits behind the count shapes. All-elements
bounds over a varying domain (`allSatisfy` over a queue)
are still not generated, and a TLA+ module gets no
element-sum candidates (it has no spelling to render);
the contract is unchanged -- a candidate is suggested
only when the conjoined proof succeeds.

`Examples/prove-element-sum.swift` is the shape:
flushing a queue into `received` needs the element
total as its strengthening lemma, and adding the
synthesised lemma as an invariant proves. Slice60Tests
(12 tests: append, consume cancellation, set
insert/remove, array update, dictionary values, the
repeated set literal staying undecided, queue and set
synthesis, a false invariant getting nothing, compile/
check/generate, DSL equivalence, and the generated
TLA+ round-trip) plus an example test pin it. VM full
suite 750 tests pass (test run 68.7 s); corpus 900
batch 895/900 (99.4%) unchanged. macOS verification
stays pending (Mac permission not obtained).

## Sixty-first slice: allSatisfy bounds

The all-elements bound is now model syntax, closing the
gap slices 59 and 60 left: the quantified all-entries
bound synthesis rendered as
`balances.values.allSatisfy { $0 >= 0 }` could not be
written back into a model, and no all-elements bound
over a queue or a set could be stated or synthesised at
all. `queue.allSatisfy { $0 >= 0 }` on `[Int]`,
`pending.allSatisfy { $0 <= 3 }` on `Set<Int>`, and
`balances.values.allSatisfy { $0 >= 0 }` on an
Int-valued dictionary are expressions (parser, type
checking, evaluation; a named closure parameter is
normalised to `$0`, and the parenthesised closure form
works). The predicate is restricted to a linear
comparison bound on the element -- the element appears
linearly with a nonzero coefficient, the other side is
an ordinary Int expression -- and anything else (a
nonlinear predicate, a non-comparison predicate, a
nested `allSatisfy`, a non-integer collection) is a
named semantic error, not a silent approximation. The
generated TLA+ is the bounded universal
(`\A index \in DOMAIN queue: queue[index] >= 0`,
`\A element \in pending: element <= 3`,
`\A key \in DOMAIN balances: balances[key] >= 0`, with
the binder freshened against the names the base and
predicate read), and the generated module round-trips
through the TLA+ frontend. The DSL spells the same
shapes `queue.allSatisfy { $0 >= 0 }` /
`pending.allSatisfy { $0 <= 3 }` /
`balances.allValuesSatisfy { $0 >= 0 }` (and the
dictionary total `balances.valuesSum`), and the macros
frontend translates `queue.reduce(0, +)`,
`balances.values.reduce(0, +)`, and `allSatisfy`
closures to the DSL forms, so all three frontends
generate byte-identical TLA+ for the same model.

In the proof fragment, a holding bound constrains a
generic element of the collection (an abstract proof
variable keyed by the collection expression and the
predicate, so the hypothesis bounds exactly the
variable the negated goal's "some old element
violates" case reads; a different predicate keys a
different variable and is bounded from the hypothesis
by the branch post-processing instead), every known
dictionary entry under a values bound, and -- for a
constant bound -- the element sum against the count
(`$0 >= 0` everywhere sums to `queue.reduce(0, +) >= 0`;
a strict bound keeps its unit per element). Over a
derived collection it recurses to the parts every
element comes from: an append's or insert's old
elements and new element, a concat's sides, a
conditional's chosen side; a tail or remove bounds
only its own generic element, and an array update
bounds the written value and the updated generic
element. A negated bound is the existence of a
violating element, split over where it can come from
(an old element, the appended/inserted/written value,
a literal's element -- the empty literal is
infeasible --, an updated dictionary entry, recursing
through nested updates); a case the fragment cannot
read stays as an unconstrained alternative rather than
being dropped, which would invent a proof. Because
extraction is conjunct-local, a branch post-processing
pass also bounds the branch's other readings of a
bounded collection -- element-index variables (the
head a consume step adds), dictionary entry variables,
generic elements keyed by another predicate, and
contained elements (`queue.contains(x)`) -- so
`queue.allSatisfy { $0 >= 0 }` is what lets
`received >= 0` survive a consume. The SMT backend
does not translate `allSatisfy`; the conjunct is
dropped there, which only enlarges the system (a sat
witness is still verified exactly), so an SMT proof
that needs the bound stays undecided rather than
guessed.

Lemma synthesis gains all-elements bound candidates
over integer arrays and sets, mirroring the dictionary
all-entries shapes: the sign facts (vacuously true
over the usual empty initial queue), bounds at the
initial extreme, a few steps toward the
counterexample extreme, and the weakest bound that
still excludes it. They sit after the cheaper shapes
so existing searches keep their order, widen the
search budgets like the quantified aggregates, and are
suggested only when the conjoined proof succeeds, as
ever.

`Examples/prove-all-satisfy.swift` is the shape:
consuming a queue into `received` needs the
all-elements bound as its strengthening lemma -- no
count or element-total fact suffices, since a queue
holding [-5, 10] has a nonnegative total and still
consumes below zero -- and adding the synthesised
lemma as an invariant proves. Slice61Tests (12 tests:
append/tail bounds, the hypothesis bounding the head,
set insert/remove, array update, dictionary values,
a false bound refuted, unsupported predicates
rejected, compile/check/generate with the generated
TLA+ round-trip, named closures and guards, synthesis,
DSL equivalence, macro equivalence) plus an example
test pin it; existing assertions unchanged. VM full
suite 763 tests pass (750 + 13, test run 61.4 s);
corpus 900 batch 895/900 (99.4%) unchanged. macOS
verification stays pending (Mac permission not
obtained).

## Sixty-fifth slice: arbitrary expressions as BY facts

The BY-fact gap from the forty-third slice closes: a
`BY` fact may be an arbitrary expression, as in TLAPM.
`PROOF BY n + 1 >= 1, (FairSpec => <>(state = "done"))
DEF Inv` parses each fact with the ordinary expression
parser, so commas inside an application, tuple, or set
do not split the fact list, and `<>P` / `<<x, y>>` are
expressions rather than step references. A single
identifier ending at a fact terminator stays a name --
discharged step, earlier proved theorem, definition, or
backend -- with the meaning it already had; in
particular a definition name asserts nothing, and a
definition used as a fact is written parenthesised,
`BY (Inv)`. Other backend names (`Zenon`, `Isa(...)`,
`PTL`, ...) stay unproven obligations; an operator
application with any other name is an expression fact.

The soundness contract is the point. Each expression
fact is discharged from the context -- ASSUME items,
discharged steps, and earlier BY facts in the same list,
in order -- by the same obligation engine as a goal
(induction, temporal obligations with fairness checked
against the fact's own antecedent, linear implication,
SMT when requested), and only then assumed for the
goal. A fact that is refuted or undecided keeps the
whole obligation unproven with the fact named in the
reason; it is never assumed, so `BY FALSE` and a goal
repeated as its own BY fact prove nothing. A `SMTT`
fact anywhere in the list requests the backend for the
expression facts too, wherever it stands, so a
nonlinear fact before it is discharged by the solver
and then assumed for the linear goal.

Two recognition rules make proved facts usable beyond
the linear fragment, both exact-match only. Modus
ponens: an established implication whose antecedent,
or each of its conjuncts, is itself an established
fact closes the goal, so `BY (FairSpec => <>Q)` closes
`<>Q` under `ASSUME FairSpec` -- a goal that is
unproven without the fact. And the initial/preservation
recognition is tightened: those facts close
`Spec => []Inv` only when the antecedent itself unfolds
to Init /\ [][Next]_vars. Before, discharged initial
and preservation steps (or, now, BY expression facts)
would have closed `Init => []Inv` too, which does not
follow without [][Next] assumed; that shape now stays
unproven however the facts are supplied.

`Examples/prove-by-fact.tla` is the shape (temporal
fact by modus ponens, chained arithmetic facts,
parenthesised definition), and Slice65Tests (12 tests)
pins the contract: proved-then-used, false and
undecided facts never assumed, chaining, commas and
DEF, parenthesised versus bare definition, step and
expression facts mixed at QED, the weak-antecedent
shape, other backends, eventually/tuple parsing, SMT
ordering, and the example. Existing assertions
unchanged. VM full suite 781 tests pass (769 + 12);
corpus 900 batch 895/900 (99.4%) unchanged; site builds.
macOS verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new example (no Java in the VM).

The TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, no library lemmas, no
ASSUME/PROVE in nested expression position, no
USE/HIDE, and step-structure checking goes no further
than the obligations each step generates. BY facts are
no longer names only.

## Sixty-sixth slice: USE/HIDE context steps

The USE/HIDE gap from the forty-third slice closes:
`USE facts [DEF defs]` and `HIDE facts [DEF defs]` are
proof steps -- named (`<1>1. USE ...`), anonymous
(`<1>. USE ...`), or unnamed (`<1> USE ...`, wildcard
level included) -- that adjust the context for the rest
of the proof sequence. An outer USE is visible inside a
step's nested proof; a USE or HIDE inside that nested
proof does not leak back to the outer sequence. The
steps take no proof of their own, and each is one
obligation: proved when every named fact and definition
could be brought in or taken out, unproven naming the
item otherwise (unknown fact, definition, or step, an
undischarged step, a backend name, a HIDE of a fact that
is not in context). A step that fails leaves the context
unchanged: application is atomic.

USE follows the BY contract from the sixty-fifth slice.
An expression fact is discharged from the context and
the earlier facts in the same list, in order, before it
may be assumed, so `USE FALSE` assumes nothing; the
step's DEF part unfolds before its own facts are
discharged, so `USE (Inv) DEF Inv` can prove the fact by
unfolding. A named fact must already be proved -- a
discharged step or an earlier proved theorem -- and a
bare definition name unfolds the definition and asserts
nothing, as in BY. HIDE removes facts (step, theorem,
assumption, or expression, matched modulo local DEFINE
unfolding) and folds definitions: a hidden definition
does not unfold in obligations discharged against the
context, however it is reached, including through
another definition that mentions it, and a hidden
invariant or temporal consequent keeps its induction or
temporal obligation unproven naming the definition
(discharged initial/preservation facts and leads-to
chains, which mention the folded form themselves, still
close their goals). Definitions start usable here --
the prover unfolds operators by default, unlike TLAPM,
where they start hidden -- so `USE DEF` is what undoes
a `HIDE DEF`, and an exact fact match still closes a
hidden-definition goal (`ASSUME Inv PROVE Inv`).

HIDE only narrows the search, and the reporting says
so: an obligation discharged against a narrowed context
that is not proved is unproven, never refuted, because
the counterexample may rest on exactly what was hidden
(hiding the assumption a goal rests on does not refute
the theorem). An explicit BY citation brings a hidden
fact or definition back for that leaf alone -- `BY
<1>1` after `HIDE <1>1`, `BY DEF Inv` after `HIDE DEF
Inv` -- and the enclosing context is unchanged.

Two soundness fixes ride along, both found by writing
the USE tests. A proved ASSUME/PROVE lemma or step now
establishes the implication `assumptions => goal`, not
the bare goal: before, citing such a lemma where its
assumption did not hold proved the goal outright, by BY
and by step fact alike. Modus ponens recognition closes
the goal where the assumption does hold. And a literal
`TRUE` goal is discharged directly, instead of falling
into the linear fragment, which rejected it for the
temporal assumptions around it.

`Examples/prove-use-hide.tla` is the shape (USE a lemma,
chained expression facts, HIDE/USE DEF, hide and restore
a step fact), and Slice66Tests (14 tests) pins the
contract: theorem-fact USE with and without, the three
step forms, expression facts proved first, hide/restore
by USE and by BY, definition folding (module, parameterised,
and local DEFINE) with exact-match closure, hiding an
assumption, unknown items, an undischarged step, proof
sequence scoping, same-step DEF unfolding, no-proof
steps, ASSUME/PROVE facts keeping their assumptions, and
the example. Existing assertions unchanged. VM full
suite 795 tests pass (781 + 14); corpus 900 batch
895/900 (99.4%) unchanged; site builds. macOS
verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new examples (no Java in the VM).

The TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, no library lemmas, no
ASSUME/PROVE in nested expression position, definitions
usable by default rather than hidden, and
step-structure checking goes no further than the
obligations each step generates. BY facts are no longer
names only, and USE/HIDE adjust the context.

## Sixty-seventh slice: nested ASSUME/PROVE

The nested ASSUME/PROVE gap from the forty-third slice
closes, scoped to the positions SANY actually allows.
ASSUME/PROVE is not a general expression -- a
definition body `A == ASSUME TRUE PROVE TRUE` is a
parse error in SANY and stays one here -- but it may
nest as an assumption item inside another ASSUME list
(labelled `lbl :: ASSUME P PROVE Q` or not, the corpus
shape `THEOREM ASSUME ASSUME TRUE PROVE FALSE PROVE
FALSE`) and as a `SUFFICES ASSUME ... PROVE ...` step.
This prover also accepts it as a BY/USE/HIDE
expression fact, under the same
discharge-before-assume contract as other expression
facts: a false nested fact is refuted, named in the
reason, and never assumed. Unnamed step keywords
(`<1> SUFFICES ...`, `<*> ASSUME ...`, and kin) parse
as steps now, as in SANY. The kind keyword of an
introduction may stand without NEW (`ASSUME CONSTANT
x \in S PROVE ...`).

A nested ASSUME/PROVE desugars to the statement it
makes: consecutive plain assumptions conjoin as one
antecedent -- so a nested preservation shape keeps the
`Inv /\ [Next]_vars => Inv'` form QED recognition
reads -- and `NEW CONSTANT n \in S` (or bare `NEW`)
quantifies over its domain, the unbounded `Any` when
none is given. Introduced names are bound by the
quantification and cannot leak into the enclosing
context: an outer goal mentioning the same name reads
the outer name, and the nested assumption alone does
not prove anything about it. `NEW VARIABLE`/`STATE`/
`ACTION`/`TEMPORAL` in nested position has no such
reading and is a parse error naming the limitation,
as is introducing a new operator; both stay available
at statement and SUFFICES level, where the names enter
the proof context directly.

SUFFICES ASSUME/PROVE decomposes into the obligations
its reading states: the statement `assumptions =>
goal` must imply the current goal (discharged by the
step's own proof, against a copy of the context so
context steps inside it cannot leak assumptions into
the remaining steps), and then the PROVE part becomes
the goal with the assumptions and introduced names in
context for the remaining steps of the proof sequence
only. The canonical shape -- `SUFFICES ASSUME Init,
[][Next]_vars PROVE []Inv` under `Spec => []Inv`,
then initial and preservation steps, then QED --
closes: the QED goal `[]Inv` is recognised from the
assumed Init and [][Next]_vars beside discharged
initial and preservation steps (the initial step's
antecedent must itself be assumed, so the facts really
chain), and the ASSUME form of the preservation step
(`ASSUME Inv, [Next]_vars PROVE Inv'`, goal `Inv'`
with Inv and the boxed Next among the facts)
discharges as the step half of induction. A SUFFICES
whose statement does not imply the goal stays
unproven however the remaining steps go.

Two intro rules support the desugaring. A universal
goal -- the form a nested NEW becomes, and a plain
`\A n \in Nat : P` theorem -- is discharged by
introducing its binders as fresh names with their
domain memberships, scoped to the obligation; a
binder shadowing a model variable, constant,
operator, introduced name, or a name the context
facts read is not introduced, so facts about the
outer name cannot leak into the universal and prove
it from a contradictory context. An implication goal
outside the induction and temporal shapes is
discharged by introducing its antecedent conjuncts as
facts for the consequent; a refuted consequent under
them refutes the implication with the same witness.
And `proveImplication` now drops temporal, primed,
and impure assumption conjuncts instead of rejecting
the obligation: proving the goal from the remaining
state-predicate assumptions is sound (dropping only
enlarges the system), while a counterexample under
the remainder is downgraded from refuted to unproven,
since the dropped conjunct may exclude it. That is
what lets state-predicate steps discharge under an
assumed `[][Next]_vars`. The goal itself must still
be a state predicate there.

A soundness hole found while writing the SUFFICES
tests is fixed with it. `antecedentCoversSpec`
accepted any spec-shaped antecedent -- any
non-temporal conjunct as Init, any boxed action as
Next -- so `(x = 0 - 5 /\ [][Next]_x) => []Inv` was
proved by induction over the model's initial states,
a false theorem proved; a different boxed action
likewise counted as the preservation step. Both now
require the antecedent to contain the model's own
expanded Init conjuncts and its own Next boxed over
all variables (a subscript covering only some
variables lets the rest change freely on a stuttering
step). A stronger initial predicate that still
contains the Init conjuncts keeps proving; a
differently-spelled one (`x \in {0}` for `Init == x =
0`) stays unproven, honestly. Structural expression
equality now covers every expression kind (EXCEPT,
record literals, quantifiers, ...), which the
expanded Init/Next comparison needs.

`Examples/prove-nested-assume.tla` is the shape
(SUFFICES ASSUME invariant proof, nested assumption
item, BY nested fact, BY quantified fact), and
Slice67Tests (14 tests) pins the contract: nested
assumption with and without its antecedent, labelled
nesting, NEW non-leakage, SUFFICES canonical and
must-imply shapes, SUFFICES NEW, BY/USE nested facts
(true and false), binder introduction and shadowing,
definition-body parse error, nested NEW VARIABLE
rejection, kind without NEW, the spec-shaped
antecedent hole, and the example. Two Slice44 SMT
tests were adjusted with reasons recorded in place:
binder introduction lets the linear fragment refute
or prove their quantified goals before the solver is
consulted, so the bogus-model and script-shape cases
now use obligations that still reach SMT; no
assertion was weakened. Existing assertions otherwise
unchanged.
VM full suite 809 tests pass (795 + 14); corpus 900
batch 895/900 (99.4%) unchanged; site builds.
macOS verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new example (no Java in the VM).

The TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, no library lemmas,
definitions usable by default rather than hidden, and
step-structure checking goes no further than the
obligations each step generates. BY facts are no
longer names only, USE/HIDE adjust the context, and
ASSUME/PROVE nests where SANY allows it.

## Sixty-eighth slice: step-structure checking

The step-structure gap from the forty-third slice
closes. TAKE, PICK, WITNESS, CASE, and DEFINE steps
are now checked against the goal and context they
stand in, instead of being accepted on sight -- two of
them were unsound as they stood: TAKE introduced its
names unconditionally, so `THEOREM x = 5` with
`TAKE x \in {5}` closed at QED from the introduced
membership, and DEFINE recorded any name, so
`DEFINE x == 5` rewrote the goal `x = 5` to `5 = 5`.

TAKE introduces only binders of a universal goal: the
TAKE binders must match the goal's first binders'
domains (compared modulo local DEFINE substitution
and operator unfolding, renaming allowed), the
introduced names must be fresh -- not a variable,
constant, operator, definition, earlier introduced
name, or a name the facts or goal read free -- and
the remaining goal is the body under the introduced
names, still quantified over any binders not taken.
WITNESS is the dual: only witnesses for an existential
goal, an annotated domain (`WITNESS e \in S`) must
match the binder's, and the memberships are
discharged -- by the step's proof when it has one --
before the goal becomes the body under the witnesses.
A membership that does not hold is unproven, never a
refutation of the theorem. PICK introduces names only
from a matching existential already in context
(assumed or discharged as a step, binders and body
matching up to renaming) or from its own proof of the
existential; the memberships and body enter the
context. Tuple binders stay outside the fragment,
named as such. A structurally invalid step of any of
these forms is an unproven obligation naming the
problem and leaves the goal and context unchanged, so
it proves nothing however the remaining steps go.

CASE steps now record what they establish:
`assumption => goal` for the goal the CASE stood
against (SUFFICES records its implication the same
way). The goal closes from CASE steps only when the
assumptions are exhaustive -- a complementary pair, an
assumption already in context, or a disjunction of
the assumptions the fragment discharges from the
facts -- never from one case whose assumption is not
itself discharged. Hiding a CASE step removes its
implication from that recognition; a BY citation
brings it back for that leaf. DEFINE is atomic and
may not shadow: parameterless definitions only
(parameterised is unproven naming the limit), a fresh
name, no duplicate or sibling mention within one
step. QED/BY reference integrity tightens with it: a
BY/USE/HIDE citation must name a discharged step that
established a fact, so citing a TAKE/WITNESS/DEFINE/
USE/HIDE step (which transform the goal or context),
a future step, the QED step itself, or an
undischarged step is unproven naming the reference.
Step forms are parse errors as theorem statements, as
in SANY; a theorem states a plain expression or an
ASSUME/PROVE.

One fragment gap fell out of WITNESS: a membership
goal `x \in Nat` under `x >= 3` did not discharge,
because the negated membership constraint was
dropped. Negated Nat membership is now `form <= -1`
and negated Int membership infeasible for an integer
form, in assumptions and goals alike.

`Examples/prove-step-structure.tla` is the shape
(TAKE renamed, WITNESS from an assumption, PICK then
WITNESS back, exhaustive CASE, fresh DEFINE), and
Slice68Tests (11 tests) pins the contract: TAKE
same-name/renamed/partial and its three invalid
shapes, WITNESS plain/annotated/partial and its
invalid shapes, PICK from context and from its own
proof and without an existential, CASE exhaustive
versus single, DEFINE fresh versus shadowing, QED
reference integrity, and step forms as theorem
statements. Existing assertions unchanged. VM full
suite 820 tests pass (809 + 11); corpus 900 batch
895/900 (99.4%) unchanged, failures still the 5
verdict-differences; site builds. macOS verification
stays pending (Mac permission not obtained), as does
real TLC/SANY re-verification including the new
example (no Java in the VM).

The TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, no library lemmas, and
definitions usable by default rather than hidden.
BY facts are arbitrary expressions, USE/HIDE adjust
the context, ASSUME/PROVE nests where SANY allows it,
and the step structure is checked against the goal
and context each step stands in.

## Sixty-ninth slice: tuple binders in TAKE/PICK/WITNESS

The tuple-binder limit the sixty-eighth slice named
closes. A `<<a, b>> \in S` binder in TAKE, PICK, or
the goal a WITNESS stands against is checked
componentwise under the same contract: the binder
shape (plain versus tuple, and the tuple arity) and
the domain must match the goal or existential fact
(domains modulo local DEFINE substitution and
operator unfolding, component renaming allowed),
every introduced component name must be fresh
(duplicates included), and a structurally invalid
step is unproven naming the problem and introduces
or supplies nothing. TAKE and PICK record the tuple
membership `<<a, b>> \in S` in the context; WITNESS
reads its witness componentwise -- a tuple literal's
elements, whose arity must match, or `value[1]`,
`value[2]`, ... for any other expression -- and
discharges the whole witness's membership first, a
membership that does not hold staying unproven
rather than a refutation. Partial TAKE/WITNESS over
mixed plain and tuple binders leaves the remaining
binders quantified, and a universal goal with tuple
binders discharges by the same introduction when
proved outright.

The fragment learned the memberships this records:
`<<a, b>> \in S \X T` decomposes to the component
memberships (its negation, one component out; a
tuple of the wrong arity is never in the product),
`<<a, b>> \in {<<1, 2>>, <<3, 4>>}` splits over the
tuples, and a non-literal `pair \in Nat \X Nat`
decomposes positively through `pair[1]`/`pair[2]`
(its negation does not -- the value may not be a
tuple at all -- so that form stays uninterpreted).
A quantified leaf over a finite tuple domain -- a
set of tuples, or a product of finite factors --
enumerates its instances componentwise.

`Examples/prove-tuple-binders.tla` is the shape
(TAKE renamed through a defined domain, WITNESS a
tuple literal, PICK then WITNESS back, TAKE over a
finite set of tuples), and Slice69Tests (8 tests)
pins the contract: TAKE renamed/defined-domain/
mixed-partial/finite-set and plain-versus-tuple,
arity, domain, shadowing, and duplicate-component
invalid shapes; WITNESS annotated/bare/mixed-partial/
non-literal/finite-set and arity, false-membership,
and annotated-domain invalid shapes; PICK from
context and from its own proof and its invalid
shapes; finite tuple quantification in the fragment.
Existing assertions unchanged. VM full suite 828
tests pass (820 + 8); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5
verdict-differences. macOS verification stays
pending (Mac permission not obtained), as does real
TLC/SANY re-verification including the new example
(no Java in the VM).

## Seventieth slice: library lemmas

The standard modules carry a registry of named lemmas
(`libraryLemmas`, `Sources/TLASwift/LibraryLemmas.swift`),
citable as `BY` / `USE` / `HIDE` facts bare
(`BY LenInNat`) or qualified (`BY Sequences!LenInNat`)
when the owning module is `EXTENDS`-ed -- directly,
through a sibling module (lowering now returns the
module with its augmented `extends`), or through the
standard hierarchy (Integers, Sequences, and FiniteSets
each bring Naturals; Reals brings Integers). Citing a
lemma whose module is not extended is unproven naming
the module to add. A proved theorem or a definition of
the same name in the module wins over the library, so a
citation never silently changes meaning. `USE` adds the
lemma for the rest of the proof sequence and `HIDE`
removes it again (hiding one that was never used is
unproven naming it), under the same contracts as any
named fact.

A citation is not trusted: the lemma's statement is
discharged by the same obligation engine, from no
context, before it may be assumed, and discharged
statements are cached per module. The registry
therefore only holds lemmas the linear fragment can
actually prove, and Slice70Tests pins every entry both
ways -- the statement outright (`PROOF OBVIOUS`) and by
citation, bare and qualified. The 22 lemmas:

- Naturals: `NatSubsetInt`, `NatNonnegative`,
  `NatAddClosed`
- Integers: `IntAddClosed`, `IntSubClosed`,
  `IntNatOrNeg`, `IntSquareNonnegative`,
  `IntLeTransitive`
- Sequences: `LenInNat`, `AppendLen`, `ConcatLen`,
  `TailLen` (under `Len(s) >= 1`), `EmptySeqLen`
  (element type pinned to `Seq(Int)`, the fragment's
  sequence reading)
- FiniteSets: `CardinalityInNat` (under
  `IsFiniteSet(S)`), `EmptySetFinite`,
  `EmptyCardinality`, `SingletonCardinality`,
  `SingletonFinite`, `UnionFinite`,
  `UnionCardinalityLe`, `IntersectCardinalityLe`,
  `DifferenceCardinalityLe`

Absent, deliberately, because the fragment cannot
discharge them and citing them would only ever report
unproven: the div/mod identity and remainder bounds,
natural multiplication closure, subset cardinality,
and sequence membership closure.

Two fragment pieces make the registry dischargeable
and cited lemmas usable. A proof-introduced name's
length/cardinality now reads linearly (`Len(s)` for a
binder `s`, `Cardinality(S)` for an unbounded set
binder: a nonnegative integer when it evaluates, the
reading an untyped state variable already got), so
Append/Tail/concat/union length relations recurse
through binders as they did through state variables.
And `IsFiniteSet(S)` extracts as an abstract 0/1
proposition keyed structurally by its argument: a
union decomposes to both sides (its negation splits),
a set literal and an integer range are finite
outright, and a finite intersection or difference
does not decompose -- it does not make its left side
finite.

A cited universal lemma also has to reach a concrete
goal, so universal facts in context -- lemma, proved
universal theorem, or discharged universal `BY`
expression alike -- are instantiated before a leaf
obligation is discharged: a bounded binder at the
terms the facts give memberships in its domain for, an
unbounded binder at the names the goal and facts read
(definitions and operators excluded), nested
universals peeling one layer per pass, all bounded.
Tuple binders do not instantiate. Along the way, a
universal goal whose plain binder shadows a model or
context name is now introduced under an alpha-renamed
binder instead of staying unproven, so a lemma over
`x \in Int` discharges in a module whose state
variable is also `x`; a shadowing tuple binder still
is not introduced.

`Examples/prove-library-lemmas.tla` is the shape
(AppendLen instantiated, Naturals lemmas through
Integers, FiniteSets lemmas at assumed finite sets,
USE/HIDE with a qualified BY citation bringing the
lemma back), and Slice70Tests (7 tests) pins the
contract: every registry entry discharges and cites,
instantiation at context terms, universal expression
facts instantiating, module gating with the missing
`EXTENDS` named, module names winning over the
library, and USE/HIDE. Existing assertions unchanged.
VM full suite 835 tests pass (828 + 7); corpus 900
batch 895/900 (99.4%) unchanged, failures still the 5
verdict-differences; site generation succeeds (9 pages
+ llms.txt). macOS verification stays pending (Mac
permission not obtained), as does real TLC/SANY
re-verification including the new example (no Java in
the VM). The TLAPM gap that remains, stated plainly:
no Isabelle/Zenon/PTL backends, definitions usable by
default (unlike TLAPM), and no liveness proof script
language.

## Seventy-first slice: div/mod identities

Division and remainder were in the linear fragment only
by a constant divisor, and each occurrence got its own
quotient and remainder variables, so even
`a = 3 * (a \div 3) + (a % 3)` stayed unproven -- the
identity relates two readings of one division, and the
fragment held them apart. (The parentheses matter:
TLA+ `%` binds no tighter than `+`, so the unparenthesised
spelling is `(3 * (a \div 3) + a) % 3`.) A variable
divisor was outside the fragment entirely, which kept
the div/mod identity and the remainder bounds out of the
library-lemma registry.

A division now introduces one shared quotient/remainder
pair, keyed by dividend, divisor, and semantics --
flooring for `\div` / `%`, truncating for Swift's `/` /
`%` -- so every occurrence of the same division reads
the same two variables. A constant divisor keeps the
exact equation `a = d*q + r` with the operator's
remainder range. A variable divisor cannot carry that
equation linearly, so the pair splits on the signs of
dividend and divisor: each case carries the remainder
range (`0 <= r < b` flooring with a positive divisor,
`b < r <= 0` with a negative one, the dividend's sign
truncating) and, when the quotient itself is read, its
sign and magnitude bound (`|q| <= |a|` once `|b| >= 1`).
The zero divisor is its own case with both values free:
TLA+ leaves them undefined and Swift traps, so a goal
must hold for every value before it proves, and the
identity and bounds stay unproven -- never refuted --
without a nonzero premise. Omitting the equation only
enlarges the system; a product of the quotient with a
multiple of the divisor, `(k*b + c) * (a \div b)`,
restores it where the goal needs it, linearising to
`k*(a - a % b) + c*(a \div b)` in the nonzero cases and
`c*(a \div b)` in the zero case, where the quotient is
an undefined value the product still reads. Past the
alternative caps, contradictory sign-case combinations
of one division pair read in several places are pruned
instead of giving up; they are infeasible branches, so
outcomes are unchanged, and a Swift invariant holding
the identity and bounds over a variable divisor proves
by induction.

The registry gains the div/mod facts (32 lemmas total):
Naturals `NatDivClosed`, `NatModClosed`, `NatModLt`;
Integers `DivModIdentity`, `ModBounds`,
`ModBoundsNegative`, `DivInInt`, `ModInInt`,
`DivNonnegative`, `DivLeDividend` -- each discharged
from no context before it may be assumed, and pinned
outright and by citation like every entry. Citing two
of them instantiates eight implication instances, whose
DNF split took 14 seconds on the example; modus ponens
therefore widens syntactically -- the antecedent may
follow from the facts by interval monotonicity (`b > 0`
for `b # 0`) and the goal may be a conjunct of the
consequent -- and the citation closes at once (0.07s).
Both checks read only comparison facts, so neither can
borrow the implication itself. The SMT backend also
translates TLA+ `\div` / `%` as SMT `div`/`mod` for any
divisor term (both leave a zero divisor unspecified, so
an `unsat` holds for every value it could take); Swift
truncating division stays literal-divisor only, where
the floor adjustment is exact.

`Examples/prove-div-mod.tla` is the shape (constant and
variable divisor outright, the bounds, and the same
facts cited as lemmas), and Slice71Tests (8 tests) pins
the contract: constant and variable identities and
bounds, quotient products with a divisor multiple, the
zero divisor staying unproven, false truncating claims
not proving, the new lemmas citing, and a Swift
truncating invariant. Existing assertions unchanged.
VM full suite 843 tests pass (835 + 8), test run 66.7s;
corpus 900 batch 895/900 (99.4%) unchanged, failures
still the 5 verdict-differences; site generation
succeeds (9 pages + llms.txt). macOS verification stays
pending (Mac permission not obtained), as does real
TLC/SANY re-verification including the new example (no
Java in the VM). The TLAPM gap that remains, stated
plainly: no Isabelle/Zenon/PTL backends, definitions
usable by default (unlike TLAPM), and no liveness proof
script language.

## Seventy-second slice: subset cardinality and natural multiplication

The last two facts the library registry named as absent
for want of a fragment reading join it. A subset leaf
`S \subseteq T` was read as no constraint at all; it now
splits on the right side's finiteness, reusing the
`IsFiniteSet` abstract keys: finite, the subset is
finite and `Cardinality(S) <= Cardinality(T)`; infinite,
nothing is claimed beyond the infiniteness itself,
because `Cardinality` of an infinite set is unspecified
in FiniteSets and the monotonicity claim would be
unsound without the premise. A finiteness assumption
elsewhere in the branch kills the infinite alternative,
and a syntactically finite right side (a set literal, a
range, a union of those) makes it infeasible outright,
so `S \subseteq {1, 2, 3}` bounds `S` with no premise.
A negated subset claims nothing, and a proper subset
does not prove a strict cardinality bound -- the
disequality leaf carries no cardinality reading, so
that stays unproven rather than guessed.

A general product splits on the factors' signs --
positive (`>= 1`), zero, negative (`<= -1`) -- each
case carrying the product's sign and, for nonzero
factors, its magnitude bounds (`|p| >= |left|` and
`|p| >= |right|`); a zero factor pins the product to
zero. Squares keep their tangent bundle and a product
of two length/cardinality variables its single
nonnegative alternative, so existing shapes do not pay
the nine-way split. The product variable is keyed by
the factor forms, sorted, so `a * b` and `b * a` share
it. Upper bounds on products of unbounded factors stay
undecided. Citing two of the new lemmas at once first
fell through to the branch product over every
instantiated instance (the slice-71 failure shape):
modus ponens could not read `a * b \in Nat` against a
nonnegativity goal, nor `a \in Int` against `a \in Nat`.
The syntactic interval reading therefore takes
membership in `Nat`/`Int` as the interval fact it is,
and a product or division at the top of a comparison
under its shared abstract key with side alternatives
dropped -- dropping them only loses facts, so the
reading stays sound, and an identical nonlinear
conjunct is now taken syntactically (the solver proved
it anyway; Slice51Tests records the change).

The registry gains six lemmas (38 total): Naturals
`NatMulClosed`; Integers `IntMulClosed`,
`MulNonnegative`, `MulNonpositive`; FiniteSets
`SubsetFinite`, `SubsetCardinalityLe` -- the subset
pair keeping the finiteness premise in their
statements. Sequence membership closure remains absent
for the same stated reason as before.

`Examples/prove-subset-product.tla` is the shape (the
subset facts outright and cited, natural multiplication
outright and cited, the sign rules), and Slice72Tests
(6 tests) pins the contract: subset of a finite set
finite and no larger (literal and transitive shapes
included), subset without finiteness and the strict
bound staying unproven, natural multiplication and
commutativity, the sign and magnitude rules, product
upper bounds staying unproven, and the example.
Existing assertions unchanged apart from the Slice51
syntactic-shape expectation above, adjusted with its
reason recorded. VM full suite 849 tests pass
(843 + 6); corpus 900 batch 895/900 (99.4%) unchanged,
failures still the 5 verdict-differences; site
generation succeeds (9 pages + llms.txt). macOS
verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new example (no Java in the VM). The
TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, definitions usable by
default (unlike TLAPM), and no liveness proof script
language.

## Seventy-third slice: sequence membership closure

The last fact the library registry named as absent
for want of a fragment reading joins it. A
`s \in Seq(S)` leaf was read as no constraint at all;
it now reads as an abstract 0/1 proposition keyed
structurally by the sequence and element-set
expressions, like `IsFiniteSet`. The decomposition is
the sound direction only: a negated closure shape
splits over the premises that would close it --
`~(Append(s, x) \in Seq(S))` is `s` out or `x` out,
`~(Tail(s) \in Seq(S))` is `s` out, concat and an
element update (`[s EXCEPT ![i] = v]`, with `@` read
as the old element in the set) split over their
parts, and `SubSeq(s, m, n)` over `s` and the integer
bounds. A holding tuple literal bounds each element
(the empty tuple is in every `Seq(S)`, so its
negation is infeasible; a non-sequence literal is
never in one), a conditional splits over its sides,
and a holding membership widens along the element
sets the fragment can order -- `Seq(Nat)` into
`Seq(Int)`, a constant integer range or set literal
into `Nat`/`Int` as its values allow -- with the dual
narrowing pin on a negated `Seq(Int)`. Set-algebra
membership (`\cup`/`\cap`/`\` on the right) now
decomposes over its sides in either polarity, which
is what an element set written as a union needs. The
converse is not claimed: `Append(s, x) \in Seq(S)`
holding proves neither part, because `Len` of a
non-sequence is unspecified in TLA+, so a closure
shape pins its own proposition and says nothing more
-- the same reason no converse lemma is registered.
Extraction is conjunct-local, so a branch
post-processing pass links readings across an
equality conjunct (`queue = <<>>` beside the negated
goal, a relational `queue' = Append(queue, 1)` beside
`queue' \notin Seq(Int)`), re-extracting each reading
on the other side, chained through further
equalities under the usual cap.

The registry gains six Sequences lemmas (44 total):
`EmptySeq`, `AppendSeq`, `TailSeq`, `ConcatSeq`,
`SubSeqSeq`, and `SeqNatSubsetInt` -- membership
closure and element-type widening, each discharged
outright and by citation under the usual contract.

`Examples/prove-seq-closure.tla` is the shape (the
`TypeOK == queue \in Seq(Int)` invariant preserved
by append/tail steps, closure outright, Nat
preservation and widening, closure cited), and
Slice73Tests (6 tests) pins the contract: closure
shapes proving, composition through nesting and
conditionals, missing premises and a wrong element
type staying unproven, the converse staying
unproven, the TypeOK preservation, and the example.
Existing assertions unchanged. VM full suite 855
tests pass (849 + 6); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5
verdict-differences; site generation succeeds
(9 pages + llms.txt). macOS verification stays
pending (Mac permission not obtained), as does real
TLC/SANY re-verification including the new example
(no Java in the VM). The TLAPM gap that remains,
stated plainly: no Isabelle/Zenon/PTL backends,
definitions usable by default (unlike TLAPM), and no
liveness proof script language.

## Seventy-fourth slice: element-reading type propagation

A holding `s \in Seq(Nat)` was an abstract proposition
with no connection to the elements read out of `s`,
and `Head(s)` was not a linear reading at all, so
neither `Head(s) \in Nat` under `Len(s) >= 1` nor
`s[i] \in Nat` under `i \in 1..Len(s)` could
discharge -- the consume step of a Nat queue could
not bound the head it adds to a total. Now `Head(s)`
reads as the first element, the same variable `s[1]`
produces, decomposed through the shapes that
determine it: a tail's element is the base's next, a
conditional's splits over its sides, an append's
literal-index element is the base's element, the
appended value at the one length where it lands
there, or an unspecified canonical variable past
that. A variable-index read `s[i]` is a canonical
abstract element variable keyed by the sequence and
index expressions, so the same reading in an
assumption and in the negated goal shares one key.
A branch post-processing pass then bounds an element
reading from a holding `Seq(S)` membership of its
sequence -- a conjunct outright, transferred across
an equality, widened along the element sets the
fragment orders, or derived through a closure shape
(tail, append with its element in `S`, concat,
SubSeq, conditional, tuple literal) -- as a split:
the index is below the sequence, past its end, or
the element is in `S`. The bound is therefore only
usable under a range premise the branch actually
carries; without one the out-of-range alternatives
stay feasible and nothing is claimed, which is the
honest reading of TLA+'s unspecified out-of-range
element. The range premise itself now extracts with
linear bounds (`i \in 1..Len(s)`), not just constant
ones, and a conditional sequence's length reads
through its sides. A sequence whose length the
fragment cannot read (a SubSeq) gets no bound: the
split could not state its out-of-range side.

The registry gains three Sequences lemmas (47
total): `HeadNat`, `TailHeadNat`, and
`SeqElementNat`, each keeping its range premise in
the statement and discharged outright and by
citation under the usual contract.

`Examples/prove-seq-elements.tla` is the shape (the
`TypeOK /\ Nonnegative` invariant of a Nat queue
preserved through enqueue/dequeue, head and indexed
readings under their premises, a bounded element
type, an append's head with no length premise, the
lemmas cited), and Slice74Tests (7 tests) pins the
contract: head and indexed readings proving, the
missing-premise and wrong-element-type forms staying
unproven, derived sequences, the invariant
preservation, citation, and the example. Existing
assertions unchanged. VM full suite 862 tests pass
(855 + 7); corpus 900 batch 895/900 (99.4%)
unchanged, failures still the 5 verdict-differences;
site generation succeeds (9 pages + llms.txt). macOS
verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new example (no Java in the VM). The
TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, definitions usable by
default (unlike TLAPM), and no liveness proof script
language.

## Seventy-fifth slice: concat/SubSeq head decomposition

Slice 74 bounded an element reading from a holding
`Seq(S)` membership, but a concat or SubSeq reading
itself stayed a canonical abstract variable unrelated
to the elements it is built from: `Head(s \o t) =
Head(s)` under `Len(s) >= 1`, `Head(s \o t) = Head(t)`
under `Len(s) = 0`, and `SubSeq(s, m, n)[i] =
s[m + i - 1]` under its range premises could not
discharge. Now the reading decomposes as a split on
where the index lands. A concat element is in the
first sequence (`1 <= i <= Len(s)`), in the second
(`Len(s) < i <= Len(s) + Len(t)`, reading
`t[i - Len(s)]`), or out of range, where it stays the
unspecified canonical variable. A literal index
splits on the exact first length, so the head reaches
`Head(t)` -- not `t[1 - Len(s)]` -- in the empty case,
and each side's element is only equated when that
side is long enough to hold it: with `Len(s) = 0` and
`t` empty the head is unspecified, not `Head(t)`. A
SubSeq element is the base element `s[m + i - 1]`
(normalised, so `SubSeq(s, 2, 3)`'s head is `s[2]`)
only inside its range (`1 <= m`, `1 <= i`,
`i <= n - m + 1`, TLAPM's `SeqSubseqApp` premises);
outside it is the canonical variable. Without the
range premise nothing is claimed. The bounding pass
also records the component readings a concat/SubSeq
reading decomposes into, each bounded under its own
range split, so `Head(SubSeq(s, 2, 3)) \in Nat` is
bounded through `s[2]` only when the branch puts 2
inside `s`; past the alternative cap, contradictory
combinations are pruned instead of giving up. A
conjunction or disjunction reached as one leaf -- a
conditional's condition, a decomposition split -- now
extracts over its parts (De Morgan on the negated
side), where before it contributed no constraints and
the split could not be killed by the branch premises.

The registry gains three Sequences lemmas (50
total): `ConcatHead`, `ConcatHeadEmpty`, and
`SubSeqHead`, each keeping its range premise in the
statement and discharged outright and by citation
under the usual contract. The indexed forms
(`ConcatElement`, `SubSeqElement`) discharge as
statements but are not registered: citing them in a
concrete context instantiates the nested index binder
at every name in scope and the assumptions split into
too many disjunctive branches, so they would be
lemmas a proof cannot actually cite; the indexed
decomposition itself discharges by OBVIOUS.

`Examples/prove-seq-decompose.tla` is the shape (the
concat head from either side of the seam, its Nat
bound when either side may supply it, indexed
elements on each side, a SubSeq element and head, the
lemmas cited), and Slice75Tests (6 tests) pins the
contract: concat head and element decomposition,
SubSeq decomposition, the missing-premise forms
staying unproven, citation, and the example. Existing
assertions unchanged. VM full suite 868 tests pass
(862 + 6); corpus 900 batch 895/900 (99.4%)
unchanged, failures still the 5 verdict-differences;
site generation succeeds (9 pages + llms.txt). macOS
verification stays pending (Mac permission not
obtained), as does real TLC/SANY re-verification
including the new example (no Java in the VM). The
TLAPM gap that remains, stated plainly: no
Isabelle/Zenon/PTL backends, definitions usable by
default (unlike TLAPM), and no liveness proof script
language.

## Seventy-sixth slice: instantiation pruning

A universal fact in context -- a cited library lemma, a
proved universal theorem, a discharged universal `BY`
expression -- instantiates before a leaf obligation: a
bounded binder at every term the facts give a membership
in its domain for, an unbounded binder at every name
the goal and facts read, nested universals peeling one
layer per pass. Every kept instance landed among the
assumptions, where each implication instance splits
the DNF branch product, so citing an indexed lemma in
a concrete context instantiated its nested index binder
at every name in scope and the obligation died on the
branch cap, however relevant the one instance at the
goal's index was; the same explosion stopped a chained
citation (`SubsetFinite` feeding `CardinalityInNat`)
and a case-split citation (`DivModIdentity` under no
sign premise) once enough unrelated names were in
scope. An unbounded binder also never instantiated at
its own name, so an index binder `i` could not reach a
context index also named `i` -- the indexed
decomposition discharged by OBVIOUS alone, and the
citation only hurt.

Now an instance is kept only when it can reach the
goal. The check runs on the universal body as a
pattern, with the binders as placeholders for the
terms they instantiated at. An instance is kept when
an antecedent that mentions every binder already
follows from the facts -- its consequent is then a
chaining fact, read or not (`SubsetFinite`'s
`IsFiniteSet(a)` feeding `CardinalityInNat`) -- or
when a compound consequent subterm mentioning every
binder matches a subterm the goal or the facts
already read, with each binder standing for its
instantiated term and any quantifiers still standing
matching as wildcards (an unbounded binder's wildcard
binds only a name, all it will instantiate at).
Checking the pattern rather than the substituted
instance matters: a term the context reads in some
other position -- the `s` in `s \o t`, when `s` is
also the index an instance chose -- cannot make that
instance look relevant, and an antecedent that does
not mention a binder (`i \in 1..Len(s)` for every
second sequence in `ConcatElement`) distinguishes an
instance from its siblings only through a consequent
the goal reads. Definitions unfold on both sides, with
premise-side subterms staying excluded in unfolded
form. A dropped instance is reconsidered on the next
pass, when a kept instance may have made its
antecedent follow or its consequent read; combinations
are enumerated past the kept cap, relevance deciding
which are kept. An unbounded binder now also
instantiates at its own name when the context reads
it. Pruning only drops instances of facts already
discharged, so it cannot prove anything new by itself;
what changes is that obligations which died on the
branch cap now discharge, and no previously proved
obligation in the suite changed outcome.

With that, the indexed forms join the registry (52
total): `ConcatElement` (both sides of the seam, each
under its range premise) and `SubSeqElement` (under
`1 <= m`, `1 <= i`, `i <= n - m + 1`), discharged
outright and by citation under the usual contract,
and citable in a concrete context full of other
sequences and integers. `Examples/prove-seq-decompose.tla`
gains the two citations, and Slice76Tests (5 tests)
pins the contract: indexed citation on both sides of
the seam and for a SubSeq, chained and case-split
instances surviving pruning, and the missing range
premise staying unproven. Existing assertions
unchanged. VM full suite 873 tests pass (868 + 5);
corpus 900 batch 895/900 (99.4%) unchanged, failures
still the 5 verdict-differences; site generation
succeeds (9 pages + llms.txt). macOS verification
stays pending (Mac permission not obtained), as does
real TLC/SANY re-verification including the updated
example (no Java in the VM). The TLAPM gap that
remains, stated plainly: no Isabelle/Zenon/PTL
backends, definitions usable by default (unlike
TLAPM), and no liveness proof script language.


## Seventy-ninth slice: parameter-pack arity

The DSL spelled helper and action arity with overloads
(helpers one to four parameters, actions up to eight) and the
macros diagnosed past those caps, while the source frontend
has no cap. Parameter packs spell every arity in one
declaration, so the caps are gone: `Action` takes
`repeat Param<each A>` and hands the body
`repeat Term<each A>`, `Helper<each A, R>` is one handle type
whose initializer and `callAsFunction` are pack-generic (the
same-type constraint `repeat (each X).ModelValueType == each A`
keeps calls type-checked per argument), and `Declare` takes
any helper. The macro guards are deleted and the generated
handle type is `Helper<...>` at every arity. Call sites are
unchanged; the public `Helper1`...`Helper4` type names are
the one break, replaced by `Helper<...>`.

One inference hazard came with the packs: a wide helper body
of generic-operator additions (`a + b + ... + g` over seven
parameters) timed out type-checking, because the closure
parameters' types arrive through the pack expansion and the
solver explored the generic operator space per operator.
Concrete `Term<Int>` / `Term<Bool>` / `Term<String>` /
`Term<T>` equality overloads beside the generic ones (same
lowering) collapse that search; a seven-parameter sum and a
twelve-parameter action guard now type-check immediately.

The only remaining bound is the analyser's
argument-combination limit (1,000,000), common to all three
frontends: twelve `Bool` action parameters are fine, twelve
`Int` parameters are the same semantic error in every
frontend. Slice79Tests (3 tests) pins a seven-parameter DSL
helper with a twelve-parameter fair action, a declared
six-parameter mixed-type helper with labels, and a
six-parameter macro helper with a ten-parameter fair action,
each byte-identical TLA+ and identical check results against
the source frontend. Existing assertions unchanged. VM full
suite 888 tests pass (885 + 3); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5 verdict-differences;
site generation succeeds (9 pages + llms.txt). macOS
verification stays pending (Mac permission not obtained),
with slices 41-78.


## Eightieth slice: nested enums

The slice-78 parity audit left one structural row: an enum
nested in the model struct was a diagnostic in the source and
macro frontends, while the DSL took the nested type directly.
It is now a finite domain in every frontend. The design
decision is that the IR keeps naming enums flatly -- a nested
`Job.Phase` is the domain `Phase`, its cases print as the same
strings, and the generated module is byte-identical to the
top-level spelling's. The parent name rides on the declaration
only so the qualified spellings (`Job.Phase`, `Self.Phase`)
resolve; a nested enum colliding with a top-level or second
nested enum of the same name is a duplicate-declaration error,
and a wrong qualifier is a semantic error, never a silent read
of the nested enum.

Source: struct member enums (with `@symmetric`), qualified
annotations in every recursive position (`[Job.Phase: Int]`,
`Set<Job.Phase>`, `Self.Item?`), qualified cases and
`allCases` in expressions, switch patterns, and for-in, and
temporal hints resolving the qualified spelling. One ambiguity
is settled by the existing reading: a case named like a
collection member (`count`, `values`, ...) stays unwritable
qualified, as it already was plainly, because
`before.queue.count` is a field's count and the parser has no
types to tell the two apart.

Macros: `@ModelEnum` on the nested enum, missing it a
diagnostic naming the fix; qualified cases translate as the
concrete Swift value, as top-level cases do. Symmetry needed a
new spelling: `@Model(symmetric: Phase.self)` cannot name a
type nested in the struct it annotates (unqualified is out of
scope there, and the qualified `S.Phase.self` is a circular
macro reference -- both measured), so a peer tag `@Symmetric`
beside `@ModelEnum` declares interchangeable cases for a
nested enum, while external enums keep
`@Model(symmetric: User.self)`. `@ModelEnum` also validates
the model-enum subset itself now -- raw type or values, no
cases, duplicate cases, generic -- with the source
frontend's messages, at top level too; previously those
reached the compiler as a broken conformance. (Associated
values joined the subset in slice 94: `@ModelEnum` then
generates the `ModelPayloadEnum` conformance and its case
declaration instead.) The DSL
needed no change: `Var<Job.Phase>` already named the nested
type, and its flat name is what the IR records.

One printed-module defect surfaced on the way:
`Item.allCases.count` generated the array itself instead of
`Len(<<...>>)`, in every frontend, because codegen could not
infer the resolved literal's element type (each enum literal
carried only its own case) and fell back to printing the base.
The checker evaluated the count correctly throughout, so only
the module was wrong -- and the slice-78 equivalence test
compared two equally wrong modules. Enum literals in a
collection literal now infer one element type with cases
unioned, and a literal base's shape decides its member
printing regardless.

Slice80Tests (11 tests) pins source nested against top-level,
DSL nested, macro nested, switch/allCases/collections,
symmetric in both spellings, the semantic errors, the macro
diagnostics, and `Examples/nested-enum.swift` exhausting
3 states. Existing assertions unchanged. VM full suite
899 tests pass (888 + 11); corpus 900 batch 895/900 (99.4%)
unchanged, failures still the 5 verdict-differences; site
generation succeeds (9 pages + llms.txt). macOS verification
stays pending (Mac permission not obtained), with slices
41-79, as does real TLC/SANY re-verification including the
new example (no Java in the VM; its generated TLA+ is
byte-identical to the top-level spelling's, which slice 77
verified).

## Eighty-first slice: explicit domains in the source frontend

The slice-78 parity table's last one-sided spelling is closed:
an explicit parameter domain, spelled `Param(..., in:)` in
the DSL and `@Bounded` in the macros, is now a doc-comment tag
in the source frontend -- `/// @bounded amount 1...2` or
`/// @bounded amount [0, 5, 100]` above the action, repeatable
once per parameter and combinable with `@fair` /
`@strongFair`. The earlier reason for withholding it was that
the source frontend's bounds table is the tla-ts contract and
narrowing there would fork it; the tag does not fork it,
because the table stays the default and the tag is the
explicit opt-in the other frontends already had, landing on
the same `domainOverride` in the IR. Checker, `Next`, and the
fairness quantification all range over exactly the values
written, so the same model in the three spellings generates
byte-identical TLA+ and identical check results.

The domain is a constant expression: a closed integer range
(an `Int` parameter only, as `Param(in: ClosedRange)` and
`@Bounded(_:_: ClosedRange)` are) or a list of values of the
parameter's type -- enum cases, strings, collections -- either
reading the model's constants (`1...limit + 1`), never its
state. It is evaluated once in analysis, so a value of the
wrong type, a reversed or half-open range, a tag naming no
parameter, a second tag for one parameter, and a tag above
anything but an action are semantic errors with the parameter
named, never silently ignored. The argument-combination cap
counts the written domain, and an explicit domain narrows a
wide `Set<T>` parameter past the subset cap, which is the
narrowing that cap's error message now asks for.

Slice81Tests (8 tests) pins source against DSL and macros on
the range spelling, the list spelling reaching outside the
Int bounds, fairness over two narrowed parameters, enum and
string domains, constant-reading domains, the wide-set
narrowing, the semantic errors, and
`Examples/bounded-deposit.swift` exhausting 4 states.
Existing assertions unchanged. VM full suite 907 tests pass
(899 + 8); corpus 900 batch 895/900 (99.4%) unchanged,
failures still the 5 verdict-differences; site generation
succeeds (9 pages + llms.txt). macOS verification stays
pending (Mac permission not obtained), with slices 41-80, as
does real TLC/SANY re-verification including the new example
(no Java in the VM; its generated `Next` quantifies over
`{1, 2}`, the shape slice 77 verified for the DSL and macro
spellings).

## Eighty-second slice: multiple `if` and `guard` conditions

Several conditions in one `if` are supported in the source
and macros frontends, closing the slice-78 parity table's
"multiple `if` conditions are unsupported everywhere" row:
`if open, count < 2`, `if let value = pending, value > 0`,
and interleavings in either order, with a second binding
reading the first. Conditions apply left to right with
Swift's short-circuit order -- a later condition is only
evaluated on the path where every earlier one held, so it may
read an optional binding an earlier condition introduced
without the nil path ever evaluating it. The spelling lowers
to the nested `if` / `if let` the IR already has, the else
body riding each failing path, so the same model written
with several conditions, nested, in the DSL (nested `If` /
`IfLet`), or with the macros generates byte-identical TLA+
and identical check results. No new IR concept was needed.

A mixed `guard` (`guard open, let value = pending, value > 0
else { return }`) is the sequential guards it means, which
is the form the macros already generated and the DSL writes
as several `Guard`s around an else-less `IfLet`; the source
frontend previously spelled only all-Bool and single-binding
guards. Two silent misreadings surfaced and are fixed: the
macros generated the guard form for an `if let` without an
else, disabling the action on the nil path where the source
frontend's `if let` stutters -- the generated code now spells
the else (empty when the source has none), and the DSL gained
an `IfLet` overload with an explicit `else`, whose empty
`else: { }` is that stuttering form, the else-less overload
keeping its guard meaning. And `if var` / `guard var`, which
the macros read as `let`, are now diagnostics naming the fix
in every frontend, as the shorthand binding and a non-Bool
or duplicate-binding condition are clear errors.

Slice82Tests (7 tests) pins multi-condition `if` and mixed
`guard` against the nested and sequential spellings, the DSL,
and the macros, the binding-reading condition exhausting
rather than crashing on the nil path, the else-less `if let`
stutter, the clear errors, and
`Examples/multi-condition.swift` exhausting 12 states (CLI
exit 0). Existing assertions unchanged. VM full suite 914
tests pass (907 + 7); corpus 900 batch 895/900 (99.4%)
unchanged, failures still the 5 verdict-differences; site
generation succeeds (9 pages + llms.txt). macOS verification
stays pending (Mac permission not obtained), with slices
41-81, as does real TLC/SANY re-verification including the
new example (no Java in the VM; its generated paths are the
nested spelling's, which slice 77 verified).

## Eighty-third slice: statements in predicate bodies

A predicate, helper, computed-property, or step-predicate
body may now be statements, in all three frontends, closing
the slice-78 parity table's last statement-shape row.
Branches return early, a `guard` else returns the failing
path's value, a switch case may assign a local and fall
through to the statements after the switch, and a `for`
loop unrolls over its finite sequence accumulating into a
local `var` -- collection mutation (`seen.append(n)`)
included -- or returning early:

```swift
func score(_ value: Int) -> Int {
    switch value {
    case 0: return 0
    case 1: return 10
    default:
        if value < 0 { return -1 }
        return 20
    }
}
var total: Int {
    var sum = 0
    for step in 1...3 { sum += step }
    if let value = pending { sum += value }
    return sum
}
```

Analysis compiles the body by continuation -- each block
compiles to the expression it returns, with whatever runs
after it as the fallthrough path -- so the body desugars to
the conditional expression it means (`score` above is
`IF value = 0 THEN 0 ELSE ...`) and no new IR concept was
needed; the prover and liveness see the same operator a
one-expression body produces. The DSL spells the same
bodies with its statement builder (`Return(value)`,
`Guard(cond) { Return(...) }`, statement-bodied predicate
components, `Derived`, and `Helper`, `Always` /
`ActionConstraint` with a `statements:` label telling the
builder form from the term form, `AppendLocal` and
friends), and the macros translate a statement body to
that builder form while a single-expression body keeps
the term form it always generated. The same model in the
three spellings generates byte-identical TLA+ and
identical check results.

Every path must return. A path that finishes without
returning, a `guard` else that falls through, a bare
`return`, assigning or mutating anything but a local
`var`, a non-exhaustive switch, a branch returning the
wrong type, and statements after a `return` are semantic
errors. Iterating a dynamic set is one too: its order is
unspecified, and one returned value cannot branch over
the orders as an action's paths do, so the error names
the spellings that work (`allCases`, a literal, a range).
Branch and loop expansion is capped, with an error asking
for simpler branches rather than an unbounded conditional.

Slice83Tests (5 tests) pins source against DSL and macros
on a switch helper, a for-accumulating computed property,
a guard invariant, and an `@always` step predicate (48
states exhausted), branch fallthrough and early return
against the conjunction spelling, local collection
mutation in all three frontends, the clear errors, and
`Examples/predicate-statements.swift` exhausting 48
states (CLI exit 0, lint clean). Existing assertions
unchanged. VM full suite 919 tests pass (914 + 5); corpus
900 batch 895/900 (99.4%) unchanged, failures still the 5
verdict-differences; site generation succeeds (9 pages +
llms.txt). macOS verification stays pending (Mac
permission not obtained), with slices 41-82, as does real
TLC/SANY re-verification including the new example (no
Java in the VM; its generated operators are the nested
conditionals slice 77 verified).

## Eighty-fourth slice: a readable record-view handle

A record view's fields can now be read in every frontend,
closing the slice-78 parity table's record-view row. Before,
the source frontend typed the view operator
`[String: Int]` with an empty key domain, so `view["count"]`
named a key outside the domain and `view.count` was read
as a collection member; the DSL `View(fields:)` component
and the macro `@View` record produced no handle another
component could read. A record view is now typed by its
fields (`ValueType.record`, each field at its own type, a
field whose type cannot be inferred left untyped rather
than guessed), extracted and typed before the other
operators so a predicate -- or a later view -- can read it:

```swift
/// @view
var view: [String: Any] { ["count": count, "open": !nonce] }
func bounded() -> Bool { view.count <= 2 }
func openMatches() -> Bool { view["open"] == !nonce }
```

`view.count` and `view["count"]` are the same field read
(the parser cannot tell `view.open` from a qualified enum
case, so analysis resolves a record-typed base to the field
read), a field named `count` is the field and not a
collection's count, and both spellings generate
`view.count` in TLA+. The DSL gains a `RecordView` handle
-- `let view = RecordView("view", fields: [...])`, pinned
with `Declare(view)`, read through its dynamic member
(`view.count`) or `view.field("open", as: Bool.self)`; the
heterogeneous record has no single-typed whole term, so
the handle is fields only. The macros generate that handle
for a record `@View` in computed-property and function
form alike (a non-record `@View` function now generates
the `Derived(..., view: true)` handle too), and a field is
read with the cast subscript real Swift requires for a
`[String: Any]` read -- `(view["count"] as? Int ?? 0)`,
the cast and default dropped because the field is always
present at its type; reading the whole record or
`view.count` (which real Swift reads as the dictionary's
element count) is a diagnostic naming the spelling. An
unknown field or a field read at the wrong type is a
semantic error naming the fields in every frontend, never
a silent misreading. The prover projects a field read of
the expanded record literal to the field's expression, so
`view.count <= 2` proves by induction like `count <= 2`.

Slice84Tests (6 tests) pins the DSL handle and both macro
forms against the source spelling (byte-identical TLA+,
5 states exhausted -- the projection keeps both fields),
the unknown-field and wrong-type errors, the induction
proof, and `Examples/record-view.swift` exhausting 5
states (CLI exit 0, lint clean). Existing assertions
unchanged. VM full suite 925 tests pass (919 + 6); corpus
900 batch 895/900 (99.4%) unchanged, failures still the 5
verdict-differences; site generation succeeds (9 pages +
llms.txt). macOS verification stays pending (Mac
permission not obtained), with slices 41-83, as does real
TLC/SANY re-verification including the new example (no
Java in the VM; its generated record and field selections
are the shapes slice 77 verified).

## Eighty-fifth slice: nested struct state

A struct nested in the model struct (or in another nested
struct) can be held as state through a stored property of
that type, in every frontend. The IR has no record state
variable, so the property desugars to one flat state
variable per leaf field -- `progress.done` is the variable
`progressDone`, `wrapper.inner.value` is
`wrapperInnerValue` -- as the struct sugar itself desugars
to the top-level spelling and a nested enum's flat name is
its identity. The generated module is therefore the flat
spelling's, byte for byte, and the checker, prover, lint,
VIEW/SYMMETRY, and the before-state tuple all work on the
flat names unchanged (a step predicate reads
`before.progressDone`).

```swift
struct Job {
    struct Progress {
        var done = 0
        var total = 2
        var open = true
    }
    var progress = Progress()
    mutating func advance() {
        guard progress.open, progress.done < progress.total
        else { return }
        progress.done += 1
        if progress.done == progress.total {
            progress.open = false
        }
    }
    mutating func reset() {
        guard !progress.open else { return }
        progress = Progress(done: 0, open: true)
    }
}
```

Field reads and assignments (including compound,
subscript-into-a-collection-field, and collection
mutation, `queue.items.append(x)`) rewrite to the flat
name; the type may be spelled plainly or qualified
(`Worker.Queue`, `Self.Progress`), and a field's type may
be an enum, a collection, an optional, a dictionary, or
another nested struct. Assigning the whole value through
the memberwise initializer -- omitted fields at their
defaults -- or copying another property of the same type
assigns every leaf field in declaration order, and
comparing two whole values with `==` / `!=` is the
conjunction of the field comparisons (negated for `!=`).
A `let` field of a `var` value changes only that way, as
replacing the whole value replaces it in Swift; a `let`
whole property's fields are constants. A whole value is
not a term: reading it, passing it, returning it, binding
it locally, or storing it in a collection or optional is
a semantic error naming the fields, as are an unknown
field, an unknown or unlabelled memberwise argument, a
field with neither argument nor default, a recursive
type, a flat name colliding with another declaration, and
a method, computed property, initializer, nested enum, or
tag inside the nested struct. Declaring a nested struct
without holding it is not an error.

The DSL spells the property `StructVar("progress",
fields: [StructField("done", initial: 0), ...])`, pinned
with `Declare(progress)`; a field handle is a `Var` of the
field's type, bound with its type written
(`let done: Var<Int> = progress.done`, or
`progress.field("open", as: Bool.self)` where the type
cannot be inferred), a nested field's handle is
`wrapper.structField("inner").value`, and
`Assign(progress, fields: [MappingField("done", Term(0)),
...])` assigns the whole value with omitted fields at
their initial values. DSL fields are all mutable; a `let`
field is the source frontend's. The macros take the
nested struct as written -- a plain nested `struct`, no
attribute -- and generate one flat handle per leaf field,
so field reads, whole assignment and comparison, and
collection mutation translate to the flat handles; the
same misuses are macro diagnostics naming the fields.

Slice85Tests (10 tests) pins the source spelling against
the flat spelling, the DSL handle, and the macro form
(byte-identical TLA+, identical check results), nested
in nested in all three frontends, collection/enum/
dictionary fields with qualified names, whole comparison
and copy, the semantic errors, and
`Examples/nested-struct.swift` exhausting (CLI exit 0,
lint clean). One existing assertion changed with the
semantics: Slice6Tests' nested struct, an error until
this slice, now compiles. VM full suite 935 tests pass
(925 + 10); corpus 900 batch 895/900 (99.4%) unchanged,
failures still the 5 verdict-differences; site generation
succeeds (9 pages + llms.txt). macOS verification stays
pending (Mac permission not obtained), with slices 41-84,
as does real TLC/SANY re-verification including the new
example (no Java in the VM; its generated module is the
flat spelling's, whose shapes slice 77 verified).

## Eighty-ninth slice: solver subprocess I/O robustness

The SMT backend's stdin write rode
`DispatchQueue.global()`. On macOS the full parallel
suite failed three times in the fake-solver tests
(slices 44/45/65): the tests hit the 10-second solver
timeout starting ~93-107 s in and the test runner died
with signal 13 (SIGPIPE), leaving tests unfinished,
while the same tests alone passed in 0.34 s. Under the
parallel suite the global queue's worker pool saturates
with blocked threads, so the queued write could starve
until the timeout terminated the solver, and the late
write into the closed pipe then raised SIGPIPE in the
host process.

Both pipe ends now run on dedicated threads, as the
stdout reader already did. The writer blocks SIGPIPE
in its own thread (and sets `F_SETNOSIGPIPE` on macOS)
and writes with POSIX `write` in a poll loop bounded
by the solver deadline and a stop flag; the reader is
the same poll shape and publishes its bytes
incrementally, so a grandchild holding the pipe cannot
pin it past the run. A solver that exits without
reading a script larger than the pipe buffer now
surfaces as EPIPE inside the backend, never as a signal
in the host. The soundness contract is unchanged:
`unsat` proves, `sat` refutes only after exact
verification, `unknown`/timeout stays unproven with
its reason.

Slice89Tests (3 tests, written first) pins the
exit-without-reading shape (before the fix it killed
the VM test runner with signal 13), stdin closed early
then hanging (the timeout reason is kept), and 24
concurrent solver runs all delivering stdin. VM full
suite 947 tests pass (944 + 3); corpus 900 batch
895/900 (99.4%) unchanged, failures still the 5
verdict-differences. The code was bundle-synced to
the build Mac at da36932 on 2026-12-24 under the
user's permission for that day, but the full parallel
`swift test` there has not run yet (stopped on an
execution-risk notice over the synced content,
awaiting explicit confirmation to run it), so macOS
verification stays pending with slices 41-88; that run
is also what covers slice 88's macOS paths (the
`pthread_mutex` `CoreLock` and the Foundation
environment dictionary).

macOS verification closed 2026-12-24: under the user's
explicit confirmation that day, HEAD 6265053 (slice 90)
was bundle-synced to the build Mac (macOS 27.2.1, Apple
Swift 6.4.4) and the full parallel `swift test` ran
there: 950 tests in 28 suites passed, with no
fake-solver timeouts and no SIGPIPE runner crash. That
closes the pending macOS range from slice 41 (the slice
41-43 "both platforms" and slice 44 "Mac fake-solver
failure" reports were wrong; nothing had run on the Mac
then) and covers slice 88's macOS paths and slice 90's
`tla-wasm` Darwin build. Real z3/cvc5 on macOS remain
unverified (not installed there).

## Ninety-second slice: while loops by bounded unrolling

`while` and `repeat`-`while` join the model subset in all
three frontends. A loop unrolls at analysis time, as `for`
does over its finite sequence: each iteration branches on
the condition clauses -- Bool expressions and `while let`
bindings, applied left to right as in `if`, a later clause
reading an earlier binding and evaluated only where the
earlier clauses held -- so an action gets one path per
exit depth and a pure body (invariant, helper, computed
property) gets the nested conditional it means. The DSL
spells `While(conditions...)`, `WhileLet(name, optional,
conditions:body:)`, and `RepeatWhile(condition)`; the
macros translate `WhileStmtSyntax` / `RepeatStmtSyntax`,
diagnosing a binding after a Bool clause, a second
binding, and `while var` with guidance. `break` and
`continue` stay diagnostics: fold the exit condition into
the loop condition.

The unrolling is capped at 100 body executions, the
`for`-range cap. A loop that has not exited at the cap
traps: the check crashes with a trace naming the limit
instead of silently truncating the transitions (which
could hide a violation) or disabling the action. In the
generated TLA+ the cap path's trap prints as `FALSE`, so
TLC sees no successor there where the checker crashes --
the checker is the stricter of the two, as with integer
overflow. Exit depths that assign identically (a
`while let` that clears its optional on the first pass, a
`repeat` that resets state) merge into one path with
disjoined guards, so the cap does not manufacture a
hundred duplicate paths; the trapping path never merges.
A `while let` re-check after the body assigned nil
substitutes the nil literal, whose type is unknown, so
the wrapped type falls back to the written expression's
type.

Unrolled trees are large -- a draining loop's assignment
expressions grow with the exit depth -- and two quadratic
corners showed it: lint's duplicate-path key built a
reflection string per node (now a recursive structural
hash ignoring source lines), and the checker's
constant-folding preparation rescanned each subtree for
closedness at every node (now combined bottom-up during
the rewrite). The generated module for
`Examples/while-loops.swift` is still megabytes of
unrolled paths and conditionals; that is the price of
spelling a loop as paths, and TLC parses it as written.

Slice92Tests (5 tests, written first) pins the same model
in the source frontend, the DSL, and the macros to
byte-identical TLA+ and identical check results (68
states exhausted), multi-clause conditions in source and
macros (136 states), the cap crash in an action and in a
predicate, the clear errors (non-Bool condition,
`while let` over a non-optional, `break`, `continue`, a
conditionless `repeat`), and the example. VM full suite
955 tests pass (950 + 5); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5
verdict-differences. macOS verification of this slice is
pending the next build-Mac permission (the 2026-12-24
permission covered slices 41-90; slice 91 was docs only);
the new example has not been through the real TLC/SANY
re-verification yet.

## Ninety-third slice: dynamic-array iteration

`for value in queue` over a state array joins the model
subset in all three frontends. The loop unrolls at
analysis time, as `while` does: each index branches on
the length condition against the array as it stood at
loop entry -- Swift evaluates the sequence once, so
appending to or clearing the array in the body changes
neither what is iterated nor how many iterations run --
so an action gets one exit path per length and a pure
body gets the nested conditional it means. The DSL
spells it `ForEach(name, in: queue.term)` and the macros
translate `for` over an array variable to that; neither
needed a new spelling, since both already lowered to the
same statement the source frontend builds.

The unrolling is capped at 100 iterations, the `while`
cap. A longer array traps: the check crashes with a
trace naming the limit instead of silently truncating
the iteration (which could hide a violation) or
disabling the action. In the generated TLA+ the cap
path's trap prints as `FALSE`, so TLC sees no successor
there where the checker crashes. The accumulated length
conditions simplify to one guard per exit -- exiting at
depth `d` is exactly `Len(queue) = d` -- inserted where
the first length condition stood, so a guard the body
branched on (which may read the element the length
condition bounds) still evaluates after it, and guards
that preceded the loop still evaluate before it. A body
that returns early exits at that depth under the single
strongest length condition; exit depths that assign
identically merge, as a while loop's do.

What does not change: a dynamic set still branches over
every iteration order in an action and is still an error
in a pure body (one returned value cannot branch over
the orders), and iterating a dictionary is still an
error -- their order is unspecified, so no length
condition can spell them. Iterate the key enum's
`allCases` and subscript instead.

Slice93Tests (6 tests, written first) pins the same
model in the source frontend, the DSL, and the macros to
byte-identical TLA+ and identical check results (17
states exhausted), the entry snapshot (appending in the
body does not extend the iteration), body guards and
early return under the simplified length guard, the cap
crash in an action and in a predicate, the clear errors
(dictionary, dynamic set in a pure body, non-collection),
and the example. Slice6Tests' old clear-error
expectation for dynamic arrays was updated with the
reason recorded. VM full suite 961 tests pass (955 + 6);
corpus 900 batch 895/900 (99.4%) unchanged, failures
still the 5 verdict-differences. macOS verification of
this slice is pending the next build-Mac permission (the
2026-12-24 permission covered slices 41-90; slice 91 was
docs only); the new example has not been through the
real TLC/SANY re-verification yet.


## Ninety-fifth slice: string operations

Strings were equality and concatenation only; interpolation
was a parse error. Now `"n=\(count)-\(ready)"` desugars in
the parser to concatenation with a `stringify` conversion
call on each interpolated expression, so no new IR kind was
needed: analysis types the conversion (`Int` prints through
TLC's `ToString`, `Bool` as `IF x THEN "true" ELSE "false"`
-- Swift's spelling, not TLA+'s `TRUE` --, `String` and
plain enum cases as themselves, since a case already prints
as its name string) and rejects payload enums, optionals,
and collections with a semantic error rather than inventing
a spelling. `String(describing:)` is the same conversion;
`String(x)` is the identity, which is what makes
`String(label.prefix(2))` and the bare slice the same term:
the slice methods return `Substring` in Swift and read as
`String` here, a documented deviation of the model subset.

The operations reuse the `.member` / `.call` IR the
collections already had. `count` is `Len(s)`, `isEmpty` is
`s = ""`, `hasPrefix` / `hasSuffix` are length-guarded
`SubSeq` equalities, `contains` is an existential over start
positions (the empty substring is contained, as in Swift,
and the generated form says so too), and `prefix` /
`suffix` / `dropFirst` / `dropLast` are `SubSeq` forms
clamped at the ends. A negative length is not clamped: the
checker crashes on it, as Swift traps, with the trace
naming the step. `uppercased()` / `lowercased()` generate
recursive `UppercasedString` / `LowercasedString` operators
(only the direction used; the names are reserved) mapping
ASCII letters and passing every other character through;
the checker evaluates exactly that reading, so the two
agree even where full Unicode casing would differ -- the
model subset's strings are ASCII-shaped by construction
(bounds `{"", "a", "b"}`), and the deviation is documented
rather than silent.

The DSL spells the operations on `Term<String>` /
`Var<String>` plus a free `Stringify(_:)` for interpolation;
the macros translate interpolation segments to concatenation
with `Stringify` (a format specifier is a macro diagnostic)
and the methods to their DSL namesakes. Translating the
example also exposed a macro gap beside strings: an
assignment whose right-hand side is itself a sequence
(`label = label + suffix`, equally `count = count + 1`) was
"this statement is not supported"; the right-hand side now
re-wraps as a sequence expression and translates.

Slice95Tests (5 tests, written first) pins the same model
in the source frontend, the DSL, and the macros to
byte-identical TLA+ and identical check results, the
clamping and case semantics by value, enum/String
interpolation, the diagnostics (negative length crash,
payload/optional interpolation, `utf8` views, methods on
non-strings), and the example (58 states exhausted, lint
clean). ErrorTests' old interpolation error expectation
was updated with the reason recorded. `tla prove` on the
example is undecided (exit 3): the linear fragment does not
decide string steps and reports so. VM full suite 972
tests pass (967 + 5); corpus 900 batch 895/900 (99.4%)
unchanged, failures still the 5 verdict-differences.
macOS verification of this slice is pending the next
build-Mac permission (the 2026-12-24 permission covered
slices 41-90; slice 91 was docs only; slices 92-95 are
pending); the new example, its generated
`UppercasedString` recursion, and the `ToString`
interpolation form have not been through the real
TLC/SANY re-verification yet.


## Ninety-sixth slice: enum raw values and tuples

An `Int` / `String` raw enum keeps the plain-case domain
and TLA+ spelling (the case name, or a model value under
`@symmetric`); the raw values -- explicit, or
Swift-implicit (Int counts from the previous case,
String is the case name) -- are type information carried
on the case type. `priority.rawValue` desugars in
analysis to a case comparison chain
(`IF priority = "low" THEN 1 ELSE ...`), because the
evaluator sees values, not the raw table;
`Priority(rawValue: raw)` desugars to the optional chain
ending in `Null`, so `if let` binds it as in Swift.
Duplicate raw values, raw beside associated values, a
non-Int/String raw type, a raw value without a raw type,
a wrong-typed raw value, implicit Int overflow, and
`.rawValue` / `init?(rawValue:)` on a plain enum are
diagnostics. The DSL reads the same table through
`RawRepresentable` (`Term.rawValue`,
`Term.fromRawValue(_:)`), and the macros accept the raw
spelling and translate both reads, so all three
frontends generate the same chains.

A tuple is a finite record value: fields `arg1`,
`arg2`, ... in TLA+ (`[arg1 |-> 0, arg2 |-> FALSE]`),
labels kept on the field type as access spelling only,
so a labelled and an unlabelled tuple of the same field
types are the same value and generate the same TLA+ in
every frontend. It can be state, a mutable local
(element assignment by label or position), a parameter
(the domain is the field domains' product,
`[arg1: -3..3, arg2: BOOLEAN]`), a helper or derived
result, an optional, an array/set element, a dictionary
value, and an enum payload; equality and switch
patterns work. A single labelled element is a tuple, a
single unlabelled one grouping, `()` a diagnostic;
tuple dictionary keys and dictionaries of tuples are
diagnosed. The DSL spells the value with `Tuple1`...
`Tuple4` wrappers (a Swift tuple cannot conform to
`ModelValue`), `TupleTerm(...)`, `.first`...`.fourth`,
and `AssignField`; the macros rewrite tuple type
spellings to the wrappers (arity 5 and up is a macro
diagnostic; the source frontend takes any arity) and
translate literals, reads, and element assignment.
Two seams the example exposed: a substituted local's
member read (`local.ready`, which the parser spells as a
qualified-case shape) now moves onto the substituted
value during substitution, as `local.0` already did;
and a canonical `argN` field prints in code generation
even when the base's type does not infer there (a
helper call's result, `combine(...).arg1`).

Slice96Tests (5 tests, written first) pins the same
model in the source frontend, the DSL, and the macros
to byte-identical TLA+ and identical check results,
implicit and String raw values, local/parameter/result
tuples with labelled and unlabelled spellings mixed,
the diagnostics, and the example (100 states exhausted,
lint clean). EnumTests', Slice80Tests', and
Slice8Tests' old raw-value/tuple error expectations
were updated with the reason recorded. VM full suite
977 tests pass (972 + 5); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5
verdict-differences. macOS verification of this slice
is pending the next build-Mac permission (the
2026-12-24 permission covered slices 41-90; slice 91
was docs only; slices 92-96 are pending); the new
example has not been through the real TLC/SANY
re-verification yet.

## Ninety-seventh slice: several files, imports, access control, attributes

A model may be split over several Swift files. The CLI takes
several `.swift` files (`tla Model.swift Types.swift`, likewise
`lint` and `prove`; a `.tla` file still stands alone and mixing
is an error), and the library takes `[SourceFile]` in
`compile` / `check` / `lint` / `prove` / `proveTemporal`. The
files merge into one module the way swiftc merges them: types,
helpers, and constants resolve across files in any order
(constants are ordered by dependency, so a file may use a
constant defined in a file listed after it; a cycle is an
error naming it), declaration order follows the file order,
and the module name comes from the first file. Implementation:
the sources are concatenated with line offsets recorded, so a
doc tag at the end of one file cannot annotate a declaration
in the next, and every error maps back to its file and line
(`TLAError.inFile`); duplicate declarations are rejected
before analysis naming both files, and lint diagnostics carry
their file. One struct model may be accompanied by enums in
other files; top-level state beside a struct, and a second
struct, keep their single-file errors.

An `import` of a known system module (Foundation, SwiftUI,
Dispatch, and the rest of the parser's list; also
`@_exported import`, `@preconcurrency import`,
`@_implementationOnly import`, `@testable import`, and
declaration-kind imports such as `import struct
Foundation.Date`) is accepted and ignored: the subset needs
nothing from it, and a name used from such a module still
fails as an unknown name. Any other module is an error naming
it and telling the user to pass the model's files together:
tla-swift does not load modules, and silently dropping the
import would turn every name from it into a misleading
unknown-name error.

Access control (`public`, `private(set)`, `package`,
`fileprivate`, ...) and inert attributes (`@available`,
`@MainActor`, `@discardableResult`, `@frozen`, `@objc`,
`@inlinable`, `@usableFromInline`, `@Sendable`,
`@preconcurrency`) are accepted and ignored on top-level
declarations, struct and nested-struct members, and enum
cases. A model is one module, so `private` does not hide a
declaration from another file of the same model -- a stated
deviation from Swift file scope. What would change meaning
is diagnosed: property-wrapper and macro attributes (`@State`,
`@Model`), `@available(..., unavailable)`, import-only
attributes off an import, and the `lazy` / `weak` / `unowned`
/ `indirect` / `override` / `required` / `convenience`
modifiers.

Pinned by Slice97Tests (10 tests: cross-file resolution in
both orders with lint and prove, the on-disk
`Examples/multi-file/` example at 5 states, duplicate and
error file attribution, constant cycle, known/unknown
imports, access control and inert attributes, meaning-changing
attributes, empty file list). The multi-file example lives in
a subdirectory, so the real-TLC harness (which globs
`Examples/*.swift`) does not pick its halves up alone; it has
not been through real TLC/SANY re-verification. macOS
verification of this slice is pending the next build-Mac
permission (2026-12-24 covered slices 41-90; slice 91 was
docs only; slices 92-97 are pending).

## Ninety-eighth slice: diagnostic quality

Errors carry a column where the frontend knows one.
`TLAError.parse` and `.semantic` gained an optional
`column` associated value with a default, so the several
hundred existing constructions and the message wording
are unchanged; `description` inserts `, column N` after
the line when present. The Swift lexer derives a token's
column from its offset from its line's start (the lexer
advances its index directly in many places, so a counter
would drift), `Expr` and `Stmt` carry the column beside
the line, and the expression-rewriting passes preserve
it -- without that, an unknown function lost its column
in the resolve pass and only the line survived. The
multi-file layout remaps the line and keeps the column,
which is exact because each file starts at a line start
in the concatenated source.

`rendered(source:)` and `rendered(sources:)` print the
compiler shape -- `file:line:column: message`, the source
line, and a caret spanning the identifier-like token at
the column, tabs expanded so the caret lines up. The
span is read off the source line rather than stored in
the error, so no frontend has to measure it. An error
with no line, or naming a file the caller did not pass,
falls back to the plain description; the CLI's check,
lint, and prove paths print the rendered form, re-reading
the files for the snippet.

An unknown name or function suggests the closest
declared name: edit distance at most 2 on a name of at
least three characters (a transposition like `cuont`
suggests `count`; `zebra` suggests nothing), a case-only
difference always, ties broken by distance then
alphabetically so the message does not depend on
dictionary order. Candidates are the names in scope at
the inference site (state, constants, locals, parameters,
enum types for a name; helpers for a function).

Pinned by Slice98Tests (6 tests). Two exact-message
expectations gained the column with the reason recorded
(ErrorTests, Slice97Tests). macOS verification is
pending the next build-Mac permission (slices 92-98).

## Ninety-ninth slice: break and continue

`break` and `continue`, labelled and unlabelled, join the
model subset in all three frontends, in `while` /
`repeat`-`while` / `for` loops (static, dynamic-array, and
dynamic-set iteration) and in `switch`, in actions and in
pure bodies alike. Swift's targeting rules hold: an
unlabelled `break` exits the innermost enclosing loop or
switch (so inside a switch in a loop it breaks the
switch), an unlabelled `continue` proceeds to the
innermost enclosing loop's next iteration (passing through
a switch), and a labelled jump targets the labelled loop
or switch. `guard ... else { break }` and
`guard ... else { continue }` work as in Swift, the else
path carrying the failing condition's negation (earlier
clauses held, as they apply left to right). The DSL spells
`Break(label:)` / `Continue(label:)` with `label:` on
`While` / `WhileLet` / `RepeatWhile` / `ForEach` /
`Switch`; the macros translate `BreakStmtSyntax` /
`ContinueStmtSyntax` / `LabeledStmtSyntax`, diagnosing a
label on anything but a loop or switch. A jump with no
enclosing loop or switch, an unknown label, `continue` to
a switch label, and a label reused on an enclosing
statement are semantic errors in every frontend (one
validation pass over the body, before expansion).

Expansion carries a jump on the path like a `return`:
statements after it in the jumped-over region are still
checked but do not run, and the target loop or switch
consumes it -- a `break` path leaves the unroll at that
depth, a `continue` path proceeds to the next iteration
(in `repeat`-`while`, to the condition check), and a jump
to an outer label propagates. In a pure body the same
jumps select the nested conditional's branch through
continuation frames for the enclosing loops and switches;
statements after a jump are checked and discarded.

A branching body whose paths both proceed -- a `continue`
beside a fallthrough, an if/else assigning on both sides
-- would otherwise double the paths at every unrolled
depth, so proceeding paths merge at each iteration
boundary: identical outcomes disjoin their guards, and
complementary single-condition guards (the branch the
paths came from) merge into the conditional value under
the common guard prefix. Overlapping paths that are
neither stay separate, since merging them would drop a
transition. A value both paths share as a strict
subexpression -- the previous iteration's value, typically
-- is factored into a `LET` (`tlaMergedValue1`), so the
merged conditional does not duplicate it at every depth;
only strict occurrences factor, so the `LET` evaluates
exactly where both paths would have. Pure bodies do not
merge this way: a branching pure loop body still unrolls
per branch, as it did for if/else before this slice.

Pinned by Slice99Tests (4 tests, written first): the same
model in the source frontend, the DSL, and the macros to
byte-identical TLA+ and identical check results,
hand-computed outcomes (while `break`, `for` `continue`,
labelled break/continue out of nested loops, `guard else
{ continue }` in `repeat`-`while`, `guard else { break }`
over a dynamic array, a pure body's `continue` and
labelled `break` out of a switch), the diagnostics, and
`Examples/break-continue.swift` (lint clean). Slice92Tests'
`break` / `continue` error expectations were removed with
the reason recorded, since they are now supported. VM
full suite 997 tests pass (993 + 4); corpus 900 batch
895/900 (99.4%) unchanged, failures still the 5
verdict-differences; site generation succeeds (9 pages +
llms.txt). macOS verification of this slice is pending
the next build-Mac permission (2026-12-24 covered slices
41-90; slice 91 was docs only; slices 92-99 pending); the
new example has not been through the real TLC/SANY
re-verification yet.

## Hundredth slice: prove over while-unrolled invariants

`tla prove Examples/while-loops.swift` did not finish. The
invariant `small` unrolls to a conditional nested a hundred
deep (102 DNF branches, each a hundred conjuncts), each
action loop to a hundred paths, and the step search
multiplied invariant branches by negated branches by paths,
solving every combination from scratch: extraction and
Fourier-Motzkin over two hundred constraints per combination,
most of them redundant bounds on the loop variable. The
syntactic fast path also re-evaluated a conditional goal's
taken subtree at every level, and the CLI proved the
invariants a second time for a temporal engine with no
properties to prove.

The search now prunes first and solves second. Interval
facts are precomputed per branch group (invariant, guard,
negated), sharing common conjunct prefixes between
consecutive branches, and a combination whose facts already
contradict each other -- the invariant branch fixes the loop
count, only the matching negated branch agrees -- is
infeasible without extraction. A path whose every guard
branch contradicts itself (the unrolled `while let` depths
past the first guard on `nil != nil`, now read as a constant
fact) is skipped before its after-state is prepared.
Redundant bounds on one form are dropped before elimination,
keeping only the tightest in each direction, so the feasible
set is unchanged. A conditional goal is decided by its
condition first, which returns the same answer as the
then-and-else check it subsumes. DNF branches are built
under a shared prefix instead of copying branch arrays at
every conditional level, add/subtract chains flatten into
one accumulated form, comparison facts and identifier
readings are cached per prover, and a temporal engine with
no properties is not built.

What pruning cannot decide is bounded honestly: the step
search carries a work budget of 100,000 branch combinations
(invariant × guard × negated, summed over paths), and past
it the search stops and reports undecided naming the budget,
never a guessed proof; a refutation found before the budget
runs out still stands. `Examples/while-loops.swift` now
reports that undecided in about two seconds (release; it
previously ran past a three-minute cutoff), and the smaller
shapes keep their verdicts: the consume model stays
undecided on the cap branch's trapping witness, and the fill
model still proves.

Pinned by Slice100Tests (4 tests, written first, with time
limits): the consume and fill models above, the drain model
hitting the work budget with the budget named in the reason,
and `proveTemporal` with no properties returning empty
without proving the invariants. VM full suite 1001 tests
pass (997 + 4); corpus 900 batch 895/900 (99.4%) unchanged,
failures still the 5 verdict-differences; site generation
succeeds (9 pages + llms.txt). macOS verification of this
slice is pending the next build-Mac permission (2026-12-24
covered slices 41-90; slice 91 was docs only; slices 92-100
pending).

## Hundred-first slice: tlaplus/Examples conformance

The corpus grew beyond tla-ts: `Conformance/run_examples.py`
runs the exhaustive-search models from the public
tlaplus/Examples repository (not vendored; each
specification's `manifest.json` records TLC's verdict,
runtime, and usually the distinct-state count) whose
recorded runtime is at most a second and distinct states at
most 200,000 — 90 models, verdict compared, counts compared
where both sides exhaust. First run 25/90; the mismatches
were real-world shapes the tla-ts corpus never exercised,
each fixed test-first: prose around the module, `\union` /
`\intersect` / `\times` spellings, proof-only EXTENDS
modules, `.cfg` assignments overriding definitions,
quantified temporal properties, fairness over a disjunction
of actions, INSTANCE refinement whose substituted
expression is primed (a PROPERTY reads it in the after
state; in Next it still fails evaluation, matching TLC and
the corpus), subscript substitution, parameterized action
definitions and `UNCHANGED` inside step predicates, TLAPS
proofs without the `PROOF` keyword, named `ASSUME` facts,
named QED steps, `LET x == CHOOSE x` rebinding, and action
names surviving a disjunction under a quantifier.

After the fixes 45/90 match. The remaining 45 are recorded
in `Conformance/README.md` by cluster: unbundled
CommunityModules, subset-subscript and other fairness
shapes, parser gaps, unknown names from unexpanded
INSTANCE shapes, property classification, one rebinding —
and one open count discrepancy, FlashProtocol exploring
2,786 states against the manifest's 2,024 under `SYMMETRY`,
so symmetry reduction is weaker than TLC's there. No new
intentional deviation.

Pinned by Slice101Tests (11 tests, written first). VM full
suite 1012 tests pass (1001 + 11); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5 verdict-differences;
site generation succeeds (9 pages + llms.txt). macOS
verification of this slice is pending the next build-Mac
permission (2026-12-24 covered slices 41-90; slice 91 was
docs only; slices 92-101 pending).

## Hundred-and-second slice: CommunityModules

The CommunityModules the tlaplus/Examples models extend are
now bundled the way the standard modules are — Folds,
Functions, FiniteSetsExt, SequencesExt, UndirectedGraphs,
VectorClocks, and SVG, in equivalent formulations. Three
operators are rewritten to evaluable forms with the same
value on finite inputs (upstream `AllSubSeqs` folds in
CHOOSE order, `ReplaceAllSubSeqs` searches a bounded-sequence
space, and `AreConnectedIn` quantifies over all sequences;
here the first is index-ordered, the second a left-to-right
scan, the third bounded by the node count, a simple path
being a connectivity witness). `SVGSerialize` returns TRUE
and writes nothing where TLC's override also writes the
animation frame; verdicts and state counts are the same, the
frames are not produced.

Those models also exposed four older defects, each fixed
with a regression test: a LET binding did not shadow a state
variable of the same name (the identifier read preferred the
environment, so `LET x == 5 IN x` read the variable);
PreparedModel inlining could capture a LET-bound or
definition-name argument under the callee's binders (only
plain environment reads inline now); an operator argument
passed on through a LAMBDA was dynamically scoped, so
`FoldLeft(op(_,_), ...)` could rebind `op` to the lambda
itself (operator arguments now capture their operators, and
LAMBDA and function-constructor arguments their
environment); and membership expansion substituted arguments
under the definition's binders, capturing free names (it now
falls back to plain evaluation when capture is possible).
Fairness targets are expanded as expressions: a definition
naming a disjunction (`WF_vars(System)`), an existential
over instances (`WF_vars(\E p \in Peers : Close(p))`), and
Next itself (`WF_vars(Next)`) are fairness on the combined
parameterless action, where parameterised actions were
previously given stronger per-instance fairness. `.cfg`
constant assignments and substitutions resolve in any order,
`IOEnv` is the process environment record, and membership
in a function or record set whose codomain contains
`SUBSET` is checked symbolically instead of enumerating the
powerset.

Examples conformance goes from 45/90 to 49/90:
MCDieHardest, DiningPhilosophers_anim, and MCtcp now match,
state counts included. The remaining four
CommunityModules models fail elsewhere — YoYo on LET
bindings inside an IF branch during action extraction and
on `ENABLED Next` in an invariant, EWD998ChanTrace on a
trace path relative to the Examples root, Hanoi_anim on the
infix `&` definition in `Bits`.

Pinned by Slice102Tests (15 tests, written first). VM full
suite 1027 tests pass (1012 + 15); corpus 900 batch 895/900
(99.4%) unchanged, failures still the 5 verdict-differences;
site generation succeeds (9 pages + llms.txt). macOS
verification of this slice is pending the next build-Mac
permission (2026-12-24 covered slices 41-90; slice 91 was
docs only; slices 92-102 pending).

## Hundred-and-third slice: Examples residual clusters

The clusters slices 101-102 recorded are mostly closed.
Three YoYo defects: LET bindings substituted in
declaration order left an earlier binding's name inside a
later binding's value (substitution now iterates to a
fixpoint, in lowering and in the solver); the predicate
solver expanded a definition reference one layer only, so
`ENABLED Next` never reached the action conjunction (it
now expands until a structural shape appears); and
parameterized LET operators read inside an existential's
domain were inlined only in a few shapes and never
registered with the solver (call inlining walks every
shape with shadowing, parameterless bindings fold into
parameterized values, the solver registers LET operators
as `evaluate` does, and combined fairness paths substitute
parameters into prime constraints too).

Fairness is general now. `WF_e(A)` where e is a subset of
the variables or A is not a Next disjunct — a conjunction,
an existential over one, an IF — is formula fairness:
enabled means `A /\ e' /= e` is satisfiable in the state
(the predicate solver decides; a formula it cannot bound
is a crash, never a guessed enabled, since overstating
enabled would strengthen fairness), taken means a step
satisfies A and changes e. Fairness naming Next disjuncts
over every variable keeps the action path. A subset box
subscript in Spec (`[][Next]_x`) is accepted; successors
still come from Next, as TLC generates them. Temporal
properties read `P => <>Q` (P in the initial state only,
not `P ~> Q`) and `[]<><<A>>_e` / `<><<A>>_e` (A-steps
recur / occur; the violating cycle is a fair cycle
traversing no A-step).

Parser and INSTANCE gaps: infix operator definitions for
`&`, `&&`, `**`, `++`, `||`, `$$`, `??`, `$`, `?` with
precedences from the corpus's recorded groupings (`&`
with `*`, `++` with `+`), one precedence-climbing loop
for user and builtin operators; `RECURSIVE` declarations
propagate through EXTENDS and INSTANCE; recursion
detection respects binder / LET shadowing; INSTANCE
substitution alpha-renames inner binders and parameters a
substitution value would capture or rebind.

Two identity defects: a sequence rebuilt as a function
hashed apart from the equal array (AlternatingBit's Lose
explored states twice), and dictionary entry order leaked
into the fingerprint — both hash canonically now. The
SYMMETRY set is closed under composition, closing the
FlashProtocol count discrepancy from slice 101
(2,786 -> 2,024, the manifest count) and GermanData
(1,461 -> 852).

Examples conformance goes from 49/90 to 67/90. Remaining
23: parser gaps (13), unexpanded INSTANCE unknown names
(8), the PaxosHowToWinATuringAward pair, and
EWD998ChanTrace's trace path.

Pinned by Slice103Tests (13 tests, written first; one
expectation corrected to the hand-counted 5 states). VM
full suite 1040 tests pass (1027 + 13); corpus 900 batch
895/900 (99.4%) unchanged; site generation succeeds
(9 pages + llms.txt). macOS verification of this slice is
pending the next build-Mac permission (2026-12-24 covered
slices 41-90; slice 91 was docs only; slices 92-103
pending).

Slice 104 closes the INSTANCE and Paxos-family clusters
from the Examples residual list. INSTANCE expansion is
recursive, with WITH values composed through the outer
substitution, unsubstituted parameters defaulting to the
inner module's same-named symbol under that substitution,
and substitution values read in the outer scope. The .cfg
forms read scoped definition overrides, parameterized
operator substitution, standard-operator overrides
(`Nat <- MCNat`, `Seq <- MCSeq`), empty sections, and
undeclared-constant assignments (ignored, as TLC does).
The parser reads tuple fairness/step subscripts, unbounded
multi-binders, `ENABLED <<Next>>_vars`, lettered and
anonymous proof steps, `BY DEFS`, DEFINE function
definitions, theorem-statement references (`Name!:`),
qualified calls through an EXTENDed instance, and a bullet
list as an implication antecedent when the `=>` aligns
with the bullets; the CommunityModules Bitwise module is
bundled (negative inputs fail evaluation where TLC's Java
override wraps, a documented deviation). Semantics: a
universal guard over a state-reading domain is a guard,
not a path expansion; Init domains reading another
variable through a definition are not collected early;
quantified fairness binding its remaining argument in the
formula is formula fairness; `[](P => []Q)` is
finite-prefix safety; mapped-definition fairness actions
decide structurally; UNION/SUBSET builder membership and
domains decide without enumerating member sets; a CASE
step's reference inside its own proof names the case
assumption, and `BY <steps>, PTL` discharges from the
cited steps with the built-in prover (a bare `BY Zenon`
stays unproven).

Examples conformance goes from 67/90 to 88/90. Remaining
two: MCPaxosTiny exceeds the harness's 25-second timeout
at 3,921 manifest states (performance, not verdict), and
EWD998ChanTrace's postcondition enumerates a function set
in CausalOrder past the cap.

Pinned by Slice104Tests (32 tests, written first). VM full
suite 1072 tests pass (1040 + 32, run in chunks after
parallel runs OOM-killed workers on this VM; the one
regression found that way, exponential expansion of a
recursive definition in solver target-mention analysis,
is fixed by expanding each definition once); corpus 900
batch 895/900 (99.4%) unchanged; site generation succeeds
(9 pages + llms.txt). macOS verification of this slice is
pending the next build-Mac permission (2026-12-24 covered
slices 41-90; slice 91 was docs only; slices 92-104
pending).


Slice 107 takes the TLAPM residuals that the built-in prover
can discharge soundly. `BY ONLY` and `USE ONLY` now actually
restrict the obligation (or the rest of the proof sequence)
to exactly the cited facts and definitions, as in TLAPM: the
ONLY flag was parsed and ignored before, and definitions
were usable by default even where the script asked for ONLY.
Context facts do not carry in, CASE implications close the
goal only when cited as steps, and uncited definitions stay
folded; an expression fact under ONLY is still discharged
from the full context before it may be cited, which is this
prover's expression-fact contract. A narrowed obligation
that is not discharged is unproven, never refuted, with the
uncited definitions named. Ordinary `BY`/`USE` keep the
documented deviation that definitions start usable.

For liveness proof scripts, a bare `BY PTL` on a temporal
goal is attempted by the built-in temporal rules (WF1/SF1/
variant obligations and leads-to chains through discharged
steps), and an eventually goal now also closes through legs
whose first source the model's Init implies, so a script
staging `Spec => (x = 0) ~> (x = 1)`, `Spec => (x = 1) ~>
(x = 2)` closes `Spec => <>(x = 2)` with `QED BY PTL`.
Isabelle/Zenon/LS4 invocations stay unproven with the
built-in attempt's reason appended -- never substituted
silently -- and a bare `BY Zenon` still proves nothing.
`tla tlapm <file.tla>` is the THEOREM/PROOF obligation
engine as its own entry point (exit 0 proved, 1 refuted, 3
unproven including a module with no theorems, 2 usage or
parse error).

Pinned by Slice107Tests (7 tests, written first). VM full
suite 1081 tests pass (1074 + 7); corpus 900 batch 895/900
(99.4%) unchanged; site generation succeeds (9 pages +
llms.txt). macOS verification of this slice is pending the
next build-Mac permission (2026-12-24 covered slices 41-90;
slice 91 was docs only; slices 92-107 pending). The TLAPM
gap that remains, stated plainly: no Isabelle/Zenon
backends, no general PTL calculus, and definitions usable
by default outside ONLY.


Slice 108 adds JSON output to every command and pins the
exit-code table end to end. `--format human|json` (`--json`
for short) on check, lint, prove, and tlapm: JSON mode
prints exactly one object on stdout and nothing else (no
generated TLA+, no `Checking ...` line), carrying the
command, a status word, the process exit code in
`exitCode`, and the structured detail -- verdict and
explored states, the counterexample trace with each step's
action and state, lint diagnostics with rule/file/line,
proof obligations with counterexample steps, or the
diagnostic error with file/line/column and the human
snippet form. Even a usage error after the flag is one
JSON object (the flag is detected by an early scan, then
validated in each command's own parsing; the last
`--format` wins). Values keep their types: integers,
booleans, strings, and arrays are native JSON, while enum
cases, dictionaries, optionals, sets, model values, and
infinite sets are tagged objects (`{"type":"enum",...}`),
so `.alice` is distinguishable from `"alice"` and a set
from an array. The renderers live in the library
(`JSONOutput.swift`, hand-rolled and Foundation-free like
the rest of the core, keys in insertion order), sharing
the exit code with the human rendering; the human format
is the default and is unchanged.

The exit-code table is now per command in the README,
the website CLI page, and `--help`: 0 success (check: no
violation exhausted or within bound; lint: clean;
prove/tlapm: proved), 1 failure with a witness (check:
violation, deadlock, crash, or postcondition; lint:
warnings; prove/tlapm: refuted), 2 usage/file/parse/
semantic error on every command, 3 prove undecided or
tlapm unproven (including no theorems). Slice108Tests
pin every renderer's status and exit code, and CLI smoke
runs covered all four commands in JSON mode at exits
0/1/2/3 plus the human rendering unchanged.

Pinned by Slice108Tests (7 tests, written first). VM full
suite 1088 tests pass (1081 + 7); corpus 900 batch
895/900 (99.4%) unchanged; site generation succeeds
(9 pages + llms.txt). macOS verification of this slice is
pending the next build-Mac permission (2026-12-24 covered
slices 41-90; slice 91 was docs only; slices 92-108
pending). Remaining CLI parity: config file discovery
and watch mode.


Slice 109 adds config file discovery and watch mode,
closing the CLI parity item. Discovery follows TLC /
tla-ts on every command: `-config` wins over the
sibling `.cfg` beside the model, a missing explicit
config is a file error rather than a silent fall back
to the sibling, and the run prints which config it
read (`Checking TwoPhaseCommit.tla with
TwoPhaseCommit.cfg (discovered beside the model)`);
the JSON object carries the discovery as a `config`
field (`{"path", "source": "explicit"|"discovered"}`,
or null). A `.cfg` or extensionless input names its
model (`tla Counter.cfg` and `tla Counter` check
`Counter.tla`, or `Counter.swift` when no `.tla`
sibling exists). A `.cfg` beside (or given for) a
Swift model -- where `-config` was previously
silently ignored -- now governs the generated module:
its SPECIFICATION / INVARIANT / PROPERTY / CONSTANTS
govern check, lint, and prove of the generated TLA+
instead of the doc-comment tags, so a liveness
PROPERTY there sees the generated Spec, which carries
no fairness; that is documented in the usage text,
README, and website CLI page.

`--watch` (with `--watch-interval SECONDS`, default
0.5) polls the model, its `.cfg`, and sibling
`.tla`/`.cfg`/`.swift` modules by content fingerprint
and reruns the command as a child process (the same
arguments minus the watch flags) on any change --
edit, deletion, recreation, or a sibling appearing --
printing each run's outcome and exit code until
Ctrl-C. With `--format json` each run is one JSON
object per line on stdout and the watch banners go to
stderr, so stdout stays machine-readable. The pure
pieces (discovery, model resolution, snapshots, child
arguments) live in the library
(`ConfigDiscovery.swift`, Foundation-free like the
rest of the core).

Pinned by Slice109Tests (9 tests, written first). VM
full suite 1097 tests pass (1088 + 9); corpus 900
batch 895/900 (99.4%) unchanged; site generation
succeeds (9 pages + llms.txt). CLI checked by hand:
discovered, explicit, `.cfg`-input, and extensionless
check; a Swift model with a sibling `.cfg`; lint and
prove via `.cfg` input; missing explicit config exit
2; and a JSON watch run rerunning on edit with
banners on stderr. macOS verification of this slice
is pending the next build-Mac permission (2026-12-24
covered slices 41-90; slice 91 was docs only; slices
92-109 pending).

Slice 110 deepens type checking in the source frontend.
The lightweight inference already caught most
mismatches; three shapes slipped through to the
checker (or silently into the state). An enum payload
argument was never checked against the payload's
type, so `.failed(code: true)` reached the checker
with a Bool where the domain says Int; payload
arguments are now checked wherever a case is
constructed (assignment, initial value, helper
result, collection element) and in literal switch
patterns. A bare `nil` inferred as "unknown" and so
passed every expected-type check; it now widens a
collection literal to optional elements (`[1, nil]`
is `[Int?]`, likewise set literals and dictionary
values), makes a ternary or `??` result optional,
and is refused where a non-optional value is
required: a collection element or dictionary value
against a known type, a tuple element, an
append/insert/remove/contains argument, a subscript
key or assigned value, an operator operand, a
condition, a string-method argument. Optional
positions still take nil, and `contains` requires
assignment compatibility rather than equality
compatibility, so an `Int?` does not fit
`[Int].contains` while the wrapped `Int` fits
`[Int?].contains`. A set variable no longer compares
equal to an array variable; only the literal spelling
(`seen == [.a, .b]`) is a set comparison. Mismatch
diagnostics name the column of the offending value,
so the snippet caret lands on it. What cannot be
decided soundly still falls to the checker, and no
well-typed shape is newly refused: the full suite is
the regression net.

Pinned by Slice110Tests (9 tests, written first). VM
full suite 1106 tests pass (1097 + 9); corpus 900
batch 895/900 (99.4%) unchanged; site generation
succeeds (9 pages + llms.txt). CLI checked by hand: a
payload mismatch is exit 2 with the caret under the
argument, and the counter example still exits 1.
macOS verification of this slice is pending the next
build-Mac permission (2026-12-24 covered slices
41-90; slice 91 was docs only; slices 92-110
pending).

## Error taxonomy

Slice 111 maps tla-ts's error classes (`errors.ts` in
the original) onto tla-swift's diagnostics, per class.
Every thrown diagnostic carries a stable classification
code -- `TLAError.code` in the library, `error.code` in
JSON output -- so a consumer branches on the class
without matching message text. Two classes that used
to fold into their neighbours are now their own, as in
tla-ts: a malformed `.cfg` is `config`, not a spec
parse error, and an EXTENDS / INSTANCE / import naming
a module that is not there is `missingModule`, not a
generic semantic error. A crash carries
`code: "evaluation"` in JSON and an undecided proof
`code: "undecided"`; a CLI file error (a model or
config that cannot be read, a `.cfg` with no sibling
model) is `code: "file"`, and any other bare CLI
message is `code: "usage"`. Exit codes are unchanged
(the table in the README and on the website CLI page):
every class below that is thrown exits 2, a crash or
violation exits 1, undecided/unproven exits 3.

| Code / outcome | tla-ts class(es) | tla-swift |
|---|---|---|
| `parse` | `TlaSyntaxError`, `TlaSanyFatalError` | `TLAError.parse` with line/column and snippet, for both the Swift subset and TLA+ input |
| `semantic` | SANY semantic errors (`createSemanticError`) | `TLAError.semantic`: unknown name (with did-you-mean), type mismatch, assignment to a constant, unsupported construct, ... |
| `config` | `TlaConfigError` | `TLAError.config`: a malformed `.cfg`, with the `.cfg`'s own line. A `.cfg` entry naming something the module does not declare stays `semantic`, where the lowering reports it |
| `missingModule` | `TlaMissingModuleError` | `TLAError.missingModule`: EXTENDS / INSTANCE with no sibling `.tla`, or an import of an unknown module |
| `evaluation` | `TlaEvaluationError` and its subclasses (`TlaUncodedError`, `TlaHeadedError`, `TlaBoundValueError`, `TlaIncompleteSuccessorError`, `TlaUnassignedError`, `TlaModuleError`, `TlaAssertionError`, `TlaSetBoundError`, `TlaTooManyStatesError`, `TlaWarningAsError`, `TlaIllegalStateError`, `TlaAliasFormatError`, `TlaEndOfInputError`, `TlaCorruptTraceError`, `TlaMissingCheckpointError`, `TlaFeatureUnsupportedError`, `TlaEvalSourceError`) | One class, not twenty: evaluation failure during checking is a crash result with a trace (exit 1), or `TLAError.evaluation` where it is thrown (initial-state and constant evaluation). The message names the construct (overflow, division by zero, unassigned variable, assertion, ...); the subclasses' extra payloads (partial state, variable name) are in the trace instead |
| `file` | `TlaFileError` | CLI only: `code: "file"` in JSON, exit 2. The library takes source text, so no file error reaches it |
| `usage` | (CLI argument errors) | `TLAError.invalidModuleName` / `.invalidBound`, and bare CLI messages, exit 2 |
| `undecided` / unproven | `TlaProofError`, `TlapmBugError`, `TlaProverError`, `TlaMethodError` | Not thrown: `ProofResult.undecided` / an unproven obligation with a reason, exit 3. A refuted obligation exits 1. Nothing is reported proved that was not discharged |
| (no counterpart) | `TlaZenonError`, `TlaIsabelleError`, the SMT family (`SmtUnsupportedError`, `SmtCanceledError`, `SmtMemoryOutError`, `SmtRewriterCanceledError`, `SmtSatCanceledError`, `SmtTacticError`, `SmtDefaultError`, `SmtInvariantError`, `NlsatUnsupportedError`, `PddMemoryOutError`, `SmtParseError`) | The Zenon/Isabelle/SMT backends shell out to external provers; absence, timeout, failure/`unknown`, and untranslatable obligations are unproven/undecided with a reason, never a guessed verdict (slice 119) |
| (no counterpart) | `TlaUnsupportedError`, `TlaJavaException` | An unsupported construct is a `semantic` diagnostic naming it; there is no Java layer to leak exceptions from |
| (no counterpart) | Resource limits: `TlaOutOfMemoryError`, `TlaStackOverflowError`, `TlaStackLimitError`, `TlaHeapLimitError`, `TlaHeapBudgetError`, `TlaStoreLimitError`, `TlaDumpLimitError`, `TlaStoppedAttemptError` | No V8 heap/stack budgets. Search is bounded by `--max-states` and says so ("no violation within bound ... not a proof"); prover search budgets report undecided with the budget named. Entry points run on a 512 MiB-stack worker thread |
| (no counterpart) | Internal-consistency classes: `TlaNativeDifferenceError`, `TlaStepEngineFallback`, `TlaStepEngineDifferenceError`, `TlaWithheldValueError`, `TlaGraphError`, `TlaInvariantError` | tla-ts engine internals (native/step-engine cross-checks, worker value withholding) with no analogue in this implementation |
| (no counterpart) | `PcalError`, `PcalRuntimeError`, `PcalBugError` | No PlusCal frontend |
| (no counterpart) | `TlaTypeScriptError`, `TlaStrippingError`, `TlaLinkError`, `TlaCommonJsLoadError` | No TypeScript frontend; the Swift frontend's diagnostics are `parse` / `semantic` / `missingModule` above |
| (base) | `TlaError` | `TLAError` itself; the `inFile` wrapper is transparent, so `code` is always the inner error's class |

Pinned by Slice111Tests (5 tests, written first). The
slice record with test counts is in TODO.md.

## Hundred-and-twelfth slice: benchmark performance

The three conformance benchmarks were remeasured in release
at the pre-slice HEAD and profiled with `gprofng`. Commit
(282,251 states) spent its time comparing message records:
`checkComparable` sorted each record's entries by building
a sort-key string per field name on every comparison
(23.8% inclusive), set canonicalisation hashed every
record into a `Set` and merged duplicates with a quadratic
`valuesEqual` pass, and sort keys were built from
mapped-and-joined intermediate strings. Philosophers was
spread across the evaluator, EXCEPT path rebuilding, and
retain/release; the queue was already fast and stayed flat
within noise.

The slice removes repeated work without changing any
verdict, state count, trace, or canonical order (the
sort-key order's prefix quirks are pinned by tests):
dictionary entries whose keys are one scalar kind sort by
the scalar itself, which is exactly their sort-key order;
sort keys append into one string; a set of dictionaries (or
arrays) with no optional/set/infinite part inside
canonicalises by sorting keyed pairs and dropping adjacent
duplicates, since key equality decides `valuesEqual` there;
scalar equality skips the comparability checks it always
passes (two model values still go through the
typed-spelling rule); record equality tries the pairwise
entry order before searching; EXCEPT walks its path by
index; fingerprint strings mix eight bytes at a time (the
128-bit fingerprint values change, which nothing persists;
the hi half is still `fastStateHash`).

Same-session interleaved release A/B on the VM, single
worker, medians: commit 52.31 s -> 40.89 s, philosophers
5.42 s -> 4.98 s, queue 0.45 s -> 0.46 s (flat; runs
overlap, no improvement claimed). Peak RSS unchanged,
state counts unchanged, corpus 900 batch 895/900 (99.4%)
unchanged. Details and run counts are in
Conformance/README.md. Pinned by Slice112Tests (4 tests).

## Hundred-and-thirteenth slice: Examples batch widened

The tlaplus/Examples batch widened to a recorded TLC
runtime of at most 5 seconds (120 models, user-approved
input processing): 99/120 matched before this slice,
100/120 after. PaxosHowToWinATuringAward/MCPaxosTiny
(3,921 states) had timed out at 60 s with set
canonicalisation building sort-key strings by repeated
`String` appends (62% inclusive in `gprofng`); sort keys
now build into a reserved UTF-8 byte buffer decoded
once, and dictionary/array keys are memoised in a
bounded cache, for 38.4 s with verdict and count
unchanged. `CausalOrder` (VectorClocks) is now a native
builtin: a topological order of the happened-before
relation, smallest ready entry in TLC's value order,
memoised on log and clock -- a permutation satisfying
IsCausalOrder whenever one exists, not necessarily the
permutation upstream's CHOOSE over the function set
would pick. EWD998ChanTrace thereby loses its
function-set enumeration crash and reaches a
postcondition verdict in about 31 s, but the trace
search still stops after 5 explored states with
TraceAccepted violated against the manifest's success;
that gap and the widened batch's remaining clusters
(parse gaps, unknown names, temporal PROPERTY shapes,
one function-set enumeration, four 60 s timeouts) are
recorded in Conformance/README.md. Pinned by
Slice113Tests (4 tests).


## Hundred-and-fourteenth slice: Examples residual clusters

The widened tlaplus/Examples batch (120 models) went
from 100/120 to 107/120 matched against the manifest.
EWD998ChanTrace's trace is accepted at last (661
states): its VIEW reads `TLCGet("level")`, and the VIEW
was evaluated at the wrong runtime level -- level 0 for
the first initial state, 1 for later initials, the
source state's level for a successor -- so the matching
initial's successor merged with the initial itself and
the search stopped after 5 states. The VIEW now reads
the state's own level, with the caller's level restored
for the action constraint. Behind that, a step
predicate converts `<<A>>_e` / `[A]_e` (the trace
constraint's `IsInitiateToken` disjuncts) instead of
crashing on a temporal formula, and
`ndJsonDeserialize` is memoised by path and file text
instead of re-parsing 654 lines per successor.
MCLiveWriteThroughCache matches too (5,196 states):
`[]<>P \/ []<><<A>>_e`, the expansion of weak fairness,
classifies with P restricting the violating cycle, and
a quantified conjunction of fairness no longer drops
every instance but the first -- each entry's synthetic
combined action shared a name, and only an identical
combined action is reused now. CoffeeCan's
IF-then-eventually and nbacg's `P => []Q` / `([]P) =>
<>Q` classify; `UNCHANGED` of a tuple definition
expands in relational-action extraction (SDP); binder
domains collect state reads transitively through
definitions (allocator; SimplifiedFastPaxos now parses
but times out); definable backslash infix operators
read from EXTENDed modules and a scoped
standard-operator cfg override falls back to unscoped
when the scoped module was merged by EXTENDS
(LeastCircularSubstring; broader than TLC's scoping,
recorded in Conformance/README.md). `atoi`, `BY DEF **`,
and a WellFoundedInduction bundle move TestGraphs,
MCQuicksort, and byzpaxos to their next gaps, and the
conjunction solver charges incremental solutions, so
MCBinarySearch's Init passes its budget and stops at
the function-set cap instead. Remaining: 13 mismatches
(parse gaps, two unknown-name shapes, one function
set, five 60 s timeouts), recorded in
Conformance/README.md. Corpus 900 batch 895/900
unchanged. Pinned by Slice114Tests (15 tests).

Slice 115 closed the Examples parse/unknown-name
clusters (\cdot composition, subexpression !(args),
cfg = [Module] override, nested INSTANCE chains,
operator-constant substitution, lazy function-set
enumeration), taking the <=5 s batch from 107/120 to
112/120; the remaining 8 are 60 s timeouts. Constant
folding no longer folds expressions reading
binder-bound names free, and the predicate solver no
longer truncates partial assignments mid-search.
Corpus 900 batch 895/900 unchanged. Pinned by
Slice115Tests (26 tests).

Slice 116 took the <=5 s Examples batch from 112/120 to
115/120 by fixing three timeout causes profiled on small
models: symmetry canonicalisation computes candidate sort
keys without building permuted candidates (fused key
walk, early prefix abandonment, prepared kind-gated
lookup tables), IOEnv is a closed constant whose record
is built once per process, and the deserialize cache
validates by size+mtime stamp instead of re-reading the
trace file per successor. SimplifiedFastPaxos >65 s to
46.4 s (1,207 states), TestGraphs >65 s to 16.8 s (2,590),
EWD998ChanTrace 60.7 s to 16.8 s (661); verdicts and
state counts unchanged. Remaining 5 are 60 s timeouts
(MCCRDT, GameOfLife, SlidingPuzzles, TransitiveClosure,
YoYoAllGraphs). Corpus 900 batch 895/900 unchanged.
Pinned by Slice116Tests (4 tests).
Slice 117 profiled the five remaining Examples timeouts
and fixed the common bottlenecks: bundled
UndirectedGraphs connectivity is a reachability closure
instead of path enumeration over function sets
(YoYoAllGraphs' Init, 98.7% of its profile, went from
>45 s at a 100-state bound to 2.3 s), canonicalisation
and comparability validation memoise and take
already-canonical fast paths, structural pairs
(edge sets, message records) are trivially comparable,
name collection accumulates into one set, and
substitution returns the expression untouched when no
assignment name appears instead of rebuilding the tree.
Bounded same-session A/B: SlidingPuzzles 1,000 states
7.3 s to 4.4 s, MCCRDT 1,000 states 2.07 s to 1.92 s,
GameOfLife 2,000 states 1.79 s to 1.95 s (no
improvement; evaluator retain/release dominates).
Examples stay 115/120 — none of the five reaches the
60 s cap yet — and the corpus 900 batch stays 895/900.
Pinned by Slice117Tests (10 tests).
Slice 118 attacked the evaluator overheads slice 117
named: `Value` hashing is the fast structural mix
instead of the synthesised SipHash walk (Hasher
seeding/combining/finalising was a top cost wherever
values hash into a set or dictionary), captured
bindings for LET and operator arguments are collected
and installed by interned name id instead of string
sets plus interner-lock lookups per invocation, and
scalar-tuple sets and tuple-keyed dictionaries order
structurally — exactly the sort-key order, pinned
against built keys — instead of building a sort key
per element or key. Same-session interleaved A/B
(release): GameOfLife 4,000 states 1.91 s to 1.34 s,
SlidingPuzzles 1,000 states 4.56 s to 4.28 s, MCCRDT
and YoYoAllGraphs bounded runs unchanged within noise;
benchmarks commit 282,251 states about 32.8 s to
29.8 s (two pairs), philosophers and queue unchanged
within noise. Examples stay 115/120 — none of the
five timeouts reaches the 60 s cap yet — and the
corpus 900 batch stays 895/900. Pinned by
Slice118Tests (5 tests).

## Slice 119: Isabelle/Zenon backend invocation

`BY Isabelle`, `BY Isa("blast")`, and `BY Zenon` now
request external backends (`ProofBackends.swift`), under
the SMT backend's soundness contract. The obligation --
context/cited facts plus the goal, usable definitions
expanded, hidden definitions folded as opaque atoms --
is translated to an Isabelle/HOL theory session
(`isabelle build`, exit status is the success response)
or a TPTP first-order problem for Zenon (`zenon -p0
-itptp -`, `PROOF-FOUND` is the success response;
ordered-ring axioms carry the arithmetic symbols, since
FOF has no arithmetic theory). Only success proves;
failure, a missing executable, a timeout, and a goal
outside the translatable fragment (integer/Bool
arithmetic and logic, quantification over
Int/Nat/BOOLEAN/ranges/finite sets; temporal goals
included) stay unproven with the reason named, and a
backend never refutes. Facts outside the fragment are
dropped, which only makes the goal harder. A bare
backend request asks that backend alone; beside cited
facts the built-in prover remains the fallback and the
reason names both, and a backend fact anywhere in the
list also attempts the expression facts, as SMTT does.
Discovery is `$TLA_ISABELLE` / `$TLA_ZENON`, then PATH,
or the explicit options / `--isabelle=PATH` /
`--zenon=PATH` flags; the Isabelle tactic is checked
against an allowlist so a proof script cannot smuggle
`sorry` into the generated theory. This is not TLAPM's
Isabelle/TLA+ object logic or its extended Zenon: set
theory beyond the fragment stays unproven. The external
process runner is now shared by all three backends
(slice-89 pipe servicing unchanged). Verified with fake
backends (Slice119Tests) and against the real Zenon from
the TLAPS 1.5.0 bundle in a temp directory (not
committed): it proves `n + 0 = n` from the generated
problem and stays unproven, naming its own error, on
the nonlinear obligation it cannot close. The bundle's
Isabelle is 2011-1, which has no `build` tool, so the
real-Isabelle path is unverified against a modern
Isabelle (the official Linux archive download failed
with an empty reply); the gated real-backend tests run
wherever `isabelle`/`zenon` are on PATH.

## Slice 120: remaining timeout performance (116/120)

TransitiveClosure's ASSUME enumeration was dominated by
TC3 = TC4 (74.5 s of the 76.5 s first ASSUME), through
two memoisation refusals: a call to a LET operator
read as a caller-supplied operator parameter, so
TC1/TC4 could not memoise by argument, and a
parameterless LET value referencing a sibling binding
(TC4's `RR == TCR(T \ {r})` reads `r`) counted as
recursive, so RR re-evaluated TCR at every read in the
comprehension predicate, branching exponentially down
the recursion. LET operator calls are pure exactly
when the binding body, checked in definition scope,
is (binder and parameter shadowing still refuse), and
a LET value referencing a sibling may cache its first
evaluation; only a self-read stays uncached, and the
cache is stored after success. TransitiveClosure went
from >70 s (96.1 s with the LET-operator fix alone) to
9.5/9.4 s with the verdict unchanged, taking the
Examples batch to 116/120. The remaining four 60 s
timeouts (MCCRDT, GameOfLife, SlidingPuzzles,
YoYoAllGraphs) are unchanged within noise on bounded
1,000-state runs and still exceed the per-model cap.

## Slice 121: remaining timeout performance (116/120)

Profiling the four remaining 60 s timeouts showed
substitution's entry scan dominating YoYoAllGraphs
(`substituting` 52% inclusive, `collectAppearingNames`
35%, `Set<String>` insertion 19%) and SlidingPuzzles.
Every `substituting` call built the full appearing-name
set plus a name set per assignment value, and the
shadow-narrowed recursive calls omitted `valueNames`,
re-entering that scan over the whole subtree at every
binder body. The entry scan now decides relevance,
renaming, and binder presence in one walk with no name
set built; value name sets are collected only when a
binder could capture; narrowed calls keep assignments
and value names paired; the captured-name union is
built only on an actual capture; and name scans walk
children through a visitor instead of allocating a
child array per node. Same-session interleaved A/B
(release, bounded runs): YoYoAllGraphs 1,000 states
9.8 s to 6.5 s, SlidingPuzzles 1,000 states 4.2 s to
3.7 s, MCCRDT and GameOfLife unchanged within noise,
benchmarks unchanged. The batch stays 116/120: the
same four models still exceed the 60 s cap, honestly
recorded rather than claimed.

## Slice 122: remaining timeout performance (116/120)

Profiling YoYoAllGraphs again showed `substituting` at
34% inclusive with retain/release dominating: every
relevant substitution rebuilt the whole tree, including
subtrees mentioning none of the substituted or renamed
names, and target rewriting rebuilt definition bodies
whole per expansion. Expressions now carry a summary
computed at construction: a 56-bit bloom of the names
read as an identifier, operator call, or member-access
base (the three places substitution can replace or
rename), plus prime/binder/ENABLED flags. Substitution
prunes disjoint subtrees, its entry scan prunes the
same way (binder presence comes from the flag), target
rewriting prunes prime-free subtrees in actions and
variable-free subtrees in Init, and `containsEnabled`
is a flag read. A bloom false positive only costs the
rebuild. Same-session interleaved A/B (release,
bounded runs, two pairs): YoYoAllGraphs 1,000 states
6.67/6.63 s to 6.25/5.78 s, SlidingPuzzles 1,000 states
3.68/3.82 s to 3.33/3.49 s, MCCRDT 2,000 states and
GameOfLife 8,000 states unchanged within noise,
philosophers (128,889 states) and queue (44,044)
unchanged. Verdicts and state counts unchanged. The
batch stays 116/120: the same four models still exceed
the 60 s cap, honestly recorded rather than claimed.

## Slice 123: remaining timeout performance (116/120)

Profiling all four remaining timeouts showed
retain/release everywhere, `substituting` at about a
third of YoYoAllGraphs inclusive, `mentionsTargets`
re-expanding definitions (and
`expandCallsMentioningTargets` asking it up to four
times per layer), every identifier/call construction
hashing its name again for the bloom summary, solver
`operators[name]` lookups interning per node, and
`internAwareSortKey` rebuilding dictionary key sort
keys per comparison. The bloom bit now derives from
the interned name id, solver lookups go by expression
name id, mentions are computed once per side, the
mentions walk uses the child visitor with an
insert/remove expanding set, the substitution entry
scan tracks a remaining count, and the dictionary
sort key decorates once. Same-session interleaved
A/B (release, bounded runs, two pairs): YoYoAllGraphs
1,000 states 5.58/5.82 s to 5.14/5.21 s, MCCRDT 2,000
states 4.20/4.52 s to 4.09/3.91 s, SlidingPuzzles
1,000 states 3.63/3.52 s to 3.35/3.46 s, GameOfLife
8,000 states unchanged within noise. Verdicts and
state counts unchanged. The batch stays 116/120: the
same four models still exceed the 60 s cap, honestly
recorded rather than claimed.

## Slice 124: LS4/PTL backend

`BY LS4`, `BY LS4T(seconds)`, and `BY PTL` -- bare or
beside cited facts -- now request the external LS4
propositional-temporal-logic decision procedure, the
same backend TLAPM names by both spellings, under the
Isabelle/Zenon soundness contract: the negated
obligation is translated to separated normal form (TRP
initial, always, next, and sometime clauses) and only
LS4's UNSAT proves. State predicates below the
Boolean/temporal structure are abstracted as atoms by
syntactic shape (so `x = 1` and `1 = x` are distinct,
as in TLAPM's PTL encoding), WF/SF expand to their
definitions with ENABLED atomic, finite quantification
expands to instances, and preservation clauses are
added for atoms reading only variables an UNCHANGED
covers, without which `Inv /\ UNCHANGED vars => Inv'`
is invisible to the abstraction. Cited proved steps,
theorems, and library lemmas are held always; context
facts stay initial; and always-lifting is withheld
entirely under ASSUME/CASE hypotheses, since a step
proved under `ASSUME x = 1` must not yield `[](x = 1)`
-- pinned against the real backend. A bare `BY LS4`
tries that backend alone and is never substituted
silently; beside cited facts the built-in prover is
the fallback; `BY PTL` keeps the built-in temporal
rules as fallback in both forms, preserving the
slice-107 contract. SAT is a model of the abstraction,
not a counterexample: failure, absence, timeout, and
untranslatable goals stay unproven with the reason
named under the spelling the script used, and the
backend never refutes. Discovery is `$TLA_LS4`, then
PATH `ls4`, or explicit `LS4BackendOptions` /
`--ls4[=PATH]` / `--ls4-timeout SECONDS`. The real
LS4 was built on the VM from ianhomer/ls4 (the bundled
`core/aiger.o` ships as a Mach-O object and must be
recompiled on Linux before `make r`; steps in the
README, binary not committed) and proves an induction
QED and a fairness goal end to end. This is the real
decision procedure over an atom abstraction, not
TLAPM's full PTL encoding; the Isabelle/TLA+ object
logic and extended Zenon remain out of scope.

## Slice 125: real modern Isabelle verification

The `BY Isabelle` path is now verified against a real
modern Isabelle: the official Isabelle2026 Linux bundle
was downloaded to a temp directory (not committed;
acquisition steps in the README) and the generated
theory session built by it. Plain, quantified, and
div/mod obligations prove; a nonlinear obligation the
default tactic cannot close stays unproven with the
reason named, as the soundness contract requires. Two
defects surfaced only against the real backend. First,
cited facts were stated as unnamed `assumes` and the
tactic ran on the goal alone: Isar tactics do not use
unnamed assumptions, so a goal identical to its cited
range fact failed to finish under `by auto`. The
generated proof now supplies the assumptions
(`using assms by <tactic>`) whenever the obligation
carries any, and `nlinarith` joined the tactic
allowlist. Second, the shared external-process runner
spawned its child with the host thread's signal mask;
under the Swift Testing runner, which blocks most
signals, Isabelle's build process never received the
signals it waits on and hung until the backend
timeout, while the same obligation proved in about
20 seconds from the CLI. The runner now clears the
mask for the spawn and restores the host mask
immediately after launch, which also keeps every
other backend (SMT, Zenon, LS4) from inheriting a
host mask. This is still deliberately not TLAPM's
Isabelle/TLA+ object logic: the obligation is encoded
in Isabelle/HOL over the integer/Bool fragment.

## Slice 126: remaining timeout performance (116/120)

Profiling the four remaining timeouts showed
`substituting` at about a third of YoYoAllGraphs
inclusive, `mentionsTargets` expanding and
substituting every definition call per ask,
`evaluateLeaf` re-expanding its expression per
candidate assignment, sort-key construction
allocating a digits array per integer, and the
canonical-set caches hashing every element of a
domain-sized set (GameOfLife's 65,536 functions)
only to miss. Definition mentions are now computed
once per solver from the target-rewritten body --
mentions plus the parameters the body actually
reads, so an unread parameter's argument is not
mentioned, exactly as substitution dropping it
decided -- and cached, with recursion cycles, a
parameter called as an operator, a nested fallback,
a binder shadowing a variable or a referenced
definition, and the depth guard all keeping the
expanding walk; the cache clears when LET operators
register or restore. Candidate loops hoist the leaf
expansion, sort-key digits are written in place
(key bytes unchanged), large-set canonicalisation
bypasses the caches whose lookups hash every record
only to miss, and binder copies keep their interned
id. Same-session interleaved A/B (release, bounded
runs, two pairs): SlidingPuzzles 1,000 states
3.53/3.38 s to 3.01/2.56 s, GameOfLife 8,000 states
1.65/1.56 s to 1.00/1.21 s, YoYoAllGraphs 1,000
states and MCCRDT 2,000 states unchanged within
noise. Verdicts and state counts unchanged. The
batch stays 116/120: the same four models still
exceed the 60 s cap, honestly recorded rather than
claimed.

## Slice 127: remaining timeout performance

Profiling the four remaining timeouts (gprofng,
bounded runs) showed `substituting` at 30% of
YoYoAllGraphs inclusive with alpha-renaming and
captured-name unions prominent, GameOfLife
canonicalisation at 47% building a sort key per
`[Pos -> BOOLEAN]` function, MCCRDT function
application and EXCEPT paying the generic
comparability/equality walk per entry, and
retain/release prominent throughout. Capture
avoidance now uses the substituted value's free
names, not every appearing name: a name bound
inside the value (YoYo's LET `downMsgs == {msg \in
mailbox[n] : ...}`) no longer renames same-named
binders in the target or rebuilds the body per
successor, and alpha renaming prunes binder-free
subtrees untouched. Fixed-shape dictionaries and
arrays (Bool/Int leaves, entries already in key
order) canonicalise by a structural order mirroring
the sort key exactly, without building a key per
function; unsorted or variable-shape parts keep the
built-key path. Scalar dictionary keys search by
direct comparison in function application and
EXCEPT, preserving TLC's linear-search failure
order. Same-session interleaved A/B (release,
bounded runs, two pairs): YoYoAllGraphs 1,000
states 13.10/12.85 s to 11.86/11.62 s,
SlidingPuzzles 1,000 states 6.67/6.62 s to
6.44/6.41 s, GameOfLife 8,000 states 2.23/2.07 s
to 1.52/1.78 s, MCCRDT 2,000 states 9.39/9.40 s
to 8.82/8.66 s. Verdicts and explored counts
unchanged; none of the four reaches the 60 s cap
yet. The Examples batch this session measured
115/120: the same four timeouts plus
SimplifiedFastPaxos/Paxos, which also exceeds the
cap with the pre-slice binary this session
(88.14/87.64 s before, 89.04/89.94 s after, 1,207
states both), so the fifth timeout is session load,
not a slice regression. Corpus 900 batch stays
895/900.

## Slice 128: remaining timeout performance

Profiling the four remaining timeouts again
(gprofng, bounded runs) showed the fixed-shape
canonicalisation still comparing the shared domain
keys of GameOfLife's `[Pos -> BOOLEAN]` functions
entry by entry per pair, tuple binder component ids
re-interned (a lock plus a string hash per component)
on every binder evaluation, EXCEPT repeating its
linear key search after a direct-index hit, and
operator calls collecting a memoisation argument
array even for operators already known ineligible
because they read state. Identical value buffers now
decide equality, trivial comparability of dictionary
keys, and fixed-shape sort order without a structural
walk (callers validate the fixed shape before
trusting that order, so a variable-shape pair cannot
become a tie). Tuple binder component ids are
interned once when the names are set. EXCEPT trusts
its direct-index hit. Ineligible operator calls
collect no argument array, the memoisation node cap
stops counting at the cap instead of walking a large
argument only to reject it, saved-binding lookups no
longer build an id array per call, and environment
reads scan from the most recent binding (ids are
unique, so scan order is not semantic).
Same-session interleaved A/B (release, bounded runs,
two pairs): GameOfLife 20,000 states 2.09/2.14 s to
1.98/1.92 s; YoYoAllGraphs 1,000 states,
SlidingPuzzles 1,000 states, and MCCRDT 2,000 states
unchanged within session noise. Verdicts and explored
counts unchanged; none of the four reaches the 60 s
cap yet, honestly recorded rather than claimed. The
Examples batch this session measured 115/120, as in
the previous session under load; the recorded 116/120
stands on the earlier session. Corpus 900 batch
stays 895/900.

## Slice 129: remaining timeout performance

Profiling YoYoAllGraphs (gprofng, bounded run)
showed retain/release throughout, with
`substituting` about 25% inclusive and
`forEachExpressionChild` about 14% inclusive: every
walk copied the `Expr` it visited. The substitution,
name-scan, alpha-renaming, rebuilding, and child
walks now take the expression `borrowing` (child
closures too), as do the solver's mention walks, and
`rebuildingExpression` preserves the source columns
it used to drop. The solver also rebuilt the
variable-name bloom (an interner lookup per
variable) on every `rewriteTargets` call and rebuilt
a definition's target-rewritten body at every
expansion; both are now cached per solver, the body
cache cleared with the mentions cache when LET
operators register or restore. LET-binding
substitution decides identity from the name bloom
instead of a structural equality walk per pass, and
expanding calls no longer pays a structural equality
walk to learn nothing changed. Same-session
interleaved A/B (release, bounded runs, two pairs):
GameOfLife 8,000 states 1.73/1.77 s to 1.55/1.46 s;
YoYoAllGraphs 1,000 states, SlidingPuzzles 1,000
states, and MCCRDT 2,000 states unchanged within
session noise. Verdicts and explored counts
unchanged; none of the four reaches the 60 s cap
yet, honestly recorded rather than claimed. The
Examples batch this session measured 115/120, as in
the previous sessions under load; the recorded
116/120 stands on the earlier session. Corpus 900
batch stays 895/900.

## Slice 130: remaining timeout performance

Profiling YoYoAllGraphs and MCCRDT (gprofng, bounded
runs) showed retain/release throughout, with
`substituting` about 22% inclusive on YoYo: its entry
scan walked the whole tree even after every candidate
name was found, because binder presence was still
undecided, although the expression summary already
carries it as a flag. `mentionsWalk` was about 13%
inclusive, building and unioning a fresh `Set<String>`
at every node and copying the bound set at every
binder, and environment reads copied each scanned
entry, retaining its value. Binder presence now comes
from the summary flag, so the entry scan stops once
every candidate and renaming name is decided, and a
bloom-disjoint substitution returns without a walk.
`mentionsWalk` accumulates into one set and trails
the bound set (insert binder names for the body walk,
remove them after, restoring the caller's set), and
environment reads index entries instead of copying
them. Same-session interleaved A/B (release, bounded
runs, two pairs): YoYoAllGraphs 1,000 states
12.93/12.03 s to 12.21/11.81 s; SlidingPuzzles 1,000
states 6.29/6.79 s to 6.35/6.34 s; MCCRDT 2,000
states and GameOfLife 8,000 states unchanged within
session noise. Verdicts and explored counts
unchanged; none of the four reaches the 60 s cap
yet, honestly recorded rather than claimed. The
Examples batch this session measured 115/120, as in
the previous sessions under load; the recorded
116/120 stands on the earlier session. Corpus 900
batch stays 895/900.

## Slice 131: remaining timeout performance

Profiling the four remaining Examples timeouts
(gprofng, bounded runs) showed retain/release
throughout, the operator table's SipHash dictionary
lookup on every operator call, and GameOfLife
canonicalising its 65,536-function set through two
validation walks over every grid: merge-safety
(key-faithfulness) and then fixed shape. The operator
table is now an open-addressing slot array keyed by
interned id — a multiplicative scramble and linear
probing decide the same lookups without hashing, with
tombstones for removals and trail restore unchanged.
Environment reads and writes scan entries by manual
reverse index. Fixed-shape validation is one fused
walk: a fixed-shape element is key-faithful by
construction, so merge safety only had to add that
every element is the same container kind as the
first; a set failing the fused check falls through to
the keyed path, which re-decides merge safety for its
own form. The fixed-shape order and shape walks take
values borrowing (nested cases, since a tuple switch
or `guard case` would consume the borrowed value)
and index elements instead of copying them, as does
value mixing. Same-session interleaved A/B (release,
bounded runs, two pairs): GameOfLife 8,000 states
1.70/1.48 s to 1.06/1.06 s; YoYoAllGraphs 1,000
states 13.68/12.27 s to 12.38/12.04 s; MCCRDT 2,000
states 9.62/9.33 s to 9.11/9.17 s; SlidingPuzzles
1,000 states 6.48/6.64 s to 6.47/6.50 s. Verdicts
and explored counts unchanged; none of the four
reaches the 60 s cap yet, honestly recorded rather
than claimed. The Examples batch this session
measured 115/120, as in the previous sessions under
load; the recorded 116/120 stands on the earlier
session. Corpus 900 batch stays 895/900.

## Slice 132: remaining timeout performance

Profiling the four remaining Examples timeouts
(gprofng, bounded runs) showed retain/release
throughout: GameOfLife's TypeOK membership scanning
its domain per entry through copying comparisons,
SlidingPuzzles' CHOOSE building intern-aware sort
keys for sets of scalar tuples, YoYoAllGraphs'
substitution and name-set traffic, and MCCRDT's
EXCEPT, function-constructor, and environment
binding traffic. Environment and operator-table
bindings are now tokens located once: a binder loop
rebinds through its token instead of rescanning the
entries per element, an operator call installs its
captured and parameter bindings in the same pass
that saves the previous ones, and a captured
operator installs its existing box, so no fresh box
is allocated per call and its memoised value
survives. LET bindings carry their interned ids,
and captured-name collection works in id arrays
rather than hashed name sets. The structured
comparisons (`valuesEqual`,
`areTriviallyComparable`) take values borrowing and
index elements, without derived equality or zip
copies. Values whose leaves are Bool/Int under
sets, arrays, dictionaries, and optionals have
their sort-key order decided structurally, so
CHOOSE over sets of scalar tuples returns an
already-canonical input untouched and a
scalar-container function set enumerates in
canonical order without a canonicalisation walk;
function and record sets enumerate by backtracking
instead of flatMap prefix copies, each record field
domain evaluated once. Function-set membership
whose entries are already in domain order skips the
per-entry domain scan, but only where every key
compares with every domain element (one scalar
kind, scalar containers, or model values of one
typed type), so an incomparable domain element
still fails in the linear search, in TLC's order.
Membership pre-checks skip the size estimate for a
set already materialised, EXCEPT's `@` id is
interned once, and constructor keys accumulate by
append/pop. Same-session interleaved A/B (release,
bounded runs, two pairs): GameOfLife 8,000 states
1.16/1.08 s to 0.67/0.63 s and 40,000 states
2.17/2.09 s to 1.04/0.96 s; SlidingPuzzles 1,000
states 6.32/6.67 s to 4.43/4.17 s; MCCRDT 2,000
states 9.06/9.04 s to 7.99/8.07 s; YoYoAllGraphs
1,000 states 12.13/12.08 s to 11.65/11.64 s.
Verdicts and explored counts unchanged; none of
the four reaches the 60 s cap yet, honestly
recorded rather than claimed. The Examples batch
this session measured 115/120 (the four timeouts
plus SimplifiedFastPaxos/Paxos under load), as in
the previous sessions; the recorded 116/120 stands
on the earlier session. Corpus 900 batch stays
895/900, the same 5 verdict-differences.

## Slice 133: remaining timeout performance

YoYoAllGraphs' profile (gprofng, 1,000 states) put
substitution at 23.5% inclusive and the mention walk
at 12.3%, both comparing and hashing name strings at
every node, with retain/release about 17% combined.
Substitution now compares interned ids end to end —
the relevance scan, identifier/call lookup, renaming,
binder shadowing, and capture avoidance (binder ids
from the precomputed `boundNameIDs`; captured ids
convert back to names only when a capture actually
happens) — and the solver's hot callers pass assignment
ids they already carry, so names are not re-interned
per successor. Assignment order semantics are kept:
identifier/call take the first assignment, a
memberAccess base the last. The mention walk's
bound/tracked/expanding/used/referenced sets, the
rewritten-definition cache key, and target-key lookup
are likewise by id, and the walk prunes subtrees whose
name bloom reads no target, tracked, or operator name.

Same-session interleaved A/B (release, bounded, two
pairs): YoYoAllGraphs 1,000 states 12.50/11.80 s ->
11.84/11.67 s, SlidingPuzzles 1,000 states
4.41/4.22 s -> 4.27/4.18 s, MCCRDT 2,000 states
7.89/7.96 s -> 8.12/8.01 s (no improvement),
GameOfLife 8,000 states within noise. Verdicts and
explored counts unchanged; none of the four remaining
timeouts reaches the 60 s cap. VM full suite 1289
tests pass on rerun (the first run reported one
uncaptured issue); corpus 900 batch 895/900 unchanged;
Examples 115/120 this session, recorded 116/120.

## Slice 135: remaining timeout performance

A predicate solver is built per successor, so its
per-solver mention cache recomputed every
definition's target mentions in every state, and
LET registration cleared it outright. The cache now
lives on the operator table, shared by every copy,
with entries and rewritten bodies keyed by
definition box, variables fingerprint, primed mode,
and a 128-bit table fingerprint; LET registration
changes the fingerprint instead of clearing, and
solver LET boxes are cached by binding identity so
the fingerprint is stable across successors. The
mention walk hoists its variable/target tables once
per solve and reads definitions through their box;
scalar key search reads entry keys borrowed.

Same-session interleaved A/B (release, bounded, two
pairs): YoYoAllGraphs 1,000 states 10.22/10.01 s ->
10.23/10.06 s (no improvement), MCCRDT 2,000
states 7.37/7.66 s -> 7.39/7.49 s, SlidingPuzzles
1,000 states 4.02/3.87 s -> 3.94/3.77 s,
GameOfLife within noise. Verdicts and explored
counts unchanged; none of the four remaining
timeouts reaches the 60 s cap. VM full suite 1301
tests pass; corpus 900 batch 895/900 unchanged;
Examples 115/120 this session, recorded 116/120.

## Slice 136: remaining timeout performance

Three repeated-work caches. First, state-dependent
operator memoisation: a parameterised pure operator
whose body reads state (SlidingPuzzles' `move` and
`update`, GameOfLife's `score`) memoises by argument
values plus the environment values of every free name
its body transitively reads -- through definitions,
LET operators, and operator arguments supplied inside
the body -- keyed by a 128-bit fingerprint with the
same documented collision risk as the state
fingerprint store. Impure names, primes, temporal
forms, caller-supplied operator parameters, and
captured bindings are refused, and a call whose table
resolves a read name to a different definition box
than the plan recorded (a LET shadow) skips the
cache, so no value is served across definitions.
Parameterless operators are excluded: an invariant
read once per new state would pay the key fingerprint
for no hit. The cache clears whole at 16,384 entries;
hits are temporal.

Second, the predicate solver's state-independent
expansions cache on the shared mentions cache by
expression identity (retaining the keyed trees) plus
bound set, variables fingerprint, primed mode, and
table fingerprint: target rewriting of the whole
predicate, LET folding, and argument substitution
into a definition body, all rebuilt at every
successor before. Third, LET first-value eligibility
caches the same way instead of walking relevant and
rebound names at every LET evaluation.

Same-session interleaved A/B (release, bounded, two
pairs): YoYoAllGraphs 1,000 states 3.56/3.44 s ->
2.44/2.40 s (about -31%), MCCRDT 2,000 states
3.12/3.28 s -> 3.09/3.02 s, SlidingPuzzles 1,000
states 1.40/1.32 s -> 1.33/1.26 s, GameOfLife N=3
full within noise (`score(p)` runs once per cell per
state, so the memo has no second call to serve).
Verdicts and explored counts unchanged. This
session's load is far below the slice 127-135
sessions, so absolute times do not compare across
sessions. VM full suite 1308 tests pass; corpus 900
batch 895/900 unchanged; Examples 117/120 this
session, with SlidingPuzzles inside the cap both
before and after the slice (a load effect) and
MCCRDT, GameOfLife, and YoYoAllGraphs still timing
out.

## Slice 137: remaining timeout performance

GameOfLife's `Sum` reaches `CHOOSE x \in S : TRUE`
once per neighbour point per cell per state, and
the plain-binder CHOOSE materialised one binding
array per candidate before testing the first
witness (about a fifth of the N=3 profile). It now
iterates the domain directly, keeping domain
evaluation, normalisation failure, CHOOSE order,
and the enumeration cap, and removing one scalar
tuple from a canonical scalar-tuple set (`S \ {x}`
in the same recursion) is decided in place instead
of through equality canonicalisation, per-element
membership, and re-canonicalisation.

MCCRDT's EXCEPT and function lookups scanned
model-value keys through a nested probe/entry
switch in a throwing closure per entry; scalar key
search is now one loop per probe kind, keeping the
linear-search failure order and the unhandled
structured-entry fallback to the generic search.
One-kind scalar domains and scalar-tuple domains
validate without the generic comparability walk or
the validated-elements cache hash. LET and
lazy-constructor capture name ids cache by
expression identity on the shared mentions cache
(only names, never captured values), and the
scalar-tuple/scalar-container order walks no
longer collect their two sides into an array of
arrays per comparison.

Same-session interleaved A/B (release, bounded,
two pairs): GameOfLife N=3 full (512 states)
1.00/0.81 s -> 0.66/0.58 s (about -30%), MCCRDT
2,000 states 3.30/3.40 s -> 3.04/3.09 s (about
-9%), YoYoAllGraphs 1,000 states 2.33/2.27 s ->
2.22/2.24 s. Verdicts and explored counts
unchanged; MCCRDT, GameOfLife, and YoYoAllGraphs
still exceed the 60 s cap. VM full suite 1315
tests pass; corpus 900 batch 895/900 unchanged;
Examples 117/120 this session, as in slice 136's
session -- SlidingPuzzles inside the cap is the
same load effect, not a slice gain, and the
recorded 116/120 stands.

## Slice 138: remaining timeout performance

The predicate solver asked which targets each
conjunct mentions at every successor, and the
conjuncts of the cached rewritten predicate are the
same nodes each time, yet the mention walk --
expanding definitions and allocating its bound,
expanding, used, and referenced sets -- reran per
ask (mentionsTargets was a quarter of the
YoYoAllGraphs profile, inclusive). Top-level asks
now cache by expression identity on the shared
mentions cache: the answer is a pure function of
the expression, the bound set, the variables, the
primed mode, and the operator table, which is the
existing expansion-cache key, and entries retain
the keyed expression so its identity cannot be
reused by an unrelated tree. The recursive
expansion ask starts from a depth the answer
depends on, so it still walks.

The operator table's fingerprint, the mention
cache's table key, rescanned every slot at every
solve. It is now maintained incrementally: each
binding XORs a 128-bit entry mix (name id and box
identity crossed in two lanes) in on install and
out on removal or replacement, so the value depends
only on the bindings -- not insertion order, slot
layout, or growth -- and trail restore returns to
the saved value. Two tables with the same
fingerprint still resolve every definition
reference to the same box, up to the documented
128-bit collision risk.

`Expr.kind` was a plain computed property, so every
evaluator switch copied the kind payload -- child
expressions, strings, and arrays, retaining each --
out of the node's box. It is now a borrowed
(`_read`) access yielding the stored kind, so a
switch matches in place; code that stores the kind
still copies it. A solver also resolves its
variables fingerprint and mention tables once
instead of once per solve.

Same-session interleaved A/B (release, bounded,
two pairs): YoYoAllGraphs 1,000 states
2.58/2.30 s -> 1.96/1.91 s (about -21%),
GameOfLife N=3 full (512 states) 0.66/0.76 s ->
0.57/0.58 s, MCCRDT 2,000 states 3.18/3.01 s ->
3.03/3.13 s (within noise). Verdicts and explored
counts unchanged; MCCRDT, GameOfLife, and
YoYoAllGraphs still exceed the 60 s cap. VM full
suite 1322 tests pass; corpus 900 batch 895/900
unchanged; Examples 117/120 this session, as in
slices 136-137 -- SlidingPuzzles inside the cap is
the same load effect, not a slice gain, and the
recorded 116/120 stands.

Slice 139 attacked MCCRDT's named costs. The
operator box now decides whether its definition is
a function constructor once, so the lazy-constructor
argument check asks the box by the argument's
interned id instead of re-interning the name and
copying the operator per identifier argument; both
memoisation eligibility answers come under one lock
acquisition, and the call's binding arrays are sized
once. An indexed plain identifier applies borrowed
in place -- the entry index is revalidated after the
key evaluates, a deferred argument error still
rethrows before the key, and the lazy-function
marker still applies its constructor at the point --
instead of copying the bound function out of the
environment per lookup, and Environment scans read
ids through the buffer pointer. EXCEPT consumes its
base, so in a multi-update EXCEPT each result's entry
buffer is uniquely referenced and later updates
mutate in place rather than copy-on-writing the
entries per update; a no-op leaf (same buffer or
equal scalar) keeps the original buffer. A base
still shared with the state copies exactly as
before, so no state is ever mutated.

Same-session interleaved A/B (release, bounded, two
pairs): MCCRDT 6,000 states 11.18/11.26 s ->
10.28/10.43 s (about -8%), YoYoAllGraphs 3,000
states flat, GameOfLife 8,000 states within noise.
Verdicts and explored counts unchanged; MCCRDT,
GameOfLife, and YoYoAllGraphs still exceed the 60 s
cap. VM full suite 1329 tests pass; corpus 900
batch 895/900 unchanged; Examples 117/120 this
session, as in slices 136-138 -- SlidingPuzzles
inside the cap is the same load effect, not a slice
gain, and the recorded 116/120 stands.

Slice 140 attacked YoYoAllGraphs' solver costs.
`collectDomains` rebuilt a singleton-substituted
tree for every conjunct at every successor and
re-walked its target mentions -- a fresh tree misses
the identity-keyed mentions cache -- and evaluated a
singleton equality's right-hand side twice, once to
learn the singleton and once to record its domain.
Substituting into a target-free expression is now
the identity, decided through the original tree's
cached mentions (a bound name equal to a target key
keeps the substituted tree), and the equality case
records the value already evaluated for that
conjunct. Assignment deduplication returns a lone
assignment without hashing it, and the
interval-domain direct index shared by function
application and EXCEPT reads earlier keys borrowed
by index instead of copying each scanned entry
through a slice closure, keeping TLC's
linear-search failure order.

Same-session interleaved A/B (release, bounded, two
pairs): YoYoAllGraphs 3,000 states 4.74/4.43 s ->
3.78/3.57 s (about -20%), MCCRDT 6,000 states flat,
GameOfLife 8,000 states 0.41/0.45 s -> 0.38/0.35 s.
Verdicts and explored counts unchanged.
YoYoAllGraphs' full run in the same session went
from over 75 s (before binary) to 55.8 s exhausted
(26,731 states), inside the 60 s cap as a slice
gain rather than a load effect; MCCRDT and
GameOfLife still exceed the cap. VM full suite 1336
tests pass; corpus 900 batch 895/900 unchanged;
Examples 118/120 this session, of which
SlidingPuzzles inside the cap remains the load
effect of slices 136-139, so the recorded count
rises to 117/120.

Slice 141 attacked GameOfLife's lazy-constructor
argument handling. Its recursive `Sum(sc, points)`
re-captured the constructor argument at every
recursion level -- a fresh operator box and sorted
capture arrays per level, `capturedBindings` about
9% inclusive in the profile -- and re-resolved the
constructor's free names in the passing scope, so a
shadowing binding there changed its value. A
lazy-constructor argument box is now marked at
creation and passed onward as-is, keeping the
captures from where the constructor was written; a
LET binding's box is not marked, since its captures
leave the LET names dynamic and passing it still
captures them at the passing scope. Captured
bindings also install directly without tuple maps,
capture collection builds no concatenated or
filtered arrays and sorts in place, and environment
and operator installs save and install in one scan
each.

Same-session interleaved A/B (release, two pairs):
GameOfLife full (65,536 states) 123.90/128.07 s ->
108.45/109.21 s (about -13%, both pairs, under
load), MCCRDT 6,000 states flat. Verdicts and
explored counts unchanged; MCCRDT and GameOfLife
still exceed the 60 s cap. VM full suite 1340 tests
pass; corpus 900 batch 895/900 unchanged; Examples
118/120 this session, of which SlidingPuzzles
inside the cap remains the load effect of slices
136-139, so the recorded count stays 117/120.

Slice 142 attacked GameOfLife's per-neighbour
set work. Every neighbour point re-evaluated the
closed-constant set expressions in `score` (the
neighbour-offset product, `{2, 3}`), materialised
each range of the constructor's product domain to
test membership, and looked `grid[<<x, y>>]` up by
a generic comparability-plus-equality walk per
entry. A closed-constant set construction now
memoises its value on the expression node:
eligibility is the closed-constant check the
operator memo uses, and a hit requires every
relevant name to still resolve to the same
definition box and read clean in the environment,
so a shadowing binder or LET never reads the
cached value; domain-sized values are not
retained. The candidate flag is decided at node
construction and the cache lock is shared --
asking the kind per evaluation and a lock object
per node each regressed MCCRDT about 7% before
being removed. Scalar-tuple dictionary keys
search by one structural order walk per entry in
function application and EXCEPT, with the generic
fallback per non-tuple entry keeping TLC's linear
failure order; range membership decides from its
bounds with the empty-range and
incomparable-probe failure shapes of the
materialised search; operator bindings reserve
capacity only when captures exist.

Same-session interleaved A/B (release, two pairs):
GameOfLife full (65,536 states) 128.78/131.29 s ->
127.38/128.79 s (about -1.5%, under load), MCCRDT
6,000 states flat. Verdicts and explored counts
unchanged; MCCRDT and GameOfLife still exceed the
60 s cap. VM full suite 1347 tests pass; corpus
900 batch 895/900 unchanged; Examples 117/120
this session (SlidingPuzzles timing out under
load as well), so the recorded count stays
117/120.

Slice 143 attacked memoisation that cost more
than it saved, and the per-call allocation
traffic around it. GameOfLife's `score(p)` runs
once per cell per state -- the boolean chain
short-circuits, so the slice-136 comment
claiming twice was wrong -- and its state memo
fingerprinted the whole grid per call without
ever hitting; MCCRDT's LET `Max(a, b)` is a
single IF, cheaper than the call memo's locks
and argument hashing. A box whose call or state
cache now misses 512 times with no hit disables
that cache for good, a hit resetting the run so
the temporal second-call pattern the caches
were built for never accumulates one, and a
straight-line cheap body (no call, binder,
constructor, or index, at most 16 nodes) never
call-memoises. Correctness never depends on
either cache. A call with no captures, no
operator parameters, and no lazy-constructor
argument installs its parameters through tokens
directly instead of building binding tuple
arrays, the lazy shapes decided before any
argument evaluates so falling back never
re-evaluates a side effect, and the memoised
tail is shared with the general path.
OperatorBox caches its call-path fields
(expression, return type, parameter ids and
types, has-captures) instead of copying the
operator struct per read. Boolean chains of at
most 64 operands evaluate by left-spine
recursion with the same order and
short-circuit, longer chains keeping the array
form so their stack depth stays bounded.
Single-binder set builders, function
constructors, and quantifiers iterate their
domain directly instead of building a domains
array and recursing through a closure per
element, sharing the general path's domain
evaluation and failure shapes. A lazy
constructor definition applies through a shared
helper with its captures installed as-is,
building no synthetic index/literal expression
and no capture tuple maps per neighbour point.

Same-session interleaved A/B (release): MCCRDT
6,000 states 13.47/13.10 s -> 12.60/12.25 s
(about -7%, two pairs), GameOfLife full
(65,536 states) 127.55 s -> 119.76 s (about
-6%, one pair; an earlier pair before the
lazy-application work was flat at
128.77/128.73 s, recorded honestly). Verdicts
and explored counts unchanged; MCCRDT and
GameOfLife still exceed the 60 s cap. VM full
suite 1355 tests pass; corpus 900 batch
895/900 unchanged; Examples 117/120 this
session, matching the recorded count.

Slice 144 removed copy traffic the profiles
attributed to retain/release rather than to any
one routine. The structural order walks --
scalarTupleOrder, scalarContainerOrder,
fixedSortKeyOrder, sameValueBuffer -- copied
both operands' arrays out of the borrowed
values, `copy right` retaining the right
container's buffer at every recursion level of
GameOfLife's CHOOSE-order and grid-lookup
checks; they now nest cases over the borrowed
operands, and scalarTupleOrder validates and
compares in one fused walk with the nil shapes
unchanged (a non-scalar leaf past a decided
prefix is still nil, so callers reading nil as
"not a scalar tuple" see no change).
`isScalarTuple` replaces the
`scalarTupleOrder(x, x)` tests that walked the
leaves twice, set and dictionary-entry sorts
sort indices instead of copying elements into
the comparator, and chooseOrdered decides
scalar-container and adjacent order in one
borrowed index pass instead of traversing the
domain twice. OperatorBox caches parameters,
captured bindings, and cacheFirstValue beside
the slice-143 fields, so the general call path,
the lazy-constructor application, and
identifier reads stop copying the whole
operator struct through `box.value` -- the
AnalyzedOperator copy witness was among the
GameOfLife profile's retain callers. LET
evaluation builds its binding-id list once
instead of mapping it per use.

Same-session interleaved A/B (release), with
load variance recorded honestly: the long
GameOfLife full runs disagreed by run order
(before-first pairs 99.07 -> 101.91 s and
100.44 -> 102.20 s; the reversed pair 93.34 s
after vs 100.04 s before), while GameOfLife
N=3 (512 states, 10 runs per side, three
rounds) improved about 5% and MCCRDT 6,000
states was flat in one session and faster in
the next (11.35/10.55 -> 10.25/10.04 s).
Verdicts and explored counts unchanged;
MCCRDT and GameOfLife still exceed the 60 s
cap. VM full suite 1362 tests pass; corpus
900 batch 895/900 unchanged; Examples 118/120
this session (SlidingPuzzles inside the cap
is the load effect of slices 140-141), so the
recorded count stays 117/120.

Slice 145 reuses LET operator boxes across
evaluations of the same LET node. Every
`score(p)` evaluation built fresh boxes for
its LET bindings, so a parameterless
binding's memoised value died with the scope
and `nbrs` rebuilt its set per cell per
state; every MCCRDT Gossip attempt likewise
rebuilt the LET `Max` box, each with its own
lock object. A capture-free binding's box is
now kept on the LET node and reused when the
captured operator boxes and the sibling
boxes it mentions are the very same boxes
(retained in the entry: keying on identity
alone is an ABA hazard, as a sibling box
freed after its scope can be reallocated at
the same address for a different capture --
the full suite caught exactly that stale
reuse before the boxes were retained). A
binding capturing environment values is not
reused: hashing and comparing the captures
per evaluation (GameOfLife's `points`,
keyed on the cell) cost more than rebuilding
saved, measured flat-to-slower with reuse.
A self-mention or a sibling installed later
never reuses, so dynamic sibling resolution
is unchanged where it matters. LET markers
and boxes install through tokens and the
replace that saves the previous box instead
of snapshot arrays and restore scans, and
the operator box's memoisation lock is
inline instead of a separate allocation.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states was faster after in most pairs across
three sessions (10.33/10.08 -> 9.76/9.38 s;
11.12/10.30 -> 9.66/9.62 s; a final session
mixed at 10.44/10.15 -> 9.86/10.63 s), and
GameOfLife was flat (full 94.53 -> 94.73 s
in one pair; N=3, 512 states, 10 runs per
side, three rounds within noise in both
directions). Verdicts and explored counts
unchanged; MCCRDT and GameOfLife still
exceed the 60 s cap. VM full suite 1368
tests pass; corpus 900 batch 895/900
unchanged; Examples 118/120 this session
(SlidingPuzzles inside the cap remains the
load effect), so the recorded count stays
117/120.

Slice 146 decides an already-ordered
scalar-tuple set's CHOOSE order with the one
fused tuple walk (which validates every
leaf even past a decided prefix) instead of
a scalar-container walk plus an order walk
over the same leaves per neighbour point,
orders strings / payload-free enumerations /
model values by decorated intern rank
instead of built padded sort-key strings
(ranks taken in element order, so first-use
rank assignment is unchanged), caches a
body's collected call/identifier names on
the expression node instead of a locked
dictionary keyed by node identity, reads
operator-table slots through the buffer
pointer, and mixes box addresses directly
in the fingerprint / LET-box hashes instead
of `ObjectIdentifier.hashValue`. The
fingerprint test caught a latent defect:
the entry mix crossed two independent lanes
after finalising, so the XOR over bindings
was unchanged when two names swapped boxes
and the mentions cache could have served
one arrangement's entries to the swapped
one; the box lane is now seeded with the
id lane before finalising.

Same-session interleaved A/B (release), load
variance recorded honestly: GameOfLife N=3
x10 was faster after in two pairs
(4.23 -> 4.10 s; 4.44 -> 4.05 s) and flat
in a reversed pair (4.30 vs 4.32 s);
MCCRDT 6,000 states was flat (9.84 ->
10.40 s; 9.36 -> 9.34 s; reversed 9.61 vs
9.56 s). Verdicts and explored counts
unchanged; MCCRDT and GameOfLife still
exceed the 60 s cap. VM full suite 1374
tests pass; corpus 900 batch 895/900
unchanged; Examples 118/120 this session
(SlidingPuzzles inside the cap remains the
load effect), so the recorded count stays
117/120.

Slice 147 keeps the small-arity direct
operator call's argument values and binding
tokens in locals instead of two heap arrays
per call (GameOfLife's `score(p)`, MCCRDT's
LET `Max(a, b)` and `Min(...)`), answers
memoisation eligibility from an atomic
both-caches-disabled flag without the box
lock once adaptive memoisation has disabled
both caches (a plain Bool on WASI; the flag
is only a hint, so a stale false takes the
locked path and correctness never depends on
it), borrows EXCEPT updates through the path
recursion instead of copying the update at
every level, and searches an untyped
model-value probe by name comparison alone,
since nothing it scans can fail the lookup.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states faster after in every pair
(9.60/9.63/9.51 -> 9.02/9.16/9.05 s, about
-5%); GameOfLife N=3 x10 flat across four
pairs. Verdicts and explored counts
unchanged; MCCRDT and GameOfLife still
exceed the 60 s cap. VM full suite 1379
tests pass; corpus 900 batch 895/900
unchanged; Examples 118/120 this session
(SlidingPuzzles inside the cap remains the
load effect), so the recorded count stays
117/120.

Slice 148 scans int-pair tuple keys by
equality alone in function lookup
(GameOfLife's `grid[<<x, y>>]` per neighbour
point; a non-pair entry keeps the general
per-entry decision, so TLC's linear failure
order is unchanged), reads each element's
leaves once for canonical / CHOOSE order of
int-pair sets, answers closed-constant
candidates from lock-free hints (a stored
ineligible plan, and a ready value whose
plan has no relevant names to revalidate;
plain Bools on WASI, and a stale hint takes
the locked path), answers an operator box's
`cachedValue()` without its lock while no
value has been stored, carries each
operator box's packed shape in its table
slot so the direct-call lazy-argument check
retains no box and reads a plain
identifier's environment value only where a
lazy-constructor argument is possible, drops
the already-decided-empty parameter lists
from the LET-eligibility key, and reads a
model value's second byte by index for the
typed test.

Same-session interleaved A/B (release), load
variance recorded honestly: GameOfLife N=3
x10 faster after in most pairs across two
sessions (4.14/4.26/4.16 -> 3.98/4.00/3.94 s;
4.18/4.08/4.16 -> 3.97/3.98/4.21 s); MCCRDT
6,000 states flat. Verdicts and explored
counts unchanged; MCCRDT and GameOfLife
still exceed the 60 s cap. VM full suite
1384 tests pass; corpus 900 batch 895/900
unchanged; Examples 118/120 this session
(SlidingPuzzles inside the cap remains the
load effect), so the recorded count stays
117/120.

Slice 149 switches the borrowed right value
in the comparison walks
(`areTriviallyComparable`, `valuesEqual`)
instead of if-case matching a copy that
retained its buffer per candidate, and does
the same for the identifier-binding
classification and the interval/sequence
index probes. Binder domains decide an
unbound Nat/Int/STRING by interned id and an
environment index probe that copies no
value. Typed model values compare by type
byte instead of first grapheme, the
model-value comparison splits only after an
underscore byte test, and an EXCEPT
model-value probe skips the typed test. A
canonical int-pair domain decides CHOOSE
validation and order in one fused pass, and
removing one int pair from such a set
verifies order and finds the pair in the
same pass. A nested index applies a
constructor operator lazily only where no
plain or deferred binding shadows it, with
the slot shape deciding first so a plain
state function pays no environment scan.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states faster after in every pair
(10.31/9.04/8.94 -> 9.18/8.86/8.67 s, the
first before-run a load spike); GameOfLife
N=3 x10 faster after in every pair
(3.92/4.00/3.93 -> 3.90/3.83/3.90 s).
Verdicts and explored counts unchanged;
MCCRDT and GameOfLife still exceed the 60 s
cap. VM full suite 1392 tests pass; corpus
900 batch 895/900 unchanged; Examples
118/120 this session (SlidingPuzzles inside
the cap remains the load effect), so the
recorded count stays 117/120.

Slice 150 applies a plain bound function at a
nested index borrowed in place: the inner
lookup decides an entry index in the borrowed
bound value (`tlaApplyIndex`, extracted from
`tlaApply`) and the outer key applies to that
entry without copying the inner function value
out (MCCRDT's `counter[n][o]` per successor),
keeping the generic evaluation order and a
reshaped-environment fallback. Identifier reads
classify the bound value borrowing instead of
if-case matching a copy of a bound model
value's name, the model-value key search
switches borrowed, and the interval candidate
key is read borrowed.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states flat (9.04/9.01/8.72 -> 8.73/9.04/8.89
s; an intermediate build measured about 1-3%
slower, reversed by the scalar revalidation
and borrowed identifier classification);
GameOfLife N=3 x10 flat (3.75/3.94/3.80 ->
4.06/3.88/3.87 s). Verdicts and explored
counts unchanged; MCCRDT and GameOfLife still
exceed the 60 s cap. VM full suite 1400 tests
pass on rerun (the first full run reported 1
uncaptured issue); corpus 900 batch 895/900
unchanged; Examples 118/120 this session
(SlidingPuzzles inside the cap remains the
load effect), so the recorded count stays
117/120.

Slice 151 iterates two plain binders as nested
loops over tokens located once in the
quantifier, set-builder, and
function-constructor forms (MCCRDT's
`\A n, o \in Node` and Min set-builder,
GameOfLife's `Pos`), instead of the general
multi-binder paths' domains array,
binding-token arrays per binder node, and
recursion through a capturing closure per
node. Domains still evaluate up front in
binder order, the combination cap is decided
after each domain as the general paths decide
it, and binder order, short-circuiting, and
shadowing restore are unchanged; tuple
binders keep the general path.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states faster after in every pair
(9.09/9.16/9.94 -> 8.91/8.89/8.91 s, the last
before-run a load spike); GameOfLife N=3 x10
flat (3.93/4.00/3.81 -> 3.90/3.95/3.95 s).
Verdicts and explored counts unchanged;
MCCRDT and GameOfLife still exceed the 60 s
cap. VM full suite 1409 tests pass; corpus
900 batch 895/900 unchanged; Examples
118/120 this session (SlidingPuzzles inside
the cap remains the load effect), so the
recorded count stays 117/120.

Slice 152 binds the single-binder
set-builder and function constructor forms
(MCCRDT's gossip view and result constructors,
GameOfLife's neighbour points and next grid),
the single tuple-binder quantifier, and a
lazy constructor applied at a point
(GameOfLife's `sc[point]`) through token
locals, reading the first two bound ids
without building the id array, instead of
allocating a token array per evaluation.
Tuple components past the second keep
tokens; domain evaluation, destructure
failure order, domain membership decided
before binding, and shadowing restore are
unchanged.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states flat (8.94/8.82/9.01 -> 9.30/8.88/8.85
s, the first after-run a load spike);
GameOfLife N=3 x10 faster after in every
pair (4.06/3.97/3.97 -> 4.01/3.95/3.93 s).
Verdicts and explored counts unchanged;
MCCRDT and GameOfLife still exceed the 60 s
cap. VM full suite 1418 tests pass; corpus
900 batch 895/900 unchanged; Examples
118/120 this session (SlidingPuzzles inside
the cap remains the load effect), so the
recorded count stays 117/120.

Slice 153 decides the boolean-chain spine
length on the node at construction (capped
at 31, packed into the name bloom's free top
bits -- growing the expression box with
fields for it regressed MCCRDT in an
intermediate build, whose solver rebuilds
expression trees per successor) instead of
re-walking the spine copying every node
before evaluating, and binds a chain's right
operand only once the left has not decided.
A plain-binder CHOOSE with a literal Bool
body (GameOfLife's Sum, `CHOOSE x \in S :
TRUE` per neighbour point) returns the first
candidate in CHOOSE order, or the no-witness
failure, after domain evaluation,
validation, and the enumeration cap, in that
order. LET binding ids are decided on the
node at construction instead of rebuilt per
evaluation, and a scalar declared return
type skips result normalisation, decided
once on the operator box.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states faster or equal after in every pair
(9.48/8.90/9.25 -> 9.10/8.90/9.01 s, the
first before-run a load spike); GameOfLife
N=3 x10 faster after in every pair
(3.93/3.98/4.09 -> 3.83/3.70/3.72 s).
Verdicts and explored counts unchanged;
MCCRDT and GameOfLife still exceed the 60 s
cap. VM full suite 1426 tests pass; corpus
900 batch 895/900 unchanged; Examples
118/120 this session (SlidingPuzzles inside
the cap remains the load effect), so the
recorded count stays 117/120.

Slice 154 skips argument normalisation for
scalar parameter types on all three operator
call paths (all-scalar decided once on the
operator box; the return-type half landed in
slice 153), reads a plain bound set binder
domain's elements from the environment entry
instead of evaluating the identifier
generically -- MCCRDT's `Node` at every
binder, GameOfLife's LET `nbrs` and Sum's
`S` at CHOOSE -- with a bound non-set
(deferred/lazy marker, scalar) keeping the
generic evaluation and its exact failure,
and memoises a validated element buffer of
eight or more by buffer address with the
list retained (GameOfLife's `Pos` tuples
revalidated at every binder per state), so
a copy-on-write mutation validates from
scratch and only successes are kept. The
general multi-binder loops and
`binderCombinations` now share
`evaluateBinderDomain` instead of
duplicating it.

Same-session interleaved A/B (release), load
variance recorded honestly: MCCRDT 6,000
states flat within load (the first three
pairs after slower, 9.12/8.78/8.87 ->
9.06/9.06/9.07 s; the reverse-order three
pairs after faster, 9.01/9.20/8.92 ->
8.98/9.09/8.88 s); GameOfLife N=3 x10
faster after in every pair (3.66/3.77/3.75
-> 3.45/3.45/3.50 s, about -7%). Verdicts
and explored counts unchanged; MCCRDT and
GameOfLife still exceed the 60 s cap. VM
full suite 1432 tests pass; corpus 900
batch 895/900 unchanged; Examples 118/120
this session (SlidingPuzzles inside the cap
remains the load effect), so the recorded
count stays 117/120.

Slice 155 (2026-12-27): upstream follow-up. tla-ts moved
d0c5be4cb -> c15c4251a (805 commits, mostly TypeScript/Node,
npm studies, coverage parity, performance); its TLC corpus
changed in one commit, 5f61a42ed (#2627): SANY checks only
the last parameter against a RECURSIVE declaration's plain
slots, so `Map(f(_), s)` under `RECURSIVE Map(_, _)` is
accepted and runs in TLC. Lowering now matches that instead
of rejecting any operator parameter. tla2tools v1.8.0 is a
rolling release; the jar fetched 2026-12-27 (rev 52a6ba2d,
sha256 660e7b33...) re-verifies 70/70 models and 46/46
liveness comparisons. Two TLC semantic fixes are followed:
`BagIn(e, B)` is `e \in DOMAIN B` (a121004b; zero/negative
counts are in the bag), and `\div` rejects a negative
divisor like `%` (fb60cad5 / 52a6ba2d, TLC's exact
message). Swift `/`/`%` keep truncating semantics, so
codegen divides absolute values and restores Swift's sign
rather than handing TLC a negative divisor. The corpus
900 batch reads 889/900 against the corpus as fetched:
the 5 long-standing verdict-differences plus 6 files whose
recorded outcomes predate those two TLC changes. Examples
118/120 this session (recorded 117/120). macOS
verification of slices 92-155 is still pending: the sync
bundle failed an execution-risk check and was not
transferred, so nothing ran on the Mac this slice.

Slice 156 closed macOS verification for slices 92-155
(2026-12-27). The sync bundle was not used; instead the VM
pushed over SSH directly to a temporary branch on the build
Mac and fast-forwarded its `main` from 6265053 to c548f9c
(the user pushes to GitHub from the Mac later; no GitHub
push was made here). Full parallel `swift test` on the Mac
(macOS 27.2.1, Xcode 27.3, Apple Swift 6.4.4) passed 1439
tests in 72 suites; the VM runs 1440, the difference being
the Linux-only Slice125Tests test. Release CLI smoke on the
Mac covered check (exit 0), a counterexample (exit 1),
`--json`, lint, prove (exit 0), and `prove --smt` (exit 3
undecided; no z3/cvc5 on the Mac, so real solvers remain
unverified there).

Slice 157 (2026-12-28) rejects ambiguous precedence as
SANY does and borrows on the call path. TLA+ operators
carry precedence ranges; adjacent infix operators whose
ranges overlap are a parse error unless they are the
same associative operator, so `x % 2 + 1` (% 10-11
against + 10-10), `8 \div 2 * 2` (both 13-13), chained
relations (5-5), mixed `/\` with `\/` (3-3), and
`2 * -3` (prefix minus is 12) all need parentheses.
The parser keeps its single grouping precedence for
accepted forms and checks conflicts against a SANY
range table in the precedence-climbing loop (`=>` and
`^` stopped being right-associative there so a chained
second operator is seen by the loop); codegen
parenthesises by the same ranges against the parent
operator, so generated TLA+ round-trips (`count * -1`
prints as `count * (-1)`). User infix symbols off the
table fall back to the grouping precedence mapped onto
SANY's scale, and prefix-operator/prime conflicts are
not yet checked. Two older tests that wrote ambiguous
forms now parenthesise them to their original grouping.

The MCCRDT/GameOfLife profiles are retain/release
bound around EXCEPT evaluation and operator calls, so
`Environment.set`/`installOne` and the operator-call
helpers now borrow their values/box instead of copying
them into parameters (the entry store makes the one
necessary copy), and single-entry capture lists skip
their sort. Same-session interleaved A/B, verdicts and
counts unchanged: MCCRDT 6,000 states median
8.824 -> 8.555 s (-3.0%); GameOfLife N=3 x20 median
7.053 -> 7.100 s (+0.7%, inside load noise, recorded
flat). Neither reaches the 60 s Examples cap. VM full
suite 1453 tests pass (one parallel run flaked on the
process-global intern ranks behind Slice123Tests'
dictionary sort key; targeted and full reruns green);
corpus 889/900 unchanged; Examples 118/120 this
session (recorded 117/120); website builds. The Mac
was synced by SSH direct push (temporary branch,
fast-forward to cd59353, branch deleted; no GitHub
push) and its full parallel `swift test` passed 1452
tests in 73 suites.

Slice 158 (2026-12-28) rejects prefix-operator
precedence conflicts as SANY does and borrows on
scalar paths. Prefix ranges (`~` 4-4,
`[]`/`<>`/`ENABLED`/`UNCHANGED` 4-15, `SUBSET`/`UNION`
8-8, `DOMAIN` 9-9, `-` 12-12, postfix 15-15, measured
against SANY rev 52a6ba2d) mean a wide prefix takes a
primary or nested-prefix operand: `ENABLED x'`,
`[]x = 1`, `SUBSET s \cup t`, and `DOMAIN f .. 3` are
parse errors, while `ENABLED (x' = 1)`, `[]~x = 1`,
and `[]x /\ y` parse, and a proof-step label after a
theorem statement is not an infix `<`. Codegen
parenthesises primed/binary operands of wide and set
prefixes so generated TLA+ round-trips. One recorded
approximation: `DOMAIN f \X s` is rejected although
SANY accepts it, a consequence of the grouping scale
putting `..` above `\X`. On performance, identifier
reads stopped binding the name string on the hot path
and the integer/model-value helpers borrow their
values; a `withUTF8` typed-name test, a top-level
boolean-chain operand function, and forced inlining
of the environment/operator-table lookups were each
measured slower on MCCRDT in the same session and
reverted. Final interleaved A/B, verdicts and counts
unchanged: MCCRDT 6,000 states median 8.960 -> 9.077 s
(+1.3%), GameOfLife N=3 x10 median 3.599 -> 3.561 s
(-1.1%) -- flat inside load noise, no improvement
claimed, and neither reaches the 60 s Examples cap.
VM full suite 1460 tests pass; corpus 889/900
unchanged; Examples 118/120 this session (recorded
117/120); website builds. The Mac was synced by SSH
direct push (temporary branch, fast-forward to
1e8b4fb, branch deleted; no GitHub push) and its full
parallel `swift test` passed 1459 tests in 74 suites.

Slice 159 (2026-12-28) borrows on the EXCEPT and
function-constructor paths and records another flat
performance result. The profiles stay retain/release
bound: MCCRDT 6,000 states has `swift_release` 14.2% /
`swift_retain` 11.5% of samples with
`evaluateExceptAndControl` inclusive 68% and the caller
of roughly 53-60% of retain/release time; GameOfLife
N=3 has retain 23.5% / release 13.8% with
`applyFunctionConstructor` inclusive 22%. Constructor
binders/body, binder domains, LET-cache eligibility
inputs, and the runtime-marker test now borrow their
arguments, multi-binder loops walk by index instead of
zipping binder copies, and EXCEPT writes a dictionary
entry's value in place instead of rebuilding the entry
and copying its key per update. Borrowed child
accessors on `Expr` -- a `_read` yield of the kind
payload so dispatch switches on the tag alone -- were
measured and reverted: MCCRDT about +12%, GameOfLife
about +5%, despite winning a microbenchmark, because
the accessor switch/coroutine per child read costs more
in the real dispatch than the pattern-binding retains
it removes; forcing the accessors inline was worse
again, and borrowing `isMember`'s element/set
expression made GameOfLife about +3%. Final
interleaved A/B, verdicts and counts unchanged: MCCRDT
6,000 states median 8.820 -> 8.843 s (+0.3%),
GameOfLife N=3 x10 median 3.503 -> 3.511 s (+0.2%) --
flat inside load noise, no improvement claimed, and
neither reaches the 60 s Examples cap. VM full suite
1465 tests pass; corpus 889/900 unchanged; Examples
118/120 this session (recorded 117/120); website
builds. The Mac was synced by SSH direct push
(temporary branch, fast-forward to b0c7cf5, branch
deleted; no GitHub push) and its full parallel
`swift test` passed 1464 tests in 75 suites.

Slice 160 (2026-12-28) memoises existential
disjuncts on the binder values they read.
MCCRDT's `ReductionNext` binds `n, o` and disjoins
four actions, two of which never read `o`; the
solver re-solved those for every `o`. A disjunct
whose transitive binder reads (through operator
definitions and LET bindings, shadowing respected,
impure names excluded) are a proper subset of the
bound names now memoises its solutions on those
values within one existential solve, with the plan
cached on the shared mentions cache. Combinations
are still enumerated in full, so empty/failing
unused domains and solution order are unchanged.
GameOfLife's captured-environment LET box reuse was
re-measured with the capture hash and multi-entry
cache and reverted again (about +1%). Interleaved
A/B, verdicts and counts unchanged: MCCRDT 6,000
states median 8.921 -> 8.856 s (-0.7%, inside load
noise), GameOfLife N=3 x10 median 3.532 -> 3.486 s
(-1.3%); neither reaches the 60 s Examples cap. VM
full suite 1472 tests pass; corpus 889/900
unchanged; Examples 118/120 this session (recorded
117/120); website builds. The Mac was synced by SSH
direct push (temporary branch, fast-forward to
45fed82, branch deleted; no GitHub push) and its
full parallel `swift test` passed 1471 tests in 76
suites.

Slice 161 (2026-12-28) classifies a nested index's
identifier base from one environment scan.
`counter[n][o]` probed the operator table for a
constructor shape and then rescanned the
environment for the plain bound function it
actually reads, per MCCRDT successor; the plain
path now reuses the scan's entry index, and only
an unbound name or the lazy marker asks the
table. The scalar-key, scalar-tuple-key, and
interval-direct searches read entries through
the buffer pointer, and environment token writes
and operator-table slot rewrites mutate through
the mutable buffer. Interleaved A/B, verdicts
and counts unchanged: MCCRDT 6,000 states median
10.780 -> 10.556 s (-2.1%, all pairs faster),
GameOfLife N=3 x10 median flat; neither reaches
the 60 s Examples cap. VM full suite 1479 tests
pass; corpus 889/900 unchanged; Examples 117/120
this session (recorded 117/120); website builds.
The Mac was synced by SSH direct push (temporary
branch, fast-forward to 2822c9e, branch deleted;
no GitHub push) and its full parallel
`swift test` passed 1478 tests in 77 suites.

Slice 162 (2026-12-28) solves generator fairness
and Spec-assumption steps once per state. MCCRDT
enabled-solved nine `WF_vars(Gossip(n, o))`
instances per state, taken-evaluated them per
generated edge, and re-evaluated the
`<>[][\E n, o : Gossip(n, o)]_vars` existential
per edge -- about 22% of its 6,000-state run. A
step that is a generator (existentials,
disjunctions, and conjunctions of equalities
assigning variables from before-state values and
before-state guards, under LETs reading no after
state, variable-tuple subscript, no impure name)
now solves once per state, and enabled, taken,
and assumption-satisfies read off the solution
set by successor fingerprint; partial assignment,
too many solutions, a crashing right-hand side,
VIEW/SYMMETRY, refinements, mapped instances, and
the parallel search keep the per-edge evaluation
and its exact failure. A spin lock for the hot
cache locks was measured and reverted (GameOfLife
-2.7% with both locks spinning but MCCRDT +2.8%;
the expression-node lock alone about +1% on
GameOfLife). Interleaved A/B, verdicts and counts
unchanged: MCCRDT 6,000 states median
8.606 -> 8.143 s (-5.4%, all pairs faster),
GameOfLife N=3 x10 median flat; neither reaches
the 60 s Examples cap. VM full suite 1486 tests
pass; corpus 889/900 unchanged; Examples 118/120
this session (recorded 117/120); website builds.
The Mac was synced by SSH direct push (temporary
branch, fast-forward to bc23316, branch deleted;
no GitHub push) and its full parallel
`swift test` passed 1485 tests in 78 suites (the
first Mac run reported one unidentified issue;
two reruns were green).
