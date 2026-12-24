# Frontends

One common IR (the analysed model plus its action paths) sits under
three frontends. The same model written three ways generates
byte-identical TLA+ and identical check results — that equivalence is
pinned by tests, not hoped for. See [Design](design.html) for why.

## Source frontend

The zero-setup path: a `.swift` file of top-level declarations, or a
struct whose stored properties are the state and whose `mutating`
methods are the actions. This is what the `tla` CLI reads, and what
the [Quickstart](quickstart.html) shows. It needs no imports and no
annotations beyond the doc-comment [tags](tags.html).

The supported subset covers enums as finite domains (including
`Int` / `String` raw values — `rawValue` reads and
`init?(rawValue:)` included — associated values — a payload ranges over its type's bounds, a
parameter of the enum type over every case/payload combination,
and switch binds the payload — and an enum nested in the struct,
spelled plainly or qualified as `Job.Phase`), a struct nested in the struct (or in another
nested struct) held as state through a property of the type
(`var progress = Progress()`, read and assigned field by
field, assigned whole through the memberwise initializer;
the property desugars to flat field variables, so the
generated TLA+ is the flat spelling's), dictionaries as total functions over their key
domain, arrays as TLA+ sequences, sets, optionals (`nil` is the TLC
model value `Null`), guards and early returns as enabling
conditions (several in one `if` / `guard`, applied left to
right, a later one reading an earlier optional binding),
`switch`, tuples as finite record values (state, locals,
parameters, and results, labelled or not), local bindings,
pure helper functions,
computed properties, and bounded `for`-in -- including inside
predicate, helper, and computed-property bodies, where
branches return early, a `guard` else returns the failing
path's value, and a loop accumulates into a local. Strings
interpolate (`"n=\(count)"`) and read `count` / `isEmpty`,
`hasPrefix` / `hasSuffix` / `contains`, `prefix` / `suffix` /
`dropFirst` / `dropLast`, and ASCII `uppercased()` /
`lowercased()`. Anything outside the
subset is an explicit error with a line number.

## Result-builder DSL

Models as values, with the Swift compiler type-checking assignments,
comparisons, and subscripts. Bounds can be narrowed in the type,
which the source frontend spells with its `@bounded` tag. This is
`Examples/dsl-bank.swift`:

{{example:dsl-bank.swift}}

`check(bankModel(), moduleName: "Bank")` and
`compile(bankModel(), moduleName: "Bank")` run the same checker and
code generator as the source frontend. Because a model is a value,
model families parameterise over constants and fragments compose.
Collection literal terms, term-form constants and initial values,
record views (a `RecordView` handle read as `view.count`),
nested-struct state (a `StructVar` handle read field by
field through typed `Var` handles, assigned whole with
`Assign(progress, fields: [...])`),
predicate components over a `Derived<Bool>` handle,
step predicates, helpers, statement-bodied predicates and
helpers (`Return(value)`, a `Guard` whose else returns), and
`lint(model, moduleName:)` are DSL spellings of the same subset.

## Swift Macros

Real declarations, annotated. `@Model` on a struct generates the DSL
construction code as `Bank.tlaModel`, and the generated code is
type-checked by the Swift compiler. This is
`Examples/macro-bank.swift`:

{{example:macro-bank.swift}}

Classification matches the source struct sugar: stored `var` is
state, `let` a constant, computed properties derived operators,
`mutating` methods actions, `Bool` methods invariants. Type-safe tag
attributes (`@Fair`, `@Eventually`, `@LeadsTo`, `@Bounded` in range
or list form, `@Refines`, ...) replace the doc-comment tags, and
predicate tags go on computed `Bool` properties too. Collection
literals, record views (a field is read with the cast
subscript real Swift requires, `(view["count"] as? Int ?? 0)`),
and constant/initial expressions are part
of the subset; a misplaced tag is a macro diagnostic. An enum may
be nested in the struct with `@ModelEnum` on it (`@Symmetric`
beside it for interchangeable cases), and a plain nested
struct may be held as state through a property of its type;
the DSL takes the nested type directly. One spelling
differs:
annotated code is real Swift, so dictionary reads need the
`default:` form, which the macro drops because model dictionaries are
total.

The macro frontend is the only part that depends on swift-syntax
(pinned to the toolchain's major version). Its declarations are a
separate product, `TLASwiftMacros`, which re-exports the core
library; importing it is what pulls the macro plugin into a build.
The core product (`TLASwift`: source frontend, DSL, CLI) has no
macro dependency, so source/DSL-only users never build
SwiftSyntax.

Explicit parameter domains are spelled in all three frontends
(the source `@bounded` tag, the DSL's `Param(..., in:)`, the
macros' `@Bounded`). The remaining differences between the
frontends are real-Swift constraints on macro code (a stored
property's initial value cannot read another member,
dictionary reads need `default:`).
Helper and action arity is uncapped in all three frontends (the
DSL spells it with parameter packs); the analyser's
argument-combination limit is the only bound. Everything else in
the model subset is spelled in all three.
