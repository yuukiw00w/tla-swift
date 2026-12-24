// The Swift Macros frontend: the third frontend over the common
// IR (docs/modeling.md). `@Model` on a struct reads its stored
// properties as state, its `mutating` methods as actions, its
// computed properties as derived operators, and its `-> Bool`
// methods as invariants -- the struct sugar of the source
// frontend, on real declarations the Swift compiler has parsed --
// and generates the result-builder DSL construction code for the
// same model as a `tlaModel` member. Generating DSL code rather
// than IR directly is deliberate: the generated code is
// type-checked by the Swift compiler, so a model that does not
// type-check as a DSL model does not compile, with the error at
// the generated line.
//
// The constraints differ in kind from the other frontends, and
// are recorded in docs/modeling.md: a macro sees syntax only, with
// no type information beyond annotation spellings; the target
// code must import TLASwiftMacros and carry the annotations; and
// the supported syntax is the model subset, with anything
// outside it a macro diagnostic rather than a silent misreading.
//
// The declarations live in their own target, apart from the
// core library, so depending on the core alone (the source
// frontend, the DSL, the CLI, a Wasm playground) does not build
// the SwiftSyntax macro plugin. This module re-exports the
// core, so macro users keep a single import and the generated
// `TLASwift.`-qualified construction code resolves.

@_exported import TLASwift

/// Marks a struct as a model and generates its `tlaModel`:
///
/// ```swift
/// @Model
/// struct Counter {
///     var count = 0
///     mutating func increment() { count += 1 }
///     func small() -> Bool { count < 3 }
/// }
/// let result = try check(Counter.tlaModel, moduleName: "Counter")
/// ```
///
/// Stored `var` properties are state variables (an initial value
/// is required), stored `let` properties are constants, computed
/// properties are derived operators, `mutating` methods are
/// actions, and non-mutating `-> Bool` methods are invariants.
/// Tag attributes (`@Fair`, `@Eventually`, `@View`, ...) refine
/// the classification. `symmetric:` names the `ModelEnum` types
/// whose cases are interchangeable, as `@symmetric` does in the
/// source frontend.
@attached(member, names: named(tlaModel))
public macro Model(symmetric: Any.Type...) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "ModelMacro")

/// Marks an enum as a finite model domain: generates the
/// `ModelEnum` conformance for a plain enum (the cases are
/// the domain), or the `ModelPayloadEnum` conformance and
/// its case declaration for an enum with associated values
/// (the domain is every case/payload combination over the
/// payload types' bounds; the enum must be `Hashable`), so
/// the enum can appear in a `@Model` struct's properties
/// and action parameters. An `Int` / `String` raw type is
/// carried through, as in the source frontend; a raw type
/// beside associated values is diagnosed.
@attached(extension, conformances: ModelEnum, ModelPayloadEnum, names: arbitrary)
public macro ModelEnum() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "ModelEnumMacro")

// MARK: - Tag attributes
//
// Peer macros that expand to nothing: `@Model` reads them from
// the member's attribute list and classifies accordingly. They
// are the type-safe spelling of the source frontend's comment
// tags (`/// @fair` and friends), checked by the compiler to
// exist and to take the right arguments.

/// Forces a method to be an action, even when it is not
/// `mutating` (the model still assigns state; the real method
/// body is not run by the checker).
@attached(peer)
public macro Action() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Forces a `-> Bool` method or computed property to be an
/// invariant.
@attached(peer)
public macro Invariant() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Weak fairness on an action (`@fair`): an action that stays
/// enabled is eventually taken, per argument instance.
@attached(peer)
public macro Fair() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Strong fairness on an action (`@strongFair`): an action that
/// is enabled infinitely often is eventually taken.
@attached(peer)
public macro StrongFair() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// `<>P` on a `-> Bool` method (`@eventually`).
@attached(peer)
public macro Eventually() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// `[]<>P` on a `-> Bool` method (`@alwaysEventually`).
@attached(peer)
public macro AlwaysEventually() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// `<>[]P` on a `-> Bool` method (`@eventuallyAlways`).
@attached(peer)
public macro EventuallyAlways() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// `P ~> Q` on a `-> Bool` method (`@leadsTo`): whenever this
/// predicate holds, the named predicate eventually holds.
@attached(peer)
public macro LeadsTo(_ target: String) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// A ranking expression for temporal proof (`@variant`),
/// beside `@Eventually` / `@AlwaysEventually` /
/// `@EventuallyAlways` / `@LeadsTo`: `@Variant("a + b")`.
/// The expression is spelled as a string, as `@LeadsTo`
/// spells its target, because a peer macro's argument is
/// type-checked where it stands and state names are
/// instance members there; the generated DSL term is
/// type-checked as usual. The prover tries it before its
/// automatic variant candidates; the checker ignores it.
@attached(peer)
public macro Variant(_ expression: String) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// An intermediate predicate for temporal proof (`@via`),
/// beside `@Eventually` / `@AlwaysEventually` /
/// `@EventuallyAlways` / `@LeadsTo`:
/// `@Via("aliceBalance == 0")`. Repeat it to name a chain,
/// in order. Spelled as a string for the same reason as
/// `@Variant`; the generated DSL term is type-checked as
/// usual. The prover tries the named chain before its
/// automatic candidates; the checker ignores it.
@attached(peer)
public macro Via(_ expression: String) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// A state constraint on a `-> Bool` method (`@constraint`):
/// states where it is false are cut from the search.
@attached(peer)
public macro Constraint() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Marks a computed property as the model's view (`@view`):
/// state identity for deduplication is its value.
@attached(peer)
public macro View() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Marks a nested enum's cases interchangeable (`@symmetric`),
/// beside `@ModelEnum` inside a `@Model` struct: the checker
/// keeps one representative per permutation orbit. An external
/// enum is marked through `@Model(symmetric: User.self)`
/// instead, since the attribute argument cannot name a type
/// nested in the struct it annotates.
@attached(peer)
public macro Symmetric() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Marks a method or computed property returning the refinement
/// mapping (`[String: Any]`, one field per abstract variable) as
/// refining the abstract contract in the named `.tla` or `.swift`
/// file (`@refines`). The contract files are supplied to `check`
/// as `files:`.
@attached(peer)
public macro Refines(_ target: String, spec: String? = nil) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Narrows an action parameter to an explicit finite domain, the
/// source frontend's `@bounded` tag:
/// `@Bounded("amount", 1...2)` on the action, or an explicit
/// list of values, `@Bounded("amount", [1, 3])`, as the DSL's
/// `Param(..., in: [1, 3])`.
@attached(peer)
public macro Bounded(_ parameter: String, _ domain: ClosedRange<Int>) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

@attached(peer)
public macro Bounded<T>(_ parameter: String, _ domain: [T]) =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// A rule about steps (`@always`, `[][P]_vars`) on a `-> Bool`
/// method taking the state before the step:
/// `func neverDecreases(before: BeforeState) -> Bool {
/// count >= before.count }`. Plain names read the after state.
@attached(peer)
public macro Always() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")

/// Transition pruning (`@actionConstraint`) on a `-> Bool`
/// method, with a `before: BeforeState` parameter as `@Always`,
/// or without one to read only the after state.
@attached(peer)
public macro ActionConstraint() =
    #externalMacro(module: "TLASwiftMacrosPlugin", type: "TagMacro")
