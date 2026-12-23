// The result-builder DSL frontend: the second frontend over the
// common IR (docs/modeling.md). A model is declared with typed
// symbolic expressions (`Term<T>`, `Var<T>`, `Param<T>`) inside
// result builders, lowered to the same `Model` AST the source
// frontend produces, and analysed by the same `analyze`, so the
// checker and TLA+ generator are shared unchanged. The equivalence
// tests (DSLTests) pin that: the same model written both ways
// generates identical TLA+ and identical check results.
//
// What the Swift type checker buys here: a `Term<Bool>` cannot be
// assigned to a `Var<Int>`, an action parameter's domain comes from
// its type (an enum's `allCases`, as a tla-ts literal union), and
// models are values, so a function can return a parameterised model
// or a fragment to compose. What it does not buy: names are strings
// (a duplicate or reserved name is a semantic error from `analyze`,
// as in the source frontend), and the expression surface is the
// supported subset, spelled with operators and components instead
// of parsed syntax.

/// The model type of a Swift type: its annotation in the IR, plus
/// the enum declarations it mentions. Produced by `ModelValue`
/// conformances; not constructed by hand.
public struct ModelType: Sendable {
    let annotation: TypeAnnotation
    let enumDecls: [EnumDecl]
}

/// A Swift type that can appear in a DSL model: `Int`, `Bool`,
/// `String`, a `ModelEnum`, and arrays, sets, optionals, and
/// dictionaries of those.
public protocol ModelValue: Sendable {
    static var modelType: ModelType { get }
    var modelValue: Value { get }
}

/// A plain Swift enum as a finite model domain: its cases are the
/// domain, exactly as an `enum` declaration in the source frontend
/// (and a literal union in tla-ts). The enum's type name and case
/// names are the names in the model, so two enums with the same
/// type name cannot appear in one model.
public protocol ModelEnum: ModelValue, CaseIterable, Hashable {}

extension ModelEnum {
    public static var modelType: ModelType {
        ModelType(
            annotation: .named(String(describing: Self.self)),
            enumDecls: [EnumDecl(
                name: String(describing: Self.self),
                cases: allCases.map { String(describing: $0) },
                unsupported: nil, line: 1
            )]
        )
    }

    public var modelValue: Value {
        .enumeration(
            typeName: String(describing: Self.self),
            caseName: String(describing: self)
        )
    }
}

extension Int: ModelValue {
    public static var modelType: ModelType {
        ModelType(annotation: .named("Int"), enumDecls: [])
    }
    public var modelValue: Value { .int(self) }
}

extension Bool: ModelValue {
    public static var modelType: ModelType {
        ModelType(annotation: .named("Bool"), enumDecls: [])
    }
    public var modelValue: Value { .bool(self) }
}

extension String: ModelValue {
    public static var modelType: ModelType {
        ModelType(annotation: .named("String"), enumDecls: [])
    }
    public var modelValue: Value { .string(self) }
}

extension Array: ModelValue where Element: ModelValue {
    public static var modelType: ModelType {
        ModelType(
            annotation: .array(element: Element.modelType.annotation),
            enumDecls: Element.modelType.enumDecls
        )
    }
    public var modelValue: Value { .array(map(\.modelValue)) }
}

extension Set: ModelValue where Element: ModelValue {
    public static var modelType: ModelType {
        ModelType(
            annotation: .set(element: Element.modelType.annotation),
            enumDecls: Element.modelType.enumDecls
        )
    }
    public var modelValue: Value {
        .set(canonicalSetElements(map(\.modelValue)))
    }
}

extension Optional: ModelValue where Wrapped: ModelValue {
    public static var modelType: ModelType {
        ModelType(
            annotation: .optional(Wrapped.modelType.annotation),
            enumDecls: Wrapped.modelType.enumDecls
        )
    }
    public var modelValue: Value { .optional(map(\.modelValue)) }
}

extension Dictionary: ModelValue where Key: ModelValue, Value: ModelValue {
    public static var modelType: ModelType {
        ModelType(
            annotation: .dictionary(
                key: Key.modelType.annotation,
                value: Value.modelType.annotation
            ),
            enumDecls: Key.modelType.enumDecls + Value.modelType.enumDecls
        )
    }
    public var modelValue: TLASwift.Value {
        // A Swift dictionary literal has no order to preserve, so
        // entries are held in canonical key order.
        .dictionary(
            map { DictionaryEntry(key: $0.key.modelValue, value: $0.value.modelValue) }
                .sorted { setElementSortKey($0.key) < setElementSortKey($1.key) }
        )
    }
}

/// A declaration a term mentions: the variable, constant, or enum
/// it reads. Terms carry their declarations, so a model collects
/// exactly the declarations its components reference, in first-
/// reference order; `Declare` pins a declaration (and its place)
/// explicitly.
enum DeclRef: Equatable, Sendable {
    case variable(VariableDecl)
    case constant(ConstantDecl)
    case enumDecl(EnumDecl)
    case computed(ComputedDecl)
    case function(FunctionDecl)

    var name: String {
        switch self {
        case .variable(let decl): return decl.name
        case .constant(let decl): return decl.name
        case .enumDecl(let decl): return decl.name
        case .computed(let decl): return decl.name
        case .function(let decl): return decl.name
        }
    }
}

func mergedRefs(_ groups: [[DeclRef]]) -> [DeclRef] {
    var result: [DeclRef] = []
    for ref in groups.flatMap({ $0 }) {
        if result.contains(ref) { continue }
        // The same enum with and without `@symmetric` is one
        // declaration; the tag wins.
        if case .enumDecl(let decl) = ref,
           let index = result.firstIndex(where: {
               if case .enumDecl(let existing) = $0 {
                   return existing.name == decl.name
                       && existing.cases == decl.cases
               }
               return false
           }) {
            if case .enumDecl(var existing) = result[index],
               existing.tags.isEmpty, !decl.tags.isEmpty {
                existing.tags = decl.tags
                result[index] = .enumDecl(existing)
            }
            continue
        }
        // The same computed declaration with and without a
        // predicate tag is one declaration; the tags union,
        // as the enum case above. `Invariant(derived)` and a
        // read of `derived.term` must not declare it twice.
        if case .computed(let decl) = ref,
           let index = result.firstIndex(where: {
               if case .computed(let existing) = $0 {
                   return existing.name == decl.name
                       && existing.annotation == decl.annotation
                       && existing.body == decl.body
               }
               return false
           }) {
            if case .computed(var existing) = result[index] {
                for tag in decl.tags
                where !existing.tags.contains(tag) {
                    existing.tags.append(tag)
                }
                result[index] = .computed(existing)
            }
            continue
        }
        result.append(ref)
    }
    return result
}

/// Encodes a value as the expression the source parser would have
/// produced for the same literal, so analysis and code generation
/// see one shape whichever frontend wrote it.
func literalExpr(_ value: Value) -> Expr {
    switch value {
    case .int, .bool, .string:
        return Expr(.literal(value), line: 1)
    case .enumeration(let typeName, let caseName):
        return Expr(
            .memberAccess(typeName: typeName, caseName: caseName), line: 1)
    case .dictionary(let entries):
        return Expr(.dictionaryLiteral(entries.map {
            DictionaryLiteralEntry(
                key: literalExpr($0.key), value: literalExpr($0.value))
        }), line: 1)
    case .optional(let wrapped):
        guard let wrapped else { return Expr(.nilLiteral, line: 1) }
        return literalExpr(wrapped)
    case .array(let elements):
        return Expr(.arrayLiteral(elements.map(literalExpr)), line: 1)
    case .set(let elements):
        // A set literal is spelled like an array literal in Swift;
        // the annotation says which it is.
        return Expr(.arrayLiteral(elements.map(literalExpr)), line: 1)
    case .modelValue, .infiniteSet:
        return Expr(.literal(value), line: 1)
    }
}

/// A typed symbolic expression in a DSL model. Operators build the
/// expression tree; nothing is evaluated until the checker runs.
public struct Term<T: ModelValue>: Sendable {
    let expr: Expr
    let refs: [DeclRef]

    init(expr: Expr, refs: [DeclRef]) {
        self.expr = expr
        self.refs = refs
    }

    /// A literal term: `Term(Status.done)`, `Term(3)`.
    public init(_ value: T) {
        self.init(
            expr: literalExpr(value.modelValue),
            refs: T.modelType.enumDecls.map(DeclRef.enumDecl)
        )
    }

    /// An array literal term from element terms: `Term([a, b])`,
    /// as the source frontend's `[a, b]`.
    public init<E: ModelValue>(_ elements: [Term<E>]) where T == [E] {
        self.init(
            expr: Expr(.arrayLiteral(elements.map(\.expr)), line: 1),
            refs: mergedRefs(elements.map(\.refs))
        )
    }

    /// A set literal term from element terms:
    /// `Term(setElements: [a, b])`, as the source frontend's
    /// `[a, b]` where a set is expected.
    public init<E: ModelValue>(setElements elements: [Term<E>])
    where T == Set<E> {
        self.init(
            expr: Expr(.arrayLiteral(elements.map(\.expr)), line: 1),
            refs: mergedRefs(elements.map(\.refs))
        )
    }

    /// A dictionary literal term from key/value terms:
    /// `Term(dictionaryEntries: [(key, value)])`, as the
    /// source frontend's `[key: value]`.
    public init<K: ModelValue, V: ModelValue>(
        dictionaryEntries entries: [(Term<K>, Term<V>)]
    ) where T == [K: V] {
        self.init(
            expr: Expr(.dictionaryLiteral(entries.map {
                DictionaryLiteralEntry(key: $0.0.expr, value: $0.1.expr)
            }), line: 1),
            refs: mergedRefs(entries.flatMap { [$0.0.refs, $0.1.refs] })
        )
    }

    /// An optional term holding a wrapped term, as assigning
    /// a wrapped value where an optional is expected does in
    /// the source frontend.
    public init<W: ModelValue>(some wrapped: Term<W>) where T == W? {
        self.init(expr: wrapped.expr, refs: wrapped.refs)
    }

    func map<U: ModelValue>(_ kind: Expr.Kind, extraRefs: [DeclRef] = []) -> Term<U> {
        Term<U>(expr: Expr(kind, line: 1), refs: mergedRefs([refs, extraRefs]))
    }
}

/// Anything that reads as a term: a `Var`, a `Constant`, an action
/// parameter (inside its action), or a `Term` itself.
public protocol TermConvertible: Sendable {
    associatedtype ModelValueType: ModelValue
    var term: Term<ModelValueType> { get }
}

extension Term: TermConvertible {
    public typealias ModelValueType = T
    public var term: Term<T> { self }
}

/// A state variable. Creating one does not register it anywhere;
/// the declaration travels with every term that reads it, and the
/// model collects it from its components.
public struct Var<T: ModelValue>: TermConvertible {
    public let name: String
    let initialExpr: Expr
    let initialRefs: [DeclRef]
    let line: Int

    public init(_ name: String, initial: T, line: Int = #line) {
        self.name = name
        initialExpr = literalExpr(initial.modelValue)
        initialRefs = []
        self.line = line
    }

    /// A variable whose initial value is a term, as the
    /// source frontend's `var count = limit`: the term may
    /// read constants (and helpers), and its declarations
    /// travel with the variable's.
    public init(_ name: String, initialTerm: Term<T>, line: Int = #line) {
        self.name = name
        initialExpr = initialTerm.expr
        initialRefs = initialTerm.refs
        self.line = line
    }

    var decl: VariableDecl {
        VariableDecl(
            name: name, annotation: T.modelType.annotation,
            initial: initialExpr, line: line
        )
    }

    public var term: Term<T> {
        Term(
            expr: Expr(.identifier(name), line: line),
            refs: mergedRefs([
                [.variable(decl)],
                initialRefs,
                T.modelType.enumDecls.map(DeclRef.enumDecl),
            ])
        )
    }
}

/// A model constant, fixed for the whole check. A parameterised
/// model family passes different values here.
public struct Constant<T: ModelValue>: TermConvertible {
    public let name: String
    let valueExpr: Expr
    let valueRefs: [DeclRef]
    let line: Int

    public init(_ name: String, _ value: T, line: Int = #line) {
        self.name = name
        valueExpr = literalExpr(value.modelValue)
        valueRefs = []
        self.line = line
    }

    /// A constant defined by a term, as the source
    /// frontend's `let limit = 1 + 1`: the term may read
    /// earlier constants, and its declarations travel with
    /// the constant's.
    public init(_ name: String, term: Term<T>, line: Int = #line) {
        self.name = name
        valueExpr = term.expr
        valueRefs = term.refs
        self.line = line
    }

    var decl: ConstantDecl {
        ConstantDecl(
            name: name, annotation: T.modelType.annotation,
            value: valueExpr, line: line
        )
    }

    public var term: Term<T> {
        Term(
            expr: Expr(.identifier(name), line: line),
            refs: mergedRefs([
                [.constant(decl)],
                valueRefs,
                T.modelType.enumDecls.map(DeclRef.enumDecl),
            ])
        )
    }
}

/// A computed property with a handle, so other components can read
/// it by name: `let small = Derived("small", count < 3)`, then
/// `Invariant("staysSmall", small.term)`. The declaration travels
/// with the terms that read it, as a `Var`'s does; `Declare` pins
/// it (and its place) explicitly. With `view: true` it is the
/// model's `@view`: state identity is its value. The `Computed`
/// and `View` components remain for a derived operator nothing
/// else references.
public struct Derived<T: ModelValue>: TermConvertible {
    public let name: String
    let value: Term<T>
    let isView: Bool
    let line: Int

    public init(
        _ name: String, _ value: Term<T>, view: Bool = false,
        line: Int = #line
    ) {
        self.name = name
        self.value = value
        self.isView = view
        self.line = line
    }

    var decl: ComputedDecl {
        var decl = ComputedDecl(
            name: name, annotation: T.modelType.annotation,
            body: [Stmt(.returnValue(value.expr), line: line)], line: line
        )
        if isView {
            decl.tags = [DeclTag(name: "view", argument: nil, line: line)]
        }
        return decl
    }

    public var term: Term<T> {
        Term(
            expr: Expr(.identifier(name), line: line),
            refs: mergedRefs([[.computed(decl)], value.refs])
        )
    }
}

/// An action parameter. Its domain is its type's domain (the
/// tla-ts bounds: `Int` is -3...3, an enum is its cases), unless
/// `in:` narrows it to an explicit finite domain -- the bound the
/// source frontend cannot spell, printed in `Next` as the set it
/// ranges over.
public struct Param<T: ModelValue>: Sendable {
    public let name: String
    let label: String?
    let domain: [Value]?
    let line: Int

    public init(
        _ name: String, label: String? = nil, unlabeled: Bool = false,
        in domain: [T]? = nil, line: Int = #line
    ) {
        self.name = name
        self.label = unlabeled ? nil : (label ?? name)
        self.domain = domain?.map(\.modelValue)
        self.line = line
    }

    var decl: ParameterDecl {
        ParameterDecl(
            label: label, name: name,
            annotation: T.modelType.annotation, line: line
        )
    }

    var term: Term<T> {
        Term(
            expr: Expr(.identifier(name), line: line),
            refs: T.modelType.enumDecls.map(DeclRef.enumDecl)
        )
    }
}

extension Param where T == Int {
    /// An integer parameter over an explicit range: `Param<Int>("amount", in: 1...2)`.
    public init(
        _ name: String, label: String? = nil, unlabeled: Bool = false,
        in range: ClosedRange<Int>, line: Int = #line
    ) {
        self.init(
            name, label: label, unlabeled: unlabeled,
            in: Array(range), line: line
        )
    }
}

// MARK: - Operators

private func binary<A: TermConvertible, B: TermConvertible, U: ModelValue>(
    _ op: BinaryOperator, _ lhs: A, _ rhs: B
) -> Term<U> {
    Term<U>(
        expr: Expr(.binary(op, lhs.term.expr, rhs.term.expr), line: 1),
        refs: mergedRefs([lhs.term.refs, rhs.term.refs])
    )
}

public func + <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Int>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.add, lhs, rhs)
}
public func - <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Int>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.subtract, lhs, rhs)
}
public func * <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Int>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.multiply, lhs, rhs)
}
public func / <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Int>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.divide, lhs, rhs)
}
public func % <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Int>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.remainder, lhs, rhs)
}
public func + <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Int>
where A.ModelValueType == Int { lhs + Term(rhs) }
public func + <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Int>
where A.ModelValueType == Int { Term(lhs) + rhs }
public func - <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Int>
where A.ModelValueType == Int { lhs - Term(rhs) }
public func - <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Int>
where A.ModelValueType == Int { Term(lhs) - rhs }
public func * <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Int>
where A.ModelValueType == Int { lhs * Term(rhs) }
public func * <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Int>
where A.ModelValueType == Int { Term(lhs) * rhs }
public func / <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Int>
where A.ModelValueType == Int { lhs / Term(rhs) }
public func % <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Int>
where A.ModelValueType == Int { lhs % Term(rhs) }
public prefix func - <A: TermConvertible>(value: A) -> Term<Int>
where A.ModelValueType == Int {
    Term<Int>(
        expr: Expr(.unary(.negate, value.term.expr), line: 1),
        refs: value.term.refs
    )
}

public func < <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.less, lhs, rhs)
}
public func <= <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.lessOrEqual, lhs, rhs)
}
public func > <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.greater, lhs, rhs)
}
public func >= <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Int, B.ModelValueType == Int {
    binary(.greaterOrEqual, lhs, rhs)
}
public func < <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Bool>
where A.ModelValueType == Int { lhs < Term(rhs) }
public func <= <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Bool>
where A.ModelValueType == Int { lhs <= Term(rhs) }
public func > <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Bool>
where A.ModelValueType == Int { lhs > Term(rhs) }
public func >= <A: TermConvertible>(lhs: A, rhs: Int) -> Term<Bool>
where A.ModelValueType == Int { lhs >= Term(rhs) }
public func < <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Bool>
where A.ModelValueType == Int { Term(lhs) < rhs }
public func <= <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Bool>
where A.ModelValueType == Int { Term(lhs) <= rhs }
public func > <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Bool>
where A.ModelValueType == Int { Term(lhs) > rhs }
public func >= <A: TermConvertible>(lhs: Int, rhs: A) -> Term<Bool>
where A.ModelValueType == Int { Term(lhs) >= rhs }

public func == <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == B.ModelValueType {
    binary(.equal, lhs, rhs)
}
public func != <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == B.ModelValueType {
    binary(.notEqual, lhs, rhs)
}
public func == <A: TermConvertible>(lhs: A, rhs: A.ModelValueType) -> Term<Bool> {
    lhs.term == Term(rhs)
}
public func == <A: TermConvertible>(lhs: A.ModelValueType, rhs: A) -> Term<Bool> {
    Term(lhs) == rhs.term
}
public func != <A: TermConvertible>(lhs: A, rhs: A.ModelValueType) -> Term<Bool> {
    lhs.term != Term(rhs)
}
public func != <A: TermConvertible>(lhs: A.ModelValueType, rhs: A) -> Term<Bool> {
    Term(lhs) != rhs.term
}

public func && <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Bool, B.ModelValueType == Bool {
    binary(.and, lhs, rhs)
}
public func || <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<Bool>
where A.ModelValueType == Bool, B.ModelValueType == Bool {
    binary(.or, lhs, rhs)
}
public prefix func ! <A: TermConvertible>(value: A) -> Term<Bool>
where A.ModelValueType == Bool {
    Term<Bool>(
        expr: Expr(.unary(.not, value.term.expr), line: 1),
        refs: value.term.refs
    )
}

public func + <A: TermConvertible, B: TermConvertible>(lhs: A, rhs: B) -> Term<String>
where A.ModelValueType == String, B.ModelValueType == String {
    binary(.add, lhs, rhs)
}

/// `condition ? then : else`, as a term: the ternary operator
/// itself cannot be overloaded.
public func Conditional<T: ModelValue>(
    _ condition: Term<Bool>, then: Term<T>, else otherwise: Term<T>
) -> Term<T> {
    Term<T>(
        expr: Expr(
            .conditional(
                condition: condition.expr, then: then.expr, else: otherwise.expr),
            line: 1
        ),
        refs: mergedRefs([condition.refs, then.refs, otherwise.refs])
    )
}

// MARK: - Collection and optional terms

/// Marker for array-typed terms, so `count` / `first` / subscript
/// are available exactly where the type allows them.
public protocol ArrayModelValue: ModelValue {
    associatedtype Element: ModelValue
}
extension Array: ArrayModelValue where Element: ModelValue {}

public protocol SetModelValue: ModelValue {
    associatedtype Element: ModelValue
}
extension Set: SetModelValue where Element: ModelValue {}

public protocol DictionaryModelValue: ModelValue {
    associatedtype Key: ModelValue
    associatedtype Value: ModelValue
}
extension Dictionary: DictionaryModelValue where Key: ModelValue, Value: ModelValue {}

public protocol OptionalModelValue: ModelValue {
    associatedtype Wrapped: ModelValue
}
extension Optional: OptionalModelValue where Wrapped: ModelValue {}

extension Term where T: ArrayModelValue {
    public var count: Term<Int> { map(.member(base: expr, name: "count")) }
    public var isEmpty: Term<Bool> { map(.member(base: expr, name: "isEmpty")) }
    public var first: Term<T.Element?> { map(.member(base: expr, name: "first")) }

    public subscript(index: Term<Int>) -> Term<T.Element> {
        Term<T.Element>(
            expr: Expr(.index(base: expr, key: index.expr), line: 1),
            refs: mergedRefs([refs, index.refs])
        )
    }

    public func contains(_ element: Term<T.Element>) -> Term<Bool> {
        Term<Bool>(
            expr: Expr(
                .call(base: expr, method: "contains", arguments: [element.expr]),
                line: 1
            ),
            refs: mergedRefs([refs, element.refs])
        )
    }
}

extension Term where T == [Int] {
    /// The element sum, `queue.reduce(0, +)` in the source
    /// frontend.
    public var sum: Term<Int> {
        map(.call(
            base: expr, method: "reduce",
            arguments: [Expr(.literal(.int(0)), line: 1)]))
    }

    /// An all-elements bound, `queue.allSatisfy
    /// { $0 >= 0 }` in the source frontend. The closure
    /// reads the element as its argument; analysis
    /// restricts it to a linear comparison bound, as in
    /// the source frontend.
    public func allSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        allSatisfyTerm(base: expr, refs: refs, predicate)
    }
}

/// Builds an `allSatisfy` term: the closure is applied
/// to the element placeholder `$0`, the name the IR
/// predicate reads it under.
private func allSatisfyTerm(
    base: Expr, refs: [DeclRef],
    _ predicate: (Term<Int>) -> Term<Bool>
) -> Term<Bool> {
    let element = Term<Int>(
        expr: Expr(.identifier("$0"), line: 1), refs: [])
    let body = predicate(element)
    return Term<Bool>(
        expr: Expr(
            .allSatisfy(base: base, predicate: body.expr),
            line: 1),
        refs: mergedRefs([refs, body.refs]))
}

extension Term where T == Set<Int> {
    /// The element sum, `pending.reduce(0, +)` in the
    /// source frontend.
    public var sum: Term<Int> {
        map(.call(
            base: expr, method: "reduce",
            arguments: [Expr(.literal(.int(0)), line: 1)]))
    }

    /// An all-elements bound, `pending.allSatisfy
    /// { $0 <= 3 }` in the source frontend.
    public func allSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        allSatisfyTerm(base: expr, refs: refs, predicate)
    }
}

extension Term where T: SetModelValue {
    public var count: Term<Int> { map(.member(base: expr, name: "count")) }
    public var isEmpty: Term<Bool> { map(.member(base: expr, name: "isEmpty")) }

    public func contains(_ element: Term<T.Element>) -> Term<Bool> {
        Term<Bool>(
            expr: Expr(
                .call(base: expr, method: "contains", arguments: [element.expr]),
                line: 1
            ),
            refs: mergedRefs([refs, element.refs])
        )
    }
}

extension Term where T: DictionaryModelValue {
    /// A dictionary is total over its key domain, so the subscript
    /// reads the value type, not an optional (the documented
    /// deviation from Swift, as in the source frontend).
    public subscript(key: Term<T.Key>) -> Term<T.Value> {
        Term<T.Value>(
            expr: Expr(.index(base: expr, key: key.expr), line: 1),
            refs: mergedRefs([refs, key.refs])
        )
    }

    public subscript(key: T.Key) -> Term<T.Value> { self[Term<T.Key>(key)] }
}

extension Term where T: DictionaryModelValue, T.Value == Int {
    /// The dictionary total, `balances.values.reduce(0, +)`
    /// in the source frontend.
    public var valuesSum: Term<Int> {
        map(.call(
            base: Expr(
                .member(base: expr, name: "values"), line: 1),
            method: "reduce",
            arguments: [Expr(.literal(.int(0)), line: 1)]))
    }

    /// An all-values bound, `balances.values.allSatisfy
    /// { $0 >= 0 }` in the source frontend.
    public func allValuesSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        allSatisfyTerm(
            base: Expr(
                .member(base: expr, name: "values"), line: 1),
            refs: refs, predicate)
    }
}

extension Term where T: OptionalModelValue {
    public var isNil: Term<Bool> {
        Term<Bool>(
            expr: Expr(.binary(.equal, expr, Expr(.nilLiteral, line: 1)), line: 1),
            refs: refs
        )
    }

    public static func ?? (lhs: Term<T>, rhs: Term<T.Wrapped>) -> Term<T.Wrapped> {
        Term<T.Wrapped>(
            expr: Expr(.coalesce(lhs.expr, rhs.expr), line: 1),
            refs: mergedRefs([lhs.refs, rhs.refs])
        )
    }

    public static func ?? (lhs: Term<T>, rhs: T.Wrapped) -> Term<T.Wrapped> {
        lhs ?? Term<T.Wrapped>(rhs)
    }
}

extension Var where T: ArrayModelValue {
    public var count: Term<Int> { term.count }
    public var isEmpty: Term<Bool> { term.isEmpty }
    public var first: Term<T.Element?> { term.first }
    public subscript(index: Term<Int>) -> Term<T.Element> { term[index] }
    public func contains(_ element: Term<T.Element>) -> Term<Bool> {
        term.contains(element)
    }
}

extension Var where T == [Int] {
    public var sum: Term<Int> { term.sum }
    public func allSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        term.allSatisfy(predicate)
    }
}

extension Var where T == Set<Int> {
    public var sum: Term<Int> { term.sum }
    public func allSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        term.allSatisfy(predicate)
    }
}

extension Var where T: DictionaryModelValue, T.Value == Int {
    public var valuesSum: Term<Int> { term.valuesSum }
    public func allValuesSatisfy(
        _ predicate: (Term<Int>) -> Term<Bool>
    ) -> Term<Bool> {
        term.allValuesSatisfy(predicate)
    }
}

extension Var where T: SetModelValue {
    public var count: Term<Int> { term.count }
    public var isEmpty: Term<Bool> { term.isEmpty }
    public func contains(_ element: Term<T.Element>) -> Term<Bool> {
        term.contains(element)
    }
}

extension Var where T: DictionaryModelValue {
    public subscript(key: Term<T.Key>) -> Term<T.Value> { term[key] }
    public subscript(key: T.Key) -> Term<T.Value> { term[key] }
}

extension Var where T: OptionalModelValue {
    public var isNil: Term<Bool> { term.isNil }
}

// MARK: - Action statements

/// One statement in an action body, built by the statement
/// constructors (`Guard`, `Assign`, `If`, ...) and collected by
/// the action's result builder. Statements run in order, with
/// sequential semantics, as in the source frontend.
public struct ActionStatement: Sendable {
    let stmts: [Stmt]
    let refs: [DeclRef]

    init(stmts: [Stmt], refs: [DeclRef]) {
        self.stmts = stmts
        self.refs = refs
    }
}

@resultBuilder
public enum ActionBuilder {
    public static func buildExpression(_ statement: ActionStatement) -> [ActionStatement] {
        [statement]
    }
    public static func buildExpression(_ statements: [ActionStatement]) -> [ActionStatement] {
        statements
    }
    public static func buildBlock(_ parts: [ActionStatement]...) -> [ActionStatement] {
        parts.flatMap { $0 }
    }
    public static func buildOptional(_ part: [ActionStatement]?) -> [ActionStatement] {
        part ?? []
    }
    public static func buildEither(first part: [ActionStatement]) -> [ActionStatement] { part }
    public static func buildEither(second part: [ActionStatement]) -> [ActionStatement] { part }
    public static func buildArray(_ parts: [[ActionStatement]]) -> [ActionStatement] {
        parts.flatMap { $0 }
    }
}

/// The action is enabled only where the condition holds: a failed
/// guard disables the action, it does not stutter.
public func Guard(_ condition: Term<Bool>, line: Int = #line) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .guardElse(
                conditions: [condition.expr],
                elseBody: [Stmt(.returnVoid, line: line)]
            ),
            line: line
        )],
        refs: condition.refs
    )
}

/// `variable = value`, with sequential semantics: later statements
/// read the new value.
public func Assign<T: ModelValue>(
    _ variable: Var<T>, _ value: Term<T>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.assign(name: variable.name, value: value.expr), line: line)],
        refs: mergedRefs([variable.term.refs, value.refs])
    )
}

public func Assign<T: ModelValue>(
    _ variable: Var<T>, _ value: T, line: Int = #line
) -> ActionStatement {
    Assign(variable, Term(value), line: line)
}

/// `optional = wrapped`, promoting the wrapped term as
/// the source frontend does.
public func Assign<T: ModelValue>(
    _ variable: Var<T?>, _ value: Term<T>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.assign(name: variable.name, value: value.expr), line: line)],
        refs: mergedRefs([variable.term.refs, value.refs])
    )
}

/// `dictionary[key] = value`.
public func Assign<D: DictionaryModelValue>(
    _ variable: Var<D>, _ key: Term<D.Key>, _ value: Term<D.Value>,
    line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .assignIndex(name: variable.name, key: key.expr, value: value.expr),
            line: line
        )],
        refs: mergedRefs([variable.term.refs, key.refs, value.refs])
    )
}

/// `array[index] = value`.
public func Assign<A: ArrayModelValue>(
    _ variable: Var<A>, _ index: Term<Int>, _ value: Term<A.Element>,
    line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .assignIndex(name: variable.name, key: index.expr, value: value.expr),
            line: line
        )],
        refs: mergedRefs([variable.term.refs, index.refs, value.refs])
    )
}

public func Append<A: ArrayModelValue>(
    _ variable: Var<A>, _ element: Term<A.Element>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(variable.name), line: line),
                method: "append", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: mergedRefs([variable.term.refs, element.refs])
    )
}

public func RemoveFirst<A: ArrayModelValue>(
    _ variable: Var<A>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(variable.name), line: line),
                method: "removeFirst", arguments: []
            ),
            line: line
        )), line: line)],
        refs: variable.term.refs
    )
}

public func Insert<S: SetModelValue>(
    _ variable: Var<S>, _ element: Term<S.Element>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(variable.name), line: line),
                method: "insert", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: mergedRefs([variable.term.refs, element.refs])
    )
}

public func Remove<S: SetModelValue>(
    _ variable: Var<S>, _ element: Term<S.Element>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(variable.name), line: line),
                method: "remove", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: mergedRefs([variable.term.refs, element.refs])
    )
}

/// A conditional in an action body. Each branch is a path; a
/// branch that returns disables the action on that path.
public func If(
    _ condition: Term<Bool>, line: Int = #line,
    @ActionBuilder then thenBody: () -> [ActionStatement],
    @ActionBuilder else elseBody: () -> [ActionStatement] = { [] }
) -> ActionStatement {
    let thenStatements = thenBody()
    let elseStatements = elseBody()
    return ActionStatement(
        stmts: [Stmt(
            .ifElse(
                condition: condition.expr,
                thenBody: thenStatements.flatMap(\.stmts),
                elseBody: elseStatements.flatMap(\.stmts)
            ),
            line: line
        )],
        refs: mergedRefs(
            [condition.refs]
                + thenStatements.map(\.refs) + elseStatements.map(\.refs)
        )
    )
}

/// `if let name = optional { ... }`. Without an `else`, a nil
/// value disables the action on this path, as `guard let` does in
/// the source frontend.
public func IfLet<T: ModelValue>(
    _ name: String, _ optional: Term<T?>, line: Int = #line,
    @ActionBuilder then thenBody: (Term<T>) -> [ActionStatement],
    @ActionBuilder else elseBody: () -> [ActionStatement] = { [] }
) -> ActionStatement {
    let bound = Term<T>(expr: Expr(.identifier(name), line: line), refs: [])
    let thenStatements = thenBody(bound)
    let elseStatements = elseBody()
    let stmt: Stmt
    if elseStatements.isEmpty {
        stmt = Stmt(
            .guardLet(
                name: name, value: optional.expr,
                elseBody: [Stmt(.returnVoid, line: line)]
            ),
            line: line
        )
        return ActionStatement(
            stmts: [stmt] + thenStatements.flatMap(\.stmts),
            refs: mergedRefs([optional.refs] + thenStatements.map(\.refs))
        )
    }
    stmt = Stmt(
        .ifLet(
            name: name, value: optional.expr,
            thenBody: thenStatements.flatMap(\.stmts),
            elseBody: elseStatements.flatMap(\.stmts)
        ),
        line: line
    )
    return ActionStatement(
        stmts: [stmt],
        refs: mergedRefs(
            [optional.refs]
                + thenStatements.map(\.refs) + elseStatements.map(\.refs)
        )
    )
}

/// Ends the action on this path; combined with `If`, an early
/// return is an enabling condition, as in the source frontend.
public func Return(line: Int = #line) -> ActionStatement {
    ActionStatement(stmts: [Stmt(.returnVoid, line: line)], refs: [])
}

/// A local binding in an action body: `let name = value`, then the
/// statements that read it. The binding snapshots the value, as a
/// local does in the source frontend; later assignments to the
/// variables it read do not change it. A `mutable` local can be
/// reassigned with `AssignLocal`.
public func Local<T: ModelValue>(
    _ name: String, _ value: Term<T>, mutable: Bool = false,
    line: Int = #line,
    @ActionBuilder body: (Term<T>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<T>(expr: Expr(.identifier(name), line: line), refs: [])
    let statements = body(bound)
    return ActionStatement(
        stmts: [Stmt(
            .localDecl(
                name: name, annotation: nil, value: value.expr,
                isMutable: mutable
            ),
            line: line
        )] + statements.flatMap(\.stmts),
        refs: mergedRefs([value.refs] + statements.map(\.refs))
    )
}

/// Reassigns a `mutable` local bound by `Local`.
public func AssignLocal<T: ModelValue>(
    _ name: String, _ value: Term<T>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.assign(name: name, value: value.expr), line: line)],
        refs: value.refs
    )
}


/// One `case` of a DSL `Switch`: patterns (nil for the default
/// case) and the statements that run when the subject matches.
public struct SwitchCaseClause: Sendable {
    let patterns: [Expr]?
    let patternRefs: [DeclRef]
    let statements: [ActionStatement]
    let line: Int
}

@resultBuilder
public enum SwitchBuilder {
    public static func buildExpression(
        _ clause: SwitchCaseClause
    ) -> [SwitchCaseClause] { [clause] }
    public static func buildBlock(
        _ parts: [SwitchCaseClause]...
    ) -> [SwitchCaseClause] { parts.flatMap { $0 } }
    public static func buildOptional(
        _ part: [SwitchCaseClause]?
    ) -> [SwitchCaseClause] { part ?? [] }
    public static func buildEither(
        first part: [SwitchCaseClause]
    ) -> [SwitchCaseClause] { part }
    public static func buildEither(
        second part: [SwitchCaseClause]
    ) -> [SwitchCaseClause] { part }
    public static func buildArray(
        _ parts: [[SwitchCaseClause]]
    ) -> [SwitchCaseClause] { parts.flatMap { $0 } }
}

/// A `case` clause of a `Switch`. Patterns are literals, enum
/// cases, or constants, as in the source frontend; analysis
/// checks exhaustiveness.
public func Case<T: ModelValue>(
    _ patterns: Term<T>..., line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> SwitchCaseClause {
    SwitchCaseClause(
        patterns: patterns.map(\.expr),
        patternRefs: mergedRefs(patterns.map(\.refs)),
        statements: body(), line: line)
}

/// The `default` clause of a `Switch`: taken when no other
/// pattern matches.
public func DefaultCase(
    line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> SwitchCaseClause {
    SwitchCaseClause(
        patterns: nil, patternRefs: [], statements: body(), line: line)
}

/// A switch in an action body: each case is a path whose enabling
/// condition is subject == pattern, as in the source frontend.
public func Switch<T: ModelValue>(
    _ subject: Term<T>, line: Int = #line,
    @SwitchBuilder cases: () -> [SwitchCaseClause]
) -> ActionStatement {
    let clauses = cases()
    return ActionStatement(
        stmts: [Stmt(
            .switchStmt(
                subject: subject.expr,
                cases: clauses.map {
                    SwitchCase(
                        patterns: $0.patterns,
                        body: $0.statements.flatMap(\.stmts),
                        line: $0.line)
                }),
            line: line
        )],
        refs: mergedRefs(
            [subject.refs] + clauses.map(\.patternRefs)
                + clauses.flatMap { $0.statements.map(\.refs) })
    )
}

/// An enum's cases as an iterable term, for `ForEach`: the
/// `Account.allCases` of the source frontend.
public func AllCases<E: ModelEnum>(_ type: E.Type) -> Term<[E]> {
    Term(
        expr: Expr(
            .memberAccess(
                typeName: String(describing: E.self),
                caseName: "allCases"),
            line: 1),
        refs: E.modelType.enumDecls.map(DeclRef.enumDecl)
    )
}

private func forEachStatement(
    name: String, iterable: ForIterable, refs: [DeclRef],
    statements: [ActionStatement], line: Int
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .forIn(
                name: name, iterable: iterable,
                body: statements.flatMap(\.stmts)),
            line: line
        )],
        refs: mergedRefs([refs] + statements.map(\.refs))
    )
}

/// Bounded iteration in an action body, expanded at analysis
/// time, as `for` in the source frontend: over an enum's
/// `AllCases`, an array or set term, or a range. A dynamic set
/// iterates in every order (one path per ordering); a dynamic
/// array or dictionary is a semantic error, as in the source
/// frontend.
public func ForEach<E: ModelValue>(
    _ name: String, in iterable: Term<[E]>, line: Int = #line,
    @ActionBuilder body: (Term<E>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<E>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name, iterable: .expression(iterable.expr),
        refs: iterable.refs, statements: body(bound), line: line)
}

public func ForEach<E: ModelValue>(
    _ name: String, in iterable: Term<Set<E>>, line: Int = #line,
    @ActionBuilder body: (Term<E>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<E>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name, iterable: .expression(iterable.expr),
        refs: iterable.refs, statements: body(bound), line: line)
}

public func ForEach(
    _ name: String, in range: ClosedRange<Int>, line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: Term(range.lowerBound).expr,
            upper: Term(range.upperBound).expr, inclusive: true),
        refs: [], statements: body(bound), line: line)
}

public func ForEach(
    _ name: String, from lower: Term<Int>, through upper: Term<Int>,
    line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: lower.expr, upper: upper.expr, inclusive: true),
        refs: mergedRefs([lower.refs, upper.refs]),
        statements: body(bound), line: line)
}

public func ForEach(
    _ name: String, from lower: Term<Int>, upTo upper: Term<Int>,
    line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: lower.expr, upper: upper.expr, inclusive: false),
        refs: mergedRefs([lower.refs, upper.refs]),
        statements: body(bound), line: line)
}

// MARK: - Model components

/// Fairness on an action: weak (`@fair`) or strong (`@strongFair`),
/// per argument instance, as in the source frontend.
public enum ActionFairness: Sendable {
    case weak
    case strong
}

/// One declaration in a DSL model: an action, an invariant, a
/// temporal property, a view, a symmetric enum, or an explicit
/// `Declare`. A fragment is an array of components.
public struct ModelComponent: Sendable {
    enum Kind: Sendable {
        case action(FunctionDecl, bounds: [(name: String, domain: [Value])])
        case predicate(FunctionDecl)
        case computed(ComputedDecl)
        case declare
    }

    let kind: Kind
    let refs: [DeclRef]
}

@resultBuilder
public enum ModelBuilder {
    public static func buildExpression(_ component: ModelComponent) -> [ModelComponent] {
        [component]
    }
    public static func buildExpression(_ components: [ModelComponent]) -> [ModelComponent] {
        components
    }
    public static func buildBlock(_ parts: [ModelComponent]...) -> [ModelComponent] {
        parts.flatMap { $0 }
    }
    public static func buildOptional(_ part: [ModelComponent]?) -> [ModelComponent] {
        part ?? []
    }
    public static func buildEither(first part: [ModelComponent]) -> [ModelComponent] { part }
    public static func buildEither(second part: [ModelComponent]) -> [ModelComponent] { part }
    public static func buildArray(_ parts: [[ModelComponent]]) -> [ModelComponent] {
        parts.flatMap { $0 }
    }
}

private func actionComponent(
    name: String, parameters: [ParameterDecl], bounds: [(String, [Value])],
    fairness: ActionFairness?, statements: [ActionStatement],
    parameterRefs: [DeclRef], line: Int
) -> ModelComponent {
    var tags: [DeclTag] = []
    if let fairness {
        tags.append(DeclTag(
            name: fairness == .strong ? "strongFair" : "fair",
            argument: nil, line: line
        ))
    }
    let decl = FunctionDecl(
        name: name, parameters: parameters, returnAnnotation: nil,
        isMutating: false, inStruct: false,
        body: statements.flatMap(\.stmts), line: line, tags: tags
    )
    return ModelComponent(
        kind: .action(decl, bounds: bounds.map { (name: $0.0, domain: $0.1) }),
        refs: mergedRefs([parameterRefs] + statements.map(\.refs))
    )
}

public func Action(
    _ name: String, fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [], bounds: [], fairness: fairness,
        statements: body(), parameterRefs: [], line: line
    )
}

public func Action<A: ModelValue>(
    _ name: String, _ a: Param<A>, fairness: ActionFairness? = nil,
    line: Int = #line,
    @ActionBuilder body: (Term<A>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl],
        bounds: a.domain.map { [(a.name, $0)] } ?? [],
        fairness: fairness, statements: body(a.term),
        parameterRefs: a.term.refs, line: line
    )
}

public func Action<A: ModelValue, B: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl],
        bounds: [a.domain.map { (a.name, $0) }, b.domain.map { (b.name, $0) }]
            .compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs]), line: line
    )
}

public func Action<A: ModelValue, B: ModelValue, C: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl],
        bounds: [
            a.domain.map { (a.name, $0) }, b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs, c.term.refs]),
        line: line
    )
}

public func Action<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue
>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>,
    _ d: Param<D>, fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>, Term<D>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl],
        bounds: [
            a.domain.map { (a.name, $0) }, b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) }, d.domain.map { (d.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term, d.term),
        parameterRefs: mergedRefs(
            [a.term.refs, b.term.refs, c.term.refs, d.term.refs]),
        line: line
    )
}


public func Action<A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue, E: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>, _ d: Param<D>, _ e: Param<E>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>, Term<D>, Term<E>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl, e.decl],
        bounds: [
            a.domain.map { (a.name, $0) },
            b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) },
            d.domain.map { (d.name, $0) },
            e.domain.map { (e.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term, d.term, e.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs, c.term.refs, d.term.refs, e.term.refs]),
        line: line
    )
}

public func Action<A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue, E: ModelValue, F: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>, _ d: Param<D>, _ e: Param<E>, _ f: Param<F>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>, Term<D>, Term<E>, Term<F>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl, e.decl, f.decl],
        bounds: [
            a.domain.map { (a.name, $0) },
            b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) },
            d.domain.map { (d.name, $0) },
            e.domain.map { (e.name, $0) },
            f.domain.map { (f.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term, d.term, e.term, f.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs, c.term.refs, d.term.refs, e.term.refs, f.term.refs]),
        line: line
    )
}

public func Action<A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue, E: ModelValue, F: ModelValue, G: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>, _ d: Param<D>, _ e: Param<E>, _ f: Param<F>, _ g: Param<G>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>, Term<D>, Term<E>, Term<F>, Term<G>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl, e.decl, f.decl, g.decl],
        bounds: [
            a.domain.map { (a.name, $0) },
            b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) },
            d.domain.map { (d.name, $0) },
            e.domain.map { (e.name, $0) },
            f.domain.map { (f.name, $0) },
            g.domain.map { (g.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term, d.term, e.term, f.term, g.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs, c.term.refs, d.term.refs, e.term.refs, f.term.refs, g.term.refs]),
        line: line
    )
}

public func Action<A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue, E: ModelValue, F: ModelValue, G: ModelValue, H: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>, _ d: Param<D>, _ e: Param<E>, _ f: Param<F>, _ g: Param<G>, _ h: Param<H>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (Term<A>, Term<B>, Term<C>, Term<D>, Term<E>, Term<F>, Term<G>, Term<H>) -> [ActionStatement]
) -> ModelComponent {
    actionComponent(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl, e.decl, f.decl, g.decl, h.decl],
        bounds: [
            a.domain.map { (a.name, $0) },
            b.domain.map { (b.name, $0) },
            c.domain.map { (c.name, $0) },
            d.domain.map { (d.name, $0) },
            e.domain.map { (e.name, $0) },
            f.domain.map { (f.name, $0) },
            g.domain.map { (g.name, $0) },
            h.domain.map { (h.name, $0) },
        ].compactMap { $0 },
        fairness: fairness, statements: body(a.term, b.term, c.term, d.term, e.term, f.term, g.term, h.term),
        parameterRefs: mergedRefs([a.term.refs, b.term.refs, c.term.refs, d.term.refs, e.term.refs, f.term.refs, g.term.refs, h.term.refs]),
        line: line
    )
}

private func predicateComponent(
    name: String, predicate: Term<Bool>, tags: [DeclTag], line: Int,
    variant: Term<Int>? = nil, via: [Term<Bool>] = []
) -> ModelComponent {
    var tags = tags
    if let variant {
        tags.append(DeclTag(
            name: "variant", argument: nil, line: line,
            expression: variant.expr))
    }
    for intermediate in via {
        tags.append(DeclTag(
            name: "via", argument: nil, line: line,
            expression: intermediate.expr))
    }
    let decl = FunctionDecl(
        name: name, parameters: [], returnAnnotation: .named("Bool"),
        isMutating: false, inStruct: false,
        body: [Stmt(.returnValue(predicate.expr), line: line)],
        line: line, tags: tags
    )
    return ModelComponent(
        kind: .predicate(decl),
        refs: mergedRefs(
            [predicate.refs, variant?.refs ?? []]
                + via.map(\.refs)))
}

/// An invariant: checked in every reachable state.
public func Invariant(
    _ name: String, _ predicate: Term<Bool>, line: Int = #line
) -> ModelComponent {
    predicateComponent(name: name, predicate: predicate, tags: [], line: line)
}

/// A state constraint (`@constraint`): states where it is false
/// are cut from the search instead of checked.
public func Constraint(
    _ name: String, _ predicate: Term<Bool>, line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "constraint", argument: nil, line: line)],
        line: line
    )
}

/// `<>P`: the predicate eventually holds on every fair execution. `variant` is a ranking term for temporal
/// proof (`@variant`), tried before the automatic
/// candidates, and `via` names intermediate predicates
/// for the proof chain (`@via`), in chain order; the
/// checker ignores both.
public func Eventually(
    _ name: String, _ predicate: Term<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "eventually", argument: nil, line: line)],
        line: line, variant: variant, via: via
    )
}

/// `[]<>P`: the predicate holds infinitely often. `variant` is a ranking term for temporal
/// proof (`@variant`), tried before the automatic
/// candidates, and `via` names intermediate predicates
/// for the proof chain (`@via`), in chain order; the
/// checker ignores both.
public func AlwaysEventually(
    _ name: String, _ predicate: Term<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "alwaysEventually", argument: nil, line: line)],
        line: line, variant: variant, via: via
    )
}

/// `<>[]P`: the predicate eventually holds forever. `variant` is a ranking term for temporal
/// proof (`@variant`), tried before the automatic
/// candidates, and `via` names intermediate predicates
/// for the proof chain (`@via`), in chain order; the
/// checker ignores both.
public func EventuallyAlways(
    _ name: String, _ predicate: Term<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "eventuallyAlways", argument: nil, line: line)],
        line: line, variant: variant, via: via
    )
}

/// `P ~> Q`: whenever the predicate holds, the named predicate
/// eventually holds. The target is another predicate's name, as
/// `@leadsTo` spells it in the source frontend. `variant` is
/// a ranking term and `via` names intermediate predicates
/// for temporal proof, as on `Eventually`.
public func LeadsTo(
    _ name: String, _ predicate: Term<Bool>, to target: String,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "leadsTo", argument: target, line: line)],
        line: line, variant: variant, via: via
    )
}

/// A computed property: a derived operator reading state. It is
/// not an invariant, even when it returns Bool.
public func Computed<A: TermConvertible>(
    _ name: String, _ value: A, line: Int = #line
) -> ModelComponent {
    let decl = ComputedDecl(
        name: name, annotation: A.ModelValueType.modelType.annotation,
        body: [Stmt(.returnValue(value.term.expr), line: line)], line: line
    )
    return ModelComponent(kind: .computed(decl), refs: value.term.refs)
}

/// A view (`@view`): state identity for deduplication is this
/// term's value, not the concrete state.
public func View<A: TermConvertible>(
    _ name: String, _ value: A, line: Int = #line
) -> ModelComponent {
    var decl = ComputedDecl(
        name: name, annotation: A.ModelValueType.modelType.annotation,
        body: [Stmt(.returnValue(value.term.expr), line: line)], line: line
    )
    decl.tags = [DeclTag(name: "view", argument: nil, line: line)]
    return ModelComponent(kind: .computed(decl), refs: value.term.refs)
}

/// A record view (`@view` returning `[String: Any]` in the
/// source frontend): state identity is the record of the
/// named fields. Fields are heterogeneous, as a `Refines`
/// mapping's are.
public func View(
    _ name: String, fields: [MappingField], line: Int = #line
) -> ModelComponent {
    let literal = Expr(
        .dictionaryLiteral(fields.map {
            DictionaryLiteralEntry(
                key: Expr(.literal(.string($0.name)), line: line),
                value: $0.expr)
        }),
        line: line)
    var decl = ComputedDecl(
        name: name,
        annotation: .dictionary(
            key: .named("String"), value: .named("Any")),
        body: [Stmt(.returnValue(literal), line: line)], line: line
    )
    decl.tags = [DeclTag(name: "view", argument: nil, line: line)]
    return ModelComponent(
        kind: .computed(decl), refs: mergedRefs(fields.map(\.refs)))
}

/// Marks an enum's cases interchangeable (`@symmetric`): the
/// checker keeps one representative per permutation orbit.
public func Symmetric<E: ModelEnum>(
    _ type: E.Type, line: Int = #line
) -> ModelComponent {
    var decl = EnumDecl(
        name: String(describing: E.self),
        cases: E.allCases.map { String(describing: $0) },
        unsupported: nil, line: line
    )
    decl.tags = [DeclTag(name: "symmetric", argument: nil, line: line)]
    return ModelComponent(kind: .declare, refs: [.enumDecl(decl)])
}


/// The state before a step, read field by field inside an
/// `Always` / `ActionConstraint` predicate: `before.count` is the
/// before value of the state variable `count`, and
/// `before(count)` spells the same read through the variable's
/// handle (which also carries its declaration into the model).
/// Plain names in the predicate read the state after the step, as
/// `@always` in the source frontend.
@dynamicMemberLookup
public struct BeforeTerms: @unchecked Sendable {
    final class Box {
        var fields: [(name: String, annotation: TypeAnnotation)] = []
        var refs: [DeclRef] = []
    }

    let box = Box()

    init() {}

    private func record(_ name: String, _ annotation: TypeAnnotation) {
        if !box.fields.contains(where: { $0.name == name }) {
            box.fields.append((name: name, annotation: annotation))
        }
    }

    public subscript<U: ModelValue>(
        dynamicMember member: String
    ) -> Term<U> {
        record(member, U.modelType.annotation)
        return Term<U>(
            expr: Expr(.identifier("before.\(member)"), line: 1),
            refs: U.modelType.enumDecls.map(DeclRef.enumDecl)
        )
    }

    public func callAsFunction<T: ModelValue>(
        _ variable: Var<T>
    ) -> Term<T> {
        record(variable.name, T.modelType.annotation)
        box.refs = mergedRefs([box.refs, variable.term.refs])
        return Term<T>(
            expr: Expr(.identifier("before.\(variable.name)"), line: 1),
            refs: variable.term.refs
        )
    }
}

/// The annotation type of a step predicate's `before` parameter
/// in the macros frontend:
///
/// ```swift
/// @Always
/// func neverDecreases(before: BeforeState) -> Bool {
///     count >= before.count
/// }
/// ```
///
/// A labelled tuple of the state variables, as the source
/// frontend spells it, is not valid Swift for a single field, so
/// the before state is this dynamic-member type instead: each
/// `before.<variable>` read is that variable's type. The method
/// body is a model, read syntactically by `@Model`; it is not
/// meant to be called, and a read traps if it is.
@dynamicMemberLookup
public struct BeforeState: Sendable {
    public init() {}

    public subscript<T>(dynamicMember member: String) -> T {
        fatalError(
            "BeforeState is a model annotation for @Always / "
                + "@ActionConstraint predicates; the predicate body "
                + "is checked by the model checker, not called")
    }
}

private func stepComponent(
    name: String, tag: String,
    predicate: (BeforeTerms) -> Term<Bool>, line: Int
) -> ModelComponent {
    let before = BeforeTerms()
    let term = predicate(before)
    let fields = before.box.fields.map {
        TupleField(label: $0.name, annotation: $0.annotation, line: line)
    }
    let decl = FunctionDecl(
        name: name,
        parameters: [ParameterDecl(
            label: "before", name: "before",
            annotation: .tuple(fields), line: line)],
        returnAnnotation: .named("Bool"),
        isMutating: false, inStruct: false,
        body: [Stmt(.returnValue(term.expr), line: line)],
        line: line,
        tags: [DeclTag(name: tag, argument: nil, line: line)]
    )
    return ModelComponent(
        kind: .predicate(decl),
        refs: mergedRefs([term.refs, before.box.refs]))
}

/// A rule about steps (`@always`, `[][P]_vars`): plain names read
/// the state after the step, `before.<variable>` the state
/// before it. Steps that change no variable are exempt, as in
/// the source frontend.
public func Always(
    _ name: String, line: Int = #line,
    _ predicate: (BeforeTerms) -> Term<Bool>
) -> ModelComponent {
    stepComponent(name: name, tag: "always", predicate: predicate, line: line)
}

/// Transition pruning (`@actionConstraint`): steps where the
/// predicate is false are dropped from the search instead of
/// checked.
public func ActionConstraint(
    _ name: String, line: Int = #line,
    _ predicate: (BeforeTerms) -> Term<Bool>
) -> ModelComponent {
    stepComponent(
        name: name, tag: "actionConstraint", predicate: predicate,
        line: line)
}

/// An action constraint reading only the after state, as
/// `@actionConstraint` without a `before` parameter in the
/// source frontend.
public func ActionConstraint(
    _ name: String, _ predicate: Term<Bool>, line: Int = #line
) -> ModelComponent {
    predicateComponent(
        name: name, predicate: predicate,
        tags: [DeclTag(name: "actionConstraint", argument: nil, line: line)],
        line: line
    )
}

/// A predicate component over a `Derived<Bool>` handle: the
/// derived operator itself carries the tag, as a tagged
/// computed property does in the source and macros
/// frontends, and other components may still read it by
/// name. `Invariant(small)`, `Eventually(done)`,
/// `Constraint(nonnegative)`.
private func derivedPredicateComponent(
    _ derived: Derived<Bool>, tags: [DeclTag], line: Int,
    variant: Term<Int>? = nil, via: [Term<Bool>] = []
) -> ModelComponent {
    var decl = derived.decl
    decl.tags += tags
    if let variant {
        decl.tags.append(DeclTag(
            name: "variant", argument: nil, line: line,
            expression: variant.expr))
    }
    for intermediate in via {
        decl.tags.append(DeclTag(
            name: "via", argument: nil, line: line,
            expression: intermediate.expr))
    }
    return ModelComponent(
        kind: .declare,
        refs: mergedRefs(
            [[.computed(decl)], derived.value.refs,
             variant?.refs ?? []] + via.map(\.refs)))
}

public func Invariant(
    _ derived: Derived<Bool>, line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(name: "invariant", argument: nil, line: line)],
        line: line)
}

public func Constraint(
    _ derived: Derived<Bool>, line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(name: "constraint", argument: nil, line: line)],
        line: line)
}

public func Eventually(
    _ derived: Derived<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(name: "eventually", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func AlwaysEventually(
    _ derived: Derived<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(
            name: "alwaysEventually", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func EventuallyAlways(
    _ derived: Derived<Bool>,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(
            name: "eventuallyAlways", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func LeadsTo(
    _ derived: Derived<Bool>, to target: String,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(name: "leadsTo", argument: target, line: line)],
        line: line, variant: variant, via: via)
}

public func ActionConstraint(
    _ derived: Derived<Bool>, line: Int = #line
) -> ModelComponent {
    derivedPredicateComponent(
        derived,
        tags: [DeclTag(
            name: "actionConstraint", argument: nil, line: line)],
        line: line)
}

/// A pure helper function with a handle, so actions and
/// predicates can call it: `let doubled = Helper("doubled",
/// Param<Int>("value", unlabeled: true)) { value in value * 2 }`,
/// then `doubled(count)`. Helpers are pure: arguments, constants,
/// and other helpers only; reading state is the same semantic
/// error as in the source frontend. Recursion cannot be spelled
/// (the handle does not exist inside its own body), which is the
/// source frontend's rule by construction. The declaration
/// travels with the terms that call it, as a `Derived`'s does;
/// `Declare` pins it explicitly.
protocol HelperHandle: Sendable {
    var helperDecl: FunctionDecl { get }
    var helperRefs: [DeclRef] { get }
}

private func helperComponentRefs(
    decl: FunctionDecl, bodyRefs: [DeclRef]
) -> [DeclRef] {
    mergedRefs([[.function(decl)], bodyRefs])
}

private func helperCall<R: ModelValue>(
    name: String, labels: [String?], arguments: [Expr], refs: [DeclRef]
) -> Term<R> {
    Term<R>(
        expr: Expr(
            .functionCall(
                name: name,
                arguments: zip(labels, arguments).map {
                    CallArgument(label: $0.0, value: $0.1)
                }),
            line: 1),
        refs: refs
    )
}

public struct Helper1<A: ModelValue, R: ModelValue>: HelperHandle {
    public let name: String
    let helperDecl: FunctionDecl
    let helperRefs: [DeclRef]
    let labels: [String?]

    public func callAsFunction<X: TermConvertible>(_ a: X) -> Term<R>
    where X.ModelValueType == A {
        helperCall(
            name: name, labels: labels, arguments: [a.term.expr],
            refs: mergedRefs([helperRefs, a.term.refs]))
    }
}

public struct Helper2<A: ModelValue, B: ModelValue, R: ModelValue>:
    HelperHandle
{
    public let name: String
    let helperDecl: FunctionDecl
    let helperRefs: [DeclRef]
    let labels: [String?]

    public func callAsFunction<X: TermConvertible, Y: TermConvertible>(
        _ a: X, _ b: Y
    ) -> Term<R> where X.ModelValueType == A, Y.ModelValueType == B {
        helperCall(
            name: name, labels: labels,
            arguments: [a.term.expr, b.term.expr],
            refs: mergedRefs([helperRefs, a.term.refs, b.term.refs]))
    }
}

public struct Helper3<
    A: ModelValue, B: ModelValue, C: ModelValue, R: ModelValue
>: HelperHandle {
    public let name: String
    let helperDecl: FunctionDecl
    let helperRefs: [DeclRef]
    let labels: [String?]

    public func callAsFunction<
        X: TermConvertible, Y: TermConvertible, Z: TermConvertible
    >(
        _ a: X, _ b: Y, _ c: Z
    ) -> Term<R>
    where X.ModelValueType == A, Y.ModelValueType == B,
        Z.ModelValueType == C
    {
        helperCall(
            name: name, labels: labels,
            arguments: [a.term.expr, b.term.expr, c.term.expr],
            refs: mergedRefs(
                [helperRefs, a.term.refs, b.term.refs, c.term.refs]))
    }
}

public struct Helper4<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue,
    R: ModelValue
>: HelperHandle {
    public let name: String
    let helperDecl: FunctionDecl
    let helperRefs: [DeclRef]
    let labels: [String?]

    public func callAsFunction<
        X: TermConvertible, Y: TermConvertible, Z: TermConvertible,
        W: TermConvertible
    >(
        _ a: X, _ b: Y, _ c: Z, _ d: W
    ) -> Term<R>
    where X.ModelValueType == A, Y.ModelValueType == B,
        Z.ModelValueType == C, W.ModelValueType == D
    {
        helperCall(
            name: name, labels: labels,
            arguments: [a.term.expr, b.term.expr, c.term.expr, d.term.expr],
            refs: mergedRefs(
                [helperRefs, a.term.refs, b.term.refs, c.term.refs,
                 d.term.refs]))
    }
}

private func helperDecl<R: ModelValue>(
    name: String, parameters: [ParameterDecl], body: Term<R>, line: Int
) -> FunctionDecl {
    FunctionDecl(
        name: name, parameters: parameters,
        returnAnnotation: R.modelType.annotation,
        isMutating: false, inStruct: false,
        body: [Stmt(.returnValue(body.expr), line: line)],
        line: line, tags: [])
}

public func Helper<A: ModelValue, R: ModelValue>(
    _ name: String, _ a: Param<A>, line: Int = #line,
    body: (Term<A>) -> Term<R>
) -> Helper1<A, R> {
    let term = body(a.term)
    let decl = helperDecl(
        name: name, parameters: [a.decl], body: term, line: line)
    return Helper1(
        name: name, helperDecl: decl,
        helperRefs: helperComponentRefs(
            decl: decl, bodyRefs: mergedRefs([a.term.refs, term.refs])),
        labels: [a.label])
}

public func Helper<A: ModelValue, B: ModelValue, R: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, line: Int = #line,
    body: (Term<A>, Term<B>) -> Term<R>
) -> Helper2<A, B, R> {
    let term = body(a.term, b.term)
    let decl = helperDecl(
        name: name, parameters: [a.decl, b.decl], body: term, line: line)
    return Helper2(
        name: name, helperDecl: decl,
        helperRefs: helperComponentRefs(
            decl: decl,
            bodyRefs: mergedRefs([a.term.refs, b.term.refs, term.refs])),
        labels: [a.label, b.label])
}

public func Helper<A: ModelValue, B: ModelValue, C: ModelValue, R: ModelValue>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>,
    line: Int = #line,
    body: (Term<A>, Term<B>, Term<C>) -> Term<R>
) -> Helper3<A, B, C, R> {
    let term = body(a.term, b.term, c.term)
    let decl = helperDecl(
        name: name, parameters: [a.decl, b.decl, c.decl],
        body: term, line: line)
    return Helper3(
        name: name, helperDecl: decl,
        helperRefs: helperComponentRefs(
            decl: decl,
            bodyRefs: mergedRefs(
                [a.term.refs, b.term.refs, c.term.refs, term.refs])),
        labels: [a.label, b.label, c.label])
}

public func Helper<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue,
    R: ModelValue
>(
    _ name: String, _ a: Param<A>, _ b: Param<B>, _ c: Param<C>,
    _ d: Param<D>, line: Int = #line,
    body: (Term<A>, Term<B>, Term<C>, Term<D>) -> Term<R>
) -> Helper4<A, B, C, D, R> {
    let term = body(a.term, b.term, c.term, d.term)
    let decl = helperDecl(
        name: name, parameters: [a.decl, b.decl, c.decl, d.decl],
        body: term, line: line)
    return Helper4(
        name: name, helperDecl: decl,
        helperRefs: helperComponentRefs(
            decl: decl,
            bodyRefs: mergedRefs(
                [a.term.refs, b.term.refs, c.term.refs, d.term.refs,
                 term.refs])),
        labels: [a.label, b.label, c.label, d.label])
}

/// One field of a `Refines` mapping: an abstract variable's name
/// and the concrete term it maps from. Fields are heterogeneous,
/// so each erases its term's type.
public struct MappingField: Sendable {
    let name: String
    let expr: Expr
    let refs: [DeclRef]

    public init<A: TermConvertible>(_ name: String, _ value: A) {
        self.name = name
        expr = value.term.expr
        refs = value.term.refs
    }
}

/// A refinement mapping (`@refines`): the concrete model refines
/// the abstract contract in `target` (a `.tla` module, optionally
/// naming its specification operator, or a `.swift` model),
/// through the given fields, one per abstract variable. The
/// contract files are supplied to `check` / `compile` as `files:`.
public func Refines(
    _ name: String, _ target: String, spec: String? = nil,
    fields: [MappingField], line: Int = #line
) -> ModelComponent {
    let literal = Expr(
        .dictionaryLiteral(fields.map {
            DictionaryLiteralEntry(
                key: Expr(.literal(.string($0.name)), line: line),
                value: $0.expr)
        }),
        line: line)
    let argument = spec.map { "\(target) \($0)" } ?? target
    let decl = FunctionDecl(
        name: name, parameters: [],
        returnAnnotation: .dictionary(
            key: .named("String"), value: .named("Any")),
        isMutating: false, inStruct: false,
        body: [Stmt(.returnValue(literal), line: line)],
        line: line,
        tags: [DeclTag(name: "refines", argument: argument, line: line)]
    )
    return ModelComponent(
        kind: .predicate(decl),
        refs: mergedRefs(fields.map(\.refs)))
}

/// Pins a variable's declaration (and its place in declaration
/// order) explicitly, instead of collecting it from first
/// reference. Also how an otherwise unreferenced variable enters
/// the model.
public func Declare<T: ModelValue>(_ variable: Var<T>) -> ModelComponent {
    ModelComponent(kind: .declare, refs: variable.term.refs)
}

public func Declare<T: ModelValue>(_ constant: Constant<T>) -> ModelComponent {
    ModelComponent(kind: .declare, refs: constant.term.refs)
}

public func Declare<T: ModelValue>(_ derived: Derived<T>) -> ModelComponent {
    ModelComponent(kind: .declare, refs: derived.term.refs)
}

public func Declare<A: ModelValue, R: ModelValue>(
    _ helper: Helper1<A, R>
) -> ModelComponent {
    ModelComponent(kind: .declare, refs: helper.helperRefs)
}

public func Declare<A: ModelValue, B: ModelValue, R: ModelValue>(
    _ helper: Helper2<A, B, R>
) -> ModelComponent {
    ModelComponent(kind: .declare, refs: helper.helperRefs)
}

public func Declare<
    A: ModelValue, B: ModelValue, C: ModelValue, R: ModelValue
>(
    _ helper: Helper3<A, B, C, R>
) -> ModelComponent {
    ModelComponent(kind: .declare, refs: helper.helperRefs)
}

public func Declare<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue,
    R: ModelValue
>(
    _ helper: Helper4<A, B, C, D, R>
) -> ModelComponent {
    ModelComponent(kind: .declare, refs: helper.helperRefs)
}

// MARK: - The model value and its entry points

/// A DSL model: a value, built by a result builder, that
/// `compile` and `check` accept wherever the source frontend's
/// source string goes.
public struct TLAModel: Sendable {
    let components: [ModelComponent]

    public init(@ModelBuilder _ build: () -> [ModelComponent]) {
        components = build()
    }

    public init(components: [ModelComponent]) {
        self.components = components
    }

    func analyzed(
        moduleName: String, files: [String: String] = [:],
        checkAbstract: Bool = false, maxStates: Int = 100_000
    ) throws(TLAError) -> AnalyzedModel {
        guard isValidModuleName(moduleName) else {
            throw TLAError.invalidModuleName(moduleName)
        }
        var model = Model()
        for ref in mergedRefs(components.map(\.refs)) {
            switch ref {
            case .variable(let decl): model.variables.append(decl)
            case .constant(let decl): model.constants.append(decl)
            case .enumDecl(let decl): model.enums.append(decl)
            case .computed(let decl): model.computed.append(decl)
            case .function(let decl): model.functions.append(decl)
            }
        }
        var bounds: [(action: String, name: String, domain: [Value])] = []
        for component in components {
            switch component.kind {
            case .action(let decl, let actionBounds):
                model.functions.append(decl)
                bounds += actionBounds.map {
                    (action: decl.name, name: $0.name, domain: $0.domain)
                }
            case .predicate(let decl):
                model.functions.append(decl)
            case .computed(let decl):
                model.computed.append(decl)
            case .declare:
                break
            }
        }
        var analyzed = try analyze(model)
        // Explicit parameter bounds ride on the analysed action,
        // where the checker and the `Next` quantification read
        // them; the type's domain is the default.
        for bound in bounds {
            guard let actionIndex = analyzed.actions.firstIndex(
                where: { $0.name == bound.action }
            ), let parameterIndex = analyzed.actions[actionIndex]
                .parameters.firstIndex(where: { $0.name == bound.name })
            else { continue }
            analyzed.actions[actionIndex].parameters[parameterIndex]
                .domainOverride = bound.domain
        }
        try resolveRefinements(
            in: &analyzed, files: files,
            checkAbstract: checkAbstract, maxStates: maxStates)
        return analyzed
    }
}

/// Transpiles a DSL model to a TLA+ module with the given name:
/// the same output the source frontend produces for the same
/// model.
public func compile(
    _ model: TLAModel, moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> String {
    try runWithLargeStack { () throws(TLAError) -> String in
        generateTLA(
            model: try model.analyzed(moduleName: moduleName, files: files),
            moduleName: moduleName)
    }
}

/// Model checks a DSL model, with the same search, bounds, and
/// result shape as the source frontend's `check`.
public func check(
    _ model: TLAModel,
    moduleName: String,
    maxStates: Int = 10_000,
    checkDeadlock: Bool = false,
    options: CheckOptions = CheckOptions(),
    files: [String: String] = [:]
) throws(TLAError) -> CheckResult {
    guard maxStates > 0 else {
        throw TLAError.invalidBound(maxStates)
    }
    return try runWithLargeStack { () throws(TLAError) -> CheckResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        return try runCheck(
            model: try model.analyzed(
                moduleName: moduleName, files: files,
                checkAbstract: true, maxStates: maxStates),
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options
        )
    }
}

/// Proves a DSL model's invariants by induction, with the
/// same obligations and result shape as the source
/// frontend's `prove`.
public func prove(
    _ model: TLAModel,
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofResult {
    try runWithLargeStack { () throws(TLAError) -> ProofResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        return try proveModel(
            model.analyzed(
                moduleName: moduleName, files: files,
                checkAbstract: false, maxStates: 100_000),
            invariants: invariants, lemmas: lemmas, smt: smt)
    }
}

/// `prove` for a DSL model, plus the strengthening search of
/// `proveWithSuggestions`.
public func proveWithSuggestions(
    _ model: TLAModel,
    moduleName: String,
    invariants: [String]? = nil,
    lemmas: [String] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> ProofAttempt {
    try runWithLargeStack { () throws(TLAError) -> ProofAttempt in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        return try proveModelWithSuggestions(
            model.analyzed(
                moduleName: moduleName, files: files,
                checkAbstract: false, maxStates: 100_000),
            invariants: invariants, lemmas: lemmas, smt: smt)
    }
}

/// Proves a DSL model's temporal properties by WF1/SF1/
/// variant obligations, with the same result shape as the
/// source frontend's `proveTemporal`. A `variant:` term
/// overrides any ranking the components carry, and `via:`
/// terms override their intermediate predicates.
public func proveTemporal(
    _ model: TLAModel,
    moduleName: String,
    properties: [String]? = nil,
    variant: Term<Int>? = nil,
    via: [Term<Bool>] = [],
    files: [String: String] = [:],
    smt: SMTBackendOptions? = nil
) throws(TLAError) -> [TemporalProofResult] {
    try runWithLargeStack {
        () throws(TLAError) -> [TemporalProofResult] in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        let extraRefs = (variant?.refs ?? [])
            + via.flatMap(\.refs)
        let effective = extraRefs.isEmpty ? model
            : TLAModel(components: model.components + [
                ModelComponent(kind: .declare, refs: extraRefs),
            ])
        return try proveTemporalModel(
            effective.analyzed(
                moduleName: moduleName, files: files,
                checkAbstract: false, maxStates: 100_000),
            properties: properties, smt: smt,
            variantOverride: variant.map {
                (name: renderVariantExpression($0.expr),
                 expression: $0.expr)
            },
            viaOverride: via.isEmpty ? nil : via.map {
                ViaPredicate(
                    name: renderVariantExpression($0.expr),
                    expression: $0.expr)
            })
    }
}

/// Statically lints a DSL model, with the same rules and
/// result shape as the source frontend's `lint`.
public func lint(
    _ model: TLAModel,
    moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> [LintDiagnostic] {
    try runWithLargeStack { () throws(TLAError) -> [LintDiagnostic] in
        lintModel(
            try model.analyzed(moduleName: moduleName, files: files),
            frontend: .swift)
    }
}
