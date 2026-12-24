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
        // A raw enum (`enum Priority: Int, ModelEnum`)
        // carries its raw values into the declaration, read
        // back through `RawRepresentable`; implicit values
        // arrive already filled in, as Swift fills them. A
        // raw type other than Int/String is left plain here
        // and diagnosed where `.rawValue` is read, since
        // the declaration itself is still a finite domain.
        let rawValues: [(type: String, value: Value)] =
            allCases.compactMap { enumCase in
                guard let raw = (enumCase as? any RawRepresentable)?
                    .rawValue
                else { return nil }
                switch raw {
                case let value as Int:
                    return ("Int", .int(value))
                case let value as String:
                    return ("String", .string(value))
                default:
                    return nil
                }
            }
        let rawType = rawValues.count == allCases.count
            ? rawValues.first?.type : nil
        return ModelType(
            annotation: .named(String(describing: Self.self)),
            enumDecls: [EnumDecl(
                name: String(describing: Self.self),
                cases: allCases.enumerated().map { index, enumCase in
                    EnumCaseDecl(
                        name: String(describing: enumCase),
                        payloads: [], line: 1,
                        rawValue: rawType == nil
                            ? nil : rawValues[index].value)
                },
                unsupported: nil, rawType: rawType, line: 1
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

/// One payload of a `ModelPayloadEnum` case: its label (nil
/// for an unlabeled payload) and its model type.
public struct Payload: Sendable {
    let label: String?
    let annotation: TypeAnnotation
    let enumDecls: [EnumDecl]

    public init<P: ModelValue>(label: String, type: P.Type) {
        self.label = label
        annotation = P.modelType.annotation
        enumDecls = P.modelType.enumDecls
    }

    public init<P: ModelValue>(type: P.Type) {
        label = nil
        annotation = P.modelType.annotation
        enumDecls = P.modelType.enumDecls
    }
}

/// One case of a `ModelPayloadEnum`: plain, or carrying
/// payloads. The declaration is the domain: a parameter of
/// the enum type ranges over every case/payload combination
/// over the payload types' bounds, as in the source
/// frontend.
public struct PayloadEnumCase: Sendable {
    let name: String
    let payloads: [Payload]

    public static func plain(_ name: String) -> PayloadEnumCase {
        PayloadEnumCase(name: name, payloads: [])
    }

    public static func payload(
        _ name: String, _ payloads: [Payload]
    ) -> PayloadEnumCase {
        PayloadEnumCase(name: name, payloads: payloads)
    }
}

/// A Swift enum with associated values as a finite model
/// domain. `payloadEnumCases` declares the cases and payload
/// types (the `@ModelEnum` macro generates it from the enum
/// declaration); a value's case and payloads are read back
/// with `Mirror`, so `Term(.failed(code: 1))` and a `Var`
/// initial value work as they do for a plain `ModelEnum`.
/// Constructing a case from terms is `Term.case`, reading a
/// payload in a switch is `Case(_:binding:payload:)`, and
/// `allCases` does not exist, as in Swift.
public protocol ModelPayloadEnum: ModelValue, Hashable {
    static var payloadEnumCases: [PayloadEnumCase] { get }
}

extension ModelPayloadEnum {
    public static var modelType: ModelType {
        ModelType(
            annotation: .named(String(describing: Self.self)),
            enumDecls: [EnumDecl(
                name: String(describing: Self.self),
                cases: payloadEnumCases.map { enumCase in
                    EnumCaseDecl(
                        name: enumCase.name,
                        payloads: enumCase.payloads.map {
                            EnumPayloadDecl(
                                label: $0.label,
                                annotation: $0.annotation)
                        },
                        line: 1)
                },
                unsupported: nil, line: 1
            )] + payloadEnumCases.flatMap { enumCase in
                enumCase.payloads.flatMap(\.enumDecls)
            }
        )
    }

    public var modelValue: Value {
        let mirror = Mirror(reflecting: self)
        guard let child = mirror.children.first,
              let caseName = child.label,
              let enumCase = Self.payloadEnumCases.first(
                where: { $0.name == caseName })
        else {
            return .enumeration(
                typeName: String(describing: Self.self),
                caseName: String(describing: self))
        }
        // A single unlabeled payload mirrors as the value
        // itself; anything else mirrors as a tuple.
        let values: [Any]
        if enumCase.payloads.count == 1,
           enumCase.payloads[0].label == nil {
            values = [child.value]
        } else {
            values = Mirror(reflecting: child.value).children.map(\.value)
        }
        return .enumeration(
            typeName: String(describing: Self.self),
            caseName: caseName,
            payloads: zip(enumCase.payloads, values).map { payload, value in
                EnumPayloadValue(
                    label: payload.label,
                    value: (value as? any ModelValue)?.modelValue
                        ?? .string(String(describing: value)))
            })
    }
}

/// One payload argument of `Term.case`: the payload label
/// (nil for an unlabeled payload) and the term carrying it.
public struct EnumPayloadTerm: Sendable {
    let label: String?
    let expr: Expr
    let refs: [DeclRef]

    public init<P: ModelValue>(_ label: String?, _ term: Term<P>) {
        self.label = label
        expr = term.expr
        refs = term.refs
    }
}

extension Term where T: ModelPayloadEnum {
    /// A payload case built from terms:
    /// `Term<Status>.case("failed", payloads: [EnumPayloadTerm("code", code)])`,
    /// as the source frontend's `.failed(code: code)`.
    /// Analysis checks the case name, labels, and payload
    /// types against the declaration.
    public static func `case`(
        _ caseName: String, payloads: [EnumPayloadTerm]
    ) -> Term<T> {
        Term(
            expr: Expr(
                .enumCase(
                    typeName: String(describing: T.self),
                    caseName: caseName,
                    arguments: payloads.map {
                        CallArgument(label: $0.label, value: $0.expr)
                    }),
                line: 1),
            refs: mergedRefs(
                [T.modelType.enumDecls.map(DeclRef.enumDecl)]
                    + payloads.map(\.refs)))
    }

    /// The payload term a switch `Case` binds:
    /// `status.term.payload("code", as: Int.self)` names the
    /// payload by label; when two cases carry the same
    /// label, `payload(case:label:as:)` names the case too.
    /// The term is only meaningful inside that `Case`, where
    /// the subject is known to be the case.
    public func payload<P: ModelValue>(
        _ label: String, as type: P.Type
    ) -> Term<P> {
        for enumCase in T.payloadEnumCases {
            if let index = enumCase.payloads.firstIndex(
                where: { $0.label == label }) {
                return payloadTerm(
                    caseName: enumCase.name, index: index)
            }
        }
        return payloadTerm(caseName: "", index: 0)
    }

    /// The payload term with its type inferred from the
    /// `Case` body that binds it: the spelling the macros
    /// frontend generates, since a macro sees the pattern
    /// but not the payload's type.
    public func payload<P: ModelValue>(_ label: String) -> Term<P> {
        payload(label, as: P.self)
    }

    /// The payload term naming its case too, type inferred
    /// from the binding `Case` body: the macros spelling.
    public func payload<P: ModelValue>(
        case caseName: String, label: String?
    ) -> Term<P> {
        payload(case: caseName, label: label, as: P.self)
    }

    /// An unlabeled payload named by case and position.
    public func payload<P: ModelValue>(
        case caseName: String, index: Int
    ) -> Term<P> {
        payloadTerm(caseName: caseName, index: index)
    }

    public func payload<P: ModelValue>(
        case caseName: String, label: String?, as type: P.Type
    ) -> Term<P> {
        let index = T.payloadEnumCases
            .first { $0.name == caseName }?.payloads
            .firstIndex { $0.label == label } ?? 0
        return payloadTerm(caseName: caseName, index: index)
    }

    private func payloadTerm<P: ModelValue>(
        caseName: String, index: Int
    ) -> Term<P> {
        Term<P>(
            expr: Expr(
                .enumPayload(
                    base: expr, caseName: caseName, index: index),
                line: 1),
            refs: refs)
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

/// A one-element labelled tuple value (`(count: Int)` in
/// the source frontend); see `Tuple2`.
public struct Tuple1<A: ModelValue>: ModelValue {
    public let first: A

    public init(_ first: A) {
        self.first = first
    }

    public static var modelType: ModelType {
        ModelType(
            annotation: .tuple([
                TupleField(
                    label: nil,
                    annotation: A.modelType.annotation, line: 1),
            ]),
            enumDecls: A.modelType.enumDecls)
    }

    public var modelValue: Value {
        .dictionary([
            DictionaryEntry(
                key: .string("arg1"), value: first.modelValue),
        ])
    }
}

extension Tuple1: Hashable where A: Hashable {}
extension Tuple1: Equatable where A: Equatable {}

/// The element type of a one-element tuple wrapper.
public protocol Tuple1Value: ModelValue {
    associatedtype First: ModelValue
}

extension Tuple1: Tuple1Value {
    public typealias First = A
}

extension Term where T: Tuple1Value {
    /// The only element: `single.term.first`.
    public var first: Term<T.First> {
        Term<T.First>(
            expr: Expr(
                .member(base: expr, name: "arg1"), line: 1),
            refs: refs)
    }
}

extension Term {
    /// A one-element tuple from an element term.
    public static func tuple<A: ModelValue>(
        _ first: Term<A>
    ) -> Term<Tuple1<A>> {
        Term<Tuple1<A>>(
            expr: Expr(
                .tupleLiteral([
                    CallArgument(label: nil, value: first.expr),
                ]),
                line: 1),
            refs: first.refs)
    }
}

/// A two-element tuple value: Swift tuples cannot conform
/// to `ModelValue`, so the DSL holds a tuple in a wrapper.
/// `Var<Tuple2<Int, Bool>>("pair", initial: Tuple2(0, false))`
/// is the source frontend's
/// `var pair: (count: Int, ready: Bool) = (0, false)` --
/// labels are access spelling only, so the generated TLA+
/// is the same record of `arg1`, `arg2` fields either way.
/// Elements read as `pair.term.first` / `.second` and
/// assign with `AssignField(pair, "arg1", ...)`.
public struct Tuple2<A: ModelValue, B: ModelValue>: ModelValue {
    public let first: A
    public let second: B

    public init(_ first: A, _ second: B) {
        self.first = first
        self.second = second
    }

    public static var modelType: ModelType {
        ModelType(
            annotation: .tuple([
                TupleField(
                    label: nil,
                    annotation: A.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: B.modelType.annotation, line: 1),
            ]),
            enumDecls: A.modelType.enumDecls
                + B.modelType.enumDecls)
    }

    public var modelValue: Value {
        .dictionary([
            DictionaryEntry(
                key: .string("arg1"), value: first.modelValue),
            DictionaryEntry(
                key: .string("arg2"), value: second.modelValue),
        ])
    }
}

extension Tuple2: Hashable where A: Hashable, B: Hashable {}
extension Tuple2: Equatable where A: Equatable, B: Equatable {}

/// A three-element tuple value; see `Tuple2`.
public struct Tuple3<
    A: ModelValue, B: ModelValue, C: ModelValue
>: ModelValue {
    public let first: A
    public let second: B
    public let third: C

    public init(_ first: A, _ second: B, _ third: C) {
        self.first = first
        self.second = second
        self.third = third
    }

    public static var modelType: ModelType {
        ModelType(
            annotation: .tuple([
                TupleField(
                    label: nil,
                    annotation: A.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: B.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: C.modelType.annotation, line: 1),
            ]),
            enumDecls: A.modelType.enumDecls
                + B.modelType.enumDecls
                + C.modelType.enumDecls)
    }

    public var modelValue: Value {
        .dictionary([
            DictionaryEntry(
                key: .string("arg1"), value: first.modelValue),
            DictionaryEntry(
                key: .string("arg2"), value: second.modelValue),
            DictionaryEntry(
                key: .string("arg3"), value: third.modelValue),
        ])
    }
}

extension Tuple3: Hashable
where A: Hashable, B: Hashable, C: Hashable {}
extension Tuple3: Equatable
where A: Equatable, B: Equatable, C: Equatable {}

/// A four-element tuple value; see `Tuple2`. Wider tuples
/// are source-frontend only for now; the macros frontend
/// diagnoses them by name.
public struct Tuple4<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue
>: ModelValue {
    public let first: A
    public let second: B
    public let third: C
    public let fourth: D

    public init(_ first: A, _ second: B, _ third: C, _ fourth: D) {
        self.first = first
        self.second = second
        self.third = third
        self.fourth = fourth
    }

    public static var modelType: ModelType {
        ModelType(
            annotation: .tuple([
                TupleField(
                    label: nil,
                    annotation: A.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: B.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: C.modelType.annotation, line: 1),
                TupleField(
                    label: nil,
                    annotation: D.modelType.annotation, line: 1),
            ]),
            enumDecls: A.modelType.enumDecls
                + B.modelType.enumDecls
                + C.modelType.enumDecls
                + D.modelType.enumDecls)
    }

    public var modelValue: Value {
        .dictionary([
            DictionaryEntry(
                key: .string("arg1"), value: first.modelValue),
            DictionaryEntry(
                key: .string("arg2"), value: second.modelValue),
            DictionaryEntry(
                key: .string("arg3"), value: third.modelValue),
            DictionaryEntry(
                key: .string("arg4"), value: fourth.modelValue),
        ])
    }
}

extension Tuple4: Hashable
where A: Hashable, B: Hashable, C: Hashable, D: Hashable {}
extension Tuple4: Equatable
where A: Equatable, B: Equatable, C: Equatable, D: Equatable {}

/// The element types of a tuple wrapper, for `Term.first`
/// and kin. `Tuple2`/`Tuple3`/`Tuple4` conform; a wider
/// tuple has no wrapper yet.
public protocol Tuple2Value: ModelValue {
    associatedtype First: ModelValue
    associatedtype Second: ModelValue
}

extension Tuple2: Tuple2Value {
    public typealias First = A
    public typealias Second = B
}

extension Tuple3: Tuple2Value {
    public typealias First = A
    public typealias Second = B
}

extension Tuple4: Tuple2Value {
    public typealias First = A
    public typealias Second = B
}

/// The third element type of a tuple wrapper.
public protocol Tuple3Value: Tuple2Value {
    associatedtype Third: ModelValue
}

extension Tuple3: Tuple3Value {
    public typealias Third = C
}

extension Tuple4: Tuple3Value {
    public typealias Third = C
}

/// The fourth element type of a tuple wrapper.
public protocol Tuple4Value: Tuple3Value {
    associatedtype Fourth: ModelValue
}

extension Tuple4: Tuple4Value {
    public typealias Fourth = D
}

extension Term where T: Tuple2Value {
    /// The first element: `pair.term.first`, the source
    /// frontend's `pair.0` / `pair.count`.
    public var first: Term<T.First> {
        Term<T.First>(
            expr: Expr(
                .member(base: expr, name: "arg1"), line: 1),
            refs: refs)
    }

    /// The second element: `pair.term.second`.
    public var second: Term<T.Second> {
        Term<T.Second>(
            expr: Expr(
                .member(base: expr, name: "arg2"), line: 1),
            refs: refs)
    }
}

extension Term where T: Tuple3Value {
    /// The third element: `triple.term.third`.
    public var third: Term<T.Third> {
        Term<T.Third>(
            expr: Expr(
                .member(base: expr, name: "arg3"), line: 1),
            refs: refs)
    }
}

extension Term where T: Tuple4Value {
    /// The fourth element: `quad.term.fourth`.
    public var fourth: Term<T.Fourth> {
        Term<T.Fourth>(
            expr: Expr(
                .member(base: expr, name: "arg4"), line: 1),
            refs: refs)
    }
}

extension Term {
    /// A tuple built from element terms:
    /// `Term<Tuple2<Int, Bool>>.tuple(count, ready)` (or
    /// the free `TupleTerm(count, ready)`), as the source
    /// frontend's `(count, ready)`.
    public static func tuple<A: ModelValue, B: ModelValue>(
        _ first: Term<A>, _ second: Term<B>
    ) -> Term<Tuple2<A, B>> {
        Term<Tuple2<A, B>>(
            expr: Expr(
                .tupleLiteral([
                    CallArgument(label: nil, value: first.expr),
                    CallArgument(label: nil, value: second.expr),
                ]),
                line: 1),
            refs: mergedRefs([first.refs, second.refs]))
    }

    /// A three-element tuple from element terms.
    public static func tuple<
        A: ModelValue, B: ModelValue, C: ModelValue
    >(
        _ first: Term<A>, _ second: Term<B>, _ third: Term<C>
    ) -> Term<Tuple3<A, B, C>> {
        Term<Tuple3<A, B, C>>(
            expr: Expr(
                .tupleLiteral([
                    CallArgument(label: nil, value: first.expr),
                    CallArgument(label: nil, value: second.expr),
                    CallArgument(label: nil, value: third.expr),
                ]),
                line: 1),
            refs: mergedRefs([first.refs, second.refs, third.refs]))
    }

    /// A four-element tuple from element terms.
    public static func tuple<
        A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue
    >(
        _ first: Term<A>, _ second: Term<B>,
        _ third: Term<C>, _ fourth: Term<D>
    ) -> Term<Tuple4<A, B, C, D>> {
        Term<Tuple4<A, B, C, D>>(
            expr: Expr(
                .tupleLiteral([
                    CallArgument(label: nil, value: first.expr),
                    CallArgument(label: nil, value: second.expr),
                    CallArgument(label: nil, value: third.expr),
                    CallArgument(label: nil, value: fourth.expr),
                ]),
                line: 1),
            refs: mergedRefs([
                first.refs, second.refs, third.refs, fourth.refs,
            ]))
    }
}

/// A tuple built from element terms, with the wrapper
/// type inferred from the elements:
/// `TupleTerm(count, ready)` is `Term<Tuple2<Int, Bool>>`.
/// The macros frontend generates this spelling.
public func TupleTerm<A: ModelValue>(
    _ first: Term<A>
) -> Term<Tuple1<A>> {
    Term<Tuple1<A>>.tuple(first)
}

/// A two-element tuple from element terms; see `TupleTerm`.
public func TupleTerm<A: ModelValue, B: ModelValue>(
    _ first: Term<A>, _ second: Term<B>
) -> Term<Tuple2<A, B>> {
    Term<Tuple2<A, B>>.tuple(first, second)
}

/// A three-element tuple from element terms.
public func TupleTerm<
    A: ModelValue, B: ModelValue, C: ModelValue
>(
    _ first: Term<A>, _ second: Term<B>, _ third: Term<C>
) -> Term<Tuple3<A, B, C>> {
    Term<Tuple3<A, B, C>>.tuple(first, second, third)
}

/// A four-element tuple from element terms.
public func TupleTerm<
    A: ModelValue, B: ModelValue, C: ModelValue, D: ModelValue
>(
    _ first: Term<A>, _ second: Term<B>,
    _ third: Term<C>, _ fourth: Term<D>
) -> Term<Tuple4<A, B, C, D>> {
    Term<Tuple4<A, B, C, D>>.tuple(first, second, third, fourth)
}

/// The resolved value type of a `ModelEnum`, for building
/// the raw-value chains the source frontend desugars to.
private func dslEnumValueType<T: ModelEnum>(
    _ type: T.Type
) -> ValueType? {
    guard let decl = T.modelType.enumDecls.first else { return nil }
    return try? enumValueType(
        decl, enums: [decl.name: decl])
}

extension Term where T: ModelEnum & RawRepresentable,
    T.RawValue == Int {
    /// The raw value: `priority.term.rawValue`, the source
    /// frontend's `priority.rawValue`, desugared to the
    /// same case-comparison chain.
    public var rawValue: Term<Int> {
        guard let type = dslEnumValueType(T.self),
              let chain = try? rawValueExpression(
                  base: expr, type: type, line: 1)
        else {
            return Term<Int>(
                expr: Expr(
                    .member(base: expr, name: "rawValue"), line: 1),
                refs: refs)
        }
        return Term<Int>(expr: chain, refs: refs)
    }

    /// The case with a raw value, or nil:
    /// `Term<Priority>.fromRawValue(raw)`, the source
    /// frontend's `Priority(rawValue: raw)`.
    public static func fromRawValue(
        _ raw: Term<Int>
    ) -> Term<T?> {
        guard let type = dslEnumValueType(T.self),
              let chain = try? rawInitExpression(
                  raw: raw.expr, type: type, line: 1)
        else {
            return Term<T?>(
                expr: Expr(.nilLiteral, line: 1), refs: raw.refs)
        }
        return Term<T?>(
            expr: chain,
            refs: mergedRefs([
                raw.refs,
                T.modelType.enumDecls.map(DeclRef.enumDecl),
            ]))
    }
}

extension Term where T: ModelEnum & RawRepresentable,
    T.RawValue == String {
    /// The raw value of a String-raw enum:
    /// `mode.term.rawValue`.
    public var rawValue: Term<String> {
        guard let type = dslEnumValueType(T.self),
              let chain = try? rawValueExpression(
                  base: expr, type: type, line: 1)
        else {
            return Term<String>(
                expr: Expr(
                    .member(base: expr, name: "rawValue"), line: 1),
                refs: refs)
        }
        return Term<String>(expr: chain, refs: refs)
    }

    /// The case with a raw value, or nil:
    /// `Term<Mode>.fromRawValue(raw)`.
    public static func fromRawValue(
        _ raw: Term<String>
    ) -> Term<T?> {
        guard let type = dslEnumValueType(T.self),
              let chain = try? rawInitExpression(
                  raw: raw.expr, type: type, line: 1)
        else {
            return Term<T?>(
                expr: Expr(.nilLiteral, line: 1), refs: raw.refs)
        }
        return Term<T?>(
            expr: chain,
            refs: mergedRefs([
                raw.refs,
                T.modelType.enumDecls.map(DeclRef.enumDecl),
            ]))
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
    case structDecl(StructDecl)

    var name: String {
        switch self {
        case .variable(let decl): return decl.name
        case .constant(let decl): return decl.name
        case .enumDecl(let decl): return decl.name
        case .computed(let decl): return decl.name
        case .function(let decl): return decl.name
        case .structDecl(let decl): return decl.name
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
    case .enumeration(let typeName, let caseName, let payloads):
        if payloads.isEmpty {
            return Expr(
                .memberAccess(typeName: typeName, caseName: caseName),
                line: 1)
        }
        return Expr(
            .enumCase(
                typeName: typeName, caseName: caseName,
                arguments: payloads.map {
                    CallArgument(
                        label: $0.label, value: literalExpr($0.value))
                }),
            line: 1)
    case .dictionary(let entries):
        // A tuple value is the record of its arg fields;
        // spell it as the tuple literal the source parser
        // would have produced.
        let sorted = entries.sorted {
            setElementSortKey($0.key) < setElementSortKey($1.key)
        }
        if !sorted.isEmpty,
           sorted.enumerated().allSatisfy({ index, entry in
               entry.key == .string("arg\(index + 1)")
           }) {
            return Expr(.tupleLiteral(sorted.map {
                CallArgument(
                    label: nil, value: literalExpr($0.value))
            }), line: 1)
        }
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
    /// A field handle of a `StructVar`: the read expression
    /// and the declarations it carries (the struct type and
    /// the whole property, whose expansion declares the
    /// flat field variable) instead of its own declaration.
    var termExpr: Expr?
    var termRefs: [DeclRef]?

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
        if let termExpr, let termRefs {
            return Term(
                expr: termExpr,
                refs: mergedRefs([
                    termRefs,
                    T.modelType.enumDecls.map(DeclRef.enumDecl),
                ]))
        }
        return Term(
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
    let body: [Stmt]
    let bodyRefs: [DeclRef]
    let isView: Bool
    let line: Int

    public init(
        _ name: String, _ value: Term<T>, view: Bool = false,
        line: Int = #line
    ) {
        self.name = name
        body = [Stmt(.returnValue(value.expr), line: line)]
        bodyRefs = value.refs
        isView = view
        self.line = line
    }

    /// A derived operator whose body is statements, as a
    /// computed property's is in the source frontend:
    /// branches `Return` early, a `Guard` else returns the
    /// failing path's value, and a `ForEach` accumulates
    /// into a `Local`. Analysis desugars the body to the
    /// conditional expression it means.
    public init(
        _ name: String, view: Bool = false, line: Int = #line,
        @ActionBuilder body: () -> [ActionStatement]
    ) {
        let statements = body()
        self.name = name
        self.body = statements.flatMap(\.stmts)
        bodyRefs = mergedRefs(statements.map(\.refs))
        isView = view
        self.line = line
    }

    var decl: ComputedDecl {
        var decl = ComputedDecl(
            name: name, annotation: T.modelType.annotation,
            body: body, line: line
        )
        if isView {
            decl.tags = [DeclTag(name: "view", argument: nil, line: line)]
        }
        return decl
    }

    public var term: Term<T> {
        Term(
            expr: Expr(.identifier(name), line: line),
            refs: mergedRefs([[.computed(decl)], bodyRefs])
        )
    }
}

/// A record view with a handle, so other components can read
/// its fields: `let view = RecordView("view", fields:
/// [MappingField("count", count)])`, then `view.count` (or
/// `view.field("count", as: Int.self)` where the type cannot
/// be inferred). Fields are heterogeneous, so the handle is
/// not a `Term` of one type; each field read is a term of
/// the field's type, as `view.count` is in the source
/// frontend. The declaration travels with the field reads,
/// as a `Derived`'s does; `Declare` pins it (and its place)
/// explicitly, and is how a view nothing reads enters the
/// model. The `View(name, fields:)` component remains for a
/// record view nothing references. An unknown field, or a
/// field read at the wrong type, is a semantic error naming
/// the fields.
@dynamicMemberLookup
public struct RecordView: Sendable {
    public let name: String
    let fields: [MappingField]
    let line: Int

    public init(
        _ name: String, fields: [MappingField], line: Int = #line
    ) {
        self.name = name
        self.fields = fields
        self.line = line
    }

    var decl: ComputedDecl {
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
        return decl
    }

    var refs: [DeclRef] {
        mergedRefs([[.computed(decl)]] + fields.map(\.refs))
    }

    /// One field's value, as a term of the field's type.
    public func field<U: ModelValue>(
        _ field: String, as type: U.Type = U.self
    ) -> Term<U> {
        Term(
            expr: Expr(
                .member(
                    base: Expr(.identifier(name), line: line),
                    name: field),
                line: line),
            refs: refs)
    }

    public subscript<U: ModelValue>(
        dynamicMember member: String
    ) -> Term<U> {
        field(member)
    }
}

/// One field of a `StructVar`: a leaf field with an initial
/// value, or a nested struct value of its own fields, as a
/// nested struct's stored field is in the source frontend.
/// Fields are heterogeneous, so each erases its type; a
/// field read through the `StructVar` handle is a `Var` of
/// the field's type.
public struct StructField: Sendable {
    let name: String
    let annotation: TypeAnnotation?
    let initialExpr: Expr?
    let initialRefs: [DeclRef]
    let nestedFields: [StructField]?
    let line: Int

    public init<T: ModelValue>(
        _ name: String, initial: T, line: Int = #line
    ) {
        self.name = name
        annotation = T.modelType.annotation
        initialExpr = literalExpr(initial.modelValue)
        initialRefs = T.modelType.enumDecls.map(DeclRef.enumDecl)
        nestedFields = nil
        self.line = line
    }

    /// A field whose initial value is a term, as the source
    /// frontend's field default reading a constant.
    public init<T: ModelValue>(
        _ name: String, initialTerm: Term<T>, line: Int = #line
    ) {
        self.name = name
        annotation = T.modelType.annotation
        initialExpr = initialTerm.expr
        initialRefs = initialTerm.refs
        nestedFields = nil
        self.line = line
    }

    /// A field holding a nested struct value of its own.
    public init(
        _ name: String, fields: [StructField], line: Int = #line
    ) {
        self.name = name
        annotation = nil
        initialExpr = nil
        initialRefs = []
        nestedFields = fields
        self.line = line
    }

    /// The leaf fields under this field, by dotted path
    /// from it (`inner.value`), with each leaf's initial
    /// expression.
    var leaves: [(path: String, suffix: String, initial: Expr, refs: [DeclRef])] {
        if let nestedFields {
            return nestedFields.flatMap { field in
                field.leaves.map {
                    (path: "\(name).\($0.path)",
                     suffix: capitalisedFieldName(name) + $0.suffix,
                     initial: $0.initial, refs: $0.refs)
                }
            }
        }
        return [(
            path: name, suffix: capitalisedFieldName(name),
            initial: initialExpr
                ?? Expr(.literal(.int(0)), line: line),
            refs: initialRefs)]
    }

    /// This field as a declaration of the struct type
    /// `parentType`, with a nested field's own type
    /// declared inside it.
    func decl(parentType: String) -> (field: StructFieldDecl, nested: StructDecl?) {
        if let nestedFields {
            let typeName = capitalisedFieldName(name)
            let nested = StructDecl(
                name: typeName,
                fields: nestedFields.map {
                    $0.decl(parentType: typeName).field
                },
                nested: nestedFields.compactMap {
                    $0.decl(parentType: typeName).nested
                },
                line: line, tags: [], parentName: parentType)
            return (
                StructFieldDecl(
                    name: name, annotation: .named(typeName),
                    initial: Expr(
                        .functionCall(name: typeName, arguments: []),
                        line: line),
                    isMutable: true, line: line, tags: []),
                nested)
        }
        return (
            StructFieldDecl(
                name: name, annotation: annotation,
                initial: initialExpr, isMutable: true,
                line: line, tags: []),
            nil)
    }
}

private func capitalisedFieldName(_ name: String) -> String {
    guard let first = name.first else { return name }
    return first.uppercased() + name.dropFirst()
}

/// A nested-struct state property with a handle, as a
/// stored property of a nested struct type is in the source
/// frontend: `let progress = StructVar("progress", fields:
/// [StructField("done", initial: 0), ...])`, then
/// `progress.done` is the field's `Var` (the flat variable
/// `progressDone` in the generated TLA+), `Assign(progress,
/// fields: [...])` assigns the whole value with omitted
/// fields at their initial values, and `Declare(progress)`
/// pins the declaration and its place. The declaration
/// travels with the field handles, as a `Var`'s does. An
/// unknown field, or a field read at the wrong type, is a
/// semantic error naming the fields. DSL fields are all
/// mutable; a `let` field is the source frontend's.
@dynamicMemberLookup
public struct StructVar: Sendable {
    public let name: String
    let fields: [StructField]
    let line: Int
    /// The flat-name prefix field handles read through:
    /// the property name at the top, extended by a nested
    /// field's handle (`wrapperInner`).
    let flatPrefix: String
    /// The dotted path from the property, for diagnosing an
    /// unknown field by the path as written.
    let dottedPrefix: String
    let carriedRefs: [DeclRef]?

    public init(
        _ name: String, fields: [StructField], line: Int = #line
    ) {
        self.name = name
        self.fields = fields
        self.line = line
        flatPrefix = name
        dottedPrefix = name
        carriedRefs = nil
    }

    init(
        name: String, fields: [StructField], line: Int,
        flatPrefix: String, dottedPrefix: String,
        carriedRefs: [DeclRef]
    ) {
        self.name = name
        self.fields = fields
        self.line = line
        self.flatPrefix = flatPrefix
        self.dottedPrefix = dottedPrefix
        self.carriedRefs = carriedRefs
    }

    var typeName: String { capitalisedFieldName(name) }

    var decl: StructDecl {
        StructDecl(
            name: typeName,
            fields: fields.map { $0.decl(parentType: typeName).field },
            nested: fields.compactMap {
                $0.decl(parentType: typeName).nested
            },
            line: line, tags: [], parentName: nil)
    }

    var wholeDecl: VariableDecl {
        VariableDecl(
            name: name, annotation: .named(typeName),
            initial: Expr(
                .functionCall(name: typeName, arguments: []),
                line: line),
            line: line)
    }

    var refs: [DeclRef] {
        if let carriedRefs { return carriedRefs }
        return mergedRefs([
            [.structDecl(decl), .variable(wholeDecl)],
            fields.flatMap(\.leaves).flatMap(\.refs),
        ])
    }

    /// One leaf field's variable handle.
    public func field<U: ModelValue>(
        _ field: String, as type: U.Type = U.self
    ) -> Var<U> {
        if let found = fields.first(where: { $0.name == field }),
           found.nestedFields == nil {
            var handle = Var<U>(
                flatPrefix + capitalisedFieldName(field),
                initialTerm: Term<U>(
                    expr: found.initialExpr
                        ?? Expr(.literal(.int(0)), line: line),
                    refs: found.initialRefs),
                line: line)
            handle.termExpr = Expr(
                .identifier(flatPrefix + capitalisedFieldName(field)),
                line: line)
            handle.termRefs = refs
            return handle
        }
        // An unknown field, or a nested value read whole:
        // the dotted read reaches analysis, which names the
        // fields there are.
        var handle = Var<U>(
            "\(dottedPrefix).\(field)",
            initialTerm: Term<U>(
                expr: Expr(.literal(.int(0)), line: line), refs: []),
            line: line)
        handle.termExpr = Expr(
            .memberAccess(typeName: dottedPrefix, caseName: field),
            line: line)
        handle.termRefs = refs
        return handle
    }

    public subscript<U: ModelValue>(
        dynamicMember member: String
    ) -> Var<U> {
        field(member)
    }

    /// The handle of a nested struct field, whose own
    /// fields read through it: `wrapper.structField("inner").value`.
    public func structField(_ field: String) -> StructVar {
        let nested = fields.first(where: { $0.name == field })?
            .nestedFields ?? []
        return StructVar(
            name: field, fields: nested, line: line,
            flatPrefix: flatPrefix + capitalisedFieldName(field),
            dottedPrefix: "\(dottedPrefix).\(field)",
            carriedRefs: refs)
    }
}

/// Assigning a whole `StructVar` value: one assignment per
/// leaf field in declaration order, a field named in
/// `fields` (by name, or by dotted path for a nested
/// field) at the given term and an omitted field at its
/// initial value, as the source frontend's memberwise
/// assignment does. An unknown field name is a semantic
/// error naming the fields.
public func Assign(
    _ variable: StructVar, fields given: [MappingField],
    line: Int = #line
) -> ActionStatement {
    let leaves = variable.fields.flatMap(\.leaves)
    var statements: [Stmt] = []
    var refs: [DeclRef] = variable.refs
    for leaf in leaves {
        if let field = given.first(where: { $0.name == leaf.path }) {
            statements.append(Stmt(
                .assign(
                    name: variable.flatPrefix + leaf.suffix,
                    value: field.expr),
                line: line))
            refs += field.refs
        } else {
            statements.append(Stmt(
                .assign(
                    name: variable.flatPrefix + leaf.suffix,
                    value: leaf.initial),
                line: line))
            refs += leaf.refs
        }
    }
    for field in given where !leaves.contains(where: {
        $0.path == field.name
    }) {
        statements.append(Stmt(
            .assign(
                name: "\(variable.dottedPrefix).\(field.name)",
                value: field.expr),
            line: line))
        refs += field.refs
    }
    return ActionStatement(stmts: statements, refs: mergedRefs([refs]))
}

/// An action parameter. Its domain is its type's domain (the
/// tla-ts bounds: `Int` is -3...3, an enum is its cases), unless
/// `in:` narrows it to an explicit finite domain -- the source
/// frontend's `@bounded` tag, printed in `Next` as the set it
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

// Concrete `Term` overloads beside the generic ones: same
// lowering, but they keep the type checker from exploring the
// generic operator space for every operator in a wide
// parameter-pack closure (a seven-parameter helper body of
// additions otherwise times out type-checking).
public func + (lhs: Term<Int>, rhs: Term<Int>) -> Term<Int> {
    binary(.add, lhs, rhs)
}
public func - (lhs: Term<Int>, rhs: Term<Int>) -> Term<Int> {
    binary(.subtract, lhs, rhs)
}
public func * (lhs: Term<Int>, rhs: Term<Int>) -> Term<Int> {
    binary(.multiply, lhs, rhs)
}
public func / (lhs: Term<Int>, rhs: Term<Int>) -> Term<Int> {
    binary(.divide, lhs, rhs)
}
public func % (lhs: Term<Int>, rhs: Term<Int>) -> Term<Int> {
    binary(.remainder, lhs, rhs)
}
public func < (lhs: Term<Int>, rhs: Term<Int>) -> Term<Bool> {
    binary(.less, lhs, rhs)
}
public func <= (lhs: Term<Int>, rhs: Term<Int>) -> Term<Bool> {
    binary(.lessOrEqual, lhs, rhs)
}
public func > (lhs: Term<Int>, rhs: Term<Int>) -> Term<Bool> {
    binary(.greater, lhs, rhs)
}
public func >= (lhs: Term<Int>, rhs: Term<Int>) -> Term<Bool> {
    binary(.greaterOrEqual, lhs, rhs)
}
public func && (lhs: Term<Bool>, rhs: Term<Bool>) -> Term<Bool> {
    binary(.and, lhs, rhs)
}
public func || (lhs: Term<Bool>, rhs: Term<Bool>) -> Term<Bool> {
    binary(.or, lhs, rhs)
}
public func + (lhs: Term<String>, rhs: Term<String>) -> Term<String> {
    binary(.add, lhs, rhs)
}
public func == <T: ModelValue>(lhs: Term<T>, rhs: Term<T>) -> Term<Bool> {
    binary(.equal, lhs, rhs)
}
public func != <T: ModelValue>(lhs: Term<T>, rhs: Term<T>) -> Term<Bool> {
    binary(.notEqual, lhs, rhs)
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

extension Term where T == String {
    /// String operations, as in the source frontend: a
    /// string is a sequence of characters, so `count` is
    /// its length, the affix tests and `contains` read
    /// substrings, the slice methods clamp at the ends
    /// (and trap the step on a negative length, as Swift
    /// does), and the case conversions map ASCII letters
    /// only.
    public var count: Term<Int> { map(.member(base: expr, name: "count")) }
    public var isEmpty: Term<Bool> { map(.member(base: expr, name: "isEmpty")) }

    public func hasPrefix(_ prefix: Term<String>) -> Term<Bool> {
        map(
            .call(base: expr, method: "hasPrefix", arguments: [prefix.expr]),
            extraRefs: prefix.refs)
    }

    public func hasSuffix(_ suffix: Term<String>) -> Term<Bool> {
        map(
            .call(base: expr, method: "hasSuffix", arguments: [suffix.expr]),
            extraRefs: suffix.refs)
    }

    public func contains(_ substring: Term<String>) -> Term<Bool> {
        map(
            .call(base: expr, method: "contains", arguments: [substring.expr]),
            extraRefs: substring.refs)
    }

    public func prefix(_ length: Term<Int>) -> Term<String> {
        map(
            .call(base: expr, method: "prefix", arguments: [length.expr]),
            extraRefs: length.refs)
    }

    public func suffix(_ length: Term<Int>) -> Term<String> {
        map(
            .call(base: expr, method: "suffix", arguments: [length.expr]),
            extraRefs: length.refs)
    }

    public func dropFirst(_ length: Term<Int> = Term<Int>(1)) -> Term<String> {
        map(
            .call(base: expr, method: "dropFirst", arguments: [length.expr]),
            extraRefs: length.refs)
    }

    public func dropLast(_ length: Term<Int> = Term<Int>(1)) -> Term<String> {
        map(
            .call(base: expr, method: "dropLast", arguments: [length.expr]),
            extraRefs: length.refs)
    }

    public func uppercased() -> Term<String> {
        map(.call(base: expr, method: "uppercased", arguments: []))
    }

    public func lowercased() -> Term<String> {
        map(.call(base: expr, method: "lowercased", arguments: []))
    }
}

/// Interpolation's conversion as a term: `Stringify(n)`
/// in the DSL is `"\\(n)"` in the source and macro
/// frontends. Int, Bool, String, and plain enum cases
/// convert (Bool with Swift's spelling); analysis refuses
/// the rest.
public func Stringify<T: ModelValue>(_ term: Term<T>) -> Term<String> {
    Term<String>(
        expr: Expr(
            .call(base: term.expr, method: "stringify", arguments: []),
            line: 1),
        refs: term.refs)
}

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

extension Var where T == String {
    public var count: Term<Int> { term.count }
    public var isEmpty: Term<Bool> { term.isEmpty }
    public func hasPrefix(_ prefix: Term<String>) -> Term<Bool> {
        term.hasPrefix(prefix)
    }
    public func hasSuffix(_ suffix: Term<String>) -> Term<Bool> {
        term.hasSuffix(suffix)
    }
    public func contains(_ substring: Term<String>) -> Term<Bool> {
        term.contains(substring)
    }
    public func prefix(_ length: Term<Int>) -> Term<String> {
        term.prefix(length)
    }
    public func suffix(_ length: Term<Int>) -> Term<String> {
        term.suffix(length)
    }
    public func dropFirst(_ length: Term<Int> = Term<Int>(1)) -> Term<String> {
        term.dropFirst(length)
    }
    public func dropLast(_ length: Term<Int> = Term<Int>(1)) -> Term<String> {
        term.dropLast(length)
    }
    public func uppercased() -> Term<String> { term.uppercased() }
    public func lowercased() -> Term<String> { term.lowercased() }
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

/// A guard in a predicate or helper body: where the
/// condition fails, the else statements run and must
/// `Return` the value for that path, as `guard ... else
/// { return false }` does in the source frontend. (In an
/// action, the else-less `Guard` above disables the action
/// instead.)
public func Guard(
    _ condition: Term<Bool>, line: Int = #line,
    @ActionBuilder else elseBody: () -> [ActionStatement]
) -> ActionStatement {
    let elseStatements = elseBody()
    return ActionStatement(
        stmts: [Stmt(
            .guardElse(
                conditions: [condition.expr],
                elseBody: elseStatements.flatMap(\.stmts)
            ),
            line: line
        )],
        refs: mergedRefs(
            [condition.refs] + elseStatements.map(\.refs))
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

/// `pair.arg1 = value`: one tuple element assigned by its
/// canonical field name (`"arg1"`, `"arg2"`, ...), as the
/// source frontend's `pair.count = value` / `pair.0 = value`.
/// An unknown field is a semantic error naming the elements.
public func AssignField<T: ModelValue, V: ModelValue>(
    _ variable: Var<T>, _ field: String, _ value: Term<V>,
    line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .assignIndex(
                name: variable.name,
                key: Expr(.literal(.string(field)), line: line),
                value: value.expr),
            line: line
        )],
        refs: mergedRefs([variable.term.refs, value.refs])
    )
}

/// One element of a `mutable` tuple local assigned by its
/// canonical field name, as `AssignField` for a state
/// variable.
public func AssignFieldLocal<V: ModelValue>(
    _ name: String, _ field: String, _ value: Term<V>,
    line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .assignIndex(
                name: name,
                key: Expr(.literal(.string(field)), line: line),
                value: value.expr),
            line: line
        )],
        refs: value.refs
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

/// `if let name = optional { ... }` with no `else`: a nil
/// value disables the action on this path, as `guard let` does
/// in the source frontend. The overload with an `else` is the
/// conditional form; an explicitly empty `else: { }` there is
/// the source frontend's `if let` without an else, where a nil
/// value does nothing and the action stutters on this path.
public func IfLet<T: ModelValue>(
    _ name: String, _ optional: Term<T?>, line: Int = #line,
    @ActionBuilder then thenBody: (Term<T>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<T>(expr: Expr(.identifier(name), line: line), refs: [])
    let thenStatements = thenBody(bound)
    let stmt = Stmt(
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

/// `if let name = optional { ... } else { ... }`: each branch
/// is a path, as in the source frontend.
public func IfLet<T: ModelValue>(
    _ name: String, _ optional: Term<T?>, line: Int = #line,
    @ActionBuilder then thenBody: (Term<T>) -> [ActionStatement],
    @ActionBuilder else elseBody: () -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<T>(expr: Expr(.identifier(name), line: line), refs: [])
    let thenStatements = thenBody(bound)
    let elseStatements = elseBody()
    let stmt = Stmt(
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

/// `break` / `break label`: exits the innermost enclosing
/// loop or switch, or the one labelled `label`, as in the
/// source frontend. Analysis checks the target exists.
public func Break(
    label: String? = nil, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.breakJump(label: label), line: line)], refs: [])
}

/// `continue` / `continue label`: proceeds to the next
/// iteration of the innermost enclosing loop, or the one
/// labelled `label`, as in the source frontend. Analysis
/// checks the target exists and is a loop.
public func Continue(
    label: String? = nil, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.continueJump(label: label), line: line)], refs: [])
}

/// Returns a value from a predicate or helper body. Every
/// path through the body must return; analysis desugars
/// the branches to the conditional expression they mean.
public func Return<T: ModelValue>(
    _ value: Term<T>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.returnValue(value.expr), line: line)],
        refs: value.refs
    )
}

public func Return<T: ModelValue>(
    _ value: T, line: Int = #line
) -> ActionStatement {
    Return(Term(value), line: line)
}

/// Mutates a `mutable` local collection bound by `Local`,
/// as `seen.append(step)` does in a predicate body in the
/// source frontend.
public func AppendLocal<E: ModelValue>(
    _ name: String, _ element: Term<E>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(name), line: line),
                method: "append", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: element.refs
    )
}

public func RemoveFirstLocal(
    _ name: String, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(name), line: line),
                method: "removeFirst", arguments: []
            ),
            line: line
        )), line: line)],
        refs: []
    )
}

public func InsertLocal<E: ModelValue>(
    _ name: String, _ element: Term<E>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(name), line: line),
                method: "insert", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: element.refs
    )
}

public func RemoveLocal<E: ModelValue>(
    _ name: String, _ element: Term<E>, line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(.expression(Expr(
            .call(
                base: Expr(.identifier(name), line: line),
                method: "remove", arguments: [element.expr]
            ),
            line: line
        )), line: line)],
        refs: element.refs
    )
}

/// `local[key] = value` for a `mutable` local dictionary or
/// array bound by `Local`.
public func AssignLocal<K: ModelValue, V: ModelValue>(
    _ name: String, _ key: Term<K>, _ value: Term<V>,
    line: Int = #line
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .assignIndex(name: name, key: key.expr, value: value.expr),
            line: line
        )],
        refs: mergedRefs([key.refs, value.refs])
    )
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
                name: name, annotation: T.modelType.annotation,
                value: value.expr, isMutable: mutable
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
    let patterns: [SwitchPattern]?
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
        patterns: patterns.map { SwitchPattern(expr: $0.expr) },
        patternRefs: mergedRefs(patterns.map(\.refs)),
        statements: body(), line: line)
}

/// A `case` clause binding one payload, as the source
/// frontend's `case .failed(let code)`: the payload term
/// (`status.term.payload("code", as: Int.self)`) names the
/// payload, and the body receives it as a term.
public func Case<P: ModelValue>(
    _ caseName: String, binding: String, payload: Term<P>,
    line: Int = #line,
    @ActionBuilder body: (Term<P>) -> [ActionStatement]
) -> SwitchCaseClause {
    bindingCaseClause(
        caseName: caseName,
        bindings: [(name: binding, payload: payload)],
        line: line, statements: body(
            Term<P>(
                expr: Expr(.identifier(binding), line: line),
                refs: [])))
}

/// A `case` clause binding two payloads, as
/// `case .pair(let first, let second)`.
public func Case<P: ModelValue, Q: ModelValue>(
    _ caseName: String,
    binding firstName: String, payload first: Term<P>,
    binding secondName: String, payload second: Term<Q>,
    line: Int = #line,
    @ActionBuilder body: (Term<P>, Term<Q>) -> [ActionStatement]
) -> SwitchCaseClause {
    // The two payload terms are heterogeneous; the clause
    // is built from their expressions directly.
    var indices: [(name: String, index: Int)] = []
    var refs: [DeclRef] = []
    for (name, expr, termRefs) in [
        (firstName, first.expr, first.refs),
        (secondName, second.expr, second.refs),
    ] {
        if case .enumPayload(_, _, let index) = expr.kind {
            indices.append((name: name, index: index))
        }
        refs = mergedRefs([refs, termRefs])
    }
    return SwitchCaseClause(
        patterns: [bindingPattern(caseName: caseName, indices: indices)],
        patternRefs: refs,
        statements: body(
            Term<P>(
                expr: Expr(.identifier(firstName), line: line), refs: []),
            Term<Q>(
                expr: Expr(.identifier(secondName), line: line), refs: [])),
        line: line)
}

private func bindingCaseClause<P: ModelValue>(
    caseName: String,
    bindings: [(name: String, payload: Term<P>)],
    line: Int,
    statements: [ActionStatement]
) -> SwitchCaseClause {
    var indices: [(name: String, index: Int)] = []
    var refs: [DeclRef] = []
    for binding in bindings {
        if case .enumPayload(_, _, let index) = binding.payload.expr.kind {
            indices.append((name: binding.name, index: index))
        }
        refs = mergedRefs([refs, binding.payload.refs])
    }
    return SwitchCaseClause(
        patterns: [bindingPattern(caseName: caseName, indices: indices)],
        patternRefs: refs, statements: statements, line: line)
}

/// The pattern expression for a binding case: placeholder
/// arguments up to the last bound payload. Positions the
/// pattern does not mention are wildcards in analysis, so
/// a case with more payloads than bindings still matches
/// the whole case.
private func bindingPattern(
    caseName: String, indices: [(name: String, index: Int)]
) -> SwitchPattern {
    let count = (indices.map(\.index).max() ?? -1) + 1
    return SwitchPattern(
        expr: Expr(
            .enumCase(
                typeName: nil, caseName: caseName,
                arguments: (0..<count).map { _ in
                    CallArgument(
                        label: nil,
                        value: Expr(.literal(.int(0)), line: 1))
                }),
            line: 1),
        bindings: indices.map {
            SwitchBinding(name: $0.name, index: $0.index)
        })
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
    _ subject: Term<T>, label: String? = nil, line: Int = #line,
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
            line: line, label: label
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
    statements: [ActionStatement], label: String?, line: Int
) -> ActionStatement {
    ActionStatement(
        stmts: [Stmt(
            .forIn(
                name: name, iterable: iterable,
                body: statements.flatMap(\.stmts)),
            line: line, label: label
        )],
        refs: mergedRefs([refs] + statements.map(\.refs))
    )
}

/// Bounded iteration in an action body, expanded at analysis
/// time, as `for` in the source frontend: over an enum's
/// `AllCases`, an array or set term, or a range. A dynamic set
/// iterates in every order (one path per ordering); a dynamic
/// array unrolls by index against its entry length, capped
/// like a `while` loop, and a dictionary is a semantic
/// error, as in the source frontend.
public func ForEach<E: ModelValue>(
    _ name: String, in iterable: Term<[E]>, label: String? = nil,
    line: Int = #line,
    @ActionBuilder body: (Term<E>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<E>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name, iterable: .expression(iterable.expr),
        refs: iterable.refs, statements: body(bound), label: label, line: line)
}

public func ForEach<E: ModelValue>(
    _ name: String, in iterable: Term<Set<E>>, label: String? = nil,
    line: Int = #line,
    @ActionBuilder body: (Term<E>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<E>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name, iterable: .expression(iterable.expr),
        refs: iterable.refs, statements: body(bound), label: label, line: line)
}

public func ForEach(
    _ name: String, in range: ClosedRange<Int>, label: String? = nil,
    line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: Term(range.lowerBound).expr,
            upper: Term(range.upperBound).expr, inclusive: true),
        refs: [], statements: body(bound), label: label, line: line)
}

public func ForEach(
    _ name: String, from lower: Term<Int>, through upper: Term<Int>,
    label: String? = nil, line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: lower.expr, upper: upper.expr, inclusive: true),
        refs: mergedRefs([lower.refs, upper.refs]),
        statements: body(bound), label: label, line: line)
}

public func ForEach(
    _ name: String, from lower: Term<Int>, upTo upper: Term<Int>,
    label: String? = nil, line: Int = #line,
    @ActionBuilder body: (Term<Int>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<Int>(expr: Expr(.identifier(name), line: line), refs: [])
    return forEachStatement(
        name: name,
        iterable: .range(
            lower: lower.expr, upper: upper.expr, inclusive: false),
        refs: mergedRefs([lower.refs, upper.refs]),
        statements: body(bound), label: label, line: line)
}

/// A `while` loop in an action or predicate body, unrolled
/// a bounded number of iterations at analysis time, as in
/// the source frontend: each iteration branches on the
/// conditions (applied left to right), and a loop that has
/// not exited at the unroll cap crashes the check instead
/// of silently truncating its transitions.
public func While(
    _ conditions: Term<Bool>..., label: String? = nil,
    line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ActionStatement {
    let statements = body()
    return ActionStatement(
        stmts: [Stmt(
            .whileLoop(
                clauses: conditions.map { .expression($0.expr) },
                body: statements.flatMap(\.stmts),
                repeatFirst: false),
            line: line, label: label
        )],
        refs: mergedRefs(
            conditions.map(\.refs) + statements.map(\.refs))
    )
}

/// `while let name = optional, conditions... { ... }`: the
/// binding is in scope for the extra conditions and the
/// body, re-bound each iteration, as in the source
/// frontend.
public func WhileLet<T: ModelValue>(
    _ name: String, _ optional: Term<T?>,
    conditions: (Term<T>) -> [Term<Bool>] = { _ in [] },
    label: String? = nil, line: Int = #line,
    @ActionBuilder body: (Term<T>) -> [ActionStatement]
) -> ActionStatement {
    let bound = Term<T>(expr: Expr(.identifier(name), line: line), refs: [])
    let extraConditions = conditions(bound)
    let statements = body(bound)
    return ActionStatement(
        stmts: [Stmt(
            .whileLoop(
                clauses: [.binding(name: name, value: optional.expr, line: line)]
                    + extraConditions.map { .expression($0.expr) },
                body: statements.flatMap(\.stmts),
                repeatFirst: false),
            line: line, label: label
        )],
        refs: mergedRefs(
            [optional.refs] + extraConditions.map(\.refs)
                + statements.map(\.refs))
    )
}

/// `repeat { ... } while condition`: the body runs once
/// before the first check, as in the source frontend. The
/// unroll cap counts body executions either way.
public func RepeatWhile(
    _ condition: Term<Bool>, label: String? = nil,
    line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ActionStatement {
    let statements = body()
    return ActionStatement(
        stmts: [Stmt(
            .whileLoop(
                clauses: [.expression(condition.expr)],
                body: statements.flatMap(\.stmts),
                repeatFirst: true),
            line: line, label: label
        )],
        refs: mergedRefs(
            [condition.refs] + statements.map(\.refs))
    )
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

/// An action of any arity: one `Param` per parameter, handed
/// to the body as terms in order. Parameter packs spell every
/// arity in this one declaration, so the DSL has no parameter
/// cap; the analyser's argument-combination limit is the only
/// bound, as in the source frontend.
public func Action<each A: ModelValue>(
    _ name: String, _ params: repeat Param<each A>,
    fairness: ActionFairness? = nil, line: Int = #line,
    @ActionBuilder body: (repeat Term<each A>) -> [ActionStatement]
) -> ModelComponent {
    var parameters: [ParameterDecl] = []
    var bounds: [(String, [Value])] = []
    var parameterRefs: [DeclRef] = []
    for param in repeat each params {
        parameters.append(param.decl)
        if let domain = param.domain {
            bounds.append((param.name, domain))
        }
        parameterRefs = mergedRefs([parameterRefs, param.term.refs])
    }
    return actionComponent(
        name: name, parameters: parameters, bounds: bounds,
        fairness: fairness,
        statements: body(repeat (each params).term),
        parameterRefs: parameterRefs, line: line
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

/// The statement-bodied form: branches `Return` early, a
/// `Guard` else returns the failing path's value, a
/// `ForEach` accumulates into a `Local` -- the source
/// frontend's predicate body, desugared by analysis to
/// the conditional expression it means.
private func predicateComponentStatements(
    name: String, statements: [ActionStatement],
    tags: [DeclTag], line: Int,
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
        body: statements.flatMap(\.stmts),
        line: line, tags: tags
    )
    return ModelComponent(
        kind: .predicate(decl),
        refs: mergedRefs(
            statements.map(\.refs)
                + [variant?.refs ?? []] + via.map(\.refs)))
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

/// Statement-bodied predicates: the same components with
/// a body of statements instead of one term, as the
/// source frontend's predicate bodies are written.
public func Invariant(
    _ name: String, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(), tags: [], line: line)
}

public func Constraint(
    _ name: String, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(name: "constraint", argument: nil, line: line)],
        line: line)
}

public func Eventually(
    _ name: String, variant: Term<Int>? = nil,
    via: [Term<Bool>] = [], line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(name: "eventually", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func AlwaysEventually(
    _ name: String, variant: Term<Int>? = nil,
    via: [Term<Bool>] = [], line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(
            name: "alwaysEventually", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func EventuallyAlways(
    _ name: String, variant: Term<Int>? = nil,
    via: [Term<Bool>] = [], line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(
            name: "eventuallyAlways", argument: nil, line: line)],
        line: line, variant: variant, via: via)
}

public func LeadsTo(
    _ name: String, to target: String,
    variant: Term<Int>? = nil, via: [Term<Bool>] = [],
    line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(name: "leadsTo", argument: target, line: line)],
        line: line, variant: variant, via: via)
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

/// A statement-bodied computed property, as a computed
/// property's body is written in the source frontend.
public func Computed<T: ModelValue>(
    _ name: String, of type: T.Type = T.self, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    let statements = body()
    let decl = ComputedDecl(
        name: name, annotation: T.modelType.annotation,
        body: statements.flatMap(\.stmts), line: line
    )
    return ModelComponent(
        kind: .computed(decl),
        refs: mergedRefs(statements.map(\.refs)))
}

/// A statement-bodied view.
public func View<T: ModelValue>(
    _ name: String, of type: T.Type = T.self, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    let statements = body()
    var decl = ComputedDecl(
        name: name, annotation: T.modelType.annotation,
        body: statements.flatMap(\.stmts), line: line
    )
    decl.tags = [DeclTag(name: "view", argument: nil, line: line)]
    return ModelComponent(
        kind: .computed(decl),
        refs: mergedRefs(statements.map(\.refs)))
}

/// A record view (`@view` returning `[String: Any]` in the
/// source frontend): state identity is the record of the
/// named fields. Fields are heterogeneous, as a `Refines`
/// mapping's are. A `RecordView` handle is the same view
/// with field reads; this component remains for a view
/// nothing references.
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
        cases: E.allCases.map {
            EnumCaseDecl(name: String(describing: $0), payloads: [], line: 1)
        },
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

private func stepComponentStatements(
    name: String, tag: String,
    predicate: (BeforeTerms) -> [ActionStatement], line: Int
) -> ModelComponent {
    let before = BeforeTerms()
    let statements = predicate(before)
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
        body: statements.flatMap(\.stmts),
        line: line,
        tags: [DeclTag(name: tag, argument: nil, line: line)]
    )
    return ModelComponent(
        kind: .predicate(decl),
        refs: mergedRefs(statements.map(\.refs) + [before.box.refs]))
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

/// Statement-bodied step predicates, as `@always` /
/// `@actionConstraint` bodies are written in the source
/// frontend. The `statements:` label tells the builder
/// form from the term form above.
public func Always(
    _ name: String, line: Int = #line,
    @ActionBuilder statements predicate: (BeforeTerms) -> [ActionStatement]
) -> ModelComponent {
    stepComponentStatements(
        name: name, tag: "always", predicate: predicate, line: line)
}

public func ActionConstraint(
    _ name: String, line: Int = #line,
    @ActionBuilder statements predicate: (BeforeTerms) -> [ActionStatement]
) -> ModelComponent {
    stepComponentStatements(
        name: name, tag: "actionConstraint",
        predicate: predicate, line: line)
}

/// A statement-bodied action constraint reading only the
/// after state.
public func ActionConstraint(
    _ name: String, line: Int = #line,
    @ActionBuilder body: () -> [ActionStatement]
) -> ModelComponent {
    predicateComponentStatements(
        name: name, statements: body(),
        tags: [DeclTag(
            name: "actionConstraint", argument: nil, line: line)],
        line: line)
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
            [[.computed(decl)], derived.bodyRefs,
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

public struct Helper<each A: ModelValue, R: ModelValue>: HelperHandle {
    public let name: String
    let helperDecl: FunctionDecl
    let helperRefs: [DeclRef]
    let labels: [String?]

    /// A helper of any arity (at least one parameter; a
    /// parameterless operator is `Derived`). Parameter packs
    /// spell every arity in this one declaration, so the DSL
    /// has no parameter cap, as the source frontend has none.
    public init(
        _ name: String, _ params: repeat Param<each A>,
        line: Int = #line,
        body: (repeat Term<each A>) -> Term<R>
    ) {
        let term = body(repeat (each params).term)
        var parameters: [ParameterDecl] = []
        var labels: [String?] = []
        var refs: [DeclRef] = []
        for param in repeat each params {
            parameters.append(param.decl)
            labels.append(param.label)
            refs = mergedRefs([refs, param.term.refs])
        }
        refs = mergedRefs([refs, term.refs])
        let decl = makeHelperDecl(
            name: name, parameters: parameters, body: term, line: line)
        self.name = name
        helperDecl = decl
        helperRefs = helperComponentRefs(decl: decl, bodyRefs: refs)
        self.labels = labels
    }

    /// A statement-bodied helper, as a helper's body is
    /// written in the source frontend: branches `Return`
    /// early, a `Guard` else returns the failing path's
    /// value, a `ForEach` accumulates into a `Local`.
    public init(
        _ name: String, _ params: repeat Param<each A>,
        line: Int = #line,
        @ActionBuilder body: (repeat Term<each A>) -> [ActionStatement]
    ) {
        let statements = body(repeat (each params).term)
        var parameters: [ParameterDecl] = []
        var labels: [String?] = []
        var refs: [DeclRef] = []
        for param in repeat each params {
            parameters.append(param.decl)
            labels.append(param.label)
            refs = mergedRefs([refs, param.term.refs])
        }
        refs = mergedRefs([refs] + statements.map(\.refs))
        let decl = makeHelperDecl(
            name: name, parameters: parameters,
            statements: statements, returning: R.self, line: line)
        self.name = name
        helperDecl = decl
        helperRefs = helperComponentRefs(decl: decl, bodyRefs: refs)
        self.labels = labels
    }

    public func callAsFunction<each X: TermConvertible>(
        _ args: repeat each X
    ) -> Term<R> where repeat (each X).ModelValueType == each A {
        var arguments: [Expr] = []
        var refs: [DeclRef] = helperRefs
        for arg in repeat each args {
            arguments.append(arg.term.expr)
            refs = mergedRefs([refs, arg.term.refs])
        }
        return helperCall(
            name: name, labels: labels, arguments: arguments,
            refs: refs)
    }
}

private func makeHelperDecl<R: ModelValue>(
    name: String, parameters: [ParameterDecl], body: Term<R>, line: Int
) -> FunctionDecl {
    FunctionDecl(
        name: name, parameters: parameters,
        returnAnnotation: R.modelType.annotation,
        isMutating: false, inStruct: false,
        body: [Stmt(.returnValue(body.expr), line: line)],
        line: line, tags: [])
}

private func makeHelperDecl<R: ModelValue>(
    name: String, parameters: [ParameterDecl],
    statements: [ActionStatement], returning: R.Type, line: Int
) -> FunctionDecl {
    FunctionDecl(
        name: name, parameters: parameters,
        returnAnnotation: R.modelType.annotation,
        isMutating: false, inStruct: false,
        body: statements.flatMap(\.stmts),
        line: line, tags: [])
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

public func Declare<each A: ModelValue, R: ModelValue>(
    _ helper: Helper<repeat each A, R>
) -> ModelComponent {
    ModelComponent(kind: .declare, refs: helper.helperRefs)
}

public func Declare(_ view: RecordView) -> ModelComponent {
    ModelComponent(kind: .declare, refs: view.refs)
}

public func Declare(_ variable: StructVar) -> ModelComponent {
    ModelComponent(kind: .declare, refs: variable.refs)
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
            case .structDecl(let decl): model.structs.append(decl)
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
