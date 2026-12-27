#if canImport(Synchronization) && !os(WASI)
import Synchronization
#endif

/// One field of a record view's type, in declaration order.
struct RecordFieldType: Equatable, Sendable {
    let name: String
    /// Nil when the field expression's type does not infer
    /// (a bare `nil`, an empty collection literal): the field
    /// still projects, and reading it stays untyped rather
    /// than acquiring a guessed type.
    let type: ValueType?
    /// A tuple field's written label (`count` in
    /// `(count: Int, ready: Bool)`), when it has one. The
    /// field itself is held under `name` (`arg1`, `arg2`,
    /// ... for a tuple, the field name for a record view),
    /// so labels are access spelling, not value identity:
    /// a labelled and an unlabelled tuple of the same field
    /// types are the same record value and generate the
    /// same TLA+ in every frontend.
    var label: String? = nil
}

/// One associated value of an enum case, resolved: its label
/// (`nil` for `case failed(Int)`) and its type. The payload
/// ranges over the type's bounds-table domain, so a payload
/// enum is a finite domain like a plain one.
struct EnumPayloadType: Equatable, Sendable {
    let label: String?
    let type: ValueType

    /// The record field the payload prints as in TLA+:
    /// its label, or `arg1`, `arg2`, ... by position.
    func fieldName(index: Int) -> String {
        label ?? "arg\(index + 1)"
    }
}

/// One case of a model enum type, resolved: a plain case
/// has no payloads; a payload case carries its associated
/// values in declaration order.
struct EnumCaseType: Equatable, Sendable {
    let name: String
    var payloads: [EnumPayloadType] = []
    /// The case's raw value (`Int` or `String`) for a raw
    /// enum, implicit values already filled in as Swift
    /// fills them; nil for a plain or payload case.
    var rawValue: Value? = nil
}

indirect enum ValueType: Equatable, Sendable {
    case int
    case bool
    case string
    /// A model `enum` type; the domain is exactly its cases,
    /// a payload case ranging over its payloads' domains.
    /// This is the Swift analogue of a tla-ts literal union,
    /// and how a parameter domain is narrowed in the source
    /// frontend.
    case enumeration(name: String, cases: [EnumCaseType])
    /// A dictionary: a total function over a finite key domain. `keys`
    /// is that domain (an enum's cases, or a String-keyed dictionary's
    /// initial keys), in canonical order.
    case dictionary(key: ValueType, value: ValueType, keys: [Value])
    /// `Int?` and friends: nil plus the wrapped type's values.
    case optional(ValueType)
    /// `[Int]`: a TLA+ sequence. A parameter ranges over every array up
    /// to 3 long, the tla-ts bound for `T[]`.
    case array(element: ValueType)
    /// `Set<Account>`: a TLA+ set. A parameter ranges over every subset
    /// when the element domain is small enough.
    case set(element: ValueType)
    /// A record view's projected state (`@view` returning
    /// `[String: Any]`): named fields, each keeping its own
    /// type, read as `view.count`; and a tuple type
    /// (`(count: Int, ready: Bool)`), whose fields are held
    /// as `arg1`, `arg2`, ... with their labels kept for
    /// access. A tuple is a finite record value, so it can
    /// be state, a local, a parameter, and a result; a view
    /// is only an operator.
    case record(fields: [RecordFieldType])

    var swiftName: String {
        switch self {
        case .int: return "Int"
        case .bool: return "Bool"
        case .string: return "String"
        case .enumeration(let name, _): return name
        case .dictionary(let key, let value, _):
            return "[\(key.swiftName): \(value.swiftName)]"
        case .optional(let wrapped): return "\(wrapped.swiftName)?"
        case .array(let element): return "[\(element.swiftName)]"
        case .set(let element): return "Set<\(element.swiftName)>"
        case .record(let fields):
            if isTuple {
                return "(" + fields.map { field in
                    (field.label.map { "\($0): " } ?? "")
                        + (field.type?.swiftName ?? "Any")
                }.joined(separator: ", ") + ")"
            }
            return "[String: Any]"
        }
    }

    /// Whether this record type is a tuple type: fields
    /// held as `arg1`, `arg2`, ... in order, each typed.
    /// A record view's fields are named by the projection
    /// instead (and may be untyped).
    /// Whether `normalized(_:as:)` returns a
    /// value of this type unchanged (the scalar
    /// types): operator calls skip the
    /// normaliser for such arguments and
    /// results instead of copying the value
    /// through it per call (slices 153/154).
    var isScalar: Bool {
        switch self {
        case .int, .bool, .string, .enumeration:
            return true
        default:
            return false
        }
    }

    var isTuple: Bool {
        guard case .record(let fields) = self, !fields.isEmpty
        else { return false }
        return fields.enumerated().allSatisfy { index, field in
            field.name == "arg\(index + 1)" && field.type != nil
        }
    }

    /// The finite domain a parameter of this type ranges over. These are
    /// the tla-ts bounds: the domain comes from the type, and no CLI flag
    /// changes it (docs/modeling.md).
    var domain: [Value] {
        switch self {
        case .int: return (-3...3).map(Value.int)
        case .bool: return [.bool(true), .bool(false)]
        case .string: return [.string(""), .string("a"), .string("b")]
        case .enumeration(let name, let cases):
            return cases.flatMap { enumCase in
                var combinations: [[Value]] = [[]]
                for payload in enumCase.payloads {
                    combinations = combinations.flatMap { prefix in
                        payload.type.domain.map { prefix + [$0] }
                    }
                }
                return combinations.map { values in
                    Value.enumeration(
                        typeName: name, caseName: enumCase.name,
                        payloads: zip(enumCase.payloads, values).map {
                            EnumPayloadValue(label: $0.label, value: $1)
                        })
                }
            }
        case .dictionary:
            // Dictionary parameters are rejected during analysis; a
            // dictionary domain would be the product of its values.
            return []
        case .record(let fields):
            // A tuple parameter ranges over the product of
            // its fields' domains. A record view is an
            // operator, never a parameter, and its fields
            // may be untyped: no domain.
            guard isTuple else { return [] }
            var combinations: [[Value]] = [[]]
            for field in fields {
                guard let fieldType = field.type else { return [] }
                combinations = combinations.flatMap { prefix in
                    fieldType.domain.map { prefix + [$0] }
                }
            }
            return combinations.map { values in
                .dictionary(zip(fields, values).map { field, value in
                    DictionaryEntry(
                        key: .string(field.name), value: value)
                })
            }
        case .optional(let wrapped):
            // As in tla-ts, a union with null adds null (first).
            return [.optional(nil)] + wrapped.domain.map { .optional($0) }
        case .array(let element):
            // Every array up to 3 long, by length then element order:
            // 15 for [Bool], 400 for [Int], as in tla-ts.
            let values = element.domain
            var arrays: [Value] = [.array([])]
            var lengthOne: [[Value]] = [[]]
            for _ in 1...3 {
                lengthOne = lengthOne.flatMap { prefix in values.map { prefix + [$0] } }
                arrays.append(contentsOf: lengthOne.map(Value.array))
            }
            return arrays
        case .set(let element):
            // Every subset, in element-domain order. Analysis rejects a
            // set parameter whose subsets would explode.
            let values = element.domain
            var subsets: [[Value]] = [[]]
            for value in values {
                subsets += subsets.map { $0 + [value] }
            }
            return subsets.map { .set(canonicalSetElements($0)) }
        }
    }

    /// How many values a parameter of this type ranges over, without
    /// building them. Capped above the argument-combination limit.
    var domainCount: Int {
        switch self {
        case .int: return 7
        case .bool: return 2
        case .string: return 3
        case .enumeration(_, let cases):
            var total = 0
            for enumCase in cases {
                var product = 1
                for payload in enumCase.payloads {
                    let count = payload.type.domainCount
                    if count > 0, product > Int.max / count {
                        product = Int.max
                        break
                    }
                    product *= count
                }
                total = total > Int.max - product ? Int.max : total + product
            }
            return total
        case .dictionary: return 0
        case .record(let fields):
            guard isTuple else { return 0 }
            var product = 1
            for field in fields {
                guard let fieldType = field.type else { return 0 }
                let count = fieldType.domainCount
                if count > 0, product > Int.max / count {
                    return Int.max
                }
                product *= count
            }
            return product
        case .optional(let wrapped): return wrapped.domainCount + 1
        case .array(let element):
            let count = element.domainCount
            return 1 + count + count * count + count * count * count
        case .set(let element):
            let count = element.domainCount
            return count >= 31 ? Int.max : 1 << count
        }
    }

    /// The domain as a TLA+ set, for the `\E` in `Next`. `binder` names
    /// the length variable an array domain needs, uniquified per
    /// parameter as tla-ts uniquifies its frame binders (`length_3`).
    func tlaDomain(binder: String, symmetric: Set<String> = []) -> String {
        switch self {
        case .int: return "-3..3"
        case .bool: return "BOOLEAN"
        case .string: return "{\"\", \"a\", \"b\"}"
        case .enumeration(let name, let cases):
            return Self.enumerationDomain(
                name: name, cases: cases, binder: binder,
                symmetric: symmetric)
        case .dictionary:
            return "{}"
        case .record(let fields):
            // A tuple domain is the record set over the
            // fields' domains: `[arg1: -3..3, arg2: BOOLEAN]`.
            guard isTuple else { return "{}" }
            let parts = fields.map { field in
                "\(field.name): "
                    + (field.type?.tlaDomain(
                        binder: binder, symmetric: symmetric) ?? "{}")
            }
            return "[" + parts.joined(separator: ", ") + "]"
        case .optional(let wrapped):
            switch wrapped {
            case .int: return "{Null} \\cup -3..3"
            case .bool: return "{Null} \\cup BOOLEAN"
            case .string: return "{Null, \"\", \"a\", \"b\"}"
            case .enumeration(let name, let cases):
                return "{Null} \\cup " + Self.enumerationDomain(
                    name: name, cases: cases, binder: binder,
                    symmetric: symmetric)
            case .record:
                return "{Null} \\cup "
                    + wrapped.tlaDomain(
                        binder: binder, symmetric: symmetric)
            case .dictionary, .optional, .array, .set:
                return "{Null}"
            }
        case .array(let element):
            // The tla-ts frame shape for T[].
            return "UNION {[1..length_\(binder) -> (\(element.tlaDomain(binder: binder, symmetric: symmetric)))]"
                + " : length_\(binder) \\in 0..3}"
        case .set(let element):
            let domain = element.tlaDomain(binder: binder, symmetric: symmetric)
            let needsParentheses: Bool
            switch element {
            case .int, .optional:
                needsParentheses = true
            case .bool, .string, .enumeration, .dictionary, .array, .set,
                 .record:
                needsParentheses = false
            }
            return needsParentheses ? "SUBSET (\(domain))" : "SUBSET \(domain)"
        }
    }

    /// An enum domain as a TLA+ set: plain cases as their
    /// strings (model values for a `@symmetric` enum, as
    /// tla-ts prints a literal union), a payload case as the
    /// record set over its tag and payload fields, the parts
    /// unioned in declaration order. An enum with any payload
    /// case prints its plain cases as tag records too, so
    /// every value of the type is a record (TLC errors on
    /// cross-shape membership and equality; slice 106).
    static func enumerationDomain(
        name: String, cases: [EnumCaseType], binder: String,
        symmetric: Set<String>
    ) -> String {
        let plain = cases.filter { $0.payloads.isEmpty }
        let hasPayload = cases.contains { !$0.payloads.isEmpty }
        var parts: [String] = []
        if !plain.isEmpty {
            if symmetric.contains(name) {
                parts.append(
                    "{" + plain.map(\.name).joined(separator: ", ") + "}")
            } else if hasPayload {
                let quoted = plain.map { "\"" + $0.name + "\"" }
                    .joined(separator: ", ")
                parts.append("[tag: {" + quoted + "}]")
            } else {
                let quoted = plain.map { "\"" + $0.name + "\"" }
                    .joined(separator: ", ")
                parts.append("{" + quoted + "}")
            }
        }
        for enumCase in cases where !enumCase.payloads.isEmpty {
            parts.append(enumCase.recordSet(binder: binder, symmetric: symmetric))
        }
        return parts.joined(separator: " \\cup ")
    }

    /// The full TLA+ set of a type's values (`Int`, `BOOLEAN`,
    /// `STRING`, an enum domain, `Seq(...)`, ...), for a
    /// payload case's record-set fields and switch guards,
    /// where a state value may sit outside the parameter
    /// bounds and the bounds-table domain would be too small.
    func tlaSet(binder: String, symmetric: Set<String> = []) -> String {
        switch self {
        case .int: return "Int"
        case .bool: return "BOOLEAN"
        case .string: return "STRING"
        case .enumeration(let name, let cases):
            return Self.enumerationDomain(
                name: name, cases: cases, binder: binder,
                symmetric: symmetric)
        case .optional(let wrapped):
            return "{Null} \\cup ("
                + wrapped.tlaSet(binder: binder, symmetric: symmetric) + ")"
        case .array(let element):
            return "Seq("
                + element.tlaSet(binder: binder, symmetric: symmetric) + ")"
        case .set(let element):
            return "SUBSET ("
                + element.tlaSet(binder: binder, symmetric: symmetric) + ")"
        case .dictionary:
            return "{}"
        case .record(let fields):
            guard isTuple else { return "{}" }
            let parts = fields.map { field in
                "\(field.name): "
                    + (field.type?.tlaSet(
                        binder: binder, symmetric: symmetric) ?? "{}")
            }
            return "[" + parts.joined(separator: ", ") + "]"
        }
    }

    init?(swiftName: String) {
        switch swiftName {
        case "Int": self = .int
        case "Bool": self = .bool
        case "String": self = .string
        default: return nil
        }
    }
}

extension EnumCaseType {
    /// The record set of a payload case over the parameter
    /// bounds: `[tag: {"failed"}, code: -3..3]`. With
    /// `full` the payload fields range over their whole
    /// type sets instead, for a guard over a state value
    /// that may sit outside the bounds.
    func recordSet(
        binder: String, symmetric: Set<String>, full: Bool = false
    ) -> String {
        var fields = ["tag: {\"" + name + "\"}"]
        for (index, payload) in payloads.enumerated() {
            let domain = full
                ? payload.type.tlaSet(binder: binder, symmetric: symmetric)
                : payload.type.tlaDomain(binder: binder, symmetric: symmetric)
            fields.append(
                "\(payload.fieldName(index: index)): \(domain)")
        }
        return "[" + fields.joined(separator: ", ") + "]"
    }
}

enum BinaryOperator: Equatable, Hashable, Sendable {
    case add, subtract, multiply, divide, remainder
    case less, lessOrEqual, greater, greaterOrEqual
    case equal, notEqual
    case and, or
    // TLA+ operators, from the TLA+ frontend. `tlaDivide` /
    // `tlaRemainder` floor, where Swift's `/` and `%` truncate; the
    // generated module's correction formula relies on the flooring
    // reading, so the two must not be conflated.
    case implies, iff
    case membership, notMembership, subsetEq
    case union, intersect, setMinus
    case range, product, concat
    case tlaDivide, tlaRemainder
    /// TLC.tla function operators: `a :> b` is the singleton
    /// function, `f @@ g` is f overriding g.
    case singletonFunction, functionMerge
    /// Exponentiation `a ^ b` (Integers/Naturals) and the Bags
    /// infix operators `(+)`, `(-)`, `\sqsubseteq`.
    case power, bagCup, bagDiff, subBag

    var precedence: Int {
        switch self {
        case .iff: return 0
        case .or, .implies: return 1
        case .and: return 2
        case .equal, .notEqual, .membership, .notMembership, .subsetEq:
            return 3
        case .less, .lessOrEqual, .greater, .greaterOrEqual: return 4
        case .add, .subtract, .union, .intersect, .setMinus, .range,
             .product, .concat:
            return 5
        case .multiply, .divide, .remainder, .tlaDivide, .tlaRemainder:
            return 6
        case .power:
            return 7
        case .bagCup, .bagDiff, .subBag:
            return 5
        case .singletonFunction, .functionMerge:
            return 5
        }
    }

    var tlaSymbol: String {
        switch self {
        case .add: return "+"
        case .subtract: return "-"
        case .multiply: return "*"
        // Printed with a floor correction in Codegen, never bare:
        // Swift truncates toward zero, TLA+ `\div` and `%` floor.
        case .divide: return "\\div"
        case .remainder: return "%"
        case .less: return "<"
        case .lessOrEqual: return "<="
        case .greater: return ">"
        case .greaterOrEqual: return ">="
        case .equal: return "="
        case .notEqual: return "/="
        case .and: return "/\\"
        case .or: return "\\/"
        case .implies: return "=>"
        case .iff: return "<=>"
        case .membership: return "\\in"
        case .notMembership: return "\\notin"
        case .subsetEq: return "\\subseteq"
        case .union: return "\\cup"
        case .intersect: return "\\cap"
        case .setMinus: return "\\"
        case .range: return ".."
        case .product: return "\\X"
        case .concat: return "\\o"
        case .tlaDivide: return "\\div"
        case .tlaRemainder: return "%"
        case .singletonFunction: return ":>"
        case .functionMerge: return "@@"
        case .power: return "^"
        case .bagCup: return "(+)"
        case .bagDiff: return "(-)"
        case .subBag: return "\\sqsubseteq"
        }
    }
}

enum UnaryOperator: Equatable, Hashable, Sendable {
    case not
    case negate
    // TLA+ prefix operators: `DOMAIN f`, `SUBSET S`, `UNION S`.
    case domain
    case subset
    case unionSet
}

struct Expr: Equatable, Hashable, Sendable,
    CustomStringConvertible
{
    enum Kind: Equatable, Hashable, Sendable {
        case literal(Value)
        case identifier(String)
        /// `.alice` (typeName nil) or `Account.alice`. Resolved to an enum
        /// literal during analysis, where the expected type is known.
        case memberAccess(typeName: String?, caseName: String)
        /// `.failed(code: 3)` / `Status.failed(code: 3)`: a
        /// payload case construction. Analysis resolves the
        /// type name (nil until then) and checks the labels
        /// against the case's payloads.
        case enumCase(
            typeName: String?, caseName: String,
            arguments: [CallArgument])
        /// The payload a switch binding reads, built by
        /// analysis from `case .failed(let code)`; not
        /// written in source. Evaluated only under the
        /// case guard, where the value is that case.
        indirect case enumPayload(base: Expr, caseName: String, index: Int)
        /// `subject` is the named payload case, whatever its
        /// payloads: the guard of a binding switch pattern,
        /// built by analysis. Prints as record-set
        /// membership; every case of a payload enum prints
        /// as a record, so a plain case is simply not a
        /// member.
        indirect case enumCaseMatch(
            subject: Expr, typeName: String, caseName: String)
        indirect case unary(UnaryOperator, Expr)
        indirect case binary(BinaryOperator, Expr, Expr)
        case dictionaryLiteral([DictionaryLiteralEntry])
        /// `balances[from]`. The dictionary is total over its key domain,
        /// so this reads the value type, not an Optional (a documented
        /// deviation from Swift).
        indirect case index(base: Expr, key: Expr)
        /// `[balances EXCEPT ![from] = value]`, built by analysis from a
        /// subscript assignment; not written in source.
        indirect case dictionaryUpdate(base: Expr, key: Expr, value: Expr)
        case nilLiteral
        /// `pending ?? 0`.
        indirect case coalesce(Expr, Expr)
        /// The unwrapped value bound by `if let` / `guard let`; built by
        /// analysis, not written in source.
        indirect case unwrap(Expr)
        /// `[1, 2]`; an empty literal's element type comes from context.
        case arrayLiteral([Expr])
        /// `(count: 1, ready: true)` / `(1, true)`: a tuple
        /// value, held as the record `[arg1 |-> 1, arg2 |->
        /// TRUE]`; labels are access spelling (see
        /// `RecordFieldType.label`).
        case tupleLiteral([CallArgument])
        /// `[.a, .b]` where a set is expected; built by analysis from an
        /// array literal, since Swift spells set literals the same way.
        case setLiteral([Expr])
        /// `queue.count`, `queue.isEmpty`, `queue.first`,
        /// `seen.count`, `seen.isEmpty`.
        indirect case member(base: Expr, name: String)
        /// `seen.contains(x)` / `queue.contains(x)` in an expression, and
        /// the mutating `append` / `insert` / `remove` / `removeFirst`
        /// as a statement (lowered by analysis, never evaluated).
        indirect case call(base: Expr, method: String, arguments: [Expr])
        /// `queue.allSatisfy { $0 >= 0 }`: every element of an
        /// integer array or set (or every value of an integer
        /// dictionary, through `.values`) satisfies a linear
        /// comparison bound. The predicate reads the element
        /// as the identifier `$0` (a named closure parameter
        /// is normalised to it by the parser); analysis
        /// restricts the predicate to that bound shape.
        indirect case allSatisfy(base: Expr, predicate: Expr)
        /// `Append(queue, item)`, built by analysis from `append`.
        indirect case append(base: Expr, element: Expr)
        /// `Tail(queue)`, built by analysis from `removeFirst()`.
        indirect case tail(base: Expr)
        /// `[queue EXCEPT ![index + 1] = value]`, built by analysis from
        /// a subscript assignment; not written in source.
        indirect case arrayUpdate(base: Expr, index: Expr, value: Expr)
        /// `seen \cup {x}`, built by analysis from `insert`.
        indirect case setInsert(base: Expr, element: Expr)
        /// `seen \ {x}`, built by analysis from `remove`.
        indirect case setRemove(base: Expr, element: Expr)
        /// `condition ? a : b`, printed as TLA+ `IF ... THEN ... ELSE ...`.
        indirect case conditional(condition: Expr, then: Expr, else: Expr)
        /// A call to a pure helper function, emitted as a TLA+ operator
        /// application `fee(amount)`. Labels are checked during analysis
        /// and do not appear in TLA+.
        case functionCall(name: String, arguments: [CallArgument])
        // TLA+ constructs, from the TLA+ frontend. The Swift frontend
        // never builds these; code generation prints them only if a
        // future frontend asks.
        /// `\E x \in S, y \in T : P` / `\A x \in S : P`.
        indirect case quantified(isUniversal: Bool, binders: [TLABinder], body: Expr)
        /// `{x \in S : P}` (element is the bound identifier) and
        /// `{e : x \in S}` (predicate nil).
        indirect case setBuilder(element: Expr, binders: [TLABinder], predicate: Expr?)
        /// `[x \in S |-> e]`: a function over the binders' domains.
        indirect case functionConstructor(binders: [TLABinder], body: Expr)
        /// `[S -> T]`: the set of functions from S to T.
        indirect case functionSet(domain: Expr, codomain: Expr)
        /// `[a : S, b : T]`: the set of records with those fields.
        case recordSet(fields: [TLARecordField])
        /// `[f EXCEPT ![k] = v, !.a = @ + 1]`; `@` in a value reads
        /// the old value at that path.
        indirect case except(base: Expr, updates: [TLAExceptUpdate])
        /// `f[x]` in TLA+: a function/record lookup by key, or a
        /// sequence index (1-based, unlike the Swift frontend's
        /// 0-based `index`).
        indirect case tlaIndex(base: Expr, key: Expr)
        /// `CHOOSE x \in S : P`.
        indirect case choose(binder: TLABinder, body: Expr)
        /// `LET Op(x) == e  y == e IN body`.
        indirect case letIn(bindings: [TLALetBinding], body: Expr)
        /// `x'`; only meaningful in an action or a step predicate,
        /// where lowering rewrites it.
        indirect case prime(Expr)
        /// `UNCHANGED x` / `UNCHANGED <<x, y>>` / `UNCHANGED vars`.
        indirect case unchanged(Expr)
        /// `[]P` / `<>P` temporal operators.
        indirect case always(Expr)
        indirect case eventually(Expr)
        /// `P ~> Q`.
        indirect case leadsTo(Expr, Expr)
        /// `[A]_vars`, and with `isAlways` the `[][A]_vars` form.
        indirect case actionBox(body: Expr, subscript: Expr, isAlways: Bool)
        /// `<<A>>_vars`.
        indirect case actionDiamond(body: Expr, subscript: Expr)
        /// `WF_vars(A)` / `SF_vars(A)`.
        indirect case fairness(isStrong: Bool, subscript: Expr, action: Expr)
        /// `ENABLED A`: some next state satisfies the action `A`.
        /// The primes inside are bound by the existential, so this
        /// is a state predicate wherever it appears.
        indirect case enabled(Expr)
        /// An evaluation trap with a message: a CASE with no matching
        /// arm, a CHOOSE with no witness.
        case trap(String)
        /// `LAMBDA x, y : body`, passed to an operator parameter
        /// (`Apply(f(_), a) == f(a)`) or a higher-order builtin
        /// (`SelectSeq(s, LAMBDA e : ...)`). It is not a value: it
        /// only appears as an argument, where the callee binds it.
        indirect case lambda(parameters: [String], body: Expr)
        /// `lab:: expr`: a label, transparent to evaluation.
        indirect case label(name: String, body: Expr)
        /// `A!1` / `A!lab`: a subexpression reference into a
        /// definition's body (1-based conjunct/disjunct index, or
        /// a label name).
        indirect case subexpression(base: Expr, selector: String)
        /// `A!(args)`: subexpression instantiation. The base
        /// resolves to a quantified formula (a theorem
        /// statement, a definition body, or a selected
        /// subexpression of one), and the arguments replace
        /// its bound variables: `SafeAtProp!(b, v)`,
        /// `a!2!2!1!(I)`.
        indirect case subexpressionApply(base: Expr, arguments: [Expr])
        /// `A \cdot B`: action composition (TLC's
        /// experimental FiniteMonotonic operator). Some
        /// intermediate state satisfies A from the current
        /// state and B from the intermediate state to the
        /// next state.
        indirect case actionCompose(left: Expr, right: Expr)
    }

    /// The payload, boxed once at construction: copying
    /// an `Expr` used to copy its whole kind payload
    /// (the indirect box, strings, and child arrays),
    /// and the remaining-timeout profiles are dominated
    /// by that retain/release traffic -- every switch
    /// over a kind, assignment tuple, and expression
    /// array paid it per successor (slice 134). The box
    /// is immutable, so a copy is one retain and shares
    /// the tree; identity then decides equality for the
    /// unchanged tree a rebuild walk hands back, where
    /// derived equality walked the whole subtree.
    /// A closed-constant set expression's memoised
    /// value (slice 142): the relevant free names
    /// with the constant value each must read as
    /// (nil for a definition name, which must be
    /// unbound in the environment) and the
    /// definition box each resolved to when the
    /// plan was made, so a later scope resolving a
    /// name differently never reads the value.
    struct ClosedConstantCache {
        let relevant: [(
            id: Int, constant: Value?,
            box: ObjectIdentifier?)]
        let eligible: Bool
        var value: Value?
    }

    /// One LET binding's operator box, kept on the
    /// LET node for reuse across evaluations
    /// (slice 145): every `score(p)` evaluation
    /// built fresh boxes for its LET bindings, so
    /// a parameterless binding's memoised value
    /// died with the scope and GameOfLife's
    /// `points` rebuilt its neighbour set per
    /// cell per state, and every MCCRDT Gossip
    /// attempt rebuilt the LET `Max` box. The box
    /// is reused only when everything it read is
    /// unchanged: the captured environment values
    /// are equal, the captured operator boxes and
    /// the sibling boxes the binding mentions are
    /// the very same boxes, and the value-cache
    /// eligibility agrees. A binding mentioning
    /// itself or a sibling not yet installed is
    /// never reused (the evaluator decides).
    struct LetBoxCacheEntry {
        let bindingIndex: Int
        let capturedEnvironment: [CapturedValue]
        // The boxes themselves, retained: keying
        // on identity alone is an ABA hazard -- a
        // sibling box freed after its scope can be
        // reallocated at the same address for a
        // different capture, and the stale entry
        // then matches (caught by Slice145Tests
        // in the full suite).
        let capturedOperators: [CapturedOperator]
        let siblings: [CapturedOperator]
        let cacheFirstValue: Bool
        let box: OperatorBox
        /// A mix of the key fields, decided when
        /// stored: scanning entries compared the
        /// captured values structurally per entry
        /// (GameOfLife's `points` entries key on
        /// the cell tuple), which cost more than
        /// the box it saved (slice 145).
        var captureHash: UInt64 = 0
    }

    private final class Box: @unchecked Sendable {
        let kind: Kind
        let line: Int
        let column: Int
        let nameID: Int
        let nameBloom: UInt64
        /// The closed-constant cache slot, the
        /// box's only mutable state, guarded by the
        /// shared lock below: a lock object per node
        /// allocated on every expression construction
        /// and regressed MCCRDT (slice 142).
        var closedCache: ClosedConstantCache?
        /// Lock-free hints for the closed-constant
        /// slot (slice 148): candidate evaluations
        /// took the shared lock per cell per state
        /// (GameOfLife's `points` set builder is
        /// ineligible, its `{2, 3}` and neighbour
        /// product are closed with no relevant
        /// names). `closedIneligible` mirrors a
        /// stored ineligible plan, which never
        /// changes; `closedReady` is stored
        /// (releasing) only after
        /// `closedReadyValue` holds the value of
        /// an eligible plan with no relevant
        /// names, whose plan and cleanliness
        /// checks are trivially true and whose
        /// value never changes once stored, so an
        /// acquiring reader may take it without
        /// the lock. A stale false takes the
        /// locked path, as before. WASI has one
        /// thread, so there they are plain Bools.
        #if canImport(Synchronization) && !os(WASI)
        let closedIneligible = Atomic<Bool>(false)
        let closedReady = Atomic<Bool>(false)
        #else
        var closedIneligible = false
        var closedReady = false
        #endif
        var closedReadyValue: Value?
        /// Reusable LET binding boxes (slice 145),
        /// guarded by the same shared lock. Only
        /// LET nodes ever fill it, and the
        /// evaluator caps it, clearing whole.
        var letBoxCache: [LetBoxCacheEntry] = []
        /// The call/identifier name ids this
        /// subtree mentions, for capture
        /// collection (slice 146): syntactic, so
        /// context-free, and read at every LET /
        /// lazy-constructor capture per successor.
        /// It lived in a locked dictionary keyed
        /// by node identity, hashing the identity
        /// per capture; the slot keeps the shared
        /// lock but drops the hash and the entry
        /// retain. Guarded by the same lock.
        var collectedNames:
            (calls: [Int], identifiers: [Int])?
        /// Whether this node is a set construction
        /// worth memoising when closed-constant,
        /// decided at construction: asking the kind
        /// at every evaluation copied its payload
        /// (child expressions retained) per node and
        /// regressed MCCRDT (slice 142).
        let isClosedConstantCandidate: Bool
        /// A LET node's binding ids, decided at
        /// construction: LET evaluation rebuilt
        /// the array per evaluation
        /// (GameOfLife's `score` LET per cell
        /// per state; slice 153). Empty for
        /// every other node. The boolean-chain
        /// spine length rides in the bloom's
        /// free top bits instead of a field:
        /// growing the box regressed MCCRDT,
        /// whose solver rebuilds expression
        /// trees per successor (slice 153).
        let letBindingIDs: [Int]

        init(
            kind: Kind, line: Int, column: Int,
            nameID: Int, nameBloom: UInt64
        ) {
            self.kind = kind
            self.line = line
            self.column = column
            self.nameID = nameID
            switch kind {
            case .setLiteral, .setBuilder, .functionSet,
                 .recordSet:
                isClosedConstantCandidate = true
            case .binary(let binaryOperator, _, _):
                switch binaryOperator {
                case .product, .range, .union, .intersect,
                     .setMinus:
                    isClosedConstantCandidate = true
                default:
                    isClosedConstantCandidate = false
                }
            case .unary(let unaryOperator, _):
                switch unaryOperator {
                case .domain, .subset, .unionSet:
                    isClosedConstantCandidate = true
                default:
                    isClosedConstantCandidate = false
                }
            default:
                isClosedConstantCandidate = false
            }
            // The left spine length of one
            // boolean operator, capped at 31,
            // in the bloom's free top bits
            // (59...63; names use 0...55 and
            // the flags 56...58): chain
            // evaluation re-walked the spine
            // copying every node before
            // evaluating any operand, per
            // successor (slice 153). The
            // `nameBloom` accessor masks the
            // bits back out, so summaries and
            // equality are unaffected.
            var spineLength = 0
            if case .binary(let binaryOperator, let left, _)
                = kind,
               binaryOperator == .and
                || binaryOperator == .or {
                spineLength = 1
                if case .binary(let leftOperator, _, _)
                    = left.kind,
                   leftOperator == binaryOperator {
                    spineLength = min(
                        Int(left.box.nameBloom >> 59) + 1,
                        31)
                }
            }
            self.nameBloom = nameBloom
                | (UInt64(spineLength) << 59)
            if case .letIn(let bindings, _) = kind {
                letBindingIDs = bindings.map(\.nameID)
            } else {
                letBindingIDs = []
            }
        }
    }

    private let box: Box

    /// Borrowed read (slice 138): a plain computed
    /// property copied the kind payload -- child
    /// expressions, strings, and arrays, retaining
    /// each -- at every one of the evaluator's
    /// switches over a node, and retain/release is
    /// the remaining-timeout profiles' largest cost.
    /// Yielding the box's stored kind lets a switch
    /// match in place; code that stores the kind
    /// still copies it, as before.
    var kind: Kind {
        _read { yield box.kind }
    }
    var line: Int { box.line }
    /// 1-based source column, 0 when the frontend does
    /// know one (DSL-built expressions, desugared forms).
    /// Diagnostics only, as `line` is.
    var column: Int { box.column }
    /// The interned id of the name this expression reads, for
    /// `.identifier` and `.functionCall`; -1 otherwise.
    /// Computed once at construction so evaluation looks the
    /// name up by integer id and never hashes the string
    /// (see Interning.swift). Derived from the name alone, so
    /// equality is unaffected: equal names intern to equal ids.
    var nameID: Int { box.nameID }
    /// A bloom summary of the names this subtree reads as
    /// an identifier, an operator call, or a member-access
    /// base: the three places substitution can replace or
    /// rename a name, in the low 56 bits. The top bits
    /// flag whether the subtree contains a prime, a
    /// binder (the shapes substitution's capture check
    /// recognises), or an ENABLED. Derived from the kind
    /// alone, so equality is unaffected. Substitution
    /// and target rewriting prune a subtree whose summary
    /// proves nothing below can change instead of
    /// rebuilding it per successor (slice 122); a bloom
    /// false positive only costs the rebuild, never a
    /// missed replacement.
    var nameBloom: UInt64 {
        box.nameBloom & ((1 << 59) - 1)
    }
    /// The capped boolean-chain spine length
    /// in the bloom's top bits (see `Box`):
    /// 31 means 31 or more.
    var booleanSpineLength: Int {
        Int(box.nameBloom >> 59)
    }
    /// See `Box.letBindingIDs`.
    var letBindingIDs: [Int] { box.letBindingIDs }

    /// Whether two expressions are the very same node,
    /// not merely equal trees: a rebuild walk that
    /// changes nothing hands back the node it was
    /// given, and its parent can then keep itself
    /// instead of allocating a fresh node per successor.
    func isIdentical(to other: Expr) -> Bool {
        box === other.box
    }

    /// This node's identity as a cache key (slice 135).
    var identityToken: ObjectIdentifier {
        ObjectIdentifier(box)
    }

    var isClosedConstantCandidate: Bool {
        box.isClosedConstantCandidate
    }

    /// Guards every node's closed-constant cache
    /// slot: parallel workers share expression
    /// trees, and candidate evaluations are the
    /// only contended path.
    private static let closedCacheLock = CoreLock()

    func closedConstantCache() -> ClosedConstantCache? {
        Expr.closedCacheLock.lock()
        defer { Expr.closedCacheLock.unlock() }
        return box.closedCache
    }

    /// Whether a stored plan already decided
    /// this candidate ineligible (slice 148).
    var isClosedIneligible: Bool {
        #if canImport(Synchronization) && !os(WASI)
        box.closedIneligible.load(ordering: .relaxed)
        #else
        box.closedIneligible
        #endif
    }

    /// The stored value of an eligible plan
    /// with no relevant names, read without
    /// the lock once the ready hint is set
    /// (slice 148); nil before that.
    func closedReadyValueIfReady() -> Value? {
        #if canImport(Synchronization) && !os(WASI)
        guard box.closedReady.load(
            ordering: .acquiring)
        else { return nil }
        #else
        guard box.closedReady else { return nil }
        #endif
        return box.closedReadyValue
    }

    func storeClosedConstantCache(
        _ cache: ClosedConstantCache
    ) {
        Expr.closedCacheLock.lock()
        box.closedCache = cache
        if !cache.eligible {
            #if canImport(Synchronization) && !os(WASI)
            box.closedIneligible.store(
                true, ordering: .relaxed)
            #else
            box.closedIneligible = true
            #endif
        } else if cache.relevant.isEmpty,
                  let value = cache.value,
                  box.closedReadyValue == nil {
            // First ready value wins: lock-free
            // readers may already hold it, and a
            // closed value with no relevant names
            // is the same on every evaluation.
            box.closedReadyValue = value
            #if canImport(Synchronization) && !os(WASI)
            box.closedReady.store(
                true, ordering: .releasing)
            #else
            box.closedReady = true
            #endif
        }
        Expr.closedCacheLock.unlock()
    }

    /// The collected call/identifier name ids
    /// cached on this node (slice 146), or nil
    /// before the first capture collection.
    func cachedCollectedNames()
        -> (calls: [Int], identifiers: [Int])?
    {
        Expr.closedCacheLock.lock()
        defer { Expr.closedCacheLock.unlock() }
        return box.collectedNames
    }

    func storeCollectedNames(
        calls: [Int], identifiers: [Int]
    ) {
        Expr.closedCacheLock.lock()
        defer { Expr.closedCacheLock.unlock() }
        box.collectedNames = (calls, identifiers)
    }

    /// The reusable LET box for one binding whose
    /// captures match exactly (slice 145), or nil.
    private static func letBoxHash(
        bindingIndex: Int,
        capturedEnvironment: [CapturedValue],
        capturedOperators: [CapturedOperator],
        siblings: [CapturedOperator],
        cacheFirstValue: Bool
    ) -> UInt64 {
        var hash: UInt64 = 0xcbf2_9ce4_8422_2325
        func mix(_ word: UInt64) {
            hash ^= word &+ 0x9e37_79b9_7f4a_7c15
            hash &*= 0x0000_0100_0000_01b3
            hash ^= hash >> 29
        }
        mix(UInt64(bitPattern: Int64(bindingIndex)))
        mix(cacheFirstValue ? 1 : 0)
        for captured in capturedEnvironment {
            mix(UInt64(bitPattern: Int64(captured.id)))
            mix(fastValueHash(captured.value))
        }
        for captured in capturedOperators {
            mix(UInt64(bitPattern: Int64(captured.id)))
            mix(boxAddressWord(captured.box))
        }
        for sibling in siblings {
            mix(UInt64(bitPattern: Int64(sibling.id)))
            mix(boxAddressWord(sibling.box))
        }
        return hash
    }

    func letBox(
        bindingIndex: Int,
        capturedEnvironment: [CapturedValue],
        capturedOperators: [CapturedOperator],
        siblings: [CapturedOperator],
        cacheFirstValue: Bool
    ) -> OperatorBox? {
        let hash = Expr.letBoxHash(
            bindingIndex: bindingIndex,
            capturedEnvironment: capturedEnvironment,
            capturedOperators: capturedOperators,
            siblings: siblings,
            cacheFirstValue: cacheFirstValue)
        Expr.closedCacheLock.lock()
        defer { Expr.closedCacheLock.unlock() }
        for entry in box.letBoxCache
        where entry.captureHash == hash
            && entry.bindingIndex == bindingIndex
            && entry.cacheFirstValue == cacheFirstValue
            && entry.capturedOperators.count
                == capturedOperators.count
            && entry.siblings.count == siblings.count
            && entry.capturedEnvironment
                == capturedEnvironment
            && zip(entry.capturedOperators, capturedOperators)
                .allSatisfy({
                    $0.id == $1.id && $0.box === $1.box
                })
            && zip(entry.siblings, siblings).allSatisfy({
                $0.id == $1.id && $0.box === $1.box
            })
        {
            return entry.box
        }
        return nil
    }

    func storeLetBox(_ entry: LetBoxCacheEntry) {
        var entry = entry
        entry.captureHash = Expr.letBoxHash(
            bindingIndex: entry.bindingIndex,
            capturedEnvironment: entry.capturedEnvironment,
            capturedOperators: entry.capturedOperators,
            siblings: entry.siblings,
            cacheFirstValue: entry.cacheFirstValue)
        Expr.closedCacheLock.lock()
        defer { Expr.closedCacheLock.unlock() }
        if box.letBoxCache.count >= 64 {
            box.letBoxCache.removeAll(keepingCapacity: true)
        }
        box.letBoxCache.append(entry)
    }

    /// The structural description the stored-property
    /// form synthesized. It must keep distinguishing
    /// trees: the prover keys fresh abstract variables
    /// by the interpolated kind, whose description
    /// embeds child expressions, and the boxed form's
    /// synthesized description (`Expr(box: ...)`)
    /// collapsed every child to the same text, merging
    /// distinct conditional terms into one proof
    /// variable and proving a drain theorem no variant
    /// discharges (caught by
    /// `theoremWithoutVariantStaysUnproven`).
    var description: String {
        "Expr(kind: \(kind), line: \(line), "
            + "column: \(column), nameID: \(nameID), "
            + "nameBloom: \(nameBloom))"
    }

    static func == (left: Expr, right: Expr) -> Bool {
        if left.box === right.box { return true }
        return left.line == right.line
            && left.column == right.column
            && left.nameID == right.nameID
            && left.nameBloom == right.nameBloom
            && left.kind == right.kind
    }

    func hash(into hasher: inout Hasher) {
        hasher.combine(kind)
        hasher.combine(line)
        hasher.combine(column)
        hasher.combine(nameID)
        hasher.combine(nameBloom)
    }

    static let primeFlag: UInt64 = 1 << 56
    static let binderFlag: UInt64 = 1 << 57
    static let enabledFlag: UInt64 = 1 << 58

    var containsPrime: Bool { nameBloom & Expr.primeFlag != 0 }
    var containsBinder: Bool { nameBloom & Expr.binderFlag != 0 }
    var containsEnabled: Bool { nameBloom & Expr.enabledFlag != 0 }

    /// The bloom bit for one name, derived from its
    /// interned id: construction already interns an
    /// identifier/call name, and hashing the string again
    /// for the summary showed in the remaining-timeout
    /// profiles (slice 123). The splitmix finaliser
    /// spreads the small sequential ids over the 56 bits.
    static func nameBloomBit(for name: String) -> UInt64 {
        nameBloomBit(forID: NameInterner.id(for: name))
    }

    static func nameBloomBit(forID id: Int) -> UInt64 {
        var hash = UInt64(bitPattern: Int64(id))
            &+ 0x9e37_79b9_7f4a_7c15
        hash = (hash ^ (hash >> 30)) &* 0xbf58_476d_1ce4_e5b9
        hash = (hash ^ (hash >> 27)) &* 0x94d0_49bb_1331_11eb
        hash ^= hash >> 31
        return 1 << (hash % 56)
    }

    init(_ kind: Kind, line: Int, column: Int = 0) {
        let nameID: Int
        switch kind {
        case .identifier(let name), .functionCall(let name, _):
            nameID = NameInterner.id(for: name)
        default:
            nameID = -1
        }
        box = Box(
            kind: kind, line: line, column: column,
            nameID: nameID,
            nameBloom: Expr.nameBloom(of: kind, nameID: nameID))
    }

    /// Rebuilding an identifier/call expression whose name is
    /// unchanged (substitution rebuilds whole trees per
    /// successor): reuse the interned id instead of hashing
    /// the name through the interner lock again. The caller
    /// must pass the id of the kind's name, or -1 for other
    /// kinds, exactly as the designated init derives it.
    init(_ kind: Kind, line: Int, column: Int, nameID: Int) {
        box = Box(
            kind: kind, line: line, column: column,
            nameID: nameID,
            nameBloom: Expr.nameBloom(of: kind, nameID: nameID))
    }

    /// The bloom summary of a kind: its own read name, if
    /// any, OR-ed with every child expression's summary.
    /// The switch is exhaustive so a new kind cannot
    /// silently drop its children's names.
    private static func nameBloom(of kind: Kind, nameID: Int) -> UInt64 {
        switch kind {
        case .identifier, .functionCall:
            var bloom = nameBloomBit(forID: nameID)
            if case .functionCall(_, let arguments) = kind {
                for argument in arguments {
                    bloom |= argument.value.nameBloom
                }
            }
            return bloom
        case .memberAccess(let typeName, _):
            return typeName.map { nameBloomBit(for: $0) } ?? 0
        case .literal, .nilLiteral, .trap:
            return 0
        case .prime(let inner):
            return inner.nameBloom | primeFlag
        case .enabled(let inner):
            return inner.nameBloom | enabledFlag
        case .lambda(_, let inner):
            return inner.nameBloom | binderFlag
        case .unary(_, let inner), .unwrap(let inner),
             .tail(let inner),
             .unchanged(let inner), .always(let inner),
             .eventually(let inner),
             .label(_, let inner),
             .subexpression(let inner, _),
             .member(let inner, _),
             .enumPayload(let inner, _, _),
             .enumCaseMatch(let inner, _, _):
            return inner.nameBloom
        case .binary(_, let left, let right),
             .coalesce(let left, let right),
             .leadsTo(let left, let right),
             .index(let left, let right),
             .tlaIndex(let left, let right),
             .append(let left, let right),
             .setInsert(let left, let right),
             .setRemove(let left, let right),
             .allSatisfy(let left, let right),
             .functionSet(let left, let right),
             .actionBox(let left, let right, _),
             .actionDiamond(let left, let right),
             .fairness(_, let left, let right),
             .actionCompose(let left, let right):
            return left.nameBloom | right.nameBloom
        case .conditional(let condition, let then, let otherwise),
             .dictionaryUpdate(let condition, let then, let otherwise),
             .arrayUpdate(let condition, let then, let otherwise):
            return condition.nameBloom | then.nameBloom
                | otherwise.nameBloom
        case .dictionaryLiteral(let entries):
            return entries.reduce(into: UInt64(0)) {
                $0 |= $1.key.nameBloom | $1.value.nameBloom
            }
        case .arrayLiteral(let elements), .setLiteral(let elements):
            return elements.reduce(into: UInt64(0)) {
                $0 |= $1.nameBloom
            }
        case .tupleLiteral(let elements),
             .enumCase(_, _, let elements):
            return elements.reduce(into: UInt64(0)) {
                $0 |= $1.value.nameBloom
            }
        case .call(let base, _, let arguments),
             .subexpressionApply(let base, let arguments):
            return arguments.reduce(into: base.nameBloom) {
                $0 |= $1.nameBloom
            }
        case .quantified(_, let binders, let body),
             .functionConstructor(let binders, let body):
            return binders.reduce(
                into: body.nameBloom | binderFlag
            ) {
                $0 |= $1.domain.nameBloom
            }
        case .setBuilder(let element, let binders, let predicate):
            var bloom = element.nameBloom | binderFlag
                | (predicate?.nameBloom ?? 0)
            for binder in binders {
                bloom |= binder.domain.nameBloom
            }
            return bloom
        case .recordSet(let fields):
            return fields.reduce(into: UInt64(0)) {
                $0 |= $1.domain.nameBloom
            }
        case .except(let base, let updates):
            var bloom = base.nameBloom
            for update in updates {
                bloom |= update.value.nameBloom
                for component in update.path {
                    if case .key(let key) = component {
                        bloom |= key.nameBloom
                    }
                }
            }
            return bloom
        case .choose(let binder, let body):
            return binder.domain.nameBloom | body.nameBloom
                | binderFlag
        case .letIn(let bindings, let body):
            return bindings.reduce(
                into: body.nameBloom | binderFlag
            ) {
                $0 |= $1.value.nameBloom
            }
        }
    }
}

struct CallArgument: Equatable, Hashable, Sendable {
    let label: String?
    let value: Expr
}

/// One `x \in S` binder in a TLA+ quantifier, set builder, or
/// function constructor.
struct TLABinder: Equatable, Hashable, Sendable {
    let name: String
    /// The interned id of `name`, for environment writes
    /// without hashing (see Interning.swift).
    let nameID: Int
    let domain: Expr
    /// `<<a, b>> \in S`: the component names, when the binder
    /// destructures a tuple. `name` is then a display spelling.
    /// The component ids are interned once, when the names
    /// are set: reading them per binder evaluation (a lock
    /// plus a string hash per component) showed in the
    /// remaining-timeout profiles (slice 128).
    private var storedTupleNames: [String]?
    private var storedTupleNameIDs: [Int]?

    var tupleNames: [String]? {
        get { storedTupleNames }
        set {
            storedTupleNames = newValue
            storedTupleNameIDs = newValue?.map {
                NameInterner.id(for: $0)
            }
        }
    }

    init(name: String, domain: Expr, tupleNames: [String]? = nil) {
        self.name = name
        nameID = NameInterner.id(for: name)
        self.domain = domain
        storedTupleNames = tupleNames
        storedTupleNameIDs = tupleNames?.map {
            NameInterner.id(for: $0)
        }
    }

    private init(
        name: String, nameID: Int, domain: Expr,
        tupleNames: [String]?, tupleNameIDs: [Int]?
    ) {
        self.name = name
        self.nameID = nameID
        self.domain = domain
        storedTupleNames = tupleNames
        storedTupleNameIDs = tupleNameIDs
    }

    /// This binder over a rewritten domain, keeping the
    /// interned id: substitution and target rewriting
    /// rebuild binder nodes per successor, and
    /// re-interning the name (a lock plus a string hash)
    /// per rebuild showed in the remaining-timeout
    /// profiles (slice 126).
    func withDomain(_ domain: Expr) -> TLABinder {
        TLABinder(
            name: name, nameID: nameID, domain: domain,
            tupleNames: tupleNames,
            tupleNameIDs: storedTupleNameIDs)
    }

    var boundNames: [String] { tupleNames ?? [name] }

    /// The interned ids of `boundNames`, in the same order.
    var boundNameIDs: [Int] {
        storedTupleNameIDs ?? [nameID]
    }

    /// The first two bound ids without building
    /// the id array: a plain binder's
    /// `boundNameIDs` allocated `[nameID]` per
    /// evaluation, and the single-binder forms
    /// located their tokens through it plus a
    /// token array per successor in both
    /// remaining-timeout models (slice 152).
    var firstBoundNameID: Int {
        storedTupleNameIDs?.first ?? nameID
    }

    var secondBoundNameID: Int? {
        guard let storedTupleNameIDs,
              storedTupleNameIDs.count > 1
        else { return nil }
        return storedTupleNameIDs[1]
    }
}

struct TLARecordField: Equatable, Hashable, Sendable {
    let name: String
    let domain: Expr
}

struct TLAExceptUpdate: Equatable, Hashable, Sendable {
    enum Component: Equatable, Hashable, Sendable {
        case key(Expr)
        case field(String)
    }

    let path: [Component]
    let value: Expr
}

struct TLALetBinding: Equatable, Hashable, Sendable {
    let name: String
    /// The interned id of `name`, and of each
    /// parameter: LET evaluation installed its
    /// bindings by re-interning every name through
    /// the interner lock per evaluation (slice 132).
    /// Derived from the names alone, so equality and
    /// hashing are unaffected.
    let nameID: Int
    let parameters: [String]
    let parameterIDs: [Int]
    let value: Expr
    /// Operator parameters by name, with their arities:
    /// `LET Apply(f(_)) == ... IN ...`.
    var operatorParameters: [String: Int] = [:]

    init(
        name: String, parameters: [String], value: Expr,
        operatorParameters: [String: Int] = [:]
    ) {
        self.name = name
        nameID = NameInterner.id(for: name)
        self.parameters = parameters
        parameterIDs = parameters.map { NameInterner.id(for: $0) }
        self.value = value
        self.operatorParameters = operatorParameters
    }
}

struct DictionaryLiteralEntry: Equatable, Hashable, Sendable {
    let key: Expr
    let value: Expr
}

struct Stmt: Equatable, Sendable {
    indirect enum Kind: Equatable, Sendable {
        case assign(name: String, value: Expr)
        case assignIndex(name: String, key: Expr, value: Expr)
        case ifElse(condition: Expr, thenBody: [Stmt], elseBody: [Stmt])
        case guardElse(conditions: [Expr], elseBody: [Stmt])
        /// `if let value = pending { ... } else { ... }`
        case ifLet(name: String, value: Expr, thenBody: [Stmt], elseBody: [Stmt])
        /// `guard let value = pending else { return }`
        case guardLet(name: String, value: Expr, elseBody: [Stmt])
        case switchStmt(subject: Expr, cases: [SwitchCase])
        /// A local `let` / `var` binding inside a body. Substituted away
        /// during analysis; `isMutable` distinguishes `var` from `let`.
        case localDecl(name: String, annotation: TypeAnnotation?, value: Expr, isMutable: Bool)
        case forIn(name: String, iterable: ForIterable, body: [Stmt])
        /// `while count > 0 { ... }`, `while let value =
        /// pending, value > 0 { ... }`, and the
        /// `repeat { ... } while count > 0` form
        /// (`repeatFirst`). Analysis unrolls the loop a
        /// bounded number of times; a loop that has not
        /// exited at the cap crashes the check instead of
        /// silently truncating its transitions.
        case whileLoop(
            clauses: [ConditionClause], body: [Stmt], repeatFirst: Bool)
        case returnVoid
        case returnValue(Expr)
        case expression(Expr)
        /// `break` / `break label`: exits the innermost
        /// enclosing loop or switch, or the labelled one.
        case breakJump(label: String?)
        /// `continue` / `continue label`: proceeds to the
        /// next iteration of the innermost enclosing loop,
        /// or the labelled one.
        case continueJump(label: String?)
    }

    let kind: Kind
    let line: Int
    /// 1-based source column, 0 when unknown (see `Expr`).
    let column: Int
    /// The statement label (`search: for ...`), on a loop
    /// or switch statement; nil elsewhere.
    let label: String?

    init(_ kind: Kind, line: Int, column: Int = 0, label: String? = nil) {
        self.kind = kind
        self.line = line
        self.column = column
        self.label = label
    }
}

/// One clause of a condition list (`if` / `guard` / `while`):
/// a Bool expression, or an optional binding a later clause
/// may read. Clauses apply left to right, as in Swift.
enum ConditionClause: Equatable, Sendable {
    case expression(Expr)
    case binding(name: String, value: Expr, line: Int)
}

/// What a `for` loop iterates over, as written. A range's bounds are
/// expressions so constants can be bounds; analysis requires them to be
/// statically known.
enum ForIterable: Equatable, Sendable {
    case expression(Expr)
    case range(lower: Expr, upper: Expr, inclusive: Bool)
}

/// One name a switch pattern binds from a payload case:
/// `case .failed(let code)` binds `code` to payload 0.
struct SwitchBinding: Equatable, Sendable {
    let name: String
    let index: Int
}

/// One pattern of a switch case: the expression matched
/// against the subject (a literal, a plain case, or a
/// payload construction whose arguments are literals or
/// `_`), plus the names a payload pattern binds.
struct SwitchPattern: Equatable, Sendable {
    let expr: Expr
    var bindings: [SwitchBinding] = []
}

/// One `case` of a switch; `patterns` is nil for `default`.
struct SwitchCase: Equatable, Sendable {
    let patterns: [SwitchPattern]?
    let body: [Stmt]
    let line: Int
}

/// A type annotation as written; resolved against the model's enum
/// declarations during analysis (an enum may be declared later).
indirect enum TypeAnnotation: Equatable, Sendable {
    case named(String)
    case dictionary(key: TypeAnnotation, value: TypeAnnotation)
    case optional(TypeAnnotation)
    case array(element: TypeAnnotation)
    case set(element: TypeAnnotation)
    /// `(count: Int, balance: Int)` / `(Int, Bool)`: a
    /// tuple type, held as a record value; and, in the
    /// `before` parameter of an `@always` /
    /// `@actionConstraint` predicate, the labelled tuple
    /// naming the state variables read from before the
    /// step, as tla-ts's `(before: { count: number })`.
    case tuple([TupleField])

    var swiftName: String {
        switch self {
        case .named(let name): return name
        case .dictionary(let key, let value):
            return "[\(key.swiftName): \(value.swiftName)]"
        case .optional(let wrapped): return "\(wrapped.swiftName)?"
        case .array(let element): return "[\(element.swiftName)]"
        case .set(let element): return "Set<\(element.swiftName)>"
        case .tuple(let fields):
            return "(" + fields.map {
                ($0.label.map { "\($0): " } ?? "")
                    + $0.annotation.swiftName
            }.joined(separator: ", ") + ")"
        }
    }
}

struct TupleField: Equatable, Sendable {
    let label: String?
    let annotation: TypeAnnotation
    let line: Int
}

/// A tag in a doc comment above a declaration, mirroring a tla-ts
/// JSDoc tag: `/// @eventually`, `/// @fair`, `/// @leadsTo isDone`.
/// The attribute spelling is left to the macros frontend.
struct DeclTag: Equatable, Sendable {
    let name: String
    let argument: String?
    let line: Int
    /// The `@variant` ranking expression, when the tag
    /// carries one as a term rather than as source text:
    /// the DSL and macros frontends build the expression
    /// directly, the source frontend leaves the text in
    /// `argument` for analysis to parse.
    var expression: Expr? = nil
}

struct VariableDecl: Equatable, Sendable {
    let name: String
    /// The interned id of `name` (see Interning.swift).
    let nameID: Int
    let annotation: TypeAnnotation?
    let initial: Expr
    let line: Int
    var tags: [DeclTag] = []

    init(
        name: String, annotation: TypeAnnotation?, initial: Expr,
        line: Int, tags: [DeclTag] = []
    ) {
        self.name = name
        nameID = NameInterner.id(for: name)
        self.annotation = annotation
        self.initial = initial
        self.line = line
        self.tags = tags
    }
}

struct ConstantDecl: Equatable, Sendable {
    let name: String
    let annotation: TypeAnnotation?
    let value: Expr
    let line: Int
    var tags: [DeclTag] = []
}

/// One action parameter. `label` is the external argument label (`nil` for
/// `_ amount`); `name` is the identifier used in the body and in TLA+.
struct ParameterDecl: Equatable, Sendable {
    let label: String?
    let name: String
    let annotation: TypeAnnotation
    let line: Int
}

/// One associated value as written: `code: Int`, or a bare
/// `Int` with no label.
struct EnumPayloadDecl: Equatable, Sendable {
    let label: String?
    let annotation: TypeAnnotation
}

/// One `case` of an enum declaration, with its associated
/// values as written (empty for a plain case).
struct EnumCaseDecl: Equatable, Sendable {
    let name: String
    var payloads: [EnumPayloadDecl] = []
    var line: Int = 1
    /// The written raw value (`case low = 1`), when the
    /// enum declares a raw type; implicit values are
    /// filled in during analysis, as Swift fills them.
    var rawValue: Value? = nil
}

/// An `enum` declaration, at top level or nested in the model
/// struct. `rawType` is the declared `Int` / `String` raw
/// type, when there is one; `unsupported` records a raw
/// type or raw values outside that subset so analysis can
/// reject them as a semantic error with a precise message. The IR names enums flatly
/// (`name` is the identity, so a nested `Phase` and a top-level
/// `Phase` collide); `parentName` only records the struct a
/// nested enum was declared in, so the qualified spelling
/// (`Job.Phase`) resolves to the same declaration.
struct EnumDecl: Equatable, Sendable {
    let name: String
    let cases: [EnumCaseDecl]
    let unsupported: String?
    var rawType: String? = nil
    let line: Int
    var tags: [DeclTag] = []
    var parentName: String? = nil

    /// `Job.Phase` for a nested enum, `Phase` at top level.
    var qualifiedName: String {
        parentName.map { "\($0).\(name)" } ?? name
    }

    var caseNames: [String] { cases.map(\.name) }

    var hasPayloads: Bool { cases.contains { !$0.payloads.isEmpty } }

    func caseDecl(named name: String) -> EnumCaseDecl? {
        cases.first { $0.name == name }
    }
}

struct FunctionDecl: Equatable, Sendable {
    let name: String
    let parameters: [ParameterDecl]
    /// The `-> T` annotation as written; nil for an action. A `-> Bool`
    /// function without parameters is an invariant; any other returning
    /// function is a pure helper.
    let returnAnnotation: TypeAnnotation?
    let isMutating: Bool
    let inStruct: Bool
    let body: [Stmt]
    let line: Int
    var tags: [DeclTag] = []

    var returnsBool: Bool { returnAnnotation == .named("Bool") }
}

/// A computed property `var total: Int { ... }`: a derived operator that
/// reads state. It is not an invariant, even when it returns Bool.
struct ComputedDecl: Equatable, Sendable {
    let name: String
    let annotation: TypeAnnotation
    let body: [Stmt]
    let line: Int
    var tags: [DeclTag] = []
}

/// One stored field of a nested struct type. A field with no
/// default must be given a value by every memberwise
/// initializer call; its annotation is then required, as
/// there is no default to infer the type from.
struct StructFieldDecl: Equatable, Sendable {
    let name: String
    let annotation: TypeAnnotation?
    let initial: Expr?
    let isMutable: Bool
    let line: Int
    var tags: [DeclTag] = []
}

/// A `struct` type declared inside the model struct (or
/// inside another nested struct): stored fields only, held
/// as state through a stored property of this type. The IR
/// has no record state variable, so analysis desugars a
/// property of this type to one flat state variable per
/// field (`progress.done` is the variable `progressDone`),
/// as the struct sugar itself desugars to the top-level
/// spelling. The flat name is the identity, so two nested
/// structs of the same name collide, as nested enums do;
/// `parentName` only records where it was declared, so the
/// qualified spelling (`Job.Progress`) resolves to the same
/// declaration.
struct StructDecl: Equatable, Sendable {
    let name: String
    var fields: [StructFieldDecl] = []
    var nested: [StructDecl] = []
    let line: Int
    var tags: [DeclTag] = []
    var parentName: String? = nil

    /// `Job.Progress` for a nested struct, `Progress` at top
    /// level (which the parser does not produce: a top-level
    /// struct is the model).
    var qualifiedName: String {
        parentName.map { "\($0).\(name)" } ?? name
    }
}

struct Model: Equatable, Sendable {
    var enums: [EnumDecl] = []
    /// Nested struct types declared in the model struct.
    var structs: [StructDecl] = []
    var variables: [VariableDecl] = []
    var constants: [ConstantDecl] = []
    var functions: [FunctionDecl] = []
    var computed: [ComputedDecl] = []
    /// The single top-level `struct` the declarations were desugared
    /// from, if any. Enums may accompany it; top-level state, constants,
    /// and functions may not (the parser enforces this).
    var structName: String?
    /// The line the model struct was declared on (for
    /// duplicate-declaration errors across files).
    var structLine: Int = 1
}

/// A set's elements deduplicated and in canonical order, so two states
/// that differ only in insertion order are the same state.
/// Canonical forms memoised by input: the same domain or
/// message set canonicalises per successor and per
/// comparison (valuesEqual of sets canonicalises both
/// sides), and the quadratic merge below re-canonicalises
/// inner sets per pair. Bounded by clearing, as the
/// sort-key cache is; canonicalisation is a pure function
/// of the input, so clearing only costs recomputation.
private enum CanonicalSetCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var forms: [[Value]: [Value]] = [:]
    }

    private static let table = Table()

    static func form(for elements: [Value]) -> [Value]? {
        table.lock.lock()
        defer { table.lock.unlock() }
        return table.forms[elements]
    }

    static func store(_ form: [Value], for elements: [Value]) {
        table.lock.lock()
        defer { table.lock.unlock() }
        if table.forms.count >= 100_000 {
            table.forms.removeAll(keepingCapacity: true)
        }
        table.forms[elements] = form
    }
}

/// Order of two tuples of int/bool scalars, exactly the
/// sort-key order: the key is the padded length then the
/// element keys joined by commas, a bool key is two bytes
/// starting '0' and an int key a fixed-width 22 bytes
/// starting '1', so length, then elementwise type rank,
/// then element value decides the key comparison too.
/// Nil when either side is not such a tuple. Tuple sets
/// (GameOfLife's positions, SlidingPuzzles' pieces,
/// YoYo's edges as tuples) canonicalise per successor;
/// building a sort key per element to discover the input
/// was already canonical dominated those profiles.
func scalarTupleOrder(
    _ left: borrowing Value, _ right: borrowing Value
) -> Int? {
    // Nested cases over the borrowed operands, and
    // one fused walk: copying both element arrays
    // out of the tuples retained their buffers per
    // comparison, and validating every leaf before
    // comparing re-walked the compared prefix
    // (GameOfLife's grid lookup and CHOOSE /
    // set-difference recursion pay this per
    // neighbour point; slice 144). The nil shape
    // is unchanged: a non-scalar leaf anywhere,
    // even past a decided prefix, is nil, so the
    // walk validates the tail after deciding.
    switch left {
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            if leftElements.count != rightElements.count {
                for index in leftElements.indices
                where !isScalarLeaf(leftElements[index]) {
                    return nil
                }
                for index in rightElements.indices
                where !isScalarLeaf(rightElements[index]) {
                    return nil
                }
                return leftElements.count
                    < rightElements.count ? -1 : 1
            }
            var decided = 0
            for index in leftElements.indices {
                switch leftElements[index] {
                case .bool(let a):
                    switch rightElements[index] {
                    case .bool(let b):
                        if decided == 0, a != b {
                            decided = a ? 1 : -1
                        }
                    case .int:
                        if decided == 0 { decided = -1 }
                    default:
                        return nil
                    }
                case .int(let a):
                    switch rightElements[index] {
                    case .bool:
                        if decided == 0 { decided = 1 }
                    case .int(let b):
                        if decided == 0, a != b {
                            decided = a < b ? -1 : 1
                        }
                    default:
                        return nil
                    }
                default:
                    return nil
                }
            }
            return decided
        default:
            return nil
        }
    default:
        return nil
    }
}

private func isScalarLeaf(
    _ value: borrowing Value
) -> Bool {
    switch value {
    case .int, .bool:
        return true
    default:
        return false
    }
}

/// Whether a value is a tuple of int/bool scalars:
/// the `scalarTupleOrder(value, value) != nil`
/// test without walking the leaves twice
/// (slice 144).
func isScalarTuple(_ value: borrowing Value) -> Bool {
    switch value {
    case .array(let elements):
        for index in elements.indices
        where !isScalarLeaf(elements[index]) {
            return false
        }
        return true
    default:
        return false
    }
}

/// Whether every element is a scalar tuple and the list
/// is already strictly increasing in canonical order, so
/// it is its own canonical form (no duplicates: distinct
/// tuples are not `valuesEqual`, the cross-representation
/// duplicate being a function, not a tuple).
/// The two int leaves of an int-pair tuple
/// (GameOfLife's positions and neighbour
/// points), read borrowed: the order and
/// lookup walks below extracted both sides'
/// leaves through `scalarTupleOrder` per
/// adjacent pair / per entry (slice 148).
func intPair(
    _ value: borrowing Value
) -> (Int, Int)? {
    switch value {
    case .array(let elements):
        guard elements.count == 2,
              case .int(let first) = elements[0],
              case .int(let second) = elements[1]
        else { return nil }
        return (first, second)
    default:
        return nil
    }
}

/// Whether every element is an int pair and the
/// list is strictly increasing, so it is its own
/// canonical form and every adjacent pair
/// compares (int leaves on both sides): CHOOSE
/// over such a domain (GameOfLife's neighbour
/// points) needs neither the comparability
/// validation walk nor the CHOOSE-order walk
/// over the same tuples (slice 149). Empty and
/// single-pair lists qualify.
func isCanonicalIntPairSet(
    _ elements: borrowing [Value]
) -> Bool {
    var previous: (Int, Int)?
    for index in elements.indices {
        guard let current = intPair(elements[index])
        else { return false }
        if let previous,
           !(previous.0 < current.0
               || (previous.0 == current.0
                   && previous.1 < current.1)) {
            return false
        }
        previous = current
    }
    return true
}

func isCanonicalScalarTupleSet(_ elements: [Value]) -> Bool {
    guard elements.count > 1 else { return false }
    // Int pairs compare lexicographically, the
    // scalar-tuple order at equal length with
    // int leaves on both sides; each element's
    // leaves are read once instead of twice
    // (as the right side of one adjacent pair
    // and the left of the next). A disordered
    // adjacent pair decides false whatever
    // follows; a non-pair element falls back
    // to the general adjacent walk.
    if let first = intPair(elements[0]) {
        var previous = first
        var allPairs = true
        for index in elements.indices.dropFirst() {
            guard let current = intPair(elements[index])
            else {
                allPairs = false
                break
            }
            guard previous.0 < current.0
                || (previous.0 == current.0
                    && previous.1 < current.1)
            else { return false }
            previous = current
        }
        if allPairs { return true }
    }
    for index in elements.indices.dropFirst() {
        guard scalarTupleOrder(
            elements[index - 1], elements[index]) == -1
        else { return false }
    }
    return true
}

func canonicalSetElements(_ elements: [Value]) -> [Value] {
    if isCanonicalScalarTupleSet(elements) {
        return elements
    }
    // A disordered scalar-tuple set canonicalises by the
    // structural order alone: no sort keys, no cache
    // hashing of the input. Adjacent duplicates after the
    // sort are the only duplicates, as distinct tuples are
    // not `valuesEqual`.
    if elements.count > 1,
       elements.indices.allSatisfy({
           isScalarTuple(elements[$0])
       }) {
        // Sort indices, not elements: the element
        // sort copied every tuple (retaining its
        // buffer) into the comparator per
        // comparison (slice 144).
        var unique: [Value] = []
        unique.reserveCapacity(elements.count)
        for index in elements.indices.sorted(by: {
            scalarTupleOrder(
                elements[$0], elements[$1]) == -1
        }) where unique.last.map({
            scalarTupleOrder($0, elements[index]) != 0
        }) ?? true {
            unique.append(elements[index])
        }
        return unique
    }
    // Scalar sets take the fast paths below without hashing
    // the input into the cache; structured elements (the
    // expensive canonicalisations) consult it first. A
    // domain-sized set (GameOfLife's 65,536 functions from
    // `[Pos -> BOOLEAN]`) is built once and never recurs,
    // so hashing every element into the cache only to
    // miss -- twice, lookup and store -- is pure cost
    // (slice 126).
    let cacheable = elements.count > 1 && elements.count <= 4096
        && elements.contains {
        switch $0 {
        case .dictionary, .array, .set, .optional, .enumeration:
            return true
        default:
            return false
        }
    }
    if cacheable, let cached = CanonicalSetCache.form(for: elements) {
        return cached
    }
    let result = canonicalSetElementsUncached(elements)
    if cacheable {
        CanonicalSetCache.store(result, for: elements)
    }
    return result
}

/// Whether two values are the same array/set/dictionary
/// buffer, so their contents are identical without a
/// structural walk. Function values built from one
/// domain enumeration share their key buffers
/// (GameOfLife's grids), and comparing those keys
/// entry by entry per canonicalisation pair was the
/// remaining-timeout profile's largest routine
/// (slice 128). Both buffers are alive for the call, so
/// equal base addresses with equal counts are the same
/// elements; distinct buffers fall back to the walk.
func sameValueBuffer(
    _ left: borrowing Value, _ right: borrowing Value
) -> Bool {
    // Nested cases, not a tuple switch: the tuple
    // would consume the borrowed values (slice 131),
    // and not `copy right`: the copy retained the
    // right buffer on every comparison that asked
    // (slice 144).
    switch left {
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            return leftElements.count
                == rightElements.count
                && leftElements.withUnsafeBufferPointer {
                    $0.baseAddress
                } == rightElements.withUnsafeBufferPointer {
                    $0.baseAddress
                }
        default:
            return false
        }
    case .set(let leftElements):
        switch right {
        case .set(let rightElements):
            return leftElements.count
                == rightElements.count
                && leftElements.withUnsafeBufferPointer {
                    $0.baseAddress
                } == rightElements.withUnsafeBufferPointer {
                    $0.baseAddress
                }
        default:
            return false
        }
    case .dictionary(let leftEntries):
        switch right {
        case .dictionary(let rightEntries):
            return leftEntries.count
                == rightEntries.count
                && leftEntries.withUnsafeBufferPointer {
                    $0.baseAddress
                } == rightEntries.withUnsafeBufferPointer {
                    $0.baseAddress
                }
        default:
            return false
        }
    default:
        return false
    }
}

/// Sort-key order decided structurally, without building
/// either key, for values whose keys are fixed-shape:
/// Bool/Int leaves under arrays and dictionaries
/// (GameOfLife's `[Pos -> BOOLEAN]` functions, tuple
/// keys with Bool values). The encoding's tag order,
/// count-first array/dictionary order, and sorted-entry
/// order are mirrored exactly, and order 0 holds
/// exactly when the keys are equal, so canonicalising
/// by this order gives the sort-key canonical form.
/// Nil when a part's key is variable-shape (a string,
/// model value, enumeration, optional, set, or infinite
/// part), where the built key still decides.
private func fixedSortKeyOrder(
    _ left: borrowing Value, _ right: borrowing Value
) -> Int? {
    // Identical buffers order equal; callers validate
    // the fixed shape (leaf kinds, entry key order)
    // before trusting this order to canonicalise, so
    // the shortcut cannot turn a variable-shape pair
    // the built key would decide into a tie.
    if sameValueBuffer(left, right) { return 0 }
    func rank(_ value: borrowing Value) -> Int? {
        switch value {
        case .bool: return 0
        case .int: return 1
        case .array: return 6
        case .dictionary: return 7
        default: return nil
        }
    }
    guard let leftRank = rank(left), let rightRank = rank(right)
    else { return nil }
    if leftRank != rightRank {
        return leftRank < rightRank ? -1 : 1
    }
    // Nested cases over the borrowed operands:
    // `copy right` retained the right container's
    // buffer at every recursion level (slice 144).
    switch left {
    case .bool(let a):
        switch right {
        case .bool(let b):
            return a == b ? 0 : (a ? 1 : -1)
        default:
            return nil
        }
    case .int(let a):
        switch right {
        case .int(let b):
            return a == b ? 0 : (a < b ? -1 : 1)
        default:
            return nil
        }
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            if leftElements.count != rightElements.count {
                return leftElements.count
                    < rightElements.count ? -1 : 1
            }
            for index in leftElements.indices {
                guard let order = fixedSortKeyOrder(
                    leftElements[index],
                    rightElements[index])
                else { return nil }
                if order != 0 { return order }
            }
            return 0
        default:
            return nil
        }
    case .dictionary(let leftEntries):
        switch right {
        case .dictionary(let rightEntries):
            if leftEntries.count != rightEntries.count {
                return leftEntries.count
                    < rightEntries.count ? -1 : 1
            }
            // Entries are in key order:
            // `isFixedShape` validated that before
            // this order is used to canonicalise,
            // as function values store them.
            for index in leftEntries.indices {
                guard let keyOrder = fixedSortKeyOrder(
                    leftEntries[index].key,
                    rightEntries[index].key)
                else { return nil }
                if keyOrder != 0 { return keyOrder }
                guard let valueOrder = fixedSortKeyOrder(
                    leftEntries[index].value,
                    rightEntries[index].value)
                else { return nil }
                if valueOrder != 0 { return valueOrder }
            }
            return 0
        default:
            return nil
        }
    default:
        return nil
    }
}

/// Whether a value is fixed-shape with dictionary
/// entries already in key order, the precondition for
/// deciding its sort-key order structurally. A
/// dictionary with unsorted entries falls back to the
/// built key, which sorts them.
private func isFixedShape(_ value: borrowing Value) -> Bool {
    switch value {
    case .bool, .int:
        return true
    case .array(let elements):
        for index in elements.indices
        where !isFixedShape(elements[index]) {
            return false
        }
        return true
    case .dictionary(let entries):
        for index in entries.indices
        where !isFixedShape(entries[index].key)
            || !isFixedShape(entries[index].value) {
            return false
        }
        for index in entries.indices.dropFirst() {
            let order = fixedSortKeyOrder(
                entries[index - 1].key, entries[index].key)
            if order == nil || order == 1 { return false }
        }
        return true
    default:
        return false
    }
}

/// Sort-key order decided structurally for values
/// whose leaves are Bool/Int under sets, arrays,
/// dictionaries, and optionals (SlidingPuzzles'
/// pieces, sets of scalar tuples): the encoding's
/// tag order and count-first container order are
/// mirrored exactly, and order 0 holds exactly when
/// the keys are equal. Nil when a leaf's key is
/// variable-shape (a string, model value,
/// enumeration, or infinite part) or a dictionary's
/// entries are not in key order, where the built
/// key still decides. For such values the
/// intern-aware CHOOSE order is this order too:
/// intern ranks only move strings, model values,
/// and enumerations.
func scalarContainerOrder(
    _ left: borrowing Value, _ right: borrowing Value
) -> Int? {
    if sameValueBuffer(left, right) { return 0 }
    func rank(_ value: borrowing Value) -> Int? {
        switch value {
        case .bool: return 0
        case .int: return 1
        case .optional: return 4
        case .set: return 5
        case .array: return 6
        case .dictionary: return 7
        default: return nil
        }
    }
    guard let leftRank = rank(left), let rightRank = rank(right)
    else { return nil }
    if leftRank != rightRank {
        return leftRank < rightRank ? -1 : 1
    }
    // Nested cases over the borrowed operands, as
    // in `fixedSortKeyOrder`: `copy right`
    // retained the right container's buffer at
    // every recursion level of GameOfLife's
    // CHOOSE-order checks (slice 144).
    switch left {
    case .bool(let a):
        switch right {
        case .bool(let b):
            return a == b ? 0 : (a ? 1 : -1)
        default:
            return nil
        }
    case .int(let a):
        switch right {
        case .int(let b):
            return a == b ? 0 : (a < b ? -1 : 1)
        default:
            return nil
        }
    case .optional(let wrapped):
        switch right {
        case .optional(let other):
            switch wrapped {
            case nil:
                switch other {
                case nil: return 0
                case .some: return -1
                }
            case .some(let a):
                switch other {
                case nil: return 1
                case .some(let b):
                    return scalarContainerOrder(a, b)
                }
            }
        default:
            return nil
        }
    case .set(let leftElements):
        switch right {
        case .set(let rightElements):
            if leftElements.count != rightElements.count {
                return leftElements.count
                    < rightElements.count ? -1 : 1
            }
            for index in leftElements.indices {
                guard let order = scalarContainerOrder(
                    leftElements[index],
                    rightElements[index])
                else { return nil }
                if order != 0 { return order }
            }
            return 0
        default:
            return nil
        }
    case .array(let leftElements):
        switch right {
        case .array(let rightElements):
            if leftElements.count != rightElements.count {
                return leftElements.count
                    < rightElements.count ? -1 : 1
            }
            for index in leftElements.indices {
                guard let order = scalarContainerOrder(
                    leftElements[index],
                    rightElements[index])
                else { return nil }
                if order != 0 { return order }
            }
            return 0
        default:
            return nil
        }
    case .dictionary(let leftEntries):
        switch right {
        case .dictionary(let rightEntries):
            if leftEntries.count != rightEntries.count {
                return leftEntries.count
                    < rightEntries.count ? -1 : 1
            }
            // Entries are in key order, as the
            // built key sorts them; an unsorted
            // dictionary falls back to the built
            // key.
            func entriesInKeyOrder(
                _ entries: borrowing [DictionaryEntry]
            ) -> Bool {
                for index in entries.indices.dropFirst() {
                    let order = scalarContainerOrder(
                        entries[index - 1].key,
                        entries[index].key)
                    if order == nil || order == 1 {
                        return false
                    }
                }
                return true
            }
            guard entriesInKeyOrder(leftEntries),
                  entriesInKeyOrder(rightEntries)
            else { return nil }
            for index in leftEntries.indices {
                guard let keyOrder = scalarContainerOrder(
                    leftEntries[index].key,
                    rightEntries[index].key)
                else { return nil }
                if keyOrder != 0 { return keyOrder }
                guard let valueOrder =
                    scalarContainerOrder(
                        leftEntries[index].value,
                        rightEntries[index].value)
                else { return nil }
                if valueOrder != 0 { return valueOrder }
            }
            return 0
        default:
            return nil
        }
    default:
        return nil
    }
}

/// Whether `scalarContainerOrder` decides this
/// value's order against any other scalar container:
/// Bool/Int leaves only, dictionary entries in key
/// order. The order's same-buffer shortcut does not
/// validate leaves, so callers that trust the order
/// as the intern-aware order check this first.
func isScalarContainer(_ value: borrowing Value) -> Bool {
    switch value {
    case .bool, .int:
        return true
    case .optional(let wrapped):
        switch wrapped {
        case nil:
            return true
        case .some(let inner):
            return isScalarContainer(inner)
        }
    case .array(let elements):
        for index in elements.indices
        where !isScalarContainer(elements[index]) {
            return false
        }
        return true
    case .set(let elements):
        // Stored in canonical order, as a set value
        // is: the intern-aware key sorts a set's
        // elements, the canonical key reads them as
        // stored, and the two agree only then.
        for index in elements.indices
        where !isScalarContainer(elements[index]) {
            return false
        }
        for index in elements.indices.dropFirst()
        where scalarContainerOrder(
            elements[index - 1], elements[index]) != -1 {
            return false
        }
        return true
    case .dictionary(let entries):
        for index in entries.indices
        where !isScalarContainer(entries[index].key)
            || !isScalarContainer(entries[index].value) {
            return false
        }
        for index in entries.indices.dropFirst() {
            let order = scalarContainerOrder(
                entries[index - 1].key, entries[index].key)
            if order == nil || order == 1 { return false }
        }
        return true
    default:
        return false
    }
}

/// Every element fixed-shape and the same container
/// kind (all dictionaries or all arrays), the
/// precondition for canonicalising by the structural
/// fixed sort-key order.
private func isFixedShapeSet(_ elements: [Value]) -> Bool {
    guard let first = elements.first else { return false }
    let dictionaries: Bool
    switch first {
    case .dictionary: dictionaries = true
    case .array: dictionaries = false
    default: return false
    }
    for index in elements.indices {
        switch elements[index] {
        case .dictionary where dictionaries,
             .array where !dictionaries:
            if !isFixedShape(elements[index]) {
                return false
            }
        default:
            return false
        }
    }
    return true
}

private func canonicalSetElementsUncached(
    _ elements: [Value]
) -> [Value] {
    // Scalar fast path: a set of one scalar kind sorts by the
    // scalar itself, which is exactly the sort-key order, so no
    // key strings are built. This is the common state-value
    // shape (a set of model values, seats, or phase names), and
    // building padded sort keys for it dominated set union.
    if elements.count > 1, let first = elements.first {
        // Already canonical scalar sets (binder domains,
        // state values) return as-is: no sort, no rebuild.
        switch first {
        case .int:
            var previous: Int?
            var canonical = true
            for element in elements {
                guard case .int(let int) = element,
                      previous.map({ $0 < int }) ?? true
                else { canonical = false; break }
                previous = int
            }
            if canonical { return elements }
        case .string:
            var previous: String?
            var canonical = true
            for element in elements {
                guard case .string(let string) = element,
                      previous.map({ $0 < string }) ?? true
                else { canonical = false; break }
                previous = string
            }
            if canonical { return elements }
        case .modelValue:
            var previous: String?
            var canonical = true
            for element in elements {
                guard case .modelValue(let name) = element,
                      previous.map({ $0 < name }) ?? true
                else { canonical = false; break }
                previous = name
            }
            if canonical { return elements }
        case .bool:
            if elements == [.bool(false), .bool(true)] {
                return elements
            }
        default:
            break
        }
        switch first {
        case .int:
            var ints: [Int] = []
            ints.reserveCapacity(elements.count)
            var allInt = true
            for element in elements {
                guard case .int(let int) = element else {
                    allInt = false
                    break
                }
                ints.append(int)
            }
            if allInt {
                ints.sort()
                var unique: [Value] = []
                for int in ints where unique.last != .int(int) {
                    unique.append(.int(int))
                }
                return unique
            }
        case .string:
            var strings: [String] = []
            strings.reserveCapacity(elements.count)
            var allString = true
            for element in elements {
                guard case .string(let string) = element else {
                    allString = false
                    break
                }
                strings.append(string)
            }
            if allString {
                strings.sort()
                var unique: [Value] = []
                for string in strings where unique.last != .string(string) {
                    unique.append(.string(string))
                }
                return unique
            }
        case .modelValue:
            var names: [String] = []
            names.reserveCapacity(elements.count)
            var allModel = true
            for element in elements {
                guard case .modelValue(let name) = element else {
                    allModel = false
                    break
                }
                names.append(name)
            }
            if allModel {
                names.sort()
                var unique: [Value] = []
                for name in names where unique.last != .modelValue(name) {
                    unique.append(.modelValue(name))
                }
                return unique
            }
        case .bool:
            var sawFalse = false
            var sawTrue = false
            var allBool = true
            for element in elements {
                guard case .bool(let bool) = element else {
                    allBool = false
                    break
                }
                if bool { sawTrue = true } else { sawFalse = true }
            }
            if allBool {
                return (sawFalse ? [.bool(false)] : [])
                    + (sawTrue ? [.bool(true)] : [])
            }
        default:
            break
        }
    }
    // Fixed-shape dictionaries/arrays (GameOfLife's
    // 65,536 functions over tuple keys) canonicalise by
    // the structural fixed sort-key order: building a
    // key per function only to discover the domain
    // enumeration was already canonical dominated that
    // profile (slice 127). The order mirrors the key
    // exactly, so the canonical form is unchanged.
    // One validation walk, not two: a fixed-shape
    // element is key-faithful by construction (Bool/Int
    // leaves under arrays and dictionaries), so the
    // merge-safety walk only had to add that every
    // element is the same container kind as the first
    // (slice 131). A set that fails here falls through
    // to the keyed path, which re-decides merge safety
    // for its own form.
    if elements.count > 1,
       isFixedShapeSet(elements) {
        var canonical = true
        for index in elements.indices.dropFirst()
        where fixedSortKeyOrder(
            elements[index - 1], elements[index]) != -1 {
            canonical = false
            break
        }
        if canonical { return elements }
        var unique: [Value] = []
        unique.reserveCapacity(elements.count)
        var keptWithOrder: [Value] = []
        var lastOrderZero: Value?
        for element in elements.sorted(by: {
            fixedSortKeyOrder($0, $1) == -1
        }) {
            if let last = lastOrderZero,
               fixedSortKeyOrder(last, element) != 0 {
                keptWithOrder = []
            }
            lastOrderZero = element
            if keptWithOrder.contains(where: {
                valuesEqual($0, element)
            }) {
                continue
            }
            unique.append(element)
            keptWithOrder.append(element)
        }
        return unique
    }
    // Decorate-sort: each sort key is a built string, so compute
    // it once per element, not once per comparison. A large
    // set's elements are mostly unique (a domain
    // enumeration), so the per-element key cache would
    // hash every record only to miss and store; build
    // those keys directly (slice 126).
    let keyed = elements.count > 512
        ? elements.map {
            (key: setElementSortKeyUncached($0), value: $0)
        }
        : elements.map { (key: setElementSortKey($0), value: $0) }
    if isMergeSafeSet(elements) {
        // Every element is a dictionary (or every one an array)
        // with no optional/set/infinite part inside, so two
        // elements are `valuesEqual` exactly when their sort
        // keys are equal. Sorting the keyed pairs and dropping
        // adjacent duplicates then gives the same result as
        // the structural dedup plus quadratic merge below --
        // the stable sort keeps the first spelling of a
        // duplicate, as the input-order dedup did -- without
        // hashing every record into a `Set` or comparing every
        // pair. This is the commit benchmark's `messages`
        // union shape. An already canonical input (the common
        // case for state values) returns as-is.
        if zip(keyed, keyed.dropFirst())
            .allSatisfy({ $0.key < $1.key }) {
            return elements
        }
        var unique: [Value] = []
        unique.reserveCapacity(keyed.count)
        // Distinct values can share a key (the key joins
        // components with separators a string field can also
        // contain), so a duplicate is checked against every
        // kept element with the same key, not just the last.
        var lastKey: String?
        var keptWithKey: [Value] = []
        for pair in keyed.sorted(by: { $0.key < $1.key }) {
            if pair.key != lastKey {
                lastKey = pair.key
                keptWithKey = []
            }
            if keptWithKey.contains(where: {
                valuesEqual($0, pair.value)
            }) {
                continue
            }
            unique.append(pair.value)
            keptWithKey.append(pair.value)
        }
        return unique
    }
    // Structural dedup first (hashable, linear); the valuesEqual
    // pass then only merges cross-representation duplicates
    // (a tuple and the equal function), which are rare and few.
    var seen: Set<Value> = []
    var unique: [(key: String, value: Value)] = []
    for pair in keyed where seen.insert(pair.value).inserted {
        unique.append(pair)
    }
    if unique.count > 1,
       unique.contains(where: {
           if case .dictionary = $0.value { return true }
           if case .array = $0.value { return true }
           return false
       }) {
        var merged: [(key: String, value: Value)] = []
        for pair in unique where !merged.contains(where: {
            valuesEqual($0.value, pair.value)
        }) {
            merged.append(pair)
        }
        unique = merged
    }
    if zip(unique, unique.dropFirst())
        .allSatisfy({ $0.key < $1.key }) {
        return unique.map(\.value)
    }
    return unique.sorted { $0.key < $1.key }.map(\.value)
}

/// Whether sort-key equality decides `valuesEqual` for every
/// element: all dictionaries or all arrays, with no optional
/// (promotion makes unequal keys equal), set (element order
/// is not identity, but is in the key), or infinite part
/// inside. Cross-representation duplicates (a tuple and the
/// equal function) are excluded by the single top case.
private func isMergeSafeSet(_ elements: [Value]) -> Bool {
    guard let first = elements.first else { return false }
    switch first {
    case .dictionary:
        return elements.allSatisfy {
            if case .dictionary = $0 { return isKeyFaithful($0) }
            return false
        }
    case .array:
        return elements.allSatisfy {
            if case .array = $0 { return isKeyFaithful($0) }
            return false
        }
    default:
        return false
    }
}

private func isKeyFaithful(_ value: Value) -> Bool {
    switch value {
    case .bool, .int, .string, .modelValue:
        return true
    case .enumeration(_, _, let payloads):
        return payloads.allSatisfy { isKeyFaithful($0.value) }
    case .dictionary(let entries):
        return entries.allSatisfy {
            isKeyFaithful($0.key) && isKeyFaithful($0.value)
        }
    case .array(let elements):
        return elements.allSatisfy(isKeyFaithful)
    case .optional, .set, .infiniteSet:
        return false
    }
}

/// Sort keys of dictionary/array values, memoised: the
/// same message records recur across states and invariant
/// evaluations, and rebuilding their keys was the largest
/// single cost in the PaxosHowToWinATuringAward profile
/// even after the byte-buffer construction. Bounded by
/// clearing at a fixed size; keys are pure functions of
/// the value, so clearing only costs recomputation.
private enum SortKeyCache {
    private final class Table: @unchecked Sendable {
        let lock = CoreLock()
        var keys: [Value: String] = [:]
    }

    private static let table = Table()

    static func key(for value: Value) -> String? {
        table.lock.lock()
        defer { table.lock.unlock() }
        return table.keys[value]
    }

    static func store(_ key: String, for value: Value) {
        table.lock.lock()
        defer { table.lock.unlock() }
        if table.keys.count >= 100_000 {
            table.keys.removeAll(keepingCapacity: true)
        }
        table.keys[value] = key
    }
}

func setElementSortKey(_ value: Value) -> String {
    switch value {
    case .dictionary, .array, .set:
        if let cached = SortKeyCache.key(for: value) {
            return cached
        }
        let built = setElementSortKeyUncached(value)
        SortKeyCache.store(built, for: value)
        return built
    default:
        return setElementSortKeyUncached(value)
    }
}

/// The sort key built without consulting the cache, for
/// callers whose values are mostly unique.
func setElementSortKeyUncached(_ value: Value) -> String {
    var key: [UInt8] = []
    key.reserveCapacity(128)
    appendSortKey(value, into: &key)
    return String(decoding: key, as: UTF8.self)
}

/// The sort key built by appending into one byte buffer:
/// the mapped-and-joined construction allocated an
/// intermediate string per component, and building keys
/// for a set of records (the commit benchmark's `messages`
/// union, per successor; PaxosHowToWinATuringAward's
/// message sets, per invariant evaluation) showed in the
/// profile -- first as intermediate strings, then, after
/// slice 112 moved to appending into one string, as
/// `String` append and capacity traffic per component.
/// Appending UTF-8 bytes into a reserved array and
/// decoding once keeps the key bytes exactly what the
/// joined construction produced.
func appendSortKey(_ value: Value, into key: inout [UInt8]) {
    switch value {
    case .bool(let bool):
        key.append(UInt8(ascii: "0"))
        key.append(bool ? UInt8(ascii: "1") : UInt8(ascii: "0"))
    case .int(let int):
        // Sign bucket plus zero-padded magnitude, so numeric
        // order survives string comparison; a negative's
        // digits are complemented so larger magnitudes sort
        // first.
        key.append(UInt8(ascii: "1"))
        key.append(int < 0 ? UInt8(ascii: "0") : UInt8(ascii: "1"))
        // Twenty digit slots written in place from the
        // least significant end: a digits array per
        // integer allocated per component of every record
        // key (slice 126). The bytes are unchanged.
        let pad = int < 0 ? UInt8(ascii: "9") : UInt8(ascii: "0")
        let start = key.count
        key.append(contentsOf: repeatElement(pad, count: 20))
        var magnitude = int.magnitude
        var position = start + 19
        repeat {
            let digit = UInt8(magnitude % 10)
            let shown = int < 0 ? 9 - digit : digit
            key[position] = UInt8(ascii: "0") + shown
            magnitude /= 10
            position -= 1
        } while magnitude > 0
    case .string(let string):
        key.append(UInt8(ascii: "2"))
        key.append(contentsOf: string.utf8)
    case .enumeration(let typeName, let caseName, let payloads):
        key.append(UInt8(ascii: "3"))
        key.append(contentsOf: typeName.utf8)
        key.append(UInt8(ascii: "."))
        key.append(contentsOf: caseName.utf8)
        key.append(UInt8(ascii: "("))
        for (index, payload) in payloads.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendSortKey(payload.value, into: &key)
        }
        key.append(UInt8(ascii: ")"))
    case .optional(let wrapped):
        key.append(UInt8(ascii: "4"))
        if let wrapped { appendSortKey(wrapped, into: &key) }
    case .modelValue(let name):
        key.append(contentsOf: "45".utf8)
        key.append(contentsOf: name.utf8)
    case .infiniteSet(let set):
        // TLC's value order puts Nat before Int.
        switch set {
        case .nat: key.append(contentsOf: "460".utf8)
        case .int: key.append(contentsOf: "461".utf8)
        case .string: key.append(contentsOf: "462".utf8)
        default: key.append(contentsOf: "463\(set)".utf8)
        }
    case .set(let elements):
        // TLC's normalized order compares sets by size first.
        key.append(UInt8(ascii: "5"))
        appendPaddedCount(elements.count, into: &key)
        for (index, element) in elements.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendSortKey(element, into: &key)
        }
    case .array(let elements):
        // TLC's normalized order compares tuples by length first.
        key.append(UInt8(ascii: "6"))
        appendPaddedCount(elements.count, into: &key)
        for (index, element) in elements.enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendSortKey(element, into: &key)
        }
    case .dictionary(let entries):
        key.append(UInt8(ascii: "7"))
        appendPaddedCount(entries.count, into: &key)
        for (index, entry) in sortedDictionaryEntries(entries)
            .enumerated() {
            if index > 0 { key.append(UInt8(ascii: ",")) }
            appendSortKey(entry.key, into: &key)
            key.append(UInt8(ascii: ":"))
            appendSortKey(entry.value, into: &key)
        }
    }
}

private func appendPaddedCount(_ count: Int, into key: inout [UInt8]) {
    // Ten digit slots in place, as the integer key
    // above; counts beyond ten digits keep every digit,
    // as the joined construction did.
    var remaining = count
    var digits = 1
    while remaining >= 10 {
        remaining /= 10
        digits += 1
    }
    let width = max(digits, 10)
    let start = key.count
    key.append(
        contentsOf: repeatElement(UInt8(ascii: "0"), count: width))
    remaining = count
    var position = start + width - 1
    repeat {
        key[position] = UInt8(ascii: "0") + UInt8(remaining % 10)
        remaining /= 10
        position -= 1
    } while remaining > 0
}

/// Dictionary entries in sort-key order of their keys. When
/// every key is the same scalar kind the scalar itself
/// orders exactly as its sort key does (a record's string
/// field names, a function's model-value or integer domain),
/// so no key strings are built; sorting records by built
/// keys per comparison was the commit profile's largest
/// single routine. The sort is stable either way, so equal
/// keys keep their input order as before.
func sortedDictionaryEntries(
    _ entries: [DictionaryEntry]
) -> [DictionaryEntry] {
    guard entries.count > 1, let first = entries.first else {
        return entries
    }
    switch first.key {
    case .string:
        if entries.allSatisfy({
            if case .string = $0.key { return true }
            return false
        }) {
            // Records built in field order are already
            // sorted; sorting them again per comparison
            // (checkComparable over message sets) allocated
            // a fresh array per pair.
            var previous: String?
            var sorted = true
            for entry in entries {
                guard case .string(let key) = entry.key,
                      previous.map({ $0 <= key }) ?? true
                else { sorted = false; break }
                previous = key
            }
            if sorted { return entries }
            return entries.sorted {
                guard case .string(let left) = $0.key,
                      case .string(let right) = $1.key
                else { return false }
                return left < right
            }
        }
    case .modelValue:
        if entries.allSatisfy({
            if case .modelValue = $0.key { return true }
            return false
        }) {
            var previous: String?
            var sorted = true
            for entry in entries {
                guard case .modelValue(let key) = entry.key,
                      previous.map({ $0 <= key }) ?? true
                else { sorted = false; break }
                previous = key
            }
            if sorted { return entries }
            return entries.sorted {
                guard case .modelValue(let left) = $0.key,
                      case .modelValue(let right) = $1.key
                else { return false }
                return left < right
            }
        }
    case .int:
        if entries.allSatisfy({
            if case .int = $0.key { return true }
            return false
        }) {
            var previous: Int?
            var sorted = true
            for entry in entries {
                guard case .int(let key) = entry.key,
                      previous.map({ $0 <= key }) ?? true
                else { sorted = false; break }
                previous = key
            }
            if sorted { return entries }
            return entries.sorted {
                guard case .int(let left) = $0.key,
                      case .int(let right) = $1.key
                else { return false }
                return left < right
            }
        }
    case .bool:
        if entries.allSatisfy({
            if case .bool = $0.key { return true }
            return false
        }) {
            return entries.sorted {
                guard case .bool(let left) = $0.key,
                      case .bool(let right) = $1.key
                else { return false }
                return !left && right
            }
        }
    default:
        break
    }
    // Tuple keys (a function's position domain): the
    // structural order is the sort-key order (see
    // `scalarTupleOrder`), so no key strings are built
    // and an already sorted domain returns as-is.
    // Building a sort key per tuple key per dictionary
    // comparison was GameOfLife's largest single cost.
    if entries.indices.allSatisfy({
        isScalarTuple(entries[$0].key)
    }) {
        var sorted = true
        for index in entries.indices.dropFirst()
        where scalarTupleOrder(
            entries[index - 1].key,
            entries[index].key) == 1 {
            sorted = false
            break
        }
        if sorted { return entries }
        return entries.indices.sorted {
            scalarTupleOrder(
                entries[$0].key, entries[$1].key) == -1
        }.map { entries[$0] }
    }
    return entries
        .map { (key: setElementSortKey($0.key), entry: $0) }
        .sorted { $0.key < $1.key }
        .map(\.entry)
}
