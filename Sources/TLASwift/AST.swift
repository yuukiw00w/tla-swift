/// One field of a record view's type, in declaration order.
struct RecordFieldType: Equatable, Sendable {
    let name: String
    /// Nil when the field expression's type does not infer
    /// (a bare `nil`, an empty collection literal): the field
    /// still projects, and reading it stays untyped rather
    /// than acquiring a guessed type.
    let type: ValueType?
}

indirect enum ValueType: Equatable, Sendable {
    case int
    case bool
    case string
    /// A model `enum` type; the domain is exactly its cases. This is the
    /// Swift analogue of a tla-ts literal union, and how a parameter
    /// domain is narrowed in the source frontend.
    case enumeration(name: String, cases: [String])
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
    /// type, read as `view.count`. Only a view operator has
    /// this type; it is never a variable's or a parameter's.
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
        case .record: return "[String: Any]"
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
            return cases.map { .enumeration(typeName: name, caseName: $0) }
        case .dictionary, .record:
            // Dictionary parameters are rejected during analysis; a
            // dictionary domain would be the product of its values.
            // A record view is an operator, never a parameter.
            return []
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
        case .enumeration(_, let cases): return cases.count
        case .dictionary, .record: return 0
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
            // As tla-ts prints a literal union: {"red", "green"}.
            // A `@symmetric` enum's cases are model values instead.
            if symmetric.contains(name) {
                return "{" + cases.joined(separator: ", ") + "}"
            }
            let quoted = cases.map { "\"" + $0 + "\"" }.joined(separator: ", ")
            return "{" + quoted + "}"
        case .dictionary, .record:
            return "{}"
        case .optional(let wrapped):
            switch wrapped {
            case .int: return "{Null} \\cup -3..3"
            case .bool: return "{Null} \\cup BOOLEAN"
            case .string: return "{Null, \"\", \"a\", \"b\"}"
            case .enumeration(let name, let cases):
                if symmetric.contains(name) {
                    return "{Null, " + cases.joined(separator: ", ") + "}"
                }
                let quoted = cases.map { "\"" + $0 + "\"" }.joined(separator: ", ")
                return "{Null, " + quoted + "}"
            case .dictionary, .optional, .array, .set, .record:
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

    init?(swiftName: String) {
        switch swiftName {
        case "Int": self = .int
        case "Bool": self = .bool
        case "String": self = .string
        default: return nil
        }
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

struct Expr: Equatable, Hashable, Sendable {
    enum Kind: Equatable, Hashable, Sendable {
        case literal(Value)
        case identifier(String)
        /// `.alice` (typeName nil) or `Account.alice`. Resolved to an enum
        /// literal during analysis, where the expected type is known.
        case memberAccess(typeName: String?, caseName: String)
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
    }

    let kind: Kind
    let line: Int
    /// The interned id of the name this expression reads, for
    /// `.identifier` and `.functionCall`; -1 otherwise.
    /// Computed once at construction so evaluation looks the
    /// name up by integer id and never hashes the string
    /// (see Interning.swift). Derived from the name alone, so
    /// equality is unaffected: equal names intern to equal ids.
    let nameID: Int

    init(_ kind: Kind, line: Int) {
        self.kind = kind
        self.line = line
        switch kind {
        case .identifier(let name), .functionCall(let name, _):
            nameID = NameInterner.id(for: name)
        default:
            nameID = -1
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
    var tupleNames: [String]? = nil

    init(name: String, domain: Expr, tupleNames: [String]? = nil) {
        self.name = name
        nameID = NameInterner.id(for: name)
        self.domain = domain
        self.tupleNames = tupleNames
    }

    var boundNames: [String] { tupleNames ?? [name] }

    /// The interned ids of `boundNames`, in the same order.
    var boundNameIDs: [Int] {
        tupleNames?.map { NameInterner.id(for: $0) } ?? [nameID]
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
    let parameters: [String]
    let value: Expr
    /// Operator parameters by name, with their arities:
    /// `LET Apply(f(_)) == ... IN ...`.
    var operatorParameters: [String: Int] = [:]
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
    }

    let kind: Kind
    let line: Int

    init(_ kind: Kind, line: Int) {
        self.kind = kind
        self.line = line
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

/// One `case` of a switch; `patterns` is nil for `default`.
struct SwitchCase: Equatable, Sendable {
    let patterns: [Expr]?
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
    /// `(count: Int, balance: Int)`: only the `before` parameter of an
    /// `@always` / `@actionConstraint` predicate, naming the state
    /// variables read from before the step, as tla-ts's
    /// `(before: { count: number })`. Anywhere else it is a semantic
    /// error.
    case tuple([TupleField])
}

struct TupleField: Equatable, Sendable {
    let label: String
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

/// An `enum` declaration, at top level or nested in the model
/// struct. `unsupported` records a raw type, raw values, or
/// associated values so analysis can reject them as a semantic
/// error with a precise message. The IR names enums flatly
/// (`name` is the identity, so a nested `Phase` and a top-level
/// `Phase` collide); `parentName` only records the struct a
/// nested enum was declared in, so the qualified spelling
/// (`Job.Phase`) resolves to the same declaration.
struct EnumDecl: Equatable, Sendable {
    let name: String
    let cases: [String]
    let unsupported: String?
    let line: Int
    var tags: [DeclTag] = []
    var parentName: String? = nil

    /// `Job.Phase` for a nested enum, `Phase` at top level.
    var qualifiedName: String {
        parentName.map { "\($0).\(name)" } ?? name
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
}

/// A set's elements deduplicated and in canonical order, so two states
/// that differ only in insertion order are the same state.
func canonicalSetElements(_ elements: [Value]) -> [Value] {
    // Scalar fast path: a set of one scalar kind sorts by the
    // scalar itself, which is exactly the sort-key order, so no
    // key strings are built. This is the common state-value
    // shape (a set of model values, seats, or phase names), and
    // building padded sort keys for it dominated set union.
    if elements.count > 1, let first = elements.first {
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
    // Structural dedup first (hashable, linear); the valuesEqual
    // pass then only merges cross-representation duplicates
    // (a tuple and the equal function), which are rare and few.
    var seen: Set<Value> = []
    var unique: [Value] = []
    for element in elements where seen.insert(element).inserted {
        unique.append(element)
    }
    if unique.count > 1,
       unique.contains(where: {
           if case .dictionary = $0 { return true }
           if case .array = $0 { return true }
           return false
       }) {
        var merged: [Value] = []
        for element in unique where !merged.contains(where: {
            valuesEqual($0, element)
        }) {
            merged.append(element)
        }
        unique = merged
    }
    // Decorate-sort: each sort key is a built string, so compute
    // it once per element, not once per comparison. An already
    // canonical set (the common case for state values) returns
    // as-is.
    let keyed = unique.map { (key: setElementSortKey($0), value: $0) }
    if zip(keyed, keyed.dropFirst()).allSatisfy({ $0.key < $1.key }) {
        return unique
    }
    return keyed.sorted { $0.key < $1.key }.map(\.value)
}

func setElementSortKey(_ value: Value) -> String {
    switch value {
    case .bool(let bool): return "0\(bool ? 1 : 0)"
    case .int(let int):
        // Sign bucket plus zero-padded magnitude, so numeric order
        // survives string comparison.
        let magnitude = String(int.magnitude)
        let padded = String(repeating: "0", count: max(0, 20 - magnitude.count)) + magnitude
        return int < 0 ? "10" + padded.map { String(9 - Int(String($0))!) }.joined()
            : "11" + padded
    case .string(let string): return "2\(string)"
    case .enumeration(let typeName, let caseName): return "3\(typeName).\(caseName)"
    case .optional(let wrapped): return wrapped.map { "4" + setElementSortKey($0) } ?? "4"
    case .modelValue(let name): return "45\(name)"
    case .infiniteSet(let set):
        // TLC's value order puts Nat before Int.
        switch set {
        case .nat: return "460"
        case .int: return "461"
        case .string: return "462"
        default: return "463\(set)"
        }
    case .set(let elements):
        // TLC's normalized order compares sets by size first.
        let size = String(elements.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        return "5" + paddedSize
            + elements.map(setElementSortKey).joined(separator: ",")
    case .array(let elements):
        // TLC's normalized order compares tuples by length first.
        let size = String(elements.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        return "6" + paddedSize
            + elements.map(setElementSortKey).joined(separator: ",")
    case .dictionary(let entries):
        let size = String(entries.count)
        let paddedSize = String(
            repeating: "0", count: max(0, 10 - size.count)) + size
        let body = entries
            .sorted { setElementSortKey($0.key) < setElementSortKey($1.key) }
            .map { setElementSortKey($0.key) + ":" + setElementSortKey($0.value) }
            .joined(separator: ",")
        return "7" + paddedSize + body
    }
}
