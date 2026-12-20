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

    var swiftName: String {
        switch self {
        case .int: return "Int"
        case .bool: return "Bool"
        case .string: return "String"
        case .enumeration(let name, _): return name
        case .dictionary(let key, let value, _):
            return "[\(key.swiftName): \(value.swiftName)]"
        case .optional(let wrapped): return "\(wrapped.swiftName)?"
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
        case .dictionary:
            // Dictionary parameters are rejected during analysis; a
            // dictionary domain would be the product of its values.
            return []
        case .optional(let wrapped):
            // As in tla-ts, a union with null adds null (first).
            return [.optional(nil)] + wrapped.domain.map { .optional($0) }
        }
    }

    /// The domain as a TLA+ set, for the `\E` in `Next`.
    var tlaDomain: String {
        switch self {
        case .int: return "-3..3"
        case .bool: return "BOOLEAN"
        case .string: return "{\"\", \"a\", \"b\"}"
        case .enumeration(_, let cases):
            // As tla-ts prints a literal union: {"red", "green"}.
            let quoted = cases.map { "\"" + $0 + "\"" }.joined(separator: ", ")
            return "{" + quoted + "}"
        case .dictionary:
            return "{}"
        case .optional(let wrapped):
            switch wrapped {
            case .int: return "{Null} \\cup -3..3"
            case .bool: return "{Null} \\cup BOOLEAN"
            case .string: return "{Null, \"\", \"a\", \"b\"}"
            case .enumeration(_, let cases):
                let quoted = cases.map { "\"" + $0 + "\"" }.joined(separator: ", ")
                return "{Null, " + quoted + "}"
            case .dictionary, .optional:
                return "{Null}"
            }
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

enum BinaryOperator: Equatable, Sendable {
    case add, subtract, multiply
    case less, lessOrEqual, greater, greaterOrEqual
    case equal, notEqual
    case and, or

    var precedence: Int {
        switch self {
        case .or: return 1
        case .and: return 2
        case .equal, .notEqual: return 3
        case .less, .lessOrEqual, .greater, .greaterOrEqual: return 4
        case .add, .subtract: return 5
        case .multiply: return 6
        }
    }

    var tlaSymbol: String {
        switch self {
        case .add: return "+"
        case .subtract: return "-"
        case .multiply: return "*"
        case .less: return "<"
        case .lessOrEqual: return "<="
        case .greater: return ">"
        case .greaterOrEqual: return ">="
        case .equal: return "="
        case .notEqual: return "/="
        case .and: return "/\\"
        case .or: return "\\/"
        }
    }
}

enum UnaryOperator: Equatable, Sendable {
    case not
    case negate
}

struct Expr: Equatable, Sendable {
    indirect enum Kind: Equatable, Sendable {
        case literal(Value)
        case identifier(String)
        /// `.alice` (typeName nil) or `Account.alice`. Resolved to an enum
        /// literal during analysis, where the expected type is known.
        case memberAccess(typeName: String?, caseName: String)
        case unary(UnaryOperator, Expr)
        case binary(BinaryOperator, Expr, Expr)
        case dictionaryLiteral([DictionaryLiteralEntry])
        /// `balances[from]`. The dictionary is total over its key domain,
        /// so this reads the value type, not an Optional (a documented
        /// deviation from Swift).
        case index(base: Expr, key: Expr)
        /// `[balances EXCEPT ![from] = value]`, built by analysis from a
        /// subscript assignment; not written in source.
        case dictionaryUpdate(base: Expr, key: Expr, value: Expr)
        case nilLiteral
        /// `pending ?? 0`.
        case coalesce(Expr, Expr)
        /// The unwrapped value bound by `if let` / `guard let`; built by
        /// analysis, not written in source.
        case unwrap(Expr)
    }

    let kind: Kind
    let line: Int

    init(_ kind: Kind, line: Int) {
        self.kind = kind
        self.line = line
    }
}

struct DictionaryLiteralEntry: Equatable, Sendable {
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
}

struct VariableDecl: Equatable, Sendable {
    let name: String
    let annotation: TypeAnnotation?
    let initial: Expr
    let line: Int
}

struct ConstantDecl: Equatable, Sendable {
    let name: String
    let annotation: TypeAnnotation?
    let value: Expr
    let line: Int
}

/// One action parameter. `label` is the external argument label (`nil` for
/// `_ amount`); `name` is the identifier used in the body and in TLA+.
struct ParameterDecl: Equatable, Sendable {
    let label: String?
    let name: String
    let annotation: TypeAnnotation
    let line: Int
}

/// A top-level `enum` declaration. `unsupported` records a raw type, raw
/// values, or associated values so analysis can reject them as a semantic
/// error with a precise message.
struct EnumDecl: Equatable, Sendable {
    let name: String
    let cases: [String]
    let unsupported: String?
    let line: Int
}

struct FunctionDecl: Equatable, Sendable {
    let name: String
    let parameters: [ParameterDecl]
    let returnsBool: Bool
    let body: [Stmt]
    let line: Int
}

struct Model: Equatable, Sendable {
    var enums: [EnumDecl] = []
    var variables: [VariableDecl] = []
    var constants: [ConstantDecl] = []
    var functions: [FunctionDecl] = []
}
