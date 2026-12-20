enum ValueType: Equatable, Sendable {
    case int
    case bool
    case string

    var swiftName: String {
        switch self {
        case .int: return "Int"
        case .bool: return "Bool"
        case .string: return "String"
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
        }
    }

    /// The domain as a TLA+ set, for the `\E` in `Next`.
    var tlaDomain: String {
        switch self {
        case .int: return "-3..3"
        case .bool: return "BOOLEAN"
        case .string: return "{\"\", \"a\", \"b\"}"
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
        case unary(UnaryOperator, Expr)
        case binary(BinaryOperator, Expr, Expr)
    }

    let kind: Kind
    let line: Int

    init(_ kind: Kind, line: Int) {
        self.kind = kind
        self.line = line
    }
}

struct Stmt: Equatable, Sendable {
    indirect enum Kind: Equatable, Sendable {
        case assign(name: String, value: Expr)
        case ifElse(condition: Expr, thenBody: [Stmt], elseBody: [Stmt])
        case guardElse(conditions: [Expr], elseBody: [Stmt])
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

struct VariableDecl: Equatable, Sendable {
    let name: String
    let annotation: ValueType?
    let initial: Expr
    let line: Int
}

struct ConstantDecl: Equatable, Sendable {
    let name: String
    let annotation: ValueType?
    let value: Expr
    let line: Int
}

/// One action parameter. `label` is the external argument label (`nil` for
/// `_ amount`); `name` is the identifier used in the body and in TLA+.
struct ParameterDecl: Equatable, Sendable {
    let label: String?
    let name: String
    let type: ValueType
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
    var variables: [VariableDecl] = []
    var constants: [ConstantDecl] = []
    var functions: [FunctionDecl] = []
}
