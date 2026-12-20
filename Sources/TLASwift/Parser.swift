struct Parser {
    private let tokens: [Token]
    private var index = 0

    init(tokens: [Token]) {
        self.tokens = tokens
    }

    private var current: Token {
        tokens[min(index, tokens.count - 1)]
    }

    private func peek(_ offset: Int) -> Token {
        tokens[min(index + offset, tokens.count - 1)]
    }

    private mutating func advance() -> Token {
        defer { index += 1 }
        return current
    }

    private func isSymbol(_ symbol: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .symbol(symbol)
    }

    private func isKeyword(_ keyword: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .identifier(keyword)
    }

    private mutating func expectSymbol(_ symbol: String) throws(TLAError) {
        guard isSymbol(symbol) else {
            throw TLAError.parse(
                line: current.line,
                message: "expected '\(symbol)', found \(current.description)"
            )
        }
        index += 1
    }

    private mutating func expectIdentifier(what: String) throws(TLAError) -> (name: String, line: Int) {
        guard case .identifier(let name) = current.kind else {
            throw TLAError.parse(
                line: current.line,
                message: "expected \(what), found \(current.description)"
            )
        }
        let line = current.line
        index += 1
        return (name, line)
    }

    mutating func parseModel() throws(TLAError) -> Model {
        var model = Model()
        while current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
            } else if isKeyword("enum") {
                model.enums.append(try parseEnum())
            } else if isKeyword("var") {
                model.variables.append(try parseVariable())
            } else if isKeyword("let") {
                model.constants.append(try parseConstant())
            } else if isKeyword("func") {
                model.functions.append(try parseFunction())
            } else {
                throw TLAError.parse(
                    line: current.line,
                    message: "expected 'enum', 'var', 'let', or 'func' at top level, found \(current.description). "
                        + "Only top-level enums, state, constants, actions, and invariants are supported yet."
                )
            }
        }
        return model
    }

    /// The annotation as written. Whether it names Int / Bool / String or
    /// a model enum is decided during analysis, so declarations may appear
    /// in any order.
    private mutating func parseAnnotation() throws(TLAError) -> TypeAnnotation? {
        guard isSymbol(":") else { return nil }
        index += 1
        return try parseType()
    }

    /// `Int`, `Account`, `Int?`, `[Account: Int]`, `[Int]`,
    /// `Set<Account>`, `Optional<Int>`.
    private mutating func parseType() throws(TLAError) -> TypeAnnotation {
        let base: TypeAnnotation
        if isSymbol("[") {
            index += 1
            let first = try parseType()
            if isSymbol(":") {
                index += 1
                let value = try parseType()
                try expectSymbol("]")
                base = .dictionary(key: first, value: value)
            } else {
                try expectSymbol("]")
                base = .array(element: first)
            }
        } else {
            let (name, _) = try expectIdentifier(what: "a type name")
            if isSymbol("<"), ["Optional", "Array", "Set"].contains(name) {
                index += 1
                let wrapped = try parseType()
                try expectSymbol(">")
                switch name {
                case "Optional": base = .optional(wrapped)
                case "Array": base = .array(element: wrapped)
                default: base = .set(element: wrapped)
                }
            } else {
                base = .named(name)
            }
        }
        if isSymbol("?") {
            index += 1
            return .optional(base)
        }
        return base
    }

    /// `enum Account { case alice, bob }`, several `case` lines allowed.
    /// A raw type (`enum E: String`), raw values (`case a = "a"`), and
    /// associated values (`case deposit(amount: Int)`) are recorded in
    /// `unsupported` so analysis rejects them as a semantic error.
    /// `CaseIterable` conformance is accepted and ignored: the domain is
    /// the cases either way.
    private mutating func parseEnum() throws(TLAError) -> EnumDecl {
        let line = advance().line // enum
        let (name, _) = try expectIdentifier(what: "an enum name")
        var unsupported: String?
        if isSymbol(":") {
            index += 1
            while true {
                let (inherited, _) = try expectIdentifier(what: "an inherited type")
                if inherited != "CaseIterable", unsupported == nil {
                    unsupported = "enum '\(name)' has raw type '\(inherited)'; "
                        + "raw values are not supported yet"
                }
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("{")
        var cases: [String] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
                continue
            }
            guard isKeyword("case") else {
                throw TLAError.parse(
                    line: current.line,
                    message: "only 'case' declarations are supported in an enum, "
                        + "found \(current.description)"
                )
            }
            index += 1
            while true {
                let (caseName, _) = try expectIdentifier(what: "a case name")
                cases.append(caseName)
                if isSymbol("(") {
                    if unsupported == nil {
                        unsupported = "enum case '\(caseName)' has associated values; "
                            + "associated values are not supported yet"
                    }
                    try skipBalancedParentheses()
                }
                if isSymbol("=") {
                    if unsupported == nil {
                        unsupported = "enum case '\(caseName)' has a raw value; "
                            + "raw values are not supported yet"
                    }
                    index += 1
                    _ = try parseUnary()
                }
                if isSymbol(",") { index += 1 } else { break }
            }
        }
        try expectSymbol("}")
        return EnumDecl(name: name, cases: cases, unsupported: unsupported, line: line)
    }

    private mutating func skipBalancedParentheses() throws(TLAError) {
        var depth = 0
        while current.kind != .endOfFile {
            if isSymbol("(") { depth += 1 }
            if isSymbol(")") {
                depth -= 1
                index += 1
                if depth == 0 { return }
                continue
            }
            index += 1
        }
        throw TLAError.parse(line: current.line, message: "unterminated '(' in enum case")
    }

    private mutating func parseVariable() throws(TLAError) -> VariableDecl {
        let line = advance().line // var
        let (name, _) = try expectIdentifier(what: "a variable name")
        let annotation = try parseAnnotation()
        try expectSymbol("=")
        let initial = try parseExpression()
        return VariableDecl(name: name, annotation: annotation, initial: initial, line: line)
    }

    private mutating func parseConstant() throws(TLAError) -> ConstantDecl {
        let line = advance().line // let
        let (name, _) = try expectIdentifier(what: "a constant name")
        let annotation = try parseAnnotation()
        try expectSymbol("=")
        let value = try parseExpression()
        return ConstantDecl(name: name, annotation: annotation, value: value, line: line)
    }

    private mutating func parseFunction() throws(TLAError) -> FunctionDecl {
        let line = advance().line // func
        let (name, _) = try expectIdentifier(what: "a function name")
        try expectSymbol("(")
        let parameters = try parseParameters()
        try expectSymbol(")")
        var returnsBool = false
        if isSymbol("->") {
            index += 1
            let (typeName, typeLine) = try expectIdentifier(what: "a return type")
            guard typeName == "Bool" else {
                throw TLAError.parse(
                    line: typeLine,
                    message: "only '-> Bool' invariants are supported yet, found '-> \(typeName)'"
                )
            }
            returnsBool = true
        }
        try expectSymbol("{")
        let body = try parseStatements()
        try expectSymbol("}")
        return FunctionDecl(
            name: name,
            parameters: parameters,
            returnsBool: returnsBool,
            body: body,
            line: line
        )
    }

    /// `amount: Int`, `_ amount: Int`, and `by amount: Int`. The type
    /// annotation is required: a parameter's finite domain comes from its
    /// type. Default values are rejected for the same reason.
    private mutating func parseParameters() throws(TLAError) -> [ParameterDecl] {
        var parameters: [ParameterDecl] = []
        while !isSymbol(")"), current.kind != .endOfFile {
            let (first, line) = try expectIdentifier(what: "a parameter name")
            var label: String? = first == "_" ? nil : first
            var name = first
            if !isSymbol(":") {
                // Two names: external label (or `_`) then internal name.
                let (internalName, _) = try expectIdentifier(what: "a parameter name")
                name = internalName
                if first != "_" { label = first }
            } else if first == "_" {
                throw TLAError.parse(
                    line: line,
                    message: "'_' alone is not a parameter name; write '_ amount: Int'"
                )
            }
            guard isSymbol(":") else {
                throw TLAError.parse(
                    line: current.line,
                    message: "parameter '\(name)' needs a type annotation "
                        + "(Int, Bool, String, or an enum); its domain comes from the type"
                )
            }
            index += 1
            let annotation = try parseType()
            if isSymbol("=") {
                throw TLAError.parse(
                    line: current.line,
                    message: "default parameter values are not supported; "
                        + "the type already says which values a caller may pass"
                )
            }
            parameters.append(ParameterDecl(label: label, name: name, annotation: annotation, line: line))
            if isSymbol(",") {
                index += 1
            } else {
                break
            }
        }
        return parameters
    }

    private mutating func parseStatements(
        stopAtCaseLabels: Bool = false
    ) throws(TLAError) -> [Stmt] {
        var statements: [Stmt] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if stopAtCaseLabels, isKeyword("case") || isKeyword("default") {
                break
            }
            if isSymbol(";") {
                index += 1
            } else {
                statements.append(try parseStatement())
            }
        }
        return statements
    }

    private mutating func parseStatement() throws(TLAError) -> Stmt {
        let line = current.line
        if isKeyword("if") {
            index += 1
            if isKeyword("let") {
                index += 1
                let (name, _) = try expectIdentifier(what: "a binding name after 'if let'")
                guard isSymbol("=") else {
                    throw TLAError.parse(
                        line: current.line,
                        message: "'if let \(name)' shorthand is not supported; "
                            + "write 'if let value = \(name)'"
                    )
                }
                index += 1
                let value = try parseExpression()
                try expectSymbol("{")
                let thenBody = try parseStatements()
                try expectSymbol("}")
                var elseBody: [Stmt] = []
                if isKeyword("else") {
                    index += 1
                    try expectSymbol("{")
                    elseBody = try parseStatements()
                    try expectSymbol("}")
                }
                return Stmt(
                    .ifLet(name: name, value: value, thenBody: thenBody, elseBody: elseBody),
                    line: line
                )
            }
            let condition = try parseExpression()
            try expectSymbol("{")
            let thenBody = try parseStatements()
            try expectSymbol("}")
            var elseBody: [Stmt] = []
            if isKeyword("else") {
                index += 1
                if isKeyword("if") {
                    elseBody = [try parseStatement()]
                } else {
                    try expectSymbol("{")
                    elseBody = try parseStatements()
                    try expectSymbol("}")
                }
            }
            return Stmt(.ifElse(condition: condition, thenBody: thenBody, elseBody: elseBody), line: line)
        }
        if isKeyword("guard") {
            index += 1
            if isKeyword("let") {
                index += 1
                let (name, _) = try expectIdentifier(what: "a binding name after 'guard let'")
                guard isSymbol("=") else {
                    throw TLAError.parse(
                        line: current.line,
                        message: "'guard let \(name)' shorthand is not supported; "
                            + "write 'guard let value = \(name) else { return }'"
                    )
                }
                index += 1
                let value = try parseExpression()
                guard isKeyword("else") else {
                    throw TLAError.parse(
                        line: current.line,
                        message: "expected 'else' after 'guard let' binding, found \(current.description)"
                    )
                }
                index += 1
                try expectSymbol("{")
                let elseBody = try parseStatements()
                try expectSymbol("}")
                return Stmt(.guardLet(name: name, value: value, elseBody: elseBody), line: line)
            }
            if isKeyword("var") {
                throw TLAError.parse(
                    line: line,
                    message: "'guard var' is not supported; use 'guard let'"
                )
            }
            var conditions = [try parseExpression()]
            while isSymbol(",") {
                index += 1
                conditions.append(try parseExpression())
            }
            guard isKeyword("else") else {
                throw TLAError.parse(
                    line: current.line,
                    message: "expected 'else' after 'guard' condition, found \(current.description)"
                )
            }
            index += 1
            try expectSymbol("{")
            let elseBody = try parseStatements()
            try expectSymbol("}")
            return Stmt(.guardElse(conditions: conditions, elseBody: elseBody), line: line)
        }
        if isKeyword("switch") {
            return try parseSwitch()
        }
        if isKeyword("fallthrough") {
            throw TLAError.parse(
                line: line,
                message: "'fallthrough' is not supported; repeat the statements "
                    + "or combine the cases ('case .alice, .bob:')"
            )
        }
        if isKeyword("break") {
            throw TLAError.parse(
                line: line,
                message: "'break' is not supported yet; a switch case ends at the next case"
            )
        }
        if isKeyword("return") {
            index += 1
            // A bare `return` ends the statement: `}`/`;`/end of file, or
            // the next statement on a following line.
            if isSymbol("}") || isSymbol(";") || current.kind == .endOfFile
                || current.line != line {
                return Stmt(.returnVoid, line: line)
            }
            let value = try parseExpression()
            return Stmt(.returnValue(value), line: line)
        }
        if case .identifier(let name) = current.kind, isSymbol("[", at: 1),
           let operatorOffset = subscriptAssignmentOperatorOffset() {
            let operatorSymbol: String
            if case .symbol(let symbol) = peek(operatorOffset).kind {
                operatorSymbol = symbol
            } else {
                operatorSymbol = "="
            }
            index += 2 // name and '['
            let key = try parseExpression()
            try expectSymbol("]")
            index += 1 // assignment operator
            let value = try parseExpression()
            let assigned: Expr
            switch operatorSymbol {
            case "+=", "-=":
                assigned = Expr(
                    .binary(
                        operatorSymbol == "+=" ? .add : .subtract,
                        Expr(.index(base: Expr(.identifier(name), line: line), key: key), line: line),
                        value
                    ),
                    line: line
                )
            default:
                assigned = value
            }
            return Stmt(.assignIndex(name: name, key: key, value: assigned), line: line)
        }
        if case .identifier(let name) = current.kind,
           isSymbol("=", at: 1) || isSymbol("+=", at: 1) || isSymbol("-=", at: 1) {
            let operatorSymbol: String
            if case .symbol(let symbol) = peek(1).kind {
                operatorSymbol = symbol
            } else {
                operatorSymbol = "="
            }
            index += 2
            let value = try parseExpression()
            let assigned: Expr
            switch operatorSymbol {
            case "+=":
                assigned = Expr(
                    .binary(.add, Expr(.identifier(name), line: line), value),
                    line: line
                )
            case "-=":
                assigned = Expr(
                    .binary(.subtract, Expr(.identifier(name), line: line), value),
                    line: line
                )
            default:
                assigned = value
            }
            return Stmt(.assign(name: name, value: assigned), line: line)
        }
        let expression = try parseExpression()
        return Stmt(.expression(expression), line: line)
    }

    /// If the statement is `name[key] = ...` (or `+=` / `-=`), the offset
    /// of the assignment operator token; nil otherwise. Scans to the
    /// matching `]` so a subscript read is not mistaken for a write.
    private func subscriptAssignmentOperatorOffset() -> Int? {
        var depth = 0
        var offset = 1
        while true {
            let token = peek(offset)
            if token.kind == .endOfFile { return nil }
            if token.kind == .symbol("[") { depth += 1 }
            if token.kind == .symbol("]") {
                depth -= 1
                if depth == 0 {
                    let next = peek(offset + 1)
                    if next.kind == .symbol("=") || next.kind == .symbol("+=")
                        || next.kind == .symbol("-=") {
                        return offset + 1
                    }
                    return nil
                }
            }
            offset += 1
        }
    }

    /// `switch subject { case pattern, pattern: ... default: ... }`.
    /// Patterns are expressions here; analysis restricts them to literals,
    /// enum cases, and constants, and checks exhaustiveness.
    private mutating func parseSwitch() throws(TLAError) -> Stmt {
        let line = advance().line // switch
        let subject = try parseExpression()
        try expectSymbol("{")
        var cases: [SwitchCase] = []
        while !isSymbol("}"), current.kind != .endOfFile {
            if isSymbol(";") {
                index += 1
            } else if isKeyword("case") {
                let caseLine = advance().line
                if isKeyword("let") || isKeyword("var") {
                    throw TLAError.parse(
                        line: caseLine,
                        message: "value-binding switch patterns ('case let value') "
                            + "are not supported yet"
                    )
                }
                var patterns = [try parseExpression()]
                while isSymbol(",") {
                    index += 1
                    patterns.append(try parseExpression())
                }
                if isKeyword("where") {
                    throw TLAError.parse(
                        line: current.line,
                        message: "'where' clauses in switch cases are not supported yet; "
                            + "use a 'guard' inside the case instead"
                    )
                }
                try expectSymbol(":")
                let body = try parseStatements(stopAtCaseLabels: true)
                cases.append(SwitchCase(patterns: patterns, body: body, line: caseLine))
            } else if isKeyword("default") {
                let caseLine = advance().line
                try expectSymbol(":")
                let body = try parseStatements(stopAtCaseLabels: true)
                cases.append(SwitchCase(patterns: nil, body: body, line: caseLine))
            } else {
                throw TLAError.parse(
                    line: current.line,
                    message: "expected 'case' or 'default' in switch, found \(current.description)"
                )
            }
        }
        try expectSymbol("}")
        guard !cases.isEmpty else {
            throw TLAError.parse(line: line, message: "'switch' must have at least one case")
        }
        return Stmt(.switchStmt(subject: subject, cases: cases), line: line)
    }

    private mutating func parseExpression() throws(TLAError) -> Expr {
        let left = try parseBinary(minimumPrecedence: 1)
        if isSymbol("??") {
            let line = current.line
            index += 1
            let right = try parseExpression()
            return Expr(.coalesce(left, right), line: line)
        }
        return left
    }

    private mutating func parseBinary(minimumPrecedence: Int) throws(TLAError) -> Expr {
        var left = try parseUnary()
        while let binaryOperator = currentBinaryOperator(),
              binaryOperator.precedence >= minimumPrecedence {
            let line = current.line
            index += 1
            let right = try parseBinary(minimumPrecedence: binaryOperator.precedence + 1)
            left = Expr(.binary(binaryOperator, left, right), line: line)
        }
        return left
    }

    private func currentBinaryOperator() -> BinaryOperator? {
        guard case .symbol(let symbol) = current.kind else { return nil }
        switch symbol {
        case "+": return .add
        case "-": return .subtract
        case "*": return .multiply
        case "<": return .less
        case "<=": return .lessOrEqual
        case ">": return .greater
        case ">=": return .greaterOrEqual
        case "==": return .equal
        case "!=": return .notEqual
        case "&&": return .and
        case "||": return .or
        default: return nil
        }
    }

    private mutating func parseUnary() throws(TLAError) -> Expr {
        let line = current.line
        if isSymbol("!") {
            index += 1
            return Expr(.unary(.not, try parseUnary()), line: line)
        }
        if isSymbol("-") {
            index += 1
            return Expr(.unary(.negate, try parseUnary()), line: line)
        }
        return try parsePrimary()
    }

    private mutating func parsePrimary() throws(TLAError) -> Expr {
        let token = advance()
        switch token.kind {
        case .intLiteral(let value):
            return Expr(.literal(.int(value)), line: token.line)
        case .stringLiteral(let value):
            return Expr(.literal(.string(value)), line: token.line)
        case .identifier("nil"):
            return Expr(.nilLiteral, line: token.line)
        case .identifier("true"):
            return Expr(.literal(.bool(true)), line: token.line)
        case .identifier("false"):
            return Expr(.literal(.bool(false)), line: token.line)
        case .identifier(let name):
            if isSymbol(".") {
                // `Account.alice` is an enum case; `queue.count`,
                // `queue.append(x)` are members of a value. The member
                // names and call shape decide, since the parser does not
                // know which identifiers are enum types.
                let memberName: String?
                if case .identifier(let candidate) = peek(1).kind {
                    memberName = candidate
                } else {
                    memberName = nil
                }
                let isValueMember = memberName.map {
                    ["count", "isEmpty", "first"].contains($0)
                } ?? false
                if !isValueMember, !isSymbol("(", at: 2) {
                    index += 1
                    let (caseName, _) = try expectIdentifier(what: "a case name after '.'")
                    return try parsePostfix(
                        Expr(.memberAccess(typeName: name, caseName: caseName), line: token.line)
                    )
                }
            }
            return try parsePostfix(Expr(.identifier(name), line: token.line))
        case .symbol("."):
            let (caseName, _) = try expectIdentifier(what: "a case name after '.'")
            return Expr(.memberAccess(typeName: nil, caseName: caseName), line: token.line)
        case .symbol("("):
            let expression = try parseExpression()
            try expectSymbol(")")
            return try parsePostfix(expression)
        case .symbol("["):
            return try parseBracketLiteral(line: token.line)
        default:
            throw TLAError.parse(
                line: token.line,
                message: "expected an expression, found \(token.description)"
            )
        }
    }

    /// Subscript reads and collection members after a primary:
    /// `balances[from]`, `queue.count`, `seen.contains(x)`. A postfix `!`
    /// is force unwrap, which a model must not do (it would crash).
    private mutating func parsePostfix(_ base: Expr) throws(TLAError) -> Expr {
        var result = base
        while true {
            if isSymbol("[") {
                let line = current.line
                index += 1
                let key = try parseExpression()
                try expectSymbol("]")
                result = Expr(.index(base: result, key: key), line: line)
            } else if isSymbol(".") {
                let line = current.line
                index += 1
                let (member, _) = try expectIdentifier(what: "a member name after '.'")
                if isSymbol("(") {
                    index += 1
                    var arguments: [Expr] = []
                    if !isSymbol(")") {
                        arguments.append(try parseExpression())
                        while isSymbol(",") {
                            index += 1
                            arguments.append(try parseExpression())
                        }
                    }
                    try expectSymbol(")")
                    result = Expr(
                        .call(base: result, method: member, arguments: arguments),
                        line: line
                    )
                } else {
                    result = Expr(.member(base: result, name: member), line: line)
                }
            } else if isSymbol("!") {
                throw TLAError.parse(
                    line: current.line,
                    message: "force unwrap '!' is not supported; a model must not crash. "
                        + "Use 'if let' / 'guard let' or '??' instead"
                )
            } else {
                return result
            }
        }
    }

    /// `[.alice: 2, .bob: 2]` / `[:]` (dictionary) or `[1, 2]` / `[]`
    /// (array; also a set literal where a set is expected).
    private mutating func parseBracketLiteral(line: Int) throws(TLAError) -> Expr {
        if isSymbol(":") {
            index += 1
            try expectSymbol("]")
            return Expr(.dictionaryLiteral([]), line: line)
        }
        if isSymbol("]") {
            index += 1
            return try parsePostfix(Expr(.arrayLiteral([]), line: line))
        }
        let first = try parseExpression()
        if isSymbol(":") {
            var entries: [DictionaryLiteralEntry] = []
            var key = first
            while true {
                try expectSymbol(":")
                let value = try parseExpression()
                entries.append(DictionaryLiteralEntry(key: key, value: value))
                if isSymbol(",") {
                    index += 1
                    if isSymbol("]") { break }
                    key = try parseExpression()
                } else {
                    break
                }
            }
            try expectSymbol("]")
            return try parsePostfix(Expr(.dictionaryLiteral(entries), line: line))
        }
        var elements = [first]
        while isSymbol(",") {
            index += 1
            if isSymbol("]") { break }
            elements.append(try parseExpression())
        }
        try expectSymbol("]")
        return try parsePostfix(Expr(.arrayLiteral(elements), line: line))
    }
}
