/// A TLA+ module as parsed: declarations and definitions over the
/// common IR expression language. Lowering (TLALowering.swift) turns
/// this into an `AnalyzedModel` the existing checker can run.
///
/// This is the SANY entry point, scoped to our generated modules and
/// typical hand-written specs. Constructs outside that scope are a
/// parse or semantic error with a line number, never a guess.
struct TLAModule {
    struct Definition: Equatable {
        let name: String
        let parameters: [String]
        let body: Expr
        let line: Int
        /// Operator parameters by name, with their arities:
        /// `Apply(f(_), a) == f(a)`.
        var operatorParameters: [String: Int] = [:]
    }

    var name: String = ""
    var extends: [String] = []
    var constants: [String] = []
    var variables: [String] = []
    var definitions: [Definition] = []
    var assumptions: [Expr] = []
    /// Named assumptions (`ASSUME NAssump == ...`), usable
    /// as BY/USE facts in proofs.
    var namedAssumptions: [(name: String, body: Expr)] = []
    /// THEOREM/LEMMA/PROPOSITION/COROLLARY declarations with
    /// their proofs, in declaration order. The checker ignores
    /// them (as TLC does); `proveTheoremsTLA` discharges them.
    var theorems: [TLATheorem] = []
    /// `RECURSIVE F(_, _)` declarations, checked against the
    /// definition's arity at lowering (SANY rejects a mismatch).
    var recursiveDeclarations: [(name: String, arity: Int, line: Int)] = []
    /// `\* PROPERTY name` / `\* CONSTRAINT name` /
    /// `\* ACTION_CONSTRAINT name` comments, as our code generator
    /// emits them. Only used when no .cfg says what to check.
    var hints: [(kind: String, name: String, argument: String?)] = []
    /// Inner modules (`---- MODULE inner ---- ... ====` inside
    /// this module), by name.
    var innerModules: [String: TLAModule] = [:]
    /// INSTANCE declarations: `M == INSTANCE Mod WITH a <- e`
    /// (name "M") or a bare `INSTANCE Mod` (name nil, operators
    /// brought into scope unqualified).
    var instances: [Instance] = []

    struct Instance {
        let name: String?
        let module: String
        let substitutions: [(name: String, value: Expr)]
        let line: Int
    }
}

struct TLAToken {
    enum Kind: Equatable {
        case identifier(String)
        case number(Int)
        case string(String)
        case symbol(String)
        case end
    }

    let kind: Kind
    let line: Int
    let column: Int
    let isFirstOnLine: Bool

    var isIdentifierToken: Bool {
        if case .identifier = kind { return true }
        return false
    }

    var isNumberOrIdentifier: Bool {
        switch kind {
        case .number, .identifier: return true
        default: return false
        }
    }

    var text: String {
        switch kind {
        case .identifier(let name): return name
        case .number(let value): return String(value)
        case .string(let value): return "\"\(value)\""
        case .symbol(let symbol): return symbol
        case .end: return "end of file"
        }
    }
}

private struct TLALexer {
    let characters: [Character]
    var index = 0
    var line = 1
    var column = 1
    var atLineStart = true
    var hints: [(kind: String, name: String, argument: String?)] = []
    /// `\* @variant EXPR` / `\* @via EXPR` proof annotations,
    /// with the line each stands on, so the parser can attach
    /// a contiguous block of them to the THEOREM or proof
    /// step below it (ProofSyntax.swift).
    var proofHints: [(line: Int, kind: String, text: String)] = []

    init(source: String) {
        characters = Array(source)
    }

    var current: Character? {
        index < characters.count ? characters[index] : nil
    }

    func peek(_ offset: Int) -> Character? {
        index + offset < characters.count ? characters[index + offset] : nil
    }

    mutating func advance() {
        guard let character = current else { return }
        index += 1
        if character == "\n" {
            line += 1
            column = 1
            atLineStart = true
        } else {
            column += 1
            if character != " ", character != "\t", character != "\r" {
                atLineStart = false
            }
        }
    }

    mutating func tokenize() throws(TLAError) -> [TLAToken] {
        var tokens: [TLAToken] = []
        while let character = current {
            if character == " " || character == "\t" || character == "\r"
                || character == "\n" {
                advance()
                continue
            }
            let tokenLine = line
            let tokenColumn = column
            let firstOnLine = atLineStart
            func token(_ kind: TLAToken.Kind) -> TLAToken {
                TLAToken(
                    kind: kind, line: tokenLine, column: tokenColumn,
                    isFirstOnLine: firstOnLine
                )
            }
            // Comments: \* to end of line, (* *) nested.
            if character == "\\", peek(1) == "*" {
                var text = ""
                while let inner = current, inner != "\n" {
                    text.append(inner)
                    advance()
                }
                recordHint(comment: text, line: tokenLine)
                continue
            }
            if character == "(", peek(1) == "*" {
                var depth = 0
                while let inner = current {
                    if inner == "(", peek(1) == "*" {
                        depth += 1
                        advance()
                        advance()
                    } else if inner == "*", peek(1) == ")" {
                        depth -= 1
                        advance()
                        advance()
                        if depth == 0 { break }
                    } else {
                        advance()
                    }
                }
                guard depth == 0 else {
                    throw TLAError.parse(
                        line: tokenLine, message: "unterminated (* *) comment"
                    )
                }
                continue
            }
            if character == "\"" {
                advance()
                var value = ""
                while let inner = current, inner != "\"" {
                    if inner == "\\" {
                        advance()
                        switch current {
                        case "n": value.append("\n")
                        case "t": value.append("\t")
                        case "r": value.append("\r")
                        case "f": value.append("\u{0C}")
                        case "\"": value.append("\"")
                        case "\\": value.append("\\")
                        case let other?:
                            throw TLAError.parse(
                                line: tokenLine,
                                message: "unknown escape '\\\(other)' in string"
                            )
                        case nil:
                            throw TLAError.parse(
                                line: tokenLine, message: "unterminated string"
                            )
                        }
                        advance()
                    } else if inner == "\n" {
                        throw TLAError.parse(
                            line: tokenLine, message: "unterminated string"
                        )
                    } else {
                        value.append(inner)
                        advance()
                    }
                }
                guard current == "\"" else {
                    throw TLAError.parse(line: tokenLine, message: "unterminated string")
                }
                advance()
                tokens.append(token(.string(value)))
                continue
            }
            if character.isNumber {
                var digits = ""
                while let inner = current, inner.isNumber {
                    digits.append(inner)
                    advance()
                }
                if current == ".", let after = peek(1), after.isNumber {
                    // A decimal numeral: TLC rejects real numbers at
                    // startup, wherever the literal appears.
                    throw TLAError.parse(
                        line: tokenLine,
                        message: "TLC can't handle real numbers: "
                            + "\(digits).\(after)...")
                }
                guard let value = Int(digits), value <= Int(Int32.max) else {
                    // TLC's integers are 32-bit; a literal above
                    // 2^31 - 1 is rejected at startup.
                    throw TLAError.parse(
                        line: tokenLine,
                        message: "TLC can't handle a number this big: \(digits)"
                    )
                }
                tokens.append(token(.number(value)))
                continue
            }
            if character.isLetter || character == "_" {
                var name = ""
                while let inner = current,
                      inner.isLetter || inner.isNumber || inner == "_" {
                    name.append(inner)
                    advance()
                }
                // A lone _ is the operator-parameter placeholder,
                // not a name; _vars stays an identifier.
                tokens.append(token(
                    name == "_" ? .symbol("_") : .identifier(name)
                ))
                continue
            }
            // Based numerals: \h7FFFFFFF, \o17, \b101 (\o is
            // also concatenation, so only before a digit).
            if character == "\\", let next = peek(1),
               "hHoObB".contains(next),
               let after = peek(2),
               after.isNumber || (next == "h" || next == "H")
                   && after.isHexDigit {
                let radix: Int
                switch next {
                case "h", "H": radix = 16
                case "o", "O": radix = 8
                default: radix = 2
                }
                advance()
                advance()
                var digits = ""
                while let inner = current, inner.isHexDigit {
                    digits.append(inner)
                    advance()
                }
                guard let value = Int(digits, radix: radix),
                      value <= Int(Int32.max) else {
                    throw TLAError.parse(
                        line: tokenLine,
                        message: "TLC can't handle a number this big: "
                            + "\\\(next)\(digits)")
                }
                tokens.append(token(.number(value)))
                continue
            }
            // Backslash operators: \in, \cup, \X, \div, \o, ...
            if character == "\\", let next = peek(1), next.isLetter {
                var name = "\\"
                advance()
                while let inner = current, inner.isLetter {
                    name.append(inner)
                    advance()
                }
                tokens.append(token(.symbol(name)))
                continue
            }
            if character == "-", peek(1) == ">" {
                advance()
                advance()
                tokens.append(token(.symbol("->")))
                continue
            }
            if character == "=", peek(1) == ">" {
                advance()
                advance()
                tokens.append(token(.symbol("=>")))
                continue
            }
            if character == "=", peek(1) == "<" {
                advance()
                advance()
                tokens.append(token(.symbol("=<")))
                continue
            }
            // Runs of - or =: ---- (module rule) and ==== (end) versus
            // the - and == operators.
            if character == "-" || character == "=" {
                var run = 0
                while current == character {
                    run += 1
                    advance()
                }
                if run >= 4 {
                    tokens.append(token(.symbol(String(repeating: character, count: 4))))
                } else if character == "=" {
                    if run == 2 {
                        tokens.append(token(.symbol("==")))
                    } else if run == 1 {
                        tokens.append(token(.symbol("=")))
                    } else {
                        throw TLAError.parse(
                            line: tokenLine, message: "unexpected '==='"
                        )
                    }
                } else {
                    for _ in 0..<run {
                        tokens.append(token(.symbol("-")))
                    }
                }
                continue
            }
            let three = String([character, peek(1) ?? " ", peek(2) ?? " "])
            let two = String([character, peek(1) ?? " "])
            if ["<=>", "|->", "..."].contains(three) {
                advance()
                advance()
                advance()
                tokens.append(token(.symbol(three)))
                continue
            }
            if ["(+)", "(-)"].contains(three) {
                advance()
                advance()
                advance()
                tokens.append(token(.symbol(three)))
                continue
            }
            if ["=>", "~>", "..", "->", "<<", ">>", "[]", "<>", "/\\", "\\/",
                "<=", ">=", "/=", ":>", "@@", "<-", "=<",
                // Definable infix operator symbols (Bits' &,
                // language concatenation **, bag cup ++, ...).
                "&&", "||", "**", "++", "$$", "??", "^^"].contains(two) {
                advance()
                advance()
                tokens.append(token(.symbol(two)))
                continue
            }
            if "<>+-*%^()[]{},:;.'!@~|#_\\&$?".contains(character) {
                advance()
                tokens.append(token(.symbol(String(character))))
                continue
            }
            throw TLAError.parse(
                line: tokenLine, message: "unexpected character '\(character)'"
            )
        }
        tokens.append(TLAToken(
            kind: .end, line: line, column: column, isFirstOnLine: atLineStart
        ))
        return tokens
    }

    mutating func recordHint(comment: String, line: Int) {
        let body = comment.dropFirst(2)
            .drop(while: { $0 == " " || $0 == "\t" })
        // Proof annotations for THEOREM temporal obligations:
        // `\* @variant EXPR` and repeatable `\* @via EXPR`,
        // the TLA+ spelling of the source frontend's tags.
        for kind in ["@variant", "@via"] where body.hasPrefix(kind) {
            let rest = body.dropFirst(kind.count)
            guard rest.first == " " || rest.first == "\t" else {
                continue
            }
            let text = rest
                .drop(while: { $0 == " " || $0 == "\t" })
            if !text.isEmpty {
                proofHints.append((
                    line: line, kind: kind, text: String(text)))
            }
            return
        }
        let words = body
            .split(whereSeparator: { $0 == " " || $0 == "\t" })
            .map(String.init)
        guard words.count >= 2,
              ["PROPERTY", "CONSTRAINT", "ACTION_CONSTRAINT",
               "VIEW", "SYMMETRY", "REFINES"].contains(words[0])
        else { return }
        hints.append((
            kind: words[0], name: words[1],
            argument: words.count > 2
                ? words.dropFirst(2).joined(separator: " ") : nil))
    }
}

let tlaKeywords: Set<String> = [
    "MODULE", "EXTENDS", "CONSTANTS", "CONSTANT", "VARIABLES", "VARIABLE",
    "ASSUME", "AXIOM", "THEOREM", "LEMMA", "COROLLARY", "PROPOSITION",
    "PROOF", "OBVIOUS", "OMITTED", "BY", "QED", "SUFFICES", "HAVE",
    "PICK", "TAKE", "WITNESS", "DEFINE", "NEW", "PROVE", "ONLY", "DEF",
    "USE", "HIDE",
    "INSTANCE", "LOCAL", "RECURSIVE", "LET", "IN", "IF", "THEN",
    "ELSE", "CASE", "OTHER", "CHOOSE", "EXCEPT", "UNCHANGED", "ENABLED",
    "DOMAIN", "SUBSET", "UNION", "TRUE", "FALSE", "LAMBDA", "WITH",
]

struct TLAParser {
    let tokens: [TLAToken]
    let hints: [(kind: String, name: String, argument: String?)]
    let proofHints: [(line: Int, kind: String, text: String)]
    var position = 0
    /// User-defined infix operators (`a \\oplus b == ...`), by
    /// symbol, as their definitions are parsed.
    var userInfixOperators: [String: Int] = [:]
    var userPostfixOperators: Set<String> = []
    /// User-defined prefix operators (`-. a == ...`), by symbol.
    var userPrefixOperators: Set<String> = []
    /// Named instances seen so far, so `M!Op` parses as a
    /// qualified reference rather than a subexpression.
    var instanceNames: Set<String> = []

    init(source: String) throws(TLAError) {
        var lexer = TLALexer(source: Self.stripModuleProse(source))
        tokens = try lexer.tokenize()
        hints = lexer.hints
        proofHints = lexer.proofHints
    }

    /// Text before the `---- MODULE ----` header and after the
    /// closing `====` is comment in TLA+, whatever characters
    /// it contains (real-world specs carry prose, URLs, and
    /// notes there). Blank those lines, preserving line
    /// numbers and `\*` comment lines (codegen hints), and
    /// track inner-module nesting so an inner `====` does not
    /// end the outer module.
    static func stripModuleProse(_ source: String) -> String {
        let lines = source.split(
            separator: "\n", omittingEmptySubsequences: false)
        func trimmed(_ line: Substring) -> Substring {
            var result = line
            while result.first == " " || result.first == "\t"
                || result.first == "\r" {
                result = result.dropFirst()
            }
            while result.last == " " || result.last == "\t"
                || result.last == "\r" {
                result = result.dropLast()
            }
            return result
        }
        func isHeader(_ line: Substring) -> Bool {
            let text = trimmed(line)
            return text.hasPrefix("----") && text.contains(" MODULE ")
        }
        func isEnd(_ line: Substring) -> Bool {
            let text = trimmed(line)
            return text.count >= 4 && text.allSatisfy { $0 == "=" }
        }
        guard lines.contains(where: isHeader) else { return source }
        var depth = 0
        var started = false
        var output: [Substring] = []
        for line in lines {
            if !started {
                if isHeader(line) {
                    started = true
                    depth = 1
                    output.append(line)
                } else {
                    output.append(
                        trimmed(line).hasPrefix("\\*") ? line : "")
                }
                continue
            }
            if depth == 0 {
                output.append(
                    trimmed(line).hasPrefix("\\*") ? line : "")
                continue
            }
            if isHeader(line) {
                depth += 1
            } else if isEnd(line) {
                depth -= 1
            }
            output.append(line)
        }
        return output.joined(separator: "\n")
    }

    /// The `@variant` / `@via` annotations in the contiguous
    /// comment block directly above `line` (each on its own
    /// line, no blank or code line between the block and the
    /// declaration or step it annotates), in source order.
    /// A second `@variant` in one block replaces the first,
    /// as a repeated ranking tag would be ambiguous; `@via`
    /// annotations accumulate in chain order.
    func proofAnnotations(
        aboveLine line: Int
    ) -> (variant: String?, via: [String]) {
        var block: [(line: Int, kind: String, text: String)] = []
        var expected = line - 1
        for hint in proofHints.reversed() {
            if hint.line == expected {
                block.append(hint)
                expected -= 1
            } else if hint.line < expected {
                break
            }
        }
        var variant: String?
        var via: [String] = []
        for hint in block.reversed() {
            if hint.kind == "@variant" {
                variant = hint.text
            } else {
                via.append(hint.text)
            }
        }
        return (variant, via)
    }

    var current: TLAToken { tokens[min(position, tokens.count - 1)] }

    func peek(_ offset: Int) -> TLAToken {
        tokens[min(position + offset, tokens.count - 1)]
    }

    mutating func advance() {
        if position < tokens.count - 1 { position += 1 }
    }

    func error(_ message: String, at token: TLAToken? = nil) -> TLAError {
        .parse(line: (token ?? current).line, message: message)
    }

    func isSymbol(_ symbol: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .symbol(symbol)
    }

    func isKeyword(_ keyword: String, at offset: Int = 0) -> Bool {
        peek(offset).kind == .identifier(keyword)
    }

    mutating func expectSymbol(_ symbol: String) throws(TLAError) {
        guard isSymbol(symbol) else {
            throw error("expected '\(symbol)', found '\(current.text)'")
        }
        advance()
    }

    mutating func expectKeyword(_ keyword: String) throws(TLAError) {
        guard isKeyword(keyword) else {
            throw error("expected \(keyword), found '\(current.text)'")
        }
        advance()
    }

    mutating func expectIdentifier() throws(TLAError) -> (name: String, line: Int) {
        guard case .identifier(let name) = current.kind,
              !tlaKeywords.contains(name) else {
            throw error("expected an identifier, found '\(current.text)'")
        }
        let line = current.line
        advance()
        return (name, line)
    }

    mutating func parseModule(
        topLevel: Bool = true
    ) throws(TLAError) -> TLAModule {
        var module = TLAModule()
        module.hints = hints
        try expectSymbol("----")
        try expectKeyword("MODULE")
        // A module name may start with a digit (`2PCwithBTM`
        // in tlaplus/Examples): the lexer splits it into a
        // number and an identifier.
        if case .number(let value) = current.kind,
           case .identifier(let rest) = peek(1).kind {
            module.name = "\(value)\(rest)"
            advance()
            advance()
        } else {
            module.name = try expectIdentifier().name
        }
        try expectSymbol("----")
        while !isSymbol("====") {
            guard current.kind != .end else {
                throw error("expected '====' at the end of the module")
            }
            if isSymbol("----"), isKeyword("MODULE", at: 1) {
                let inner = try parseModule(topLevel: false)
                module.innerModules[inner.name] = inner
                continue
            }
            if isSymbol("----") {
                advance()
                continue
            }
            if isKeyword("EXTENDS") {
                advance()
                module.extends += try parseNameList()
                continue
            }
            if isKeyword("CONSTANTS") || isKeyword("CONSTANT") {
                advance()
                module.constants += try parseNameList(allowOperator: true)
                continue
            }
            if isKeyword("VARIABLES") || isKeyword("VARIABLE") {
                advance()
                module.variables += try parseNameList()
                continue
            }
            if isKeyword("ASSUME") || isKeyword("AXIOM") {
                advance()
                // ASSUME Name == expr, or a bare ASSUME expr.
                var assumptionName: String?
                if case .identifier(let name) = current.kind,
                   isSymbol("==", at: 1) {
                    assumptionName = name
                    advance()
                    advance()
                }
                let assumption = try parseExpr(
                    minPrecedence: 0, bullet: nil)
                module.assumptions.append(assumption)
                if let assumptionName {
                    module.namedAssumptions.append(
                        (name: assumptionName, body: assumption))
                }
                continue
            }
            if isKeyword("RECURSIVE") {
                advance()
                while true {
                    let (name, line) = try expectIdentifier()
                    var arity = 0
                    if isSymbol("(") {
                        advance()
                        while !isSymbol(")") {
                            if isSymbol("_") {
                                arity += 1
                                advance()
                            } else if isSymbol(",") {
                                advance()
                            } else {
                                throw error(
                                    "expected '_' in RECURSIVE declaration",
                                    at: peek(0))
                            }
                        }
                        advance()
                    }
                    module.recursiveDeclarations.append(
                        (name: name, arity: arity, line: line))
                    guard isSymbol(",") else { break }
                    advance()
                }
                continue
            }
            if isKeyword("INSTANCE")
                || (isKeyword("LOCAL") && isKeyword("INSTANCE", at: 1)) {
                if isKeyword("LOCAL") { advance() }
                module.instances.append(
                    try parseInstance(named: nil))
                continue
            }
            // `M == INSTANCE Mod WITH ...`, optionally LOCAL.
            let instanceNameOffset = isKeyword("LOCAL") ? 1 : 0
            if case .identifier(let instanceName)
                = peek(instanceNameOffset).kind,
               isSymbol("==", at: instanceNameOffset + 1),
               isKeyword("INSTANCE", at: instanceNameOffset + 2) {
                if instanceNameOffset == 1 { advance() }
                advance()
                advance()
                module.instances.append(
                    try parseInstance(named: instanceName))
                instanceNames.insert(instanceName)
                continue
            }
            if isKeyword("THEOREM") || isKeyword("LEMMA")
                || isKeyword("COROLLARY") || isKeyword("PROPOSITION") {
                module.theorems.append(try parseTheorem())
                continue
            }
            if isKeyword("PROOF") {
                throw error(
                    "PROOF without a preceding THEOREM or proof step")
            }
            var isLocal = false
            if isKeyword("LOCAL") {
                advance()
                isLocal = true
            }
            _ = isLocal
            module.definitions.append(try parseDefinition())
        }
        advance()
        if topLevel {
            guard current.kind == .end else {
                throw error("unexpected '\(current.text)' after '===='")
            }
        }
        return module
    }

    /// `INSTANCE Mod` / `INSTANCE Mod WITH a <- e, b <- f`, after
    /// any `M ==` prefix. The INSTANCE keyword is current.
    mutating func parseInstance(
        named name: String?
    ) throws(TLAError) -> TLAModule.Instance {
        let line = current.line
        try expectKeyword("INSTANCE")
        let moduleName = try expectIdentifier().name
        var substitutions: [(name: String, value: Expr)] = []
        if isKeyword("WITH") {
            advance()
            while true {
                let parameter = try expectIdentifier().name
                try expectSymbol("<-")
                let value = try parseExpr(minPrecedence: 4, bullet: nil)
                substitutions.append((name: parameter, value: value))
                guard isSymbol(",") else { break }
                advance()
            }
        }
        return TLAModule.Instance(
            name: name, module: moduleName,
            substitutions: substitutions, line: line
        )
    }

    mutating func parseNameList(allowOperator: Bool = false) throws(TLAError) -> [String] {
        var names: [String] = []
        while true {
            let (name, line) = try expectIdentifier()
            if isSymbol("(") {
                guard allowOperator else {
                    throw error("'\(name)(...)' is not supported here", at: peek(0))
                }
                // An operator constant C(_, _): recorded by name; using
                // it as an operator is rejected at lowering.
                advance()
                while !isSymbol(")") {
                    if isSymbol("_") || isSymbol(",") {
                        advance()
                    } else {
                        throw error("expected '_' in operator declaration", at: peek(0))
                    }
                }
                advance()
                _ = line
            }
            names.append(name)
            guard isSymbol(",") else { break }
            advance()
        }
        return names
    }

    mutating func parseDefinition() throws(TLAError) -> TLAModule.Definition {
        // Prefix operator definition: `-. a == body`.
        if isSymbol("-"), isSymbol(".", at: 1) {
            let line = current.line
            advance()
            advance()
            let parameter = try expectIdentifier().name
            try expectSymbol("==")
            let body = try parseExpr(minPrecedence: 0, bullet: nil)
            userPrefixOperators.insert("-.")
            return TLAModule.Definition(
                name: "-.", parameters: [parameter], body: body, line: line
            )
        }
        let (name, line) = try expectIdentifier()
        // Recursive function definition: `F[x \in S] == body`,
        // a function constructor bound to F (self-reference inside
        // the body applies F at a point, lazily).
        if isSymbol("[") {
            advance()
            let binders = try parseBinders()
            try expectSymbol("]")
            try expectSymbol("==")
            let body = try parseExpr(minPrecedence: 0, bullet: nil)
            return TLAModule.Definition(
                name: name, parameters: [],
                body: Expr(
                    .functionConstructor(binders: binders, body: body),
                    line: line
                ),
                line: line
            )
        }
        // Infix operator definition: `a \\oplus b == body`,
        // `a (+) b == body`, `x & y == body` (the Bits module),
        // `A ** B == body`, or redefining a builtin: `a + b == 7`
        // (without EXTENDS Naturals, + is the user's to define).
        // The symbol may span two tokens (`a - - b` is not one;
        // the lexer joins the common pairs, so one token is the
        // norm, but `^ +` style spellings still join here).
        if case .symbol(let symbol) = current.kind,
           symbol != "==", symbol != "(" {
            var joined = symbol
            var width = 1
            if case .symbol(let second) = peek(1).kind,
               second != "==",
               case .identifier = peek(2).kind, isSymbol("==", at: 3),
               Self.definableInfixSymbols.contains(symbol + second) {
                joined = symbol + second
                width = 2
            }
            if case .identifier = peek(width).kind,
               isSymbol("==", at: width + 1) {
                for _ in 0..<width { advance() }
                let right = try expectIdentifier().name
                try expectSymbol("==")
                let body = try parseExpr(minPrecedence: 0, bullet: nil)
                userInfixOperators[joined] =
                    Self.userInfixPrecedence(joined)
                return TLAModule.Definition(
                    name: joined, parameters: [name, right], body: body,
                    line: line
                )
            }
        }
        // Postfix operator definition: `a ^+ == a + 1`. The symbol
        // may lex as two tokens (^ then +); join them.
        if case .symbol(let first) = current.kind, first != "==" {
            var symbol = first
            var width = 1
            if case .symbol(let second) = peek(1).kind,
               second != "==", isSymbol("==", at: 2) {
                symbol += second
                width = 2
            }
            if isSymbol("==", at: width) {
                for _ in 0..<width { advance() }
                try expectSymbol("==")
                let body = try parseExpr(minPrecedence: 0, bullet: nil)
                userPostfixOperators.insert(symbol)
                return TLAModule.Definition(
                    name: symbol, parameters: [name], body: body,
                    line: line
                )
            }
        }
        var parameters: [String] = []
        var operatorParameters: [String: Int] = [:]
        if isSymbol("(") {
            advance()
            while !isSymbol(")") {
                let parameter = try expectIdentifier().name
                parameters.append(parameter)
                if isSymbol("(") {
                    // An operator parameter f(_) / f(_, _).
                    advance()
                    var arity = 0
                    while !isSymbol(")") {
                        try expectSymbol("_")
                        arity += 1
                        if isSymbol(",") { advance() }
                    }
                    advance()
                    operatorParameters[parameter] = arity
                }
                if isSymbol(",") { advance() }
            }
            advance()
        }
        guard isSymbol("==") else {
            throw error(
                "expected '==' after '\(name)', found '\(current.text)' "
                    + "(infix operator definitions are not supported yet)"
            )
        }
        advance()
        let body = try parseExpr(minPrecedence: 0, bullet: nil)
        return TLAModule.Definition(
            name: name, parameters: parameters, body: body, line: line,
            operatorParameters: operatorParameters
        )
    }

    // MARK: Expressions

    /// Binary operators by symbol: (operator, precedence, rightAssoc).
    /// The single precedence number drives grouping of the
    /// forms SANY accepts; whether two adjacent operators may
    /// appear unparenthesised at all is decided by their
    /// SANY precedence *ranges* (`infixRange` below), whose
    /// overlap is a parse error. `=>` and `^` are not
    /// right-associative here: SANY rejects `a => b => c`
    /// and `a ^ b ^ c`, so the second operator must return
    /// to the enclosing loop, where the conflict is seen.
    static let binaryOperators: [String: (BinaryOperator, Int, Bool)] = [
        "=>": (.implies, 1, false),
        "<=>": (.iff, 2, false),
        "~>": (.implies, 2, false),
        "/\\": (.and, 3, false),
        "\\/": (.or, 3, false),
        "=": (.equal, 5, false),
        "/=": (.notEqual, 5, false),
        "#": (.notEqual, 5, false),
        "<": (.less, 5, false),
        "<=": (.lessOrEqual, 5, false),
        ">": (.greater, 5, false),
        ">=": (.greaterOrEqual, 5, false),
        "\\in": (.membership, 5, false),
        "\\notin": (.notMembership, 5, false),
        "\\subseteq": (.subsetEq, 5, false),
        "\\leq": (.lessOrEqual, 5, false),
        "\\geq": (.greaterOrEqual, 5, false),
        "@@": (.functionMerge, 6, true),
        ":>": (.singletonFunction, 7, false),
        "\\cup": (.union, 8, false),
        "\\union": (.union, 8, false),
        "\\cap": (.intersect, 8, false),
        "\\intersect": (.intersect, 8, false),
        "\\": (.setMinus, 8, false),
        "\\X": (.product, 9, false),
        "\\times": (.product, 9, false),
        "..": (.range, 10, false),
        "+": (.add, 11, false),
        "-": (.subtract, 11, false),
        "%": (.tlaRemainder, 11, false),
        "*": (.multiply, 12, false),
        "\\div": (.tlaDivide, 12, false),
        "\\o": (.concat, 12, false),
        "\\circ": (.concat, 12, false),
        "=<": (.lessOrEqual, 5, false),
        "^": (.power, 13, false),
        "(+)": (.bagCup, 11, false),
        "(-)": (.bagDiff, 11, false),
        "\\sqsubseteq": (.subBag, 5, false),
        "\\oplus": (.bagCup, 11, false),
        "\\ominus": (.bagDiff, 11, false),
    ]

    /// SANY precedence ranges (low, high, associative) by
    /// infix symbol. Two adjacent infix operators whose
    /// ranges overlap conflict -- SANY rejects the
    /// expression -- unless they are the same associative
    /// operator (`a + b + c`, `a /\\ b /\\ c`; `\\X`
    /// chains too, as an n-ary product). This is why
    /// `x % 2 + 1` (% is 10-11, + is 10-10),
    /// `8 \\div 2 * 2` (both 13-13), chained relations
    /// (5-5), and mixed `/\\` with `\\/` (3-3) all
    /// need parentheses, while `1 + 2 * 3` and
    /// `10 - 2 + 3` (11-11 against 10-10) do not.
    static func infixRange(
        _ symbol: String
    ) -> (low: Int, high: Int, associative: Bool) {
        switch symbol {
        case "=>": return (1, 1, false)
        case "<=>", "~>": return (2, 2, false)
        case "/\\", "\\/": return (3, 3, true)
        case "=", "/=", "#", "<", "<=", ">", ">=", "=<",
             "\\in", "\\notin", "\\subseteq", "\\leq",
             "\\geq", "\\sqsubseteq",
             "\\preceq", "\\succeq", "\\prec", "\\succ",
             "\\ll", "\\gg", "\\sim", "\\simeq",
             "\\approx", "\\asymp", "\\cong", "\\doteq",
             "\\propto", "\\subset", "\\supset",
             "\\supseteq", "\\sqsubset", "\\sqsupset":
            return (5, 5, false)
        case "\\cdot": return (5, 14, true)
        case "@@": return (6, 6, true)
        case ":>": return (7, 7, false)
        case "\\cup", "\\union", "\\cap", "\\intersect":
            return (8, 8, true)
        case "\\": return (8, 8, false)
        case "..": return (9, 9, false)
        case "$$", "$", "??", "##",
             "\\sqcap", "\\sqcup", "\\uplus":
            return (9, 13, true)
        case "!!", "?": return (9, 13, false)
        case "\\wr": return (9, 14, false)
        case "+", "++", "(+)", "\\oplus":
            return (10, 10, true)
        case "%": return (10, 11, false)
        case "%%", "|", "||": return (10, 11, true)
        case "\\X", "\\times": return (10, 13, true)
        case "-", "--", "(-)", "\\ominus":
            return (11, 11, true)
        case "*", "**", "&", "&&", "\\o", "\\circ",
             "\\odot", "\\otimes",
             "\\bigcirc", "\\bullet", "\\star":
            return (13, 13, true)
        case "\\div", "\\oslash": return (13, 13, false)
        case "^", "^^": return (14, 14, false)
        case "\\bigcap", "\\bigcup":
            return (8, 8, true)
        default:
            // A user symbol off the table: fall back to the
            // grouping precedence, mapped onto SANY's scale.
            switch userInfixPrecedence(symbol) {
            case 5: return (5, 5, false)
            case 8: return (8, 8, true)
            case 12: return (13, 13, true)
            case 13: return (14, 14, false)
            default: return (10, 10, true)
            }
        }
    }

    /// Infix symbols a definition may introduce beyond the
    /// builtins, with their precedences on the binaryOperators
    /// scale. `&`/`&&`/`**` sit with `*` (they group inside
    /// `+` and conflict with `*` unparenthesized in SANY);
    /// `++`/`||` sit with `+`. `$`/`?` conflict with both in
    /// SANY, so either level is a choice; `+` level it is.
    static func userInfixPrecedence(_ symbol: String) -> Int {
        if let builtin = binaryOperators[symbol] { return builtin.1 }
        switch symbol {
        case "&", "&&", "**": return 12
        // The definable backslash relations bind like the
        // builtin comparisons (SANY precedence 5).
        case "\\preceq", "\\succeq", "\\prec", "\\succ",
             "\\ll", "\\gg", "\\sim", "\\simeq",
             "\\approx", "\\asymp", "\\cong", "\\doteq",
             "\\propto", "\\subset", "\\supset",
             "\\supseteq", "\\sqsubset", "\\sqsupset":
            return 5
        case "\\bigcap", "\\bigcup", "\\sqcap",
             "\\sqcup", "\\uplus", "\\wr":
            return 8
        case "\\otimes", "\\oslash", "\\odot":
            return 12
        case "\\bigcirc", "\\bullet", "\\star":
            return 13
        default: return 11
        }
    }

    /// Two-token spellings a definition may join (`a ^ ^ b`);
    /// the lexer already joins the common pairs into one token.
    static let definableInfixSymbols: Set<String> = [
        "&&", "||", "**", "++", "$$", "??", "##", "!!", "//",
        "%%", "^^", "--", ":=", "=|", "|-", "<:", ":<",
    ]

    static let definableInfixUseSymbols: Set<String> = [
        "&", "&&", "||", "**", "++", "$$", "??", "$", "?",
        // The Bitwise module's operators (SDP's `d ^^ k`).
        "^^", "|",
        // The definable backslash operators, whose
        // definitions may live in an EXTENDed module this
        // parser has not seen (LeastCircularSubstring uses
        // ZSequences' `\\preceq`); lowering rejects a use
        // nothing defines.
        "\\preceq", "\\succeq", "\\prec", "\\succ",
        "\\ll", "\\gg", "\\sim", "\\simeq",
        "\\approx", "\\asymp", "\\cong", "\\doteq",
        "\\propto", "\\subset", "\\supset",
        "\\supseteq", "\\sqsubset", "\\sqsupset",
        "\\bigcap", "\\bigcup", "\\sqcap",
        "\\sqcup", "\\uplus", "\\wr",
        "\\otimes", "\\oslash", "\\odot",
        "\\bigcirc", "\\bullet", "\\star",
    ]

    /// Reject an infix operator whose SANY precedence range
    /// overlaps the previous operator at this level (see
    /// `infixRange`), and a negated right operand after an
    /// operator binding tighter than prefix minus (12):
    /// `2 * -3` and `2 ^ -1` are precedence conflicts in
    /// SANY, while `1 + -2` is fine.
    func checkPrecedenceConflict(
        previous: String?, symbol: String
    ) throws(TLAError) {
        let range = Self.infixRange(symbol)
        if let previous {
            let previousRange = Self.infixRange(previous)
            let overlaps = previousRange.low <= range.high
                && range.low <= previousRange.high
            if overlaps,
               !(previous == symbol && range.associative) {
                throw error(
                    "precedence conflict between "
                        + "'\(previous)' and '\(symbol)'; "
                        + "parenthesise to disambiguate")
            }
        }
        if range.low > 12, isSymbol("-", at: 1) {
            throw error(
                "precedence conflict between "
                    + "'\(symbol)' and '-'; "
                    + "parenthesise to disambiguate",
                at: peek(1))
        }
    }

    /// Parse a prefix operator's operand and reject a
    /// following operator that conflicts with the prefix
    /// operator's SANY precedence range. Prefix ranges:
    /// `~` 4-4, `[]`/`<>`/`ENABLED`/`UNCHANGED` 4-15,
    /// `SUBSET`/`UNION` 8-8, `DOMAIN` 9-9, `-`/`-.`
    /// 12-12. The operand is parsed above the range's
    /// high end (on this parser's grouping scale), so
    /// `[]x = 1` leaves `=` unconsumed and the check
    /// then rejects it, as SANY does; a following
    /// operator whose range stays below the prefix
    /// range (`[]x /\ y`, `DOMAIN f = s`) is fine, and
    /// a nested prefix operand (`[]~x = 1`,
    /// `ENABLED ~x'`) discharges the outer check
    /// because the inner operand consumes the operator.
    /// `DOMAIN`'s operand minimum is 11 rather than a
    /// scale-exact value: this parser's grouping scale
    /// puts `..` (10) above `\X` (9) where SANY's low
    /// ends are 9 and 10, so `DOMAIN f \X s` is
    /// rejected here although SANY accepts it, in
    /// exchange for rejecting `DOMAIN f .. 3` as SANY
    /// does.
    mutating func parsePrefixOperand(
        name: String, low: Int, operandMinPrecedence: Int,
        bullet: Int?
    ) throws(TLAError) -> Expr {
        let operand = try parseExpr(
            minPrecedence: operandMinPrecedence, bullet: bullet)
        // A proof-step label (`<1> USE ...`) following
        // a theorem statement is not an infix `<`.
        let isProofStepLabel = isSymbol("<")
            && { if case .number = peek(1).kind {
                return isSymbol(">", at: 2)
            }; return false }()
        if !isProofStepLabel,
           case .symbol(let symbol) = current.kind {
            let nextHigh: Int?
            if symbol == "'"
                || userPostfixOperators.contains(symbol) {
                nextHigh = 15
            } else if symbol == "\\cdot" {
                nextHigh = 14
            } else if Self.binaryOperators[symbol] != nil
                || Self.definableInfixUseSymbols.contains(symbol)
                || userInfixOperators[symbol] != nil {
                nextHigh = Self.infixRange(symbol).high
            } else {
                nextHigh = nil
            }
            if let nextHigh, nextHigh >= low {
                throw error(
                    "precedence conflict between "
                        + "'\(name)' and '\(symbol)'; "
                        + "parenthesise to disambiguate")
            }
        }
        return operand
    }

    mutating func parseExpr(
        minPrecedence: Int, bullet: Int?
    ) throws(TLAError) -> Expr {
        var left = try parsePrefix(
            bullet: bullet, minPrecedence: minPrecedence)
        // The previous infix operator consumed at this
        // level, for SANY's precedence-conflict rule.
        var previousInfix: String?
        // One precedence-climbing loop for user postfix, user
        // infix, and builtin infix operators, so mixed forms
        // (`a + b & c`, `x & y = z`) group by precedence rather
        // than by which loop ran first.
        while case .symbol(let symbol) = current.kind {
            // A user postfix operator binds tightest: `1^+`.
            var postfix = symbol
            var postfixWidth = 1
            if case .symbol(let second) = peek(1).kind,
               userPostfixOperators.contains(symbol + second) {
                postfix = symbol + second
                postfixWidth = 2
            }
            // Postfix operators (precedence 15) are not
            // consumed above that level: a wide prefix
            // operator's operand (`ENABLED x^+`) leaves
            // them for the conflict check.
            if minPrecedence <= 15,
               userPostfixOperators.contains(postfix) {
                let line = current.line
                for _ in 0..<postfixWidth { advance() }
                left = Expr(.functionCall(name: postfix, arguments: [
                    CallArgument(label: nil, value: left),
                ]), line: line)
                continue
            }
            // A bullet at or left of the enclosing list's column
            // ends this item; the list parser consumes it.
            if (symbol == "/\\" || symbol == "\\/"),
               current.isFirstOnLine,
               let bullet, current.column <= bullet {
                break
            }
            // A `=>` aligned with the enclosing bullet list
            // takes the whole list as its antecedent
            // (Paxos's Inv: `/\ mm.type = "2a" /\ mm.bal =
            // m.bal => mm.val = m.val` with the `=>` under
            // the bullets); the list parser consumes it.
            if symbol == "=>", current.isFirstOnLine,
               let bullet, current.column == bullet {
                break
            }
            // A proof step `<1>2.` ends the preceding step's
            // statement; the `<` is not a less-than here.
            if symbol == "<", isProofStepStart(at: 0) {
                break
            }
            // Action composition `A \cdot B`
            // (FiniteMonotonic). It binds tighter than
            // `/\` and `\/` (precedence 3) and looser
            // than comparisons, so a composed action can
            // sit as one conjunct/disjunct of Next.
            if symbol == "\\cdot", 4 >= minPrecedence {
                try checkPrecedenceConflict(
                    previous: previousInfix, symbol: symbol)
                previousInfix = symbol
                let line = current.line
                advance()
                let right = try parseExpr(
                    minPrecedence: 5, bullet: bullet)
                left = Expr(
                    .actionCompose(left: left, right: right),
                    line: line)
                continue
            }
            // A definable symbol reads as a user infix operator
            // even when its definition lives in an EXTENDed
            // module this parser has not seen (Hanoi uses Bits'
            // `&`); lowering rejects it if nothing defines it.
            let userPrecedence = userInfixOperators[symbol]
                ?? (Self.definableInfixUseSymbols.contains(symbol)
                    ? Self.userInfixPrecedence(symbol) : nil)
            if let precedence = userPrecedence,
               precedence >= minPrecedence {
                try checkPrecedenceConflict(
                    previous: previousInfix, symbol: symbol)
                previousInfix = symbol
                let line = current.line
                advance()
                let right = try parseExpr(
                    minPrecedence: precedence + 1, bullet: bullet)
                left = Expr(.functionCall(name: symbol, arguments: [
                    CallArgument(label: nil, value: left),
                    CallArgument(label: nil, value: right),
                ]), line: line)
                continue
            }
            guard let (binaryOperator, precedence, rightAssoc)
                    = Self.binaryOperators[symbol],
                  precedence >= minPrecedence
            else { break }
            try checkPrecedenceConflict(
                previous: previousInfix, symbol: symbol)
            previousInfix = symbol
            let line = current.line
            advance()
            let right = try parseExpr(
                minPrecedence: rightAssoc ? precedence : precedence + 1,
                bullet: bullet
            )
            if symbol == "~>" {
                left = Expr(.leadsTo(left, right), line: line)
            } else {
                left = Expr(.binary(binaryOperator, left, right), line: line)
            }
        }
        return left
    }

    mutating func parsePrefix(
        bullet: Int?, minPrecedence: Int = 0
    ) throws(TLAError) -> Expr {
        let token = current
        if isSymbol("/\\") || isSymbol("\\/") {
            // Passed by name as an operator argument: Apply2(/\, ...)
            if isSymbol(",", at: 1) || isSymbol(")", at: 1) {
                let symbol = current.text
                advance()
                let left = Expr(.identifier("_op_a"), line: token.line)
                let right = Expr(.identifier("_op_b"), line: token.line)
                return Expr(
                    .lambda(parameters: ["_op_a", "_op_b"], body: Expr(
                        .binary(
                            symbol == "/\\" ? .and : .or, left, right),
                        line: token.line)),
                    line: token.line)
            }
            return try parseBulletList()
        }
        // Prefix minus passed by name: Apply(-., 3).
        if isSymbol("-"), isSymbol(".", at: 1),
           isSymbol(",", at: 2) || isSymbol(")", at: 2) {
            advance()
            advance()
            let operand = Expr(.identifier("_op_a"), line: token.line)
            return Expr(
                .lambda(parameters: ["_op_a"], body: Expr(
                    .unary(.negate, operand), line: token.line)),
                line: token.line)
        }
        if isSymbol("++"),
           userInfixOperators["++"] != nil,
           isSymbol(",", at: 1) || isSymbol(")", at: 1) {
            advance()
            let left = Expr(.identifier("_op_a"), line: token.line)
            let right = Expr(.identifier("_op_b"), line: token.line)
            return Expr(
                .lambda(parameters: ["_op_a", "_op_b"], body: Expr(
                    .functionCall(name: "++", arguments: [
                        CallArgument(label: nil, value: left),
                        CallArgument(label: nil, value: right),
                    ]), line: token.line)),
                line: token.line)
        }
        if isSymbol("~") {
            advance()
            let operand = try parsePrefixOperand(
                name: "~", low: 4, operandMinPrecedence: 4,
                bullet: bullet)
            return Expr(.unary(.not, operand), line: token.line)
        }
        if isSymbol("-"), userPrefixOperators.contains("-.") {
            advance()
            let operand = try parsePrefixOperand(
                name: "-.", low: 12, operandMinPrecedence: 12,
                bullet: bullet)
            return Expr(.functionCall(name: "-.", arguments: [
                CallArgument(label: nil, value: operand)
            ]), line: token.line)
        }
        if case .identifier(let labelName) = token.kind,
           !tlaKeywords.contains(labelName),
           isSymbol(":", at: 1), isSymbol(":", at: 2) {
            advance()
            advance()
            advance()
            let body = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(
                .label(name: labelName, body: body), line: token.line)
        }
        if isSymbol("-") {
            advance()
            // Prefix negation has precedence 12 in TLA+: looser
            // than * and \div (13 in SANY's table, 12 here), so
            // -7 \div 2 is -(7 \div 2); tighter than %, +, and
            // .., which then apply outside: -7 % 2 is (-7) % 2
            // and -3..3 is (-3)..3. A following operator
            // whose range reaches 12 (`-x \X s`) conflicts.
            let operand = try parsePrefixOperand(
                name: "-", low: 12, operandMinPrecedence: 12,
                bullet: bullet)
            return Expr(.unary(.negate, operand), line: token.line)
        }
        if isSymbol("[]") {
            // [][A]_vars is an action property; []P is always.
            if isSymbol("[", at: 1) {
                let saved = position
                advance()
                advance()
                let body = try parseExpr(minPrecedence: 0, bullet: nil)
                if isSymbol("]") {
                    advance()
                    if let subscriptExpression = try parseSubscript() {
                        return Expr(.actionBox(
                            body: body, subscript: subscriptExpression, isAlways: true
                        ), line: token.line)
                    }
                }
                position = saved
            }
            advance()
            let operand = try parsePrefixOperand(
                name: "[]", low: 4, operandMinPrecedence: 16,
                bullet: bullet)
            return Expr(.always(operand), line: token.line)
        }
        if isSymbol("<>") {
            advance()
            let operand = try parsePrefixOperand(
                name: "<>", low: 4, operandMinPrecedence: 16,
                bullet: bullet)
            return Expr(.eventually(operand), line: token.line)
        }
        if isKeyword("DOMAIN") || isKeyword("SUBSET") || isKeyword("UNION") {
            let keyword = token.text
            advance()
            // DOMAIN is 9-9, SUBSET/UNION 8-8: the operand
            // reaches over tighter operators (`SUBSET
            // 1..2`, `DOMAIN f + 1` group inside), and a
            // following operator at the prefix level
            // (`SUBSET s \cup t`, `DOMAIN f .. 3`) is a
            // precedence conflict.
            let operand = try parsePrefixOperand(
                name: keyword,
                low: keyword == "DOMAIN" ? 9 : 8,
                operandMinPrecedence: keyword == "DOMAIN" ? 11 : 9,
                bullet: bullet)
            let unary: UnaryOperator = keyword == "DOMAIN"
                ? .domain : keyword == "SUBSET" ? .subset : .unionSet
            return Expr(.unary(unary, operand), line: token.line)
        }
        if isKeyword("UNCHANGED") {
            advance()
            let operand = try parsePrefixOperand(
                name: "UNCHANGED", low: 4,
                operandMinPrecedence: 16, bullet: bullet)
            return Expr(.unchanged(operand), line: token.line)
        }
        if isKeyword("ENABLED") {
            advance()
            // Like []: the operand is a primary or nested
            // prefix form; an equality or prime needs
            // parentheses (ENABLED (x' = 1)), while a
            // following /\ or \/ stays outside.
            let operand = try parsePrefixOperand(
                name: "ENABLED", low: 4,
                operandMinPrecedence: 16, bullet: bullet)
            return Expr(.enabled(operand), line: token.line)
        }
        if isSymbol("\\E") || isSymbol("\\A") {
            let isUniversal = isSymbol("\\A")
            advance()
            let binders = try parseBinders()
            try expectSymbol(":")
            let body = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(
                .quantified(isUniversal: isUniversal, binders: binders, body: body),
                line: token.line
            )
        }
        if isKeyword("LAMBDA") {
            advance()
            var parameters = [try expectIdentifier().name]
            while isSymbol(",") {
                advance()
                parameters.append(try expectIdentifier().name)
            }
            try expectSymbol(":")
            let body = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(
                .lambda(parameters: parameters, body: body), line: token.line
            )
        }
        if isKeyword("CHOOSE") {
            advance()
            if isSymbol("<<") {
                let binders = try parseBinders()
                try expectSymbol(":")
                let body = try parseExpr(minPrecedence: 0, bullet: bullet)
                return Expr(
                    .choose(binder: binders[0], body: body), line: token.line
                )
            }
            let name = try expectIdentifier().name
            if isSymbol(":") {
                // Unbounded CHOOSE: an error only when evaluated
                // (TLC), so parse it over Any and let evaluation
                // fail if it is ever reached.
                advance()
                let body = try parseExpr(minPrecedence: 0, bullet: bullet)
                return Expr(
                    .choose(
                        binder: TLABinder(
                            name: name,
                            domain: Expr(.identifier("Any"), line: token.line)
                        ),
                        body: body
                    ),
                    line: token.line
                )
            }
            guard isSymbol("\\in") else {
                throw error(
                    "expected '\\in' or ':' after 'CHOOSE \(name)'"
                )
            }
            advance()
            let domain = try parseExpr(minPrecedence: 5, bullet: bullet)
            try expectSymbol(":")
            let body = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(
                .choose(binder: TLABinder(name: name, domain: domain), body: body),
                line: token.line
            )
        }
        if isKeyword("LET") {
            advance()
            var bindings: [TLALetBinding] = []
            while !isKeyword("IN") {
                if isKeyword("RECURSIVE") {
                    // LET RECURSIVE F(_) F(x) == ... IN ...: the
                    // declaration only licenses self-reference,
                    // which evaluation already allows.
                    advance()
                    _ = try expectIdentifier()
                    if isSymbol("(") {
                        advance()
                        while !isSymbol(")") { advance() }
                        advance()
                    }
                    continue
                }
                let name = try expectIdentifier().name
                // Recursive function in a LET: F[x \in S] == body.
                if isSymbol("[") {
                    advance()
                    let binders = try parseBinders()
                    try expectSymbol("]")
                    try expectSymbol("==")
                    let body = try parseExpr(
                        minPrecedence: 0, bullet: bullet)
                    bindings.append(TLALetBinding(
                        name: name, parameters: [],
                        value: Expr(
                            .functionConstructor(
                                binders: binders, body: body),
                            line: token.line),
                        operatorParameters: [:]
                    ))
                    continue
                }
                var parameters: [String] = []
                var operatorParameters: [String: Int] = [:]
                if isSymbol("(") {
                    advance()
                    while !isSymbol(")") {
                        let parameter = try expectIdentifier().name
                        parameters.append(parameter)
                        if isSymbol("(") {
                            advance()
                            var arity = 0
                            while !isSymbol(")") {
                                try expectSymbol("_")
                                arity += 1
                                if isSymbol(",") { advance() }
                            }
                            advance()
                            operatorParameters[parameter] = arity
                        }
                        if isSymbol(",") { advance() }
                    }
                    advance()
                }
                try expectSymbol("==")
                let value = try parseExpr(minPrecedence: 0, bullet: bullet)
                bindings.append(TLALetBinding(
                    name: name, parameters: parameters, value: value,
                    operatorParameters: operatorParameters
                ))
            }
            advance()
            let body = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(.letIn(bindings: bindings, body: body), line: token.line)
        }
        if isKeyword("IF") {
            advance()
            let condition = try parseExpr(minPrecedence: 0, bullet: bullet)
            try expectKeyword("THEN")
            let thenExpr = try parseExpr(minPrecedence: 0, bullet: bullet)
            try expectKeyword("ELSE")
            let elseExpr = try parseExpr(minPrecedence: 0, bullet: bullet)
            return Expr(
                .conditional(condition: condition, then: thenExpr, else: elseExpr),
                line: token.line
            )
        }
        if isKeyword("CASE") {
            advance()
            var arms: [(condition: Expr?, value: Expr)] = []
            while true {
                if isKeyword("OTHER") {
                    advance()
                    try expectSymbol("->")
                    arms.append((nil, try parseExpr(minPrecedence: 0, bullet: bullet)))
                } else {
                    let condition = try parseExpr(minPrecedence: 0, bullet: bullet)
                    try expectSymbol("->")
                    arms.append((
                        condition,
                        try parseExpr(minPrecedence: 0, bullet: bullet)
                    ))
                }
                guard isSymbol("[]") else { break }
                advance()
            }
            var result = Expr(
                .trap("CASE with no matching arm (undefined in TLA+)"),
                line: token.line
            )
            for arm in arms.reversed() {
                if let condition = arm.condition {
                    result = Expr(.conditional(
                        condition: condition, then: arm.value, else: result
                    ), line: token.line)
                } else {
                    result = arm.value
                }
            }
            return result
        }
        return try parsePostfix(
            bullet: bullet, minPrecedence: minPrecedence)
    }

    /// A bullet list: `/\` or `\/` items aligned in one column.
    /// The first bullet may be inline (`Spec == /\ Init`); the rest
    /// must start a line at the same column.
    mutating func parseBulletList() throws(TLAError) -> Expr {
        let first = current
        let symbol = first.text
        let column = first.column
        var items: [Expr] = []
        while isSymbol(symbol),
              items.isEmpty
                || (current.isFirstOnLine && current.column == column) {
            advance()
            items.append(try parseExpr(minPrecedence: 0, bullet: column))
        }
        let binaryOperator: BinaryOperator = symbol == "/\\" ? .and : .or
        let list = items.dropFirst().reduce(items[0]) { result, next in
            Expr(.binary(binaryOperator, result, next), line: next.line)
        }
        if isSymbol("=>"), current.isFirstOnLine,
           current.column == column {
            let line = current.line
            advance()
            let consequent = try parseExpr(
                minPrecedence: 1, bullet: column)
            return Expr(
                .binary(.implies, list, consequent), line: line)
        }
        return list
    }

    /// `x \in S, y \in T`, the shared-domain form `x, y \in S`,
    /// and the tuple form `<<a, b>> \in S`.
    mutating func parseBinders() throws(TLAError) -> [TLABinder] {
        var binders: [TLABinder] = []
        while true {
            if isSymbol("<<") {
                advance()
                var tupleNames = [try expectIdentifier().name]
                while isSymbol(",") {
                    advance()
                    tupleNames.append(try expectIdentifier().name)
                }
                try expectSymbol(">>")
                guard isSymbol("\\in") else {
                    throw error("expected '\\in' after tuple binder")
                }
                advance()
                let domain = try parseExpr(minPrecedence: 5, bullet: nil)
                binders.append(TLABinder(
                    name: "<<" + tupleNames.joined(separator: ", ") + ">>",
                    domain: domain, tupleNames: tupleNames
                ))
                guard isSymbol(",") else { break }
                advance()
                continue
            }
            var names = [try expectIdentifier().name]
            while isSymbol(","), case .identifier = peek(1).kind,
                  isSymbol(",", at: 2) || isSymbol("\\in", at: 2)
                    || isSymbol(":", at: 2) {
                // `x, y \in S`: a comma followed by a name that is
                // itself followed by `,` or `\in` shares the domain
                // that comes after the last name.
                advance()
                names.append(try expectIdentifier().name)
            }
            if isSymbol(":") {
                // Unbounded binder `\E x : P`, and the shared
                // form `\A X, Y, Z : P` (bcastByz): domain
                // Any, an evaluation failure only if actually
                // evaluated.
                for name in names {
                    binders.append(TLABinder(
                        name: name,
                        domain: Expr(
                            .identifier("Any"), line: current.line)
                    ))
                }
                break
            }
            guard isSymbol("\\in") else {
                throw error("expected '\\in' after binder '\(names[0])'")
            }
            advance()
            let domain = try parseExpr(minPrecedence: 5, bullet: nil)
            for name in names {
                binders.append(TLABinder(name: name, domain: domain))
            }
            guard isSymbol(",") else { break }
            advance()
        }
        return binders
    }

    /// `_vars`, `_<<x, y>>`, or nil when there is no subscript.
    mutating func parseSubscript() throws(TLAError) -> Expr? {
        if isSymbol("_") {
            advance()
            return try parsePostfix(bullet: nil)
        }
        if case .identifier(let name) = current.kind,
           name.hasPrefix("_"), name.count > 1 {
            let line = current.line
            advance()
            return Expr(.identifier(String(name.dropFirst())), line: line)
        }
        return nil
    }

    mutating func parsePostfix(
        bullet: Int?, minPrecedence: Int = 0
    ) throws(TLAError) -> Expr {
        var expression = try parsePrimary(bullet: bullet)
        while true {
            // Prime (precedence 15) is not consumed above
            // that level: `ENABLED x'` leaves it for the
            // prefix conflict check.
            if minPrecedence <= 15, isSymbol("'") {
                let line = current.line
                advance()
                expression = Expr(.prime(expression), line: line)
                continue
            }
            if isSymbol("[") {
                // Function application f[x] or f[x, y] (= f[<<x, y>>]).
                let line = current.line
                advance()
                var keys = [try parseExpr(minPrecedence: 0, bullet: nil)]
                while isSymbol(",") {
                    advance()
                    keys.append(try parseExpr(minPrecedence: 0, bullet: nil))
                }
                try expectSymbol("]")
                let key = keys.count == 1
                    ? keys[0]
                    : Expr(.arrayLiteral(keys), line: line)
                expression = Expr(
                    .tlaIndex(base: expression, key: key), line: line
                )
                continue
            }
            if isSymbol("!"), isSymbol("(", at: 1) {
                // `SafeAtProp!(b, v)` / `a!2!2!1!(I)`:
                // subexpression instantiation, replacing
                // the quantified formula's bound variables
                // with the arguments.
                let line = current.line
                advance()
                advance()
                var arguments: [Expr] = []
                if !isSymbol(")") {
                    while true {
                        arguments.append(try parseExpr(
                            minPrecedence: 0, bullet: nil))
                        guard isSymbol(",") else { break }
                        advance()
                    }
                }
                try expectSymbol(")")
                expression = Expr(
                    .subexpressionApply(
                        base: expression, arguments: arguments),
                    line: line)
                continue
            }
            if isSymbol("!"), isSymbol(":", at: 1) {
                // `Name!:`: the whole statement of a theorem
                // (or definition body), as Paxos's MCVoting
                // reads `QuorumNonEmpty!:` in an ASSUME and an
                // invariant. The empty selector marks it.
                let line = current.line
                advance()
                advance()
                expression = Expr(
                    .subexpression(base: expression, selector: ""),
                    line: line
                )
                continue
            }
            if isSymbol("!"), peek(1).isNumberOrIdentifier {
                let line = current.line
                advance()
                let selector: String
                if case .number(let index) = current.kind {
                    selector = String(index)
                    advance()
                } else {
                    selector = try expectIdentifier().name
                }
                // `V!ShowsSafeAt(Q, b, v)` where V is
                // instantiated in an EXTENDed module (MCPaxos
                // EXTENDS Paxos): the parser cannot know V is
                // an instance, but a call after the selector
                // makes it a qualified operator call.
                if isSymbol("(") {
                    func qualifiedName(of expr: Expr) -> String? {
                        switch expr.kind {
                        case .identifier(let name):
                            return name
                        case .subexpression(let base, let part):
                            return qualifiedName(of: base)
                                .map { "\($0)!\(part)" }
                        default:
                            return nil
                        }
                    }
                    if let baseName = qualifiedName(of: expression) {
                        advance()
                        var arguments: [CallArgument] = []
                        if !isSymbol(")") {
                            while true {
                                arguments.append(CallArgument(
                                    label: nil,
                                    value: try parseExpr(
                                        minPrecedence: 0, bullet: nil)))
                                guard isSymbol(",") else { break }
                                advance()
                            }
                        }
                        try expectSymbol(")")
                        expression = Expr(
                            .functionCall(
                                name: "\(baseName)!\(selector)",
                                arguments: arguments),
                            line: line)
                        continue
                    }
                }
                expression = Expr(
                    .subexpression(base: expression, selector: selector),
                    line: line
                )
                continue
            }
            if isSymbol(".") {
                let line = current.line
                advance()
                if case .number(let field) = current.kind {
                    advance()
                    expression = Expr(.tlaIndex(
                        base: expression,
                        key: Expr(.literal(.int(field)), line: line)
                    ), line: line)
                } else {
                    // Record selection r.a is not r["a"]: TLC's
                    // OPCODE_rs converts through toFcnRcd, which
                    // enumerates the domain, so a lazy function
                    // over STRING fails there. The .member kind
                    // carries that distinction to evaluation.
                    let field = try expectIdentifier().name
                    expression = Expr(
                        .member(base: expression, name: field),
                        line: line)
                }
                continue
            }
            break
        }
        return expression
    }

    mutating func parsePrimary(bullet: Int?) throws(TLAError) -> Expr {
        let token = current
        switch token.kind {
        case .number(let value):
            advance()
            return Expr(.literal(.int(value)), line: token.line)
        case .string(let value):
            advance()
            return Expr(.literal(.string(value)), line: token.line)
        case .identifier(let name):
            switch name {
            case "TRUE":
                advance()
                return Expr(.literal(.bool(true)), line: token.line)
            case "FALSE":
                advance()
                return Expr(.literal(.bool(false)), line: token.line)
            case "BOOLEAN":
                advance()
                return Expr(.setLiteral([
                    Expr(.literal(.bool(true)), line: token.line),
                    Expr(.literal(.bool(false)), line: token.line),
                ]), line: token.line)
            case _ where (name.hasPrefix("WF_") || name.hasPrefix("SF_"))
                && name.count > 3:
                // WF_vars(A), and WF_x(A) when the subscript is a
                // plain name the lexer glues to the prefix. The
                // bare WF_ (a tuple subscript follows, as in
                // WF_<<x, y>>(A)) is the next case.
                let suffix = String(name.dropFirst(3))
                advance()
                try expectSymbol("(")
                let action = try parseExpr(minPrecedence: 0, bullet: nil)
                try expectSymbol(")")
                return Expr(.fairness(
                    isStrong: name.hasPrefix("SF_"),
                    subscript: Expr(.identifier(suffix), line: token.line),
                    action: action
                ), line: token.line)
            case "WF_", "SF_":
                advance()
                var subscriptExpression = try parseSubscript()
                if subscriptExpression == nil {
                    subscriptExpression = try parseTupleOrNil()
                }
                guard let subscriptExpression else {
                    throw error("expected a subscript after '\(name)'")
                }
                try expectSymbol("(")
                let action = try parseExpr(minPrecedence: 0, bullet: nil)
                try expectSymbol(")")
                return Expr(.fairness(
                    isStrong: name == "SF_",
                    subscript: subscriptExpression, action: action
                ), line: token.line)
            default:
                break
            }
            if tlaKeywords.contains(name) {
                throw error("unexpected keyword \(name)")
            }
            advance()
            var qualifiedName = name
            while instanceNames.contains(qualifiedName),
                  isSymbol("!") {
                if case .identifier(let member) = peek(1).kind {
                    advance()
                    advance()
                    qualifiedName += "!" + member
                } else if isSymbol("-", at: 1), isSymbol(".", at: 2) {
                    // M!-. : the Neg operator of an Integers instance.
                    advance()
                    advance()
                    advance()
                    qualifiedName += "!-."
                } else if case .symbol(let symbol) = peek(1).kind,
                          Self.binaryOperators[symbol] != nil {
                    // N!+(1, 2): a named INSTANCE's infix operator
                    // applied as a function.
                    advance()
                    advance()
                    qualifiedName += "!" + symbol
                } else {
                    break
                }
            }
            if isSymbol("(") {
                advance()
                var arguments: [CallArgument] = []
                if !isSymbol(")") {
                    while true {
                        if isSymbol("_") {
                            throw error(
                                "operator arguments ('\(name)(_)') are not supported yet"
                            )
                        }
                        arguments.append(CallArgument(
                            label: nil,
                            value: try parseExpr(minPrecedence: 0, bullet: nil)
                        ))
                        guard isSymbol(",") else { break }
                        advance()
                    }
                }
                try expectSymbol(")")
                return Expr(
                    .functionCall(name: qualifiedName, arguments: arguments),
                    line: token.line
                )
            }
            return Expr(.identifier(qualifiedName), line: token.line)
        case .symbol("@"):
            advance()
            return Expr(.identifier("@"), line: token.line)
        case .symbol("<")
            where (peek(1).isNumberOrIdentifier
                   || isSymbol("*", at: 1))
                && isSymbol(">", at: 2)
                && peek(3).isNumberOrIdentifier
                && !isSymbol(".", at: 4):
            // A proof step reference used as an expression
            // operand (VoteProof's `SafeAt(e, w)' <=>
            // <4>4`): the statement established by that
            // step. Kept as the identifier "<4>4"; outside
            // a proof it is an unknown name, as it should
            // be, and inside a proof the prover resolves
            // it against the step's statement.
            let level = peek(1).text
            let label = peek(3).text
            advance()
            advance()
            advance()
            advance()
            return Expr(
                .identifier("<\(level)>\(label)"),
                line: token.line)
        case .symbol("("):
            advance()
            let inner = try parseExpr(minPrecedence: 0, bullet: nil)
            try expectSymbol(")")
            // Parentheses are semantically transparent except for
            // \X nesting: ({1} \X {2}) \X {3} is a set of pairs
            // whose first component is a pair, while the bare
            // {1} \X {2} \X {3} is a set of triples. The marker
            // label records the parentheses for the product case.
            if case .binary(.product, _, _) = inner.kind {
                return Expr(
                    .label(name: "\u{1}paren", body: inner),
                    line: token.line)
            }
            return inner
        case .symbol("{"):
            return try parseSetLiteral()
        case .symbol("<<"):
            return try parseTuple()
        case .symbol("["):
            return try parseBracket()
        case .symbol(let symbol)
            where Self.binaryOperators[symbol] != nil
                || userInfixOperators[symbol] != nil:
            // A builtin (or user) infix operator passed by name:
            // Fold(\cup, {}, s), SortSeq(s, <). Desugars to a
            // LAMBDA over two fresh parameters.
            advance()
            let left = Expr(.identifier("_op_a"), line: token.line)
            let right = Expr(.identifier("_op_b"), line: token.line)
            let body: Expr
            if let (binaryOperator, _, _) = Self.binaryOperators[symbol] {
                body = Expr(
                    .binary(binaryOperator, left, right), line: token.line)
            } else {
                body = Expr(.functionCall(name: symbol, arguments: [
                    CallArgument(label: nil, value: left),
                    CallArgument(label: nil, value: right),
                ]), line: token.line)
            }
            return Expr(
                .lambda(parameters: ["_op_a", "_op_b"], body: body),
                line: token.line
            )
        default:
            throw error("expected an expression, found '\(token.text)'")
        }
    }

    mutating func parseTupleOrNil() throws(TLAError) -> Expr? {
        guard isSymbol("<<") else { return nil }
        return try parseTuple()
    }

    mutating func parseTuple() throws(TLAError) -> Expr {
        let line = current.line
        try expectSymbol("<<")
        var elements: [Expr] = []
        if !isSymbol(">>") {
            while true {
                elements.append(try parseExpr(minPrecedence: 0, bullet: nil))
                guard isSymbol(",") else { break }
                advance()
            }
        }
        try expectSymbol(">>")
        if elements.count == 1, let subscriptExpression = try parseSubscript() {
            return Expr(.actionDiamond(
                body: elements[0], subscript: subscriptExpression
            ), line: line)
        }
        return Expr(.arrayLiteral(elements), line: line)
    }

    mutating func parseSetLiteral() throws(TLAError) -> Expr {
        let line = current.line
        try expectSymbol("{")
        if isSymbol("}") {
            advance()
            return Expr(.setLiteral([]), line: line)
        }
        // {x \in S : P} and {<<a, b>> \in S : P}
        let startsBinder: Bool
        if case .identifier = current.kind {
            // x \in S, or the shared-domain x, y \in S.
            var offset = 1
            while isSymbol(",", at: offset),
                  peek(offset + 1).isNumberOrIdentifier {
                offset += 2
            }
            startsBinder = isSymbol("\\in", at: offset)
        } else {
            startsBinder = isSymbol("<<")
        }
        if startsBinder {
            if isSymbol("<<") {
                // Only a tuple binder makes this a set builder; a
                // tuple element {<<1, 2>>} must fall through. Look
                // ahead for `<<name, ...>> \in`.
                var offset = 1
                var isTupleBinder = false
                if case .identifier = peek(offset).kind {
                    offset += 1
                    while isSymbol(",", at: offset),
                          case .identifier = peek(offset + 1).kind {
                        offset += 2
                    }
                    isTupleBinder = isSymbol(">>", at: offset)
                        && isSymbol("\\in", at: offset + 1)
                }
                if !isTupleBinder {
                    return try parseSetLiteralElements(line: line)
                }
            }
            let binders = try parseBinders()
            if isSymbol(":") {
                advance()
                let predicate = try parseExpr(minPrecedence: 0, bullet: nil)
                try expectSymbol("}")
                let element = binders[0].tupleNames.map { names in
                    Expr(.arrayLiteral(names.map {
                        Expr(.identifier($0), line: line)
                    }), line: line)
                } ?? Expr(.identifier(binders[0].name), line: line)
                return Expr(.setBuilder(
                    element: element,
                    binders: binders, predicate: predicate
                ), line: line)
            }
            // {x \in S} alone is a one-element set of a Bool; fall
            // through by rewinding is complex, so reject clearly.
            throw error(
                "expected ':' in set builder '{x \\in S : P}'"
            )
        }
        return try parseSetLiteralElements(line: line)
    }

    mutating func parseSetLiteralElements(line: Int) throws(TLAError) -> Expr {
        var elements = [try parseExpr(minPrecedence: 0, bullet: nil)]
        if isSymbol(":") {
            // {e : x \in S, y \in T}
            advance()
            let binders = try parseBinders()
            try expectSymbol("}")
            return Expr(.setBuilder(
                element: elements[0], binders: binders, predicate: nil
            ), line: line)
        }
        while isSymbol(",") {
            advance()
            elements.append(try parseExpr(minPrecedence: 0, bullet: nil))
        }
        try expectSymbol("}")
        return Expr(.setLiteral(elements), line: line)
    }

    /// The `[...]` family: records, functions, function/record sets,
    /// EXCEPT, and `[A]_vars`.
    mutating func parseBracket() throws(TLAError) -> Expr {
        let line = current.line
        try expectSymbol("[")
        // [x \in S |-> e] and [<<a, b>> \in S |-> e]
        let startsBinder: Bool
        if case .identifier = current.kind {
            // x \in S, or the shared-domain x, y \in S.
            var offset = 1
            while isSymbol(",", at: offset),
                  peek(offset + 1).isNumberOrIdentifier {
                offset += 2
            }
            startsBinder = isSymbol("\\in", at: offset)
        } else {
            startsBinder = isSymbol("<<")
        }
        if startsBinder {
            if isSymbol("<<") {
                var offset = 1
                var isTupleBinder = false
                if case .identifier = peek(offset).kind {
                    offset += 1
                    while isSymbol(",", at: offset),
                          case .identifier = peek(offset + 1).kind {
                        offset += 2
                    }
                    isTupleBinder = isSymbol(">>", at: offset)
                        && isSymbol("\\in", at: offset + 1)
                }
                if !isTupleBinder {
                    return try parseBracketRest(line: line)
                }
            }
            let binders = try parseBinders()
            try expectSymbol("|->")
            let body = try parseExpr(minPrecedence: 0, bullet: nil)
            try expectSymbol("]")
            return Expr(
                .functionConstructor(binders: binders, body: body), line: line
            )
        }
        return try parseBracketRest(line: line)
    }

    mutating func parseBracketRest(line: Int) throws(TLAError) -> Expr {
        // [a |-> 1, b |-> 2]
        if case .identifier = current.kind, isSymbol("|->", at: 1) {
            var entries: [DictionaryLiteralEntry] = []
            var seenFields: Set<String> = []
            while true {
                let field = try expectIdentifier().name
                guard seenFields.insert(field).inserted else {
                    throw error(
                        "duplicate field '\(field)' in record")
                }
                try expectSymbol("|->")
                entries.append(DictionaryLiteralEntry(
                    key: Expr(.literal(.string(field)), line: line),
                    value: try parseExpr(minPrecedence: 0, bullet: nil)
                ))
                guard isSymbol(",") else { break }
                advance()
            }
            try expectSymbol("]")
            return Expr(.dictionaryLiteral(entries), line: line)
        }
        // [a : S, b : T]
        if case .identifier = current.kind, isSymbol(":", at: 1) {
            var fields: [TLARecordField] = []
            var seenFields: Set<String> = []
            while true {
                let field = try expectIdentifier().name
                guard seenFields.insert(field).inserted else {
                    throw error(
                        "duplicate field '\(field)' in record set")
                }
                try expectSymbol(":")
                fields.append(TLARecordField(
                    name: field,
                    domain: try parseExpr(minPrecedence: 0, bullet: nil)
                ))
                guard isSymbol(",") else { break }
                advance()
            }
            try expectSymbol("]")
            return Expr(.recordSet(fields: fields), line: line)
        }
        let inner = try parseExpr(minPrecedence: 0, bullet: nil)
        if isKeyword("EXCEPT") {
            advance()
            var updates: [TLAExceptUpdate] = []
            while true {
                try expectSymbol("!")
                var path: [TLAExceptUpdate.Component] = []
                while true {
                    if isSymbol("[") {
                        advance()
                        var keys = [try parseExpr(
                            minPrecedence: 0, bullet: nil)]
                        while isSymbol(",") {
                            advance()
                            keys.append(try parseExpr(
                                minPrecedence: 0, bullet: nil))
                        }
                        try expectSymbol("]")
                        path.append(.key(
                            keys.count == 1
                                ? keys[0]
                                : Expr(.arrayLiteral(keys), line: line)
                        ))
                    } else if isSymbol(".") {
                        advance()
                        path.append(.field(try expectIdentifier().name))
                    } else {
                        break
                    }
                }
                guard !path.isEmpty else {
                    throw error("expected '![...]' or '!.field' after EXCEPT")
                }
                try expectSymbol("=")
                updates.append(TLAExceptUpdate(
                    path: path,
                    value: try parseExpr(minPrecedence: 0, bullet: nil)
                ))
                guard isSymbol(",") else { break }
                advance()
            }
            try expectSymbol("]")
            return Expr(.except(base: inner, updates: updates), line: line)
        }
        if isSymbol("->") {
            advance()
            let codomain = try parseExpr(minPrecedence: 0, bullet: nil)
            try expectSymbol("]")
            return Expr(
                .functionSet(domain: inner, codomain: codomain), line: line
            )
        }
        try expectSymbol("]")
        if let subscriptExpression = try parseSubscript() {
            return Expr(.actionBox(
                body: inner, subscript: subscriptExpression, isAlways: false
            ), line: line)
        }
        throw error(
            "'[expr]' alone is not a TLA+ expression; expected a record, "
                + "function, EXCEPT, or [A]_vars"
        )
    }
}

