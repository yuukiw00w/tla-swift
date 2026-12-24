/// One piece of an interpolated string literal: literal
/// text, or the source of an interpolated expression
/// (parsed by the parser, which owns expressions).
enum StringLiteralSegment: Equatable, Sendable {
    case literal(String)
    case expression(String)
}

struct Token: Equatable, Sendable {
    enum Kind: Equatable, Sendable {
        case identifier(String)
        case intLiteral(Int)
        case stringLiteral(String)
        case interpolatedString([StringLiteralSegment])
        case symbol(String)
        /// A doc comment's text (without the `///` or `/** */`), which
        /// may carry tags. Ordinary comments are discarded.
        case docComment(String)
        case endOfFile
    }

    let kind: Kind
    let line: Int
    /// 1-based column of the token's first character.
    let column: Int
    /// The last line the token spans; differs from `line` only for a
    /// block doc comment. Tag adjacency is checked against it.
    var endLine: Int = 0

    init(kind: Kind, line: Int, column: Int = 1, endLine: Int = 0) {
        self.kind = kind
        self.line = line
        self.column = column
        self.endLine = endLine == 0 ? line : endLine
    }

    var description: String {
        switch kind {
        case .identifier(let name): return "'\(name)'"
        case .intLiteral(let value): return "'\(value)'"
        case .stringLiteral(let value): return "\"\(value)\""
        case .interpolatedString: return "an interpolated string"
        case .symbol(let symbol): return "'\(symbol)'"
        case .docComment: return "a doc comment"
        case .endOfFile: return "end of file"
        }
    }
}

struct Lexer {
    private let characters: [Character]
    /// Index of each line's first character, so a token's
    /// column is its offset from its line's start. The
    /// lexer advances `index` directly in many places;
    /// deriving the column from the offset keeps every
    /// advance correct without threading a counter.
    private let lineStarts: [Int]
    private var index = 0
    private var line = 1

    init(source: String) {
        characters = Array(source)
        var starts = [0]
        for (offset, character) in characters.enumerated()
        where character == "\n" {
            starts.append(offset + 1)
        }
        lineStarts = starts
    }

    /// 1-based column of the character at `offset`, which
    /// must be on the current line.
    private func column(at offset: Int) -> Int {
        offset - lineStarts[line - 1] + 1
    }

    mutating func tokenize() throws(TLAError) -> [Token] {
        var tokens: [Token] = []
        while true {
            try skipWhitespaceAndOrdinaryComments()
            if let doc = try lexDocComment() {
                tokens.append(doc)
                continue
            }
            guard index < characters.count else {
                tokens.append(Token(
                    kind: .endOfFile, line: line,
                    column: column(at: index)))
                return tokens
            }
            tokens.append(try nextToken())
        }
    }

    private var current: Character? {
        index < characters.count ? characters[index] : nil
    }

    private func peek(_ offset: Int) -> Character? {
        let position = index + offset
        return position < characters.count ? characters[position] : nil
    }

    /// Whitespace and ordinary comments. Doc comments (`///` and
    /// `/** */`) stop the skip: they are tokens, because they may
    /// carry tags.
    private mutating func skipWhitespaceAndOrdinaryComments() throws(TLAError) {
        while let character = current {
            if character == "\n" {
                line += 1
                index += 1
            } else if character == " " || character == "\t" || character == "\r" {
                index += 1
            } else if isDocCommentStart {
                return
            } else if character == "/", peek(1) == "/" {
                while let inner = current, inner != "\n" { index += 1 }
            } else if character == "/", peek(1) == "*" {
                try skipBlockComment()
            } else {
                return
            }
        }
    }

    private var isDocCommentStart: Bool {
        guard current == "/" else { return false }
        if peek(1) == "/", peek(2) == "/", peek(3) != "/" { return true }
        // `/** ... */` is a doc comment; `/**/` is an empty ordinary one.
        return peek(1) == "*" && peek(2) == "*" && peek(3) != "/"
    }

    private mutating func lexDocComment() throws(TLAError) -> Token? {
        guard isDocCommentStart else { return nil }
        let startLine = line
        let startColumn = column(at: index)
        if peek(1) == "/" {
            index += 3
            var text = ""
            while let inner = current, inner != "\n" {
                text.append(inner)
                index += 1
            }
            return Token(
                kind: .docComment(text), line: startLine,
                column: startColumn)
        }
        index += 3
        var text = ""
        while let character = current {
            if character == "*", peek(1) == "/" {
                index += 2
                return Token(
                    kind: .docComment(text), line: startLine,
                    column: startColumn, endLine: line)
            }
            if character == "\n" { line += 1 }
            text.append(character)
            index += 1
        }
        throw TLAError.parse(
            line: startLine, column: startColumn,
            message: "unterminated block comment")
    }

    private mutating func skipBlockComment() throws(TLAError) {
        let startLine = line
        let startColumn = column(at: index)
        var depth = 0
        while let character = current {
            if character == "/", peek(1) == "*" {
                depth += 1
                index += 2
            } else if character == "*", peek(1) == "/" {
                depth -= 1
                index += 2
                if depth == 0 { return }
            } else {
                if character == "\n" { line += 1 }
                index += 1
            }
        }
        throw TLAError.parse(
            line: startLine, column: startColumn,
            message: "unterminated block comment")
    }

    private mutating func nextToken() throws(TLAError) -> Token {
        guard let character = current else {
            return Token(
                kind: .endOfFile, line: line, column: column(at: index))
        }
        let tokenLine = line
        let tokenColumn = column(at: index)
        if character.isLetter || character == "_" {
            var name = ""
            while let inner = current, inner.isLetter || inner.isNumber || inner == "_" {
                name.append(inner)
                index += 1
            }
            return Token(kind: .identifier(name), line: tokenLine, column: tokenColumn)
        }
        if character == "$", peek(1)?.isNumber == true {
            // A closure's implicit argument (`$0` in
            // `queue.allSatisfy { $0 >= 0 }`), lexed as an
            // identifier so the parser can bind it.
            var name = "$"
            index += 1
            while let inner = current, inner.isNumber {
                name.append(inner)
                index += 1
            }
            return Token(kind: .identifier(name), line: tokenLine, column: tokenColumn)
        }
        if character.isNumber {
            var digits = ""
            while let inner = current, inner.isNumber {
                digits.append(inner)
                index += 1
            }
            // `1.5` / `1e3`: floating point is not supported yet
            // (tla-ts's number is bounded integers; Reals are a later
            // decision), and lexing it as `1` `.` `5` would give a
            // misleading parse error.
            if current == ".", peek(1)?.isNumber == true {
                throw TLAError.parse(
                    line: tokenLine, column: tokenColumn,
                    message: "floating-point literals are not supported yet; "
                        + "model numbers are Int"
                )
            }
            if let marker = current, marker == "e" || marker == "E",
               peek(1)?.isNumber == true
                || ((peek(1) == "+" || peek(1) == "-") && peek(2)?.isNumber == true) {
                throw TLAError.parse(
                    line: tokenLine, column: tokenColumn,
                    message: "floating-point literals are not supported yet; "
                        + "model numbers are Int"
                )
            }
            guard let value = Int(digits) else {
                throw TLAError.parse(
                    line: tokenLine, column: tokenColumn, message: "integer literal is too large: \(digits)")
            }
            return Token(kind: .intLiteral(value), line: tokenLine, column: tokenColumn)
        }
        if character == "\"" {
            return Token(kind: try lexString(startLine: tokenLine, startColumn: tokenColumn), line: tokenLine, column: tokenColumn)
        }
        let threeCharacters = String([character, peek(1) ?? " ", peek(2) ?? " "])
        if threeCharacters == "..." || threeCharacters == "..<" {
            index += 3
            return Token(kind: .symbol(threeCharacters), line: tokenLine, column: tokenColumn)
        }
        let twoCharacters = String([character, peek(1) ?? " "])
        let twoCharacterSymbols = [
            "+=", "-=", "*=", "/=", "%=", "==", "!=", "<=", ">=", "&&", "||", "->", "??",
        ]
        if twoCharacterSymbols.contains(twoCharacters) {
            index += 2
            return Token(kind: .symbol(twoCharacters), line: tokenLine, column: tokenColumn)
        }
        if "(){}[]?=<>!+-*/%:;,.@".contains(character) {
            index += 1
            return Token(kind: .symbol(String(character)), line: tokenLine, column: tokenColumn)
        }
        throw TLAError.parse(
                    line: tokenLine, column: tokenColumn, message: "unexpected character '\(character)'")
    }

    /// A string literal, plain or interpolated. An
    /// interpolation's expression source is captured with
    /// parenthesis balancing (nested strings included) and
    /// parsed by the parser.
    private mutating func lexString(
        startLine: Int, startColumn: Int
    ) throws(TLAError) -> Token.Kind {
        index += 1 // opening quote
        var segments: [StringLiteralSegment] = []
        var value = ""
        var interpolated = false
        while let character = current {
            switch character {
            case "\"":
                index += 1
                if !interpolated {
                    return .stringLiteral(value)
                }
                if !value.isEmpty {
                    segments.append(.literal(value))
                }
                return .interpolatedString(segments)
            case "\n":
                throw TLAError.parse(
                    line: startLine, column: startColumn,
                    message: "unterminated string literal")
            case "\\":
                index += 1
                guard let escaped = current else {
                    throw TLAError.parse(
                        line: startLine, column: startColumn,
                        message: "unterminated string literal")
                }
                switch escaped {
                case "\"": value.append("\"")
                case "\\": value.append("\\")
                case "n": value.append("\n")
                case "t": value.append("\t")
                case "r": value.append("\r")
                case "0": value.append("\0")
                case "(":
                    interpolated = true
                    if !value.isEmpty {
                        segments.append(.literal(value))
                        value = ""
                    }
                    index += 1 // the '('
                    segments.append(
                        .expression(
                            try lexInterpolation(
                                startLine: startLine,
                                startColumn: startColumn)))
                    continue
                case "u":
                    // `\u{41}`: a unicode scalar escape.
                    guard peek(1) == "{" else {
                        throw TLAError.parse(
                            line: startLine, column: startColumn,
                            message: "unsupported escape '\\u'; "
                                + "write '\\u{41}'")
                    }
                    var digits = ""
                    var offset = 2
                    while let digit = peek(offset), digit != "}" {
                        digits.append(digit)
                        offset += 1
                    }
                    guard peek(offset) == "}",
                          let code = UInt32(digits, radix: 16),
                          let scalar = Unicode.Scalar(code)
                    else {
                        throw TLAError.parse(
                            line: startLine, column: startColumn,
                            message: "invalid unicode escape "
                                + "'\\u{\(digits)}'")
                    }
                    value.append(Character(scalar))
                    index += offset + 1
                    continue
                default:
                    throw TLAError.parse(
                        line: startLine, column: startColumn,
                        message: "unsupported escape '\\\(escaped)'")
                }
                index += 1
            default:
                value.append(character)
                index += 1
            }
        }
        throw TLAError.parse(
            line: startLine, column: startColumn,
            message: "unterminated string literal")
    }

    /// The source inside a `\( ... )` interpolation, up to
    /// its matching close parenthesis. Nested strings (with
    /// their own interpolations) and comments do not count
    /// toward the balance.
    private mutating func lexInterpolation(
        startLine: Int, startColumn: Int
    ) throws(TLAError) -> String {
        var depth = 1
        var source = ""
        while let character = current {
            switch character {
            case "(":
                depth += 1
                source.append(character)
                index += 1
            case ")":
                depth -= 1
                index += 1
                if depth == 0 { return source }
                source.append(character)
            case "\"":
                // A nested string, copied verbatim; its own
                // interpolation parentheses are inside it.
                source.append(character)
                index += 1
                var nestedDepth = 0
                while let inner = current {
                    source.append(inner)
                    index += 1
                    if inner == "\\", let next = current {
                        source.append(next)
                        index += 1
                        if next == "(" { nestedDepth += 1 }
                    } else if inner == "(" {
                        if nestedDepth > 0 { nestedDepth += 1 }
                    } else if inner == ")" {
                        if nestedDepth > 0 { nestedDepth -= 1 }
                    } else if inner == "\"", nestedDepth == 0 {
                        break
                    } else if inner == "\n" {
                        throw TLAError.parse(
                            line: startLine, column: startColumn,
                            message: "unterminated string literal")
                    }
                }
            case "\n":
                throw TLAError.parse(
                    line: startLine, column: startColumn,
                    message: "unterminated string interpolation")
            default:
                source.append(character)
                index += 1
            }
        }
        throw TLAError.parse(
            line: startLine, column: startColumn,
            message: "unterminated string interpolation")
    }
}
