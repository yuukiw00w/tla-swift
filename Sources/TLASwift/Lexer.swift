struct Token: Equatable, Sendable {
    enum Kind: Equatable, Sendable {
        case identifier(String)
        case intLiteral(Int)
        case stringLiteral(String)
        case symbol(String)
        case endOfFile
    }

    let kind: Kind
    let line: Int

    var description: String {
        switch kind {
        case .identifier(let name): return "'\(name)'"
        case .intLiteral(let value): return "'\(value)'"
        case .stringLiteral(let value): return "\"\(value)\""
        case .symbol(let symbol): return "'\(symbol)'"
        case .endOfFile: return "end of file"
        }
    }
}

struct Lexer {
    private let characters: [Character]
    private var index = 0
    private var line = 1

    init(source: String) {
        characters = Array(source)
    }

    mutating func tokenize() throws(TLAError) -> [Token] {
        var tokens: [Token] = []
        while true {
            try skipWhitespaceAndComments()
            guard index < characters.count else {
                tokens.append(Token(kind: .endOfFile, line: line))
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

    private mutating func skipWhitespaceAndComments() throws(TLAError) {
        while let character = current {
            if character == "\n" {
                line += 1
                index += 1
            } else if character == " " || character == "\t" || character == "\r" {
                index += 1
            } else if character == "/", peek(1) == "/" {
                while let inner = current, inner != "\n" { index += 1 }
            } else if character == "/", peek(1) == "*" {
                try skipBlockComment()
            } else {
                return
            }
        }
    }

    private mutating func skipBlockComment() throws(TLAError) {
        let startLine = line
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
        throw TLAError.parse(line: startLine, message: "unterminated block comment")
    }

    private mutating func nextToken() throws(TLAError) -> Token {
        guard let character = current else {
            return Token(kind: .endOfFile, line: line)
        }
        let tokenLine = line
        if character.isLetter || character == "_" {
            var name = ""
            while let inner = current, inner.isLetter || inner.isNumber || inner == "_" {
                name.append(inner)
                index += 1
            }
            return Token(kind: .identifier(name), line: tokenLine)
        }
        if character.isNumber {
            var digits = ""
            while let inner = current, inner.isNumber {
                digits.append(inner)
                index += 1
            }
            guard let value = Int(digits) else {
                throw TLAError.parse(line: tokenLine, message: "integer literal is too large: \(digits)")
            }
            return Token(kind: .intLiteral(value), line: tokenLine)
        }
        if character == "\"" {
            return Token(kind: .stringLiteral(try lexString(startLine: tokenLine)), line: tokenLine)
        }
        let threeCharacters = String([character, peek(1) ?? " ", peek(2) ?? " "])
        if threeCharacters == "..." || threeCharacters == "..<" {
            index += 3
            return Token(kind: .symbol(threeCharacters), line: tokenLine)
        }
        let twoCharacters = String([character, peek(1) ?? " "])
        let twoCharacterSymbols = ["+=", "-=", "==", "!=", "<=", ">=", "&&", "||", "->", "??"]
        if twoCharacterSymbols.contains(twoCharacters) {
            index += 2
            return Token(kind: .symbol(twoCharacters), line: tokenLine)
        }
        if "(){}[]?=<>!+-*:;,.".contains(character) {
            index += 1
            return Token(kind: .symbol(String(character)), line: tokenLine)
        }
        throw TLAError.parse(line: tokenLine, message: "unexpected character '\(character)'")
    }

    private mutating func lexString(startLine: Int) throws(TLAError) -> String {
        index += 1 // opening quote
        var value = ""
        while let character = current {
            switch character {
            case "\"":
                index += 1
                return value
            case "\n":
                throw TLAError.parse(line: startLine, message: "unterminated string literal")
            case "\\":
                index += 1
                guard let escaped = current else {
                    throw TLAError.parse(line: startLine, message: "unterminated string literal")
                }
                switch escaped {
                case "\"": value.append("\"")
                case "\\": value.append("\\")
                case "n": value.append("\n")
                case "t": value.append("\t")
                case "(":
                    throw TLAError.parse(
                        line: startLine,
                        message: "string interpolation is not supported yet"
                    )
                default:
                    throw TLAError.parse(line: startLine, message: "unsupported escape '\\\(escaped)'")
                }
                index += 1
            default:
                value.append(character)
                index += 1
            }
        }
        throw TLAError.parse(line: startLine, message: "unterminated string literal")
    }
}
