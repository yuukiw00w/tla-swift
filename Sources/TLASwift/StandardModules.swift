extension Value {
    var isDictionary: Bool {
        if case .dictionary = self { return true }
        return false
    }
    var isInfiniteSet: Bool {
        if case .infiniteSet = self { return true }
        return false
    }
}

/// The mutable runtime TLC's standard modules expose: registers
/// (`TLCGet`/`TLCSet`), the current level and behavior (`Trace`),
/// search statistics, the counterexample, `TLCCache` entries, and
/// `_Possible` counts. TLC keeps this state outside the model state
/// (a register write is not part of a state and does not affect
/// state equality), so it lives here rather than in the IR. It is
/// reset at the start of every `check`/`checkTLA` run. Concurrent
/// runs in one process share it, as concurrent TLC runs in one JVM
/// would share registers; the CLI runs one check per process.
final class TLCRuntime: @unchecked Sendable {
    static let shared = TLCRuntime()

    private let lock = CoreLock()
    /// One check at a time: registers, Trace, and statistics are
    /// run-global in TLC, so concurrent checks would corrupt each
    /// other's runtime state.
    let runLock = CoreLock()
    private var registers: [Int: Value] = [:]
    private var namedRegisters: [String: Value] = [:]
    private var cache: [String: Value] = [:]
    private var possibleCounts: [String: Int] = [:]
    private var possibleTotals: [String: Int] = [:]

    /// `TLCGet("level")`: 0 in the initial predicate and in a
    /// postcondition, 1 in an initial state, one more per step.
    var level = 0
    /// The behavior reaching the state being evaluated, as state
    /// records in variable order (`Trace`).
    var trace: [[VariableValue]] = []
    /// Whether the successor being constrained was already seen
    /// (`PickSuccessor` skips its guard then, as in TLC).
    var successorSeen = false
    /// While successors are being generated, `PickSuccessor`
    /// defers: whether it prompts depends on the finished
    /// successor being already seen, which is not known yet.
    var deferPickSuccessor = false
    var counterExample: Value?
    var counterExampleKeys: Set<String> = []
    var distinctStates = 0
    var generatedStates = 0
    var initialStates = 0
    var diameter = 0
    var queueStates = 0
    /// `TLCGet("spec")` fields: the model's variable and action
    /// names, set by the checker at the start of a run.
    var specVariables: [String] = []
    var specActions: [String] = []
    var specInits: [String] = []
    var specInvariants: [String] = []
    var specConstraints: [String] = []
    var specProperties: [String] = []
    /// Simulation statistics: the current trace's id and action
    /// counts (`stats.behavior`), and finished traces' depths
    /// (`stats.levelmean` / `levelvariance`).
    var traceID = 1
    var traceActionCounts: [String: Int] = [:]
    var finishedTraceLevels: [Int] = []
    var currentActionLine = 0
    /// Finished simulated traces, for `-simulate file=` output.
    var simulatedTraces: [[TraceStep]] = []
    /// `TLCGet("action")`: the action being evaluated, if any.
    var currentAction: String?
    /// In simulation there is no main checker, so the search
    /// statistics (`generated`, `distinct`, ...) are undefined
    /// registers, as in TLC; `stats` and `config` still read.
    var simulating = false
    /// `TLCGet("worker")` / stats.worker: 0 on the main thread
    /// (ASSUME evaluation, postconditions), 1 in the search.
    var workerID = 0
    /// `TLCGet("config")`: the run's mode record.
    var configRecord: Value?
    /// `-Dkey=value` system properties for `TLCGet("-Dkey")`.
    var defines: [String: String] = [:]
    /// Action call counts for `-simulate stats=...` reporting.
    var actionCounts: [String: Int] = [:]
    var coverage = false
    var toolMode = false
    /// `TLCSet("exit", TRUE)` was evaluated: stop with success.
    var exitRequested = false
    /// UniqueString intern order: TLC orders strings (and model
    /// values, by name) by when UniqueString first saw them —
    /// source order for literals and names in the module, then
    /// runtime-created strings after every source string. CHOOSE
    /// witnesses follow this order. Seeded from the source text
    /// at the start of a run; unseeded names rank on first use.
    private var internRanks: [String: Int] = [:]
    private var nextInternRank = 0

    func seedInternOrder(_ names: [String]) {
        lock.lock()
        defer { lock.unlock() }
        for name in names where internRanks[name] == nil {
            internRanks[name] = nextInternRank
            nextInternRank += 1
        }
    }

    func internRank(_ name: String) -> Int {
        lock.lock()
        defer { lock.unlock() }
        if let rank = internRanks[name] { return rank }
        let rank = nextInternRank
        internRanks[name] = rank
        nextInternRank += 1
        return rank
    }

    func reset() {
        lock.lock()
        defer { lock.unlock() }
        registers = [:]
        namedRegisters = [:]
        cache = [:]
        possibleCounts = [:]
        possibleTotals = [:]
        level = 0
        trace = []
        successorSeen = false
        deferPickSuccessor = false
        counterExample = nil
        counterExampleKeys = []
        distinctStates = 0
        generatedStates = 0
        initialStates = 0
        // The initial level: TLCGet("diameter") answers 1 in an
        // ASSUME, before any state is generated.
        diameter = 1
        queueStates = 0
        specVariables = []
        specActions = []
        specInits = []
        specInvariants = []
        specConstraints = []
        specProperties = []
        traceID = 1
        traceActionCounts = [:]
        finishedTraceLevels = []
        currentActionLine = 0
        simulatedTraces = []
        currentAction = nil
        simulating = false
        workerID = 0
        configRecord = nil
        defines = [:]
        actionCounts = [:]
        coverage = false
        toolMode = false
        exitRequested = false
        internRanks = [:]
        nextInternRank = 0
    }

    /// `TLCGet("all")`: each register index mapped to a tuple
    /// with one value per worker (one worker here).
    func allRegisters() -> Value {
        lock.lock()
        defer { lock.unlock() }
        return .dictionary(registers.keys.sorted().map {
            DictionaryEntry(
                key: .int($0), value: .array([registers[$0]!]))
        })
    }

    func register(_ key: Int) -> Value? {
        lock.lock()
        defer { lock.unlock() }
        return registers[key]
    }

    func setRegister(_ key: Int, _ value: Value) {
        lock.lock()
        defer { lock.unlock() }
        registers[key] = value
    }

    func namedRegister(_ key: String) -> Value? {
        lock.lock()
        defer { lock.unlock() }
        return namedRegisters[key]
    }

    func setNamedRegister(_ key: String, _ value: Value) {
        lock.lock()
        defer { lock.unlock() }
        namedRegisters[key] = value
    }

    func allNamedRegisters() -> Value {
        lock.lock()
        defer { lock.unlock() }
        return .dictionary(namedRegisters.keys.sorted().map {
            DictionaryEntry(key: .string($0), value: namedRegisters[$0]!)
        })
    }

    func cached(key: String) -> Value? {
        lock.lock()
        defer { lock.unlock() }
        return cache[key]
    }

    func storeCache(key: String, value: Value) {
        lock.lock()
        defer { lock.unlock() }
        cache[key] = value
    }

    func track(name: String, holds: Bool) {
        lock.lock()
        defer { lock.unlock() }
        possibleTotals[name, default: 0] += 1
        if holds {
            possibleCounts[name, default: 0] += 1
        }
    }

    func counts() -> Value {
        lock.lock()
        defer { lock.unlock() }
        return .dictionary(possibleTotals.keys.sorted().map { name in
            DictionaryEntry(
                key: .string(name),
                value: .array([
                    .int(possibleCounts[name] ?? 0),
                    .int(possibleTotals[name] ?? 0),
                ])
            )
        })
    }

    func checkName(_ name: String) -> Bool {
        lock.lock()
        defer { lock.unlock() }
        return (possibleCounts[name] ?? 0) > 0
    }

    func stats() -> Value {
        let levels = finishedTraceLevels
        let mean = levels.isEmpty
            ? 0 : levels.reduce(0, +) / levels.count
        let variance = levels.isEmpty
            ? 0
            : levels.reduce(0) { $0 + ($1 - mean) * ($1 - mean) }
                / levels.count
        return .dictionary([
            DictionaryEntry(key: .string("queue"), value: .int(queueStates)),
            // In simulation distinct is -1 (no state set is kept).
            DictionaryEntry(
                key: .string("distinct"),
                value: .int(simulating ? -1 : distinctStates)),
            DictionaryEntry(key: .string("initial"), value: .int(initialStates)),
            DictionaryEntry(key: .string("generated"), value: .int(generatedStates)),
            DictionaryEntry(key: .string("diameter"), value: .int(diameter)),
            DictionaryEntry(key: .string("worker"), value: .int(workerID)),
            // -1 without extended statistics, as in TLC.
            DictionaryEntry(key: .string("retries"), value: .int(-1)),
            DictionaryEntry(key: .string("distinctvalues"), value: .int(-1)),
            DictionaryEntry(key: .string("levelmean"), value: .int(mean)),
            DictionaryEntry(
                key: .string("levelvariance"), value: .int(variance)),
            DictionaryEntry(key: .string("traces"), value: .int(initialStates)),
            DictionaryEntry(
                key: .string("behavior"),
                value: .dictionary([
                    DictionaryEntry(key: .string("id"), value: .int(traceID)),
                    DictionaryEntry(
                        key: .string("actions"),
                        value: .dictionary(
                            traceActionCounts.keys.sorted().map {
                                DictionaryEntry(
                                    key: .string($0),
                                    value: .int(traceActionCounts[$0]!))
                            })),
                ])),
            DictionaryEntry(
                key: .string("actions"),
                // Empty in simulation without extended statistics.
                value: .dictionary(simulating ? [] : actionCounts.keys.sorted().map {
                    DictionaryEntry(
                        key: .string($0), value: .int(actionCounts[$0]!))
                })
            ),
        ])
    }
}

/// String literals and identifiers of a source text in first-
/// appearance order, for UniqueString intern seeding. Comments
/// are skipped (TLA+ `\*` and `(* *)`, Swift `//` and `/* */`);
/// escapes in string literals are resolved the way both
/// languages spell the common ones.
func internOrderNames(in source: String) -> [String] {
    let characters = Array(source)
    var names: [String] = []
    var seen: Set<String> = []
    func record(_ name: String) {
        if seen.insert(name).inserted { names.append(name) }
    }
    var index = 0
    while index < characters.count {
        let character = characters[index]
        let next: Character? = index + 1 < characters.count
            ? characters[index + 1] : nil
        if character == "\\", next == "*" {
            while index < characters.count, characters[index] != "\n" {
                index += 1
            }
        } else if character == "/", next == "/" {
            while index < characters.count, characters[index] != "\n" {
                index += 1
            }
        } else if (character == "(" && next == "*")
                    || (character == "/" && next == "*") {
            let closer: Character = character == "(" ? ")" : "/"
            var depth = 1
            index += 2
            while index < characters.count, depth > 0 {
                if characters[index] == character,
                   index + 1 < characters.count,
                   characters[index + 1] == "*" {
                    depth += 1
                    index += 2
                } else if characters[index] == "*",
                          index + 1 < characters.count,
                          characters[index + 1] == closer {
                    depth -= 1
                    index += 2
                } else {
                    index += 1
                }
            }
        } else if character == "\"" {
            index += 1
            var literal = ""
            while index < characters.count, characters[index] != "\"" {
                if characters[index] == "\\",
                   index + 1 < characters.count {
                    let escaped = characters[index + 1]
                    switch escaped {
                    case "n": literal.append("\n")
                    case "t": literal.append("\t")
                    case "r": literal.append("\r")
                    default: literal.append(escaped)
                    }
                    index += 2
                } else {
                    literal.append(characters[index])
                    index += 1
                }
            }
            index += 1
            record(literal)
        } else if character.isLetter || character == "_" {
            var name = ""
            while index < characters.count,
                  characters[index].isLetter
                    || characters[index].isNumber
                    || characters[index] == "_" {
                name.append(characters[index])
                index += 1
            }
            record(name)
        } else {
            index += 1
        }
    }
    return names
}

/// A state as a TLA+ record value, fields in variable order.
func stateRecord(_ state: [VariableValue]) -> Value {
    .dictionary(state.map {
        DictionaryEntry(key: .string($0.name), value: $0.value)
    })
}

/// TLC's CounterExample shape: a record with `state` (the set of
/// `<<index, stateRecord>>` pairs) and `action` (the set of
/// `<<fromPair, actionRecord, toPair>>` steps). The empty
/// counterexample (no violation) has both empty. `ToTrace` accepts
/// only values built here, not lookalike records.
func makeCounterExample(trace: [TraceStep]) -> Value {
    let pairs: [Value] = trace.enumerated().map { index, step in
        .array([.int(index + 1), stateRecord(step.state)])
    }
    var steps: [Value] = []
    for index in trace.indices.dropFirst() {
        let action = Value.dictionary([
            DictionaryEntry(
                key: .string("name"),
                value: .string(trace[index].action ?? "UnnamedAction")
            ),
            DictionaryEntry(
                key: .string("location"),
                value: .dictionary([
                    DictionaryEntry(key: .string("beginLine"), value: .int(0)),
                    DictionaryEntry(key: .string("beginColumn"), value: .int(0)),
                    DictionaryEntry(key: .string("endLine"), value: .int(0)),
                    DictionaryEntry(key: .string("endColumn"), value: .int(0)),
                    DictionaryEntry(
                        key: .string("module"),
                        value: .string("--TLA+ BUILTINS--")
                    ),
                ])
            ),
        ])
        steps.append(.array([pairs[index - 1], action, pairs[index]]))
    }
    let value = Value.dictionary([
        DictionaryEntry(key: .string("action"), value: .set(canonicalSetElements(steps))),
        DictionaryEntry(key: .string("state"), value: .set(canonicalSetElements(pairs))),
    ])
    TLCRuntime.shared.counterExampleKeys.insert(fingerprintKey(value))
    return value
}

func emptyCounterExample() -> Value {
    makeCounterExample(trace: [])
}

/// A canonical encoding of a value for fingerprinting and cache
/// keys: equal TLA+ values encode alike however they were written
/// (a tuple and the equal function, an interval and the equal set).
func fingerprintKey(_ value: Value) -> String {
    switch value {
    case .int(let int):
        return "i\(int);"
    case .bool(let bool):
        return bool ? "b1;" : "b0;"
    case .string(let string):
        return "s\(string.count):\(string);"
    case .enumeration(_, let caseName, let payloads):
        if payloads.isEmpty {
            return "s\(caseName.count):\(caseName);"
        }
        // A payload case fingerprints as the record it
        // prints as in TLA+.
        return fingerprintKey(.dictionary(
            [DictionaryEntry(key: .string("tag"), value: .string(caseName))]
                + payloads.enumerated().map { index, payload in
                    DictionaryEntry(
                        key: .string(payload.label ?? "arg\(index + 1)"),
                        value: payload.value)
                }))
    case .modelValue(let name):
        return "m\(name.count):\(name);"
    case .optional(let wrapped):
        return wrapped.map(fingerprintKey) ?? "m4:Null;"
    case .array(let elements):
        return "t["
            + elements.map(fingerprintKey).joined() + "];"
    case .set(let elements):
        return "S{"
            + canonicalSetElements(elements).map(fingerprintKey).joined()
            + "};"
    case .dictionary(let entries):
        if let elements = sequenceElements(of: value) {
            return fingerprintKey(.array(elements))
        }
        let sorted = entries.sorted {
            fingerprintKey($0.key) < fingerprintKey($1.key)
        }
        return "f["
            + sorted.map {
                fingerprintKey($0.key) + "->" + fingerprintKey($0.value)
            }.joined()
            + "];"
    case .infiniteSet(let set):
        return "I\(set);"
    }
}

/// `TLCFP`: a 32-bit fingerprint of a value. TLC's exact polynomial
/// is not reproduced (its pinned values are a conformance gap);
/// what is preserved is that it is a function of the value alone.
func tlcFingerprint(_ value: Value) -> Int {
    var hash: UInt64 = 0xcbf2_9ce4_8422_2325
    for byte in fingerprintKey(value).utf8 {
        hash ^= UInt64(byte)
        hash = hash &* 0x0000_0100_0000_01b3
    }
    return Int(Int32(truncatingIfNeeded: hash))
}

// MARK: - Json

/// TLC's Json conversion: a function on `1..n` is an array, any
/// other function is an object (string keys bare, other keys via
/// ToString), a set is an array in canonical order, a record is an
/// object, a model value is its name as a string. Infinite sets
/// (Nat, Seq(S), ...) are an evaluation failure.
func jsonText(of value: Value) throws(TLAError) -> String {
    switch value {
    case .string(let string):
        return jsonString(string)
    case .int(let int):
        return String(int)
    case .bool(let bool):
        return bool ? "true" : "false"
    case .modelValue(let name):
        return jsonString(name)
    case .enumeration(_, let caseName, let payloads):
        if payloads.isEmpty { return jsonString(caseName) }
        return try jsonText(of: .dictionary(
            [DictionaryEntry(key: .string("tag"), value: .string(caseName))]
                + payloads.enumerated().map { index, payload in
                    DictionaryEntry(
                        key: .string(payload.label ?? "arg\(index + 1)"),
                        value: payload.value)
                }))
    case .optional(let wrapped):
        guard let wrapped else {
            throw TLAError.evaluation(
                message: "Cannot convert value: unsupported value type Null"
            )
        }
        return try jsonText(of: wrapped)
    case .array(let elements):
        var parts: [String] = []
        for element in elements { parts.append(try jsonText(of: element)) }
        return "[" + parts.joined(separator: ",") + "]"
    case .set(let elements):
        try validateComparableElements(elements)
        var parts: [String] = []
        for element in canonicalSetElements(elements) {
            parts.append(try jsonText(of: element))
        }
        return "[" + parts.joined(separator: ",") + "]"
    case .dictionary:
        return try jsonFunctionText(of: value)
    case .infiniteSet:
        throw TLAError.evaluation(
            message: "Cannot convert value: unsupported value type \(value)"
        )
    }
}

private func jsonFunctionText(of value: Value) throws(TLAError) -> String {
    guard case .dictionary(let entries) = value else {
        throw TLAError.evaluation(message: "Cannot convert value: not a function")
    }
    if let elements = sequenceElements(of: value) {
        var parts: [String] = []
        for element in elements { parts.append(try jsonText(of: element)) }
        return "[" + parts.joined(separator: ",") + "]"
    }
    return try jsonObjectText(entries: entries)
}

private func jsonObjectText(entries: [DictionaryEntry]) throws(TLAError) -> String {
    let sorted = entries.sorted {
        fingerprintKey($0.key) < fingerprintKey($1.key)
    }
    // Record fields and string keys keep declaration order in TLC's
    // printed pairs; canonical key order is the deterministic
    // approximation used here (string keys sort as themselves).
    let ordered = entries.allSatisfy {
        if case .string = $0.key { return true }
        return false
    } ? entries : sorted
    var members: [String] = []
    for entry in ordered {
        let key: String
        switch entry.key {
        case .string(let string):
            key = string
        case .enumeration(_, let caseName, let payloads)
        where payloads.isEmpty:
            key = caseName
        default:
            key = tlaToString(entry.key)
        }
        members.append("\(jsonString(key)):\(try jsonText(of: entry.value))")
    }
    return "{" + members.joined(separator: ",") + "}"
}

func jsonArrayText(of value: Value) throws(TLAError) -> String {
    switch value {
    case .array, .set, .dictionary:
        return try jsonText(of: value)
    default:
        throw TLAError.evaluation(
            message: "Cannot convert value: unsupported value type \(value)"
        )
    }
}

func jsonObjectText(of value: Value) throws(TLAError) -> String {
    switch value {
    case .dictionary(let entries):
        // The empty function is a sequence, so TLC prints [].
        if entries.isEmpty { return "[]" }
        if sequenceElements(of: value) != nil,
           !entries.allSatisfy({ if case .string = $0.key { return true }; return false }) {
            return try jsonFunctionText(of: value)
        }
        return try jsonObjectText(entries: entries)
    case .array(let elements):
        var members: [String] = []
        for (offset, element) in elements.enumerated() {
            members.append(
                "\(jsonString(String(offset))):\(try jsonText(of: element))"
            )
        }
        return "{" + members.joined(separator: ",") + "}"
    default:
        throw TLAError.evaluation(
            message: "Cannot convert value: unsupported value type \(value)"
        )
    }
}

private func jsonString(_ string: String) -> String {
    var result = "\""
    for scalar in string.unicodeScalars {
        switch scalar {
        case "\"":
            result += "\\\""
        case "\\":
            result += "\\\\"
        case "\n":
            result += "\\n"
        case "\r":
            result += "\\r"
        case "\t":
            result += "\\t"
        default:
            if scalar.value < 0x20 {
                result += "\\u"
                    + String(scalar.value, radix: 16)
                        .paddedToFourHexDigits
            } else {
                result.unicodeScalars.append(scalar)
            }
        }
    }
    return result + "\""
}

/// A small JSON reader for JsonDeserialize: objects become records
/// (field order as written), arrays tuples, numbers must be 32-bit
/// integers, null is an evaluation failure, as in TLC.
struct JSONReader {
    private let characters: [Character]
    private var index = 0

    init(_ text: String) {
        characters = Array(text)
    }

    mutating func read() throws(TLAError) -> Value {
        let value = try readValue()
        // Gson checks the end strictly: a trailing comment is
        // not skipped here, unlike inside the document.
        while index < characters.count,
              " \n\r\t".contains(characters[index]) {
            index += 1
        }
        guard index == characters.count else {
            throw TLAError.evaluation(message: "trailing characters in JSON input")
        }
        return value
    }

    private mutating func skipWhitespace() {
        // Gson's lenient parser also skips // and /* */ comments.
        while index < characters.count {
            let character = characters[index]
            if character == " " || character == "\n"
                || character == "\r" || character == "\t" {
                index += 1
            } else if character == "/", index + 1 < characters.count,
                      characters[index + 1] == "/" {
                while index < characters.count,
                      characters[index] != "\n" {
                    index += 1
                }
            } else if character == "/", index + 1 < characters.count,
                      characters[index + 1] == "*" {
                index += 2
                while index + 1 < characters.count,
                      !(characters[index] == "*"
                        && characters[index + 1] == "/") {
                    index += 1
                }
                index = min(index + 2, characters.count)
            } else {
                break
            }
        }
    }

    /// A lenient name or string value: quoted (either quote) or a
    /// bare word up to a delimiter.
    private mutating func readLenientString() throws(TLAError) -> String {
        let character = try peek()
        if character == "\"" || character == "'" {
            return try readString()
        }
        var result = ""
        while index < characters.count,
              !" \n\r\t:,}]".contains(characters[index]) {
            result.append(characters[index])
            index += 1
        }
        guard !result.isEmpty else {
            throw TLAError.evaluation(
                message: "expected a value in JSON input")
        }
        return result
    }

    private mutating func peek() throws(TLAError) -> Character {
        skipWhitespace()
        guard index < characters.count else {
            throw TLAError.evaluation(message: "unexpected end of JSON input")
        }
        return characters[index]
    }

    private mutating func expect(_ character: Character) throws(TLAError) {
        guard try peek() == character else {
            throw TLAError.evaluation(
                message: "expected '\(character)' in JSON input"
            )
        }
        index += 1
    }

    private mutating func readValue() throws(TLAError) -> Value {
        switch try peek() {
        case "{":
            index += 1
            var entries: [DictionaryEntry] = []
            if try peek() == "}" {
                index += 1
                return .dictionary(entries)
            }
            while true {
                let key = try readLenientString()
                try expect(":")
                let value = try readValue()
                // A duplicate key: the last one wins.
                if let existing = entries.firstIndex(
                    where: { $0.key == .string(key) }) {
                    entries[existing] = DictionaryEntry(
                        key: .string(key), value: value)
                } else {
                    entries.append(DictionaryEntry(
                        key: .string(key), value: value))
                }
                if try peek() == "," {
                    index += 1
                    continue
                }
                try expect("}")
                return .dictionary(entries)
            }
        case "[":
            index += 1
            var elements: [Value] = []
            if try peek() == "]" {
                index += 1
                return .array(elements)
            }
            while true {
                elements.append(try readValue())
                if try peek() == "," {
                    index += 1
                    continue
                }
                try expect("]")
                return .array(elements)
            }
        case "\"", "'":
            return .string(try readString())
        case "t":
            try readLiteral("true")
            return .bool(true)
        case "f":
            try readLiteral("false")
            return .bool(false)
        case "n":
            try readLiteral("null")
            throw TLAError.evaluation(
                message: "Cannot convert value: unsupported JSON value null"
            )
        case let character
            where character.isNumber || character == "-":
            return try readNumber()
        default:
            return .string(try readLenientString())
        }
    }

    private mutating func readLiteral(_ literal: String) throws(TLAError) {
        for character in literal {
            guard index < characters.count, characters[index] == character else {
                throw TLAError.evaluation(message: "invalid JSON literal")
            }
            index += 1
        }
    }

    private mutating func readString() throws(TLAError) -> String {
        let quote = try peek()
        guard quote == "\"" || quote == "'" else {
            throw TLAError.evaluation(
                message: "expected '\"' in JSON input")
        }
        index += 1
        var result = ""
        while index < characters.count {
            let character = characters[index]
            index += 1
            switch character {
            case quote:
                return result
            case "\\":
                guard index < characters.count else { break }
                let escaped = characters[index]
                index += 1
                switch escaped {
                case "\"": result.append("\"")
                case "\\": result.append("\\")
                case "/": result.append("/")
                case "b": result.append("\u{08}")
                case "f": result.append("\u{0C}")
                case "n": result.append("\n")
                case "r": result.append("\r")
                case "t": result.append("\t")
                case "u":
                    var code = 0
                    for _ in 0..<4 {
                        guard index < characters.count,
                              let digit = characters[index].hexDigitValue else {
                            throw TLAError.evaluation(
                                message: "invalid \\u escape in JSON string"
                            )
                        }
                        code = code * 16 + digit
                        index += 1
                    }
                    guard let scalar = Unicode.Scalar(UInt32(code)) else {
                        throw TLAError.evaluation(
                            message: "invalid \\u escape in JSON string"
                        )
                    }
                    result.unicodeScalars.append(scalar)
                default:
                    throw TLAError.evaluation(
                        message: "invalid escape in JSON string"
                    )
                }
            default:
                result.append(character)
            }
        }
        throw TLAError.evaluation(message: "unterminated JSON string")
    }

    private mutating func readNumber() throws(TLAError) -> Value {
        var literal = ""
        while index < characters.count,
              characters[index].isNumber || "-+.eE".contains(characters[index]) {
            literal.append(characters[index])
            index += 1
        }
        guard let value = Int(literal),
              value >= Int32.min, value <= Int32.max else {
            throw TLAError.evaluation(
                message: "Cannot convert value: expected a 32-bit integer "
                    + "JSON number, but found \(literal)"
            )
        }
        return .int(value)
    }
}

func jsonPath(of value: Value, operatorName: String) throws(TLAError) -> String {
    guard case .string(let path) = value else {
        throw TLAError.evaluation(
            message: "the first argument of \(operatorName) should be a "
                + "string path, but instead it is: \(value)"
        )
    }
    return path
}

func writeJSONFile(path: String, text: String) throws(TLAError) {
    let directory = deletingLastPathComponent(of: path)
    if !directory.isEmpty {
        createDirectoryPath(directory)
    }
    if let error = writeTextFile(atPath: path, text: text) {
        throw TLAError.evaluation(
            message: "cannot write \(path): \(error)"
        )
    }
}

func readJSONFile(path: String) throws(TLAError) -> String {
    guard let text = readTextFile(atPath: path) else {
        throw TLAError.evaluation(
            message: "\(path) (No such file or directory)"
        )
    }
    return text
}

// MARK: - Bags

/// A bag is a function from elements to positive counts (Bags.tla).
/// Tuples and records are functions, so they can be bags.
func bagEntries(of value: Value, operatorName: String) throws(TLAError) -> [DictionaryEntry] {
    switch value {
    case .dictionary(let entries):
        return entries
    case .array(let elements):
        return elements.enumerated().map {
            DictionaryEntry(key: .int($0.offset + 1), value: $0.element)
        }
    default:
        throw TLAError.evaluation(
            message: "the argument of \(operatorName) should be a bag "
                + "(a function), but instead it is: \(value)"
        )
    }
}

func isABag(_ value: Value) -> Bool {
    guard let entries = try? bagEntries(of: value, operatorName: "IsABag") else {
        return false
    }
    return entries.allSatisfy {
        if case .int(let count) = $0.value { return count > 0 }
        return false
    }
}

/// The integer counts of a bag-like value; a non-function or a
/// non-integer count contributes nothing. TLC's Bags Java
/// overrides are total in this way: `3 (+) EmptyBag` is EmptyBag,
/// not an evaluation failure (corpus standard/bags).
func bagCounts(of value: Value) -> [(key: Value, count: Int)] {
    guard let entries = try? bagEntries(of: value, operatorName: "bag")
    else { return [] }
    return entries.compactMap { entry in
        if case .int(let count) = entry.value {
            return (entry.key, count)
        }
        return nil
    }
}

/// The counts of a function value for the Bags infix operators.
/// Both operands must be functions; for `(+)` they must be bags
/// (positive integer counts). Anything else is an evaluation
/// failure in TLC's override, not EmptyBag (the corpus cases
/// named `... = EmptyBag` record that failure).
func bagOperandCounts(
    _ value: Value, operatorName: String, side: String,
    requireBag: Bool
) throws(TLAError) -> [(key: Value, count: Int)] {
    let entries: [DictionaryEntry]
    do {
        entries = try bagEntries(of: value, operatorName: operatorName)
    } catch {
        throw TLAError.evaluation(
            message: "The \(side) argument of \(operatorName) should "
                + "be a bag, but instead it is: \(value)")
    }
    var counts: [(key: Value, count: Int)] = []
    for entry in entries {
        guard case .int(let count) = entry.value,
              !requireBag || count > 0 else {
            throw TLAError.evaluation(
                message: "The \(side) argument of \(operatorName) "
                    + "should be a bag, but instead it is: \(value)")
        }
        counts.append((entry.key, count))
    }
    return counts
}

/// `B1 (+) B2` (sign 1) and `B1 (-) B2` (sign -1). `(+)` requires
/// bags and crashes on 32-bit overflow; `(-)` requires functions
/// and drops non-positive results (checked subtraction; TLC's
/// 32-bit wrap is a flagged bug, not reproduced).
func bagCombine(
    _ left: Value, _ right: Value, sign: Int
) throws(TLAError) -> Value {
    let symbol = sign > 0 ? "(+)" : "(-)"
    var totals = try bagOperandCounts(
        left, operatorName: symbol, side: "first",
        requireBag: sign > 0)
    for (key, count) in try bagOperandCounts(
        right, operatorName: symbol, side: "second",
        requireBag: sign > 0) {
        if let index = totals.firstIndex(where: { valuesEqual($0.key, key) }) {
            if sign > 0 {
                let combined = totals[index].count
                    .addingReportingOverflow(count)
                guard !combined.overflow,
                      combined.partialValue <= Int(Int32.max) else {
                    throw TLAError.evaluation(
                        message: "Overflow when computing (+) of bags")
                }
                totals[index].count = combined.partialValue
            } else {
                // Checked 32-bit subtraction. TLC wraps here;
                // that is a flagged TLC bug we do not reproduce.
                let difference = totals[index].count - count
                guard difference >= Int(Int32.min),
                      difference <= Int(Int32.max) else {
                    throw TLAError.evaluation(
                        message: "Overflow when computing (-) of bags")
                }
                totals[index].count = difference
            }
        } else if sign > 0 {
            totals.append((key, count))
        }
    }
    return .dictionary(totals.filter { $0.count > 0 }.map {
        DictionaryEntry(key: $0.key, value: .int($0.count))
    })
}

/// `B1 \sqsubseteq B2`: both operands must be functions with
/// integer counts; every positive count of B1 is at most the
/// copies in B2.
func isSubBag(_ left: Value, of right: Value) throws(TLAError) -> Bool {
    let leftCounts = try bagOperandCounts(
        left, operatorName: "\\sqsubseteq", side: "first",
        requireBag: false)
    let rightCounts = try bagOperandCounts(
        right, operatorName: "\\sqsubseteq", side: "second",
        requireBag: false)
    for (key, count) in leftCounts where count > 0 {
        let copies = rightCounts.first(where: { valuesEqual($0.key, key) })?.count ?? 0
        if count > copies { return false }
    }
    return true
}

/// `SubBag(B)`: every subbag of B.
func subBags(of value: Value) -> Value {
    var bags: [[DictionaryEntry]] = [[]]
    for (key, count) in bagCounts(of: value) where count > 0 {
        bags = bags.flatMap { prefix in
            (0...count).map { copies in
                copies == 0
                    ? prefix
                    : prefix + [DictionaryEntry(key: key, value: .int(copies))]
            }
        }
    }
    return .set(canonicalSetElements(bags.map(Value.dictionary)))
}

// MARK: - Randomization

/// RandomSubset / RandomSetOfSubsets pick deterministically here:
/// the first subsets in canonical combination order. TLC picks with
/// a seeded RNG, so a model may only rely on properties that hold
/// for every pick — which is also all TLC guarantees. The argument
/// validation (finite set, counts in range) matches TLC's failures.
func combinations<T>(_ elements: [T], choose count: Int) -> [[T]] {
    guard count >= 0, count <= elements.count else { return [] }
    if count == 0 { return [[]] }
    guard let first = elements.first else { return [] }
    let rest = Array(elements.dropFirst())
    return combinations(rest, choose: count - 1).map { [first] + $0 }
        + combinations(rest, choose: count)
}
