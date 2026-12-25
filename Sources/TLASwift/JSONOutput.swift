/// Machine-readable rendering of every command outcome:
/// one JSON object carrying the command, a status word,
/// the process exit code, and the structured detail
/// (verdict, explored states, counterexample trace, lint
/// diagnostics, proof obligations). The CLI prints this
/// object and nothing else under `--format json`; the
/// human rendering stays the default and is unchanged.
///
/// The encoder is hand-rolled and Foundation-free, like
/// the rest of the core (the Wasm build links no
/// Foundation), with keys in insertion order so output
/// is deterministic. Values keep their types: integers,
/// booleans, strings, and arrays are native JSON; enum
/// cases, dictionaries, optionals, sets, model values,
/// and infinite sets are tagged objects (`{"type": ...}`)
/// so a consumer can tell `.alice` from `"alice"` and a
/// set from an array.

/// A JSON value with ordered object keys.
enum JSONValue {
    case null
    case bool(Bool)
    case int(Int)
    case string(String)
    case array([JSONValue])
    case object([(String, JSONValue)])

    var rendered: String {
        switch self {
        case .null: return "null"
        case .bool(let value): return value ? "true" : "false"
        case .int(let value): return String(value)
        case .string(let value): return Self.quoted(value)
        case .array(let elements):
            return "[" + elements.map(\.rendered)
                .joined(separator: ",") + "]"
        case .object(let fields):
            return "{" + fields.map {
                Self.quoted($0.0) + ":" + $0.1.rendered
            }.joined(separator: ",") + "}"
        }
    }

    static func quoted(_ value: String) -> String {
        var result = "\""
        for scalar in value.unicodeScalars {
            switch scalar {
            case "\"": result += "\\\""
            case "\\": result += "\\\\"
            case "\n": result += "\\n"
            case "\r": result += "\\r"
            case "\t": result += "\\t"
            default:
                if scalar.value < 0x20 {
                    result += "\\u"
                    let hex = String(scalar.value, radix: 16)
                    result += String(
                        repeating: "0", count: 4 - hex.count)
                    result += hex
                } else {
                    result.unicodeScalars.append(scalar)
                }
            }
        }
        return result + "\""
    }
}

extension Value {
    var json: JSONValue {
        switch self {
        case .int(let value): return .int(value)
        case .bool(let value): return .bool(value)
        case .string(let value): return .string(value)
        case .enumeration(let typeName, let caseName, let payloads):
            return .object([
                ("type", .string("enum")),
                ("typeName", .string(typeName)),
                ("case", .string(caseName)),
                ("payloads", .array(payloads.map { payload in
                    .object([
                        ("label", payload.label.map(JSONValue.string)
                            ?? .null),
                        ("value", payload.value.json),
                    ])
                })),
            ])
        case .dictionary(let entries):
            return .object([
                ("type", .string("dictionary")),
                ("entries", .array(entries.map { entry in
                    .object([
                        ("key", entry.key.json),
                        ("value", entry.value.json),
                    ])
                })),
            ])
        case .optional(let wrapped):
            return .object([
                ("type", .string("optional")),
                ("value", wrapped?.json ?? .null),
            ])
        case .array(let elements):
            return .array(elements.map(\.json))
        case .set(let elements):
            return .object([
                ("type", .string("set")),
                ("elements", .array(elements.map(\.json))),
            ])
        case .modelValue(let name):
            return .object([
                ("type", .string("modelValue")),
                ("name", .string(name)),
            ])
        case .infiniteSet:
            return .object([
                ("type", .string("infiniteSet")),
                ("description", .string(description)),
            ])
        }
    }
}

private func stateJSON(_ state: [VariableValue]) -> JSONValue {
    .object(state.map { ($0.name, $0.value.json) })
}

private func traceJSON(_ trace: [TraceStep]) -> JSONValue {
    .array(trace.map { step in
        .object([
            ("action", step.action.map(JSONValue.string) ?? .null),
            ("state", stateJSON(step.state)),
        ])
    })
}

private func counterexampleJSON(
    _ counterexample: ProofCounterexample
) -> JSONValue {
    var fields: [(String, JSONValue)] = [
        ("invariant", .string(counterexample.invariant)),
    ]
    switch counterexample.obligation {
    case .initial:
        fields.append(("obligation", .string("initial")))
    case .step(let action):
        fields.append(("obligation", .string("step")))
        fields.append(("action", .string(action)))
    }
    fields.append(("before", stateJSON(counterexample.before)))
    fields.append((
        "after",
        counterexample.after.map(stateJSON) ?? .null))
    return .object(fields)
}

/// The `config` field carrying a config discovery:
/// the path read and whether it was explicit,
/// discovered beside the model, or absent (null).
private func configJSON(
    _ config: ConfigDiscovery
) -> (String, JSONValue) {
    guard let path = config.path else {
        return ("config", .null)
    }
    return ("config", .object([
        ("path", .string(path)),
        ("source", .string(config.source.rawValue)),
    ]))
}

/// A check result as one JSON object, with the same exit
/// code `renderCheckResult` assigns the human rendering.
/// A config discovery, when given, is carried as the
/// `config` field.
public func renderCheckResultJSON(
    _ result: CheckResult,
    config: ConfigDiscovery? = nil
) -> RenderedCheckResult {
    let exitCode = renderCheckResult(result).exitCode
    var fields: [(String, JSONValue)] = [
        ("command", .string("check")),
    ]
    switch result {
    case .violated(let violation):
        fields += [
            ("status", .string("violated")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(violation.exploredStates)),
            ("violation", .object([
                ("invariant", .string(violation.invariant)),
                ("isProperty", .bool(violation.isProperty)),
                ("trace", traceJSON(violation.trace)),
            ])),
        ]
    case .actionViolated(let violation):
        fields += [
            ("status", .string("actionViolated")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(violation.exploredStates)),
            ("violation", .object([
                ("property", .string(violation.property)),
                ("trace", traceJSON(violation.trace)),
            ])),
        ]
    case .temporalViolated(let violation):
        fields += [
            ("status", .string("temporalViolated")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(violation.exploredStates)),
            ("violation", .object([
                ("property", .string(violation.property)),
                ("kind", .string(violation.kind.jsonName)),
                ("trace", traceJSON(violation.trace)),
                ("loopBackToState",
                 violation.loopBackToState.map(JSONValue.int)
                    ?? .null),
                ("loopAction",
                 violation.loopAction.map(JSONValue.string)
                    ?? .null),
            ])),
        ]
    case .deadlocked(let deadlock):
        fields += [
            ("status", .string("deadlocked")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(deadlock.exploredStates)),
            ("deadlock", .object([
                ("trace", traceJSON(deadlock.trace)),
            ])),
        ]
    case .postconditionViolated(let violation):
        fields += [
            ("status", .string("postconditionViolated")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(violation.exploredStates)),
            ("violation", .object([
                ("name", .string(violation.name)),
            ])),
        ]
    case .crashed(let crash):
        fields += [
            ("status", .string("crashed")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(crash.exploredStates)),
            ("crash", .object([
                ("code", .string("evaluation")),
                ("message", .string(crash.message)),
                ("trace", traceJSON(crash.trace)),
            ])),
        ]
    case .noViolationWithinBound(let exploredStates, let bound):
        fields += [
            ("status", .string("noViolationWithinBound")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(exploredStates)),
            ("bound", .int(bound)),
        ]
    case .temporalUndecidedWithinBound(
        let exploredStates, let bound, let properties):
        fields += [
            ("status", .string("temporalUndecidedWithinBound")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(exploredStates)),
            ("bound", .int(bound)),
            ("properties", .array(properties.map(JSONValue.string))),
        ]
    case .noViolationExhausted(let exploredStates):
        fields += [
            ("status", .string("noViolationExhausted")),
            ("exitCode", .int(Int(exitCode))),
            ("exploredStates", .int(exploredStates)),
        ]
    }
    if let config {
        fields.append(configJSON(config))
    }
    return RenderedCheckResult(
        text: JSONValue.object(fields).rendered,
        exitCode: exitCode)
}

extension TemporalPropertyKind {
    var jsonName: String {
        switch self {
        case .always: return "always"
        case .eventually: return "eventually"
        case .alwaysEventually: return "alwaysEventually"
        case .eventuallyAlways: return "eventuallyAlways"
        case .leadsTo: return "leadsTo"
        case .refines: return "refines"
        }
    }
}

/// Lint diagnostics as one JSON object: exit 0 when
/// clean, 1 with warnings, as the human rendering.
/// `defaultFile` names the file for diagnostics that
/// carry none (the CLI passes the first model file, as
/// its human output does).
public func renderLintDiagnosticsJSON(
    _ diagnostics: [LintDiagnostic],
    defaultFile: String? = nil,
    config: ConfigDiscovery? = nil
) -> RenderedCheckResult {
    let exitCode: Int32 = diagnostics.isEmpty ? 0 : 1
    var fields: [(String, JSONValue)] = [
        ("command", .string("lint")),
        ("status", .string(
            diagnostics.isEmpty ? "clean" : "warnings")),
        ("exitCode", .int(Int(exitCode))),
        ("diagnostics", .array(diagnostics.map { diagnostic in
            .object([
                ("rule", .string(diagnostic.rule)),
                ("message", .string(diagnostic.message)),
                ("file", (diagnostic.file ?? defaultFile)
                    .map(JSONValue.string) ?? .null),
                ("line", diagnostic.line.map(JSONValue.int)
                    ?? .null),
            ])
        })),
    ]
    if let config {
        fields.append(configJSON(config))
    }
    return RenderedCheckResult(
        text: JSONValue.object(fields).rendered,
        exitCode: exitCode)
}

/// A proof attempt (invariant induction plus temporal
/// properties) as one JSON object. The exit code is the
/// CLI's: 0 proved, 1 refuted, 3 undecided or unproven.
/// A vacuous invariant attempt beside temporal results
/// (temporal properties but no invariant) does not make
/// the outcome undecided, as in the human rendering.
public func renderProofAttemptJSON(
    _ attempt: ProofAttempt,
    temporal: [TemporalProofResult],
    config: ConfigDiscovery? = nil
) -> RenderedCheckResult {
    let invariantAttemptIsVacuous = !temporal.isEmpty
        && attempt.result == .undecided(
            reason: "the model has no invariant to prove",
            obligation: nil)
    var exitCode: Int32 = 0
    var invariantFields: [(String, JSONValue)] = []
    switch attempt.result {
    case .proved(let invariants, let obligations):
        invariantFields = [
            ("status", .string("proved")),
            ("invariants", .array(invariants.map(JSONValue.string))),
            ("obligations", .int(obligations)),
        ]
    case .refuted(let counterexample):
        exitCode = 1
        invariantFields = [
            ("status", .string("refuted")),
            ("counterexample", counterexampleJSON(counterexample)),
            ("suggestedLemmas", .array(
                attempt.suggestedLemmas.map(JSONValue.string))),
            ("synthesizedLemmas", .array(
                attempt.synthesizedLemmas.map(JSONValue.string))),
        ]
    case .undecided(let reason, let obligation):
        if !invariantAttemptIsVacuous { exitCode = 3 }
        invariantFields = [
            ("status", .string(
                invariantAttemptIsVacuous ? "vacuous" : "undecided")),
            ("code", .string(
                invariantAttemptIsVacuous ? "vacuous" : "undecided")),
            ("reason", .string(reason)),
            ("obligation", obligation.map(JSONValue.string)
                ?? .null),
        ]
    }
    let temporalJSON = temporal.map { result -> JSONValue in
        var fields: [(String, JSONValue)] = [
            ("property", .string(result.property)),
            ("kind", .string(result.kind.jsonName)),
        ]
        switch result.status {
        case .proved(let method):
            fields += [
                ("status", .string("proved")),
                ("method", .string(method)),
            ]
        case .unproven(let reason):
            if exitCode == 0 { exitCode = 3 }
            fields += [
                ("status", .string("unproven")),
                ("reason", .string(reason)),
            ]
        case .refuted(let violation):
            exitCode = 1
            fields += [
                ("status", .string("refuted")),
                ("trace", traceJSON(violation.trace)),
                ("loopBackToState",
                 violation.loopBackToState.map(JSONValue.int)
                    ?? .null),
                ("loopAction",
                 violation.loopAction.map(JSONValue.string)
                    ?? .null),
            ]
        }
        return .object(fields)
    }
    let status: String
    if exitCode == 1 {
        status = "refuted"
    } else if exitCode == 3 {
        status = "undecided"
    } else {
        status = "proved"
    }
    var fields: [(String, JSONValue)] = [
        ("command", .string("prove")),
        ("status", .string(status)),
        ("exitCode", .int(Int(exitCode))),
        ("invariant", .object(invariantFields)),
        ("temporal", .array(temporalJSON)),
    ]
    if let config {
        fields.append(configJSON(config))
    }
    return RenderedCheckResult(
        text: JSONValue.object(fields).rendered,
        exitCode: exitCode)
}

/// THEOREM/PROOF obligation results as one JSON object,
/// for `tla tlapm` and the theorem path of `tla prove`:
/// exit 0 when every obligation is proved, 1 when one
/// is refuted, 3 when some stay unproven -- including
/// no theorems at all, where nothing was discharged.
public func renderTheoremProofsJSON(
    _ theorems: [TheoremProofResult],
    command: String,
    config: ConfigDiscovery? = nil
) -> RenderedCheckResult {
    var exitCode: Int32 = theorems.isEmpty ? 3 : 0
    let theoremsJSON = theorems.map { theorem -> JSONValue in
        let obligations = theorem.obligations.map {
            obligation -> JSONValue in
            var fields: [(String, JSONValue)] = [
                ("name", .string(obligation.name)),
                ("line", .int(obligation.line)),
            ]
            switch obligation.status {
            case .proved:
                fields.append(("status", .string("proved")))
            case .unproven(let reason):
                if exitCode == 0 { exitCode = 3 }
                fields += [
                    ("status", .string("unproven")),
                    ("reason", .string(reason)),
                ]
            case .refuted(let counterexample):
                exitCode = 1
                fields += [
                    ("status", .string("refuted")),
                    ("counterexample",
                     counterexampleJSON(counterexample)),
                ]
            case .refutedState(let state):
                exitCode = 1
                fields += [
                    ("status", .string("refuted")),
                    ("state", stateJSON(state)),
                ]
            }
            return .object(fields)
        }
        return .object([
            ("kind", .string(theorem.kind)),
            ("name", .string(theorem.name)),
            ("line", .int(theorem.line)),
            ("obligations", .array(obligations)),
        ])
    }
    let status: String
    if exitCode == 1 {
        status = "refuted"
    } else if exitCode == 3 {
        status = "unproven"
    } else {
        status = "proved"
    }
    var fields: [(String, JSONValue)] = [
        ("command", .string(command)),
        ("status", .string(status)),
        ("exitCode", .int(Int(exitCode))),
        ("theorems", .array(theoremsJSON)),
    ]
    if let config {
        fields.append(configJSON(config))
    }
    return RenderedCheckResult(
        text: JSONValue.object(fields).rendered,
        exitCode: exitCode)
}

/// A diagnostic error as one JSON object (exit 2), with
/// the file, line, and column when the error carries
/// them. `rendered` is the human snippet form, when the
/// caller rendered one.
public func renderErrorJSON(
    _ error: TLAError,
    command: String,
    rendered: String? = nil
) -> RenderedCheckResult {
    var file: String?
    var line: Int?
    var column: Int?
    var message = error.description
    var current = error
    while case .inFile(let name, let inner) = current {
        file = name
        current = inner
    }
    switch current {
    case .parse(let parseLine, let errorColumn, let errorMessage):
        line = parseLine
        column = errorColumn
        message = errorMessage
    case .semantic(let errorLine, let errorColumn, let errorMessage),
         .config(let errorLine, let errorColumn, let errorMessage),
         .missingModule(
            _, let errorLine, let errorColumn, let errorMessage):
        line = errorLine
        column = errorColumn
        message = errorMessage
    case .evaluation(let errorMessage):
        message = errorMessage
    case .invalidModuleName, .invalidBound, .inFile:
        break
    }
    var fields: [(String, JSONValue)] = [
        ("code", .string(error.code)),
        ("message", .string(message)),
        ("file", file.map(JSONValue.string) ?? .null),
        ("line", line.map(JSONValue.int) ?? .null),
        ("column", column.map(JSONValue.int) ?? .null),
    ]
    if let rendered {
        fields.append(("rendered", .string(rendered)))
    }
    let object = JSONValue.object([
        ("command", .string(command)),
        ("status", .string("error")),
        ("exitCode", .int(2)),
        ("error", .object(fields)),
    ])
    return RenderedCheckResult(text: object.rendered, exitCode: 2)
}

/// A usage or file error (no structured diagnostic) as
/// one JSON object, exit 2. `code` is the taxonomy
/// class: `usage` by default, `file` for a file the
/// CLI could not read.
public func renderMessageErrorJSON(
    _ message: String,
    command: String,
    code: String = "usage"
) -> RenderedCheckResult {
    let object = JSONValue.object([
        ("command", .string(command)),
        ("status", .string("error")),
        ("exitCode", .int(2)),
        ("error", .object([
            ("code", .string(code)),
            ("message", .string(message)),
        ])),
    ])
    return RenderedCheckResult(text: object.rendered, exitCode: 2)
}
