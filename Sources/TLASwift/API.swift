/// A value a state variable can hold in the supported Swift subset.
/// One entry of a dictionary value, in declaration order.
public struct DictionaryEntry: Equatable, Hashable, Sendable {
    public let key: Value
    // Internal setter: EXCEPT writes the updated
    // value in place instead of rebuilding the
    // entry (and copying its key) per update
    // (slice 159). External readers see a let.
    public internal(set) var value: Value

    public init(key: Value, value: Value) {
        self.key = key
        self.value = value
    }
}

/// A set too large to enumerate, held symbolically: `Nat`, `Int`,
/// `STRING`, `Seq(S)`, `SUBSET S`, a function or record set over an
/// infinite part, and unions / differences / products / intersections
/// involving one. TLC holds these as values too (they compare equal
/// to themselves, print by name, and decide membership without
/// enumeration); what TLC cannot do is fingerprint one, so a state
/// variable holding an infinite set is an evaluation failure.
public enum InfiniteSet: Equatable, Hashable, Sendable {
    case nat
    case int
    case string
    indirect case seq(Value)
    indirect case subset(Value)
    indirect case functionSet(domain: Value, codomain: Value)
    /// Fields as dictionary entries (string key, domain value).
    indirect case recordSet([DictionaryEntry])
    indirect case product([Value])
    indirect case union([Value])
    indirect case intersection([Value])
    indirect case difference(Value, Value)
    /// An integer interval too large to enumerate, held by its
    /// bounds: `1..2147483647` compares and intersects without
    /// materialising its elements, as in TLC.
    case interval(Int, Int)
    /// TLC's `Any`: the set of all values.
    case any
}

/// One associated value of an enum case value: its label
/// (`nil` for `case failed(Int)`) and the payload value.
public struct EnumPayloadValue: Equatable, Hashable, Sendable {
    public let label: String?
    public let value: Value

    public init(label: String?, value: Value) {
        self.label = label
        self.value = value
    }
}

public enum Value: Equatable, Hashable, Sendable, CustomStringConvertible {
    case int(Int)
    case bool(Bool)
    case string(String)
    /// A case of a model `enum`, e.g. `Account.alice`. Printed Swift-like
    /// (`.alice`) in traces; in TLA+ it is the string `"alice"`, as tla-ts
    /// prints a literal union. The two-string payload is boxed: inline
    /// it was the widest case and set `Value`'s stride to 40 bytes,
    /// while every other payload fits in 16 bytes plus the tag.
    indirect case enumeration(
        typeName: String, caseName: String, payloads: [EnumPayloadValue] = [])
    /// A dictionary: a total function over its key domain, entries in
    /// declaration order. Printed Swift-like: `[.alice: 5, .bob: -1]`.
    case dictionary([DictionaryEntry])
    /// An optional value: `nil`, or the wrapped value.
    indirect case optional(Value?)
    /// An array, in order. Printed Swift-like: `[1, 2]`; in TLA+ it is a
    /// sequence, `<<1, 2>>`.
    case array([Value])
    /// A set, in canonical order so state equality does not depend on
    /// insertion order. Printed Swift-like: `[.a, .b]`.
    case set([Value])
    /// A TLA+ model value, from a `.cfg` constant assignment such as
    /// `CONSTANTS Null = Null` or `RM = {rm1, rm2}`. Distinct from the
    /// string of the same spelling, as in TLC.
    case modelValue(String)
    /// An infinite set held symbolically (see `InfiniteSet`).
    indirect case infiniteSet(InfiniteSet)

    public var description: String {
        switch self {
        case .int(let value): return String(value)
        case .bool(let value): return value ? "true" : "false"
        case .string(let value): return "\"\(value)\""
        case .enumeration(_, let caseName, let payloads):
            if payloads.isEmpty { return ".\(caseName)" }
            return ".\(caseName)(" + payloads.map {
                ($0.label.map { "\($0): " } ?? "") + "\($0.value)"
            }.joined(separator: ", ") + ")"
        case .dictionary(let entries):
            if entries.isEmpty { return "[:]" }
            let body = entries.map { "\($0.key): \($0.value)" }.joined(separator: ", ")
            return "[\(body)]"
        case .optional(let wrapped):
            return wrapped.map { "\($0)" } ?? "nil"
        case .array(let elements), .set(let elements):
            return "[\(elements.map { "\($0)" }.joined(separator: ", "))]"
        case .modelValue(let name):
            return name
        case .infiniteSet(let set):
            return set.description
        }
    }
}

extension InfiniteSet: CustomStringConvertible {
    public var description: String {
        switch self {
        case .nat: return "Nat"
        case .int: return "Int"
        case .string: return "STRING"
        case .seq(let range): return "Seq(\(range.setDescription))"
        case .subset(let base): return "SUBSET \(base.setDescription)"
        case .functionSet(let domain, let codomain):
            return "[\(domain.setDescription) -> \(codomain.setDescription)]"
        case .recordSet(let fields):
            let body = fields.map { entry in
                if case .string(let field) = entry.key {
                    return "\(field): \(entry.value.setDescription)"
                }
                return entry.value.setDescription
            }.joined(separator: ", ")
            return "[\(body)]"
        case .product(let parts):
            return parts.map(\.setDescription).joined(separator: " \\X ")
        case .union(let parts):
            return parts.map(\.setDescription).joined(separator: " \\cup ")
        case .intersection(let parts):
            return parts.map(\.setDescription).joined(separator: " \\cap ")
        case .difference(let left, let right):
            return "\(left.setDescription) \\ \(right.setDescription)"
        case .interval(let low, let high):
            return "\(low)..\(high)"
        case .any: return "ANY"
        }
    }
}

extension Value {
    /// Structural hashing through the evaluator's fast
    /// mix (FastHash.swift) instead of the synthesised
    /// SipHash walk: profiles of the timeout models and
    /// the benchmarks put `Hasher` seeding, combining, and
    /// finalising among the top costs wherever values hash
    /// into a `Set` or dictionary (set canonicalisation,
    /// sort-key and canonical-form caches, call caches).
    /// The mix agrees with `==` (equal values hash equal;
    /// dictionary entry order is not part of the mix, so
    /// reorderings collide but stay distinct entries, as
    /// the synthesised hash also allowed collisions), so
    /// set and dictionary semantics are unchanged.
    public func hash(into hasher: inout Hasher) {
        hasher.combine(fastValueHash(self))
    }

    /// A set value printed as a set (`{1, 2}`), for infinite-set
    /// descriptions; other values use their plain description.
    var setDescription: String {
        if case .set(let elements) = self {
            return "{\(elements.map { "\($0)" }.joined(separator: ", "))}"
        }
        return description
    }
}

/// One variable's value in a counterexample trace step.
public struct VariableValue: Equatable, Sendable {
    public let name: String
    public let value: Value

    public init(name: String, value: Value) {
        self.name = name
        self.value = value
    }
}

/// One step of a counterexample trace: the state reached, and the action
/// that led to it (`nil` for the initial state).
public struct TraceStep: Equatable, Sendable {
    public let action: String?
    public let state: [VariableValue]

    public init(action: String?, state: [VariableValue]) {
        self.action = action
        self.state = state
    }
}

/// A violated invariant with the shortest counterexample trace found.
public struct Violation: Equatable, Sendable {
    public let invariant: String
    public let trace: [TraceStep]
    public let exploredStates: Int
    /// The violated predicate was a `.cfg PROPERTY` (`[]P` or a
    /// state-level property), which TLC reports as a temporal
    /// property violation rather than an invariant violation.
    public let isProperty: Bool

    public init(
        invariant: String, trace: [TraceStep], exploredStates: Int,
        isProperty: Bool = false
    ) {
        self.invariant = invariant
        self.trace = trace
        self.exploredStates = exploredStates
        self.isProperty = isProperty
    }

    /// The action names that lead from the initial state to the violation.
    public var actions: [String] {
        trace.compactMap(\.action)
    }
}

/// A trap during checking: an out-of-bounds subscript, `removeFirst()`
/// on an empty array, integer overflow. As in tla-ts, where an
/// engine-raised error fails the run, a crash is a check failure with
/// the trace that reaches it -- never a silently disabled action. The
/// last trace step is the crashing call, with the state it crashed in.
public struct Crash: Equatable, Sendable {
    public let message: String
    public let trace: [TraceStep]
    public let exploredStates: Int

    public init(message: String, trace: [TraceStep], exploredStates: Int) {
        self.message = message
        self.trace = trace
        self.exploredStates = exploredStates
    }

    /// The action names that lead to the crash, crashing call last.
    public var actions: [String] {
        trace.compactMap(\.action)
    }
}

/// The kind of a temporal property, from its doc-comment tag.
public enum TemporalPropertyKind: Equatable, Sendable {
    /// `[]P` / `[][A]_vars`: an always or implied-action property.
    case always
    case eventually
    case alwaysEventually
    case eventuallyAlways
    case leadsTo(target: String)
    /// An `@refines` mapping whose mapped behavior is not a
    /// behavior of the abstract contract (tla-ts reports this as
    /// a temporal property violation, the abstract specification
    /// being a property of the concrete model).
    case refines
}

/// A violated temporal (liveness) property. The trace is a lasso: a
/// prefix from the initial state, then either a loop back to an
/// earlier state (`loopBackToState` is the 1-based state number in
/// the trace, `loopAction` the call that closes the loop) or
/// stuttering forever in the last state (the last trace step's action
/// is "Stuttering").
public struct TemporalViolation: Equatable, Sendable {
    public let property: String
    public let kind: TemporalPropertyKind
    public let trace: [TraceStep]
    public let loopBackToState: Int?
    public let loopAction: String?
    public let exploredStates: Int

    public init(
        property: String,
        kind: TemporalPropertyKind,
        trace: [TraceStep],
        loopBackToState: Int?,
        loopAction: String?,
        exploredStates: Int
    ) {
        self.property = property
        self.kind = kind
        self.trace = trace
        self.loopBackToState = loopBackToState
        self.loopAction = loopAction
        self.exploredStates = exploredStates
    }

    public var isStuttering: Bool { loopBackToState == nil }

    /// The action names along the trace, not counting the loop-closing
    /// call (that is `loopAction`).
    public var actions: [String] {
        trace.compactMap(\.action)
    }
}

/// A violated `@always` action property: a step that broke the rule
/// about steps (tla-ts: "Action property X is violated"). The trace
/// ends with the offending step, in the state it reached. A step
/// that changes no variable is exempt, as in `[][P]_vars`.
public struct ActionViolation: Equatable, Sendable {
    public let property: String
    public let trace: [TraceStep]
    public let exploredStates: Int

    public init(property: String, trace: [TraceStep], exploredStates: Int) {
        self.property = property
        self.trace = trace
        self.exploredStates = exploredStates
    }

    /// The action names that lead from the initial state to the
    /// violating step, that step last.
    public var actions: [String] {
        trace.compactMap(\.action)
    }
}

/// A deadlock: a reachable state where no action can run. Only
/// reported when deadlock checking is asked for (`checkDeadlock`),
/// as in tla-ts, where a source-file check does not report one by
/// default and `-checkDeadlock` opts in. A model that is meant to
/// terminate (a job reaching `done`) relies on that default.
public struct Deadlock: Equatable, Sendable {
    public let trace: [TraceStep]
    public let exploredStates: Int

    public init(trace: [TraceStep], exploredStates: Int) {
        self.trace = trace
        self.exploredStates = exploredStates
    }

    public var actions: [String] {
        trace.compactMap(\.action)
    }
}

/// A `.cfg` POSTCONDITION that evaluated to false after the search.
/// TLC reports this as an assumption violation; the search itself
/// found no counterexample (or the postcondition would not be the
/// reported outcome). A postcondition that traps is a `Crash`.
public struct PostconditionViolation: Equatable, Sendable {
    public let name: String
    public let exploredStates: Int

    public init(name: String, exploredStates: Int) {
        self.name = name
        self.exploredStates = exploredStates
    }
}

/// The outcome of a model check.
///
/// Unlike tla-ts (which reimplements TLC and explores the whole reachable
/// state space), this checker is bounded: `maxStates` caps how many distinct
/// states are explored. The two non-violation cases keep that honest.
/// `noViolationWithinBound` means the search was cut off and says nothing
/// about states beyond the bound; `noViolationExhausted` means every
/// reachable state was explored, so the invariants hold for this model.
public enum CheckResult: Equatable, Sendable {
    case violated(Violation)
    case actionViolated(ActionViolation)
    case temporalViolated(TemporalViolation)
    case deadlocked(Deadlock)
    case postconditionViolated(PostconditionViolation)
    case crashed(Crash)
    case noViolationWithinBound(exploredStates: Int, bound: Int)
    /// The bound cut the search off before liveness could be decided:
    /// a temporal property is about whole executions, so a partial
    /// state graph proves nothing either way.
    case temporalUndecidedWithinBound(
        exploredStates: Int, bound: Int, properties: [String]
    )
    case noViolationExhausted(exploredStates: Int)

    public var isViolation: Bool {
        switch self {
        case .violated, .actionViolated, .temporalViolated, .deadlocked,
             .postconditionViolated: return true
        case .crashed, .noViolationWithinBound,
             .temporalUndecidedWithinBound, .noViolationExhausted:
            return false
        }
    }

    public var isCrash: Bool {
        if case .crashed = self { return true }
        return false
    }

    public var exploredStates: Int {
        switch self {
        case .violated(let violation): return violation.exploredStates
        case .actionViolated(let violation): return violation.exploredStates
        case .temporalViolated(let violation): return violation.exploredStates
        case .deadlocked(let deadlock): return deadlock.exploredStates
        case .postconditionViolated(let violation): return violation.exploredStates
        case .crashed(let crash): return crash.exploredStates
        case .noViolationWithinBound(let exploredStates, _): return exploredStates
        case .temporalUndecidedWithinBound(let exploredStates, _, _): return exploredStates
        case .noViolationExhausted(let exploredStates): return exploredStates
        }
    }
}

/// A check result rendered the way the `tla` CLI prints it:
/// the `Check: ...` block (with any counterexample trace)
/// and the process exit code that goes with it (0 when no
/// violation was found, 1 for a violation, deadlock, or
/// crash). The CLI and the Wasm playground executable share
/// this rendering so the browser cannot show a verdict in
/// words the CLI would not use.
public struct RenderedCheckResult: Equatable, Sendable {
    public var text: String
    public var exitCode: Int32

    public init(text: String, exitCode: Int32) {
        self.text = text
        self.exitCode = exitCode
    }
}

public func renderCheckResult(
    _ result: CheckResult
) -> RenderedCheckResult {
    func traceText(_ trace: [TraceStep]) -> String {
        trace.map { step in
            let state = step.state.isEmpty
                ? "(no state)"
                : step.state.map { "\($0.name) = \($0.value)" }
                    .joined(separator: ", ")
            return "  \(step.action ?? "Init"): \(state)"
        }.joined(separator: "\n")
    }
    switch result {
    case .violated(let violation):
        let kind = violation.isProperty
            ? "temporal property" : "invariant"
        return RenderedCheckResult(
            text: "Check: \(kind) \"\(violation.invariant)\" "
                + "violated (explored "
                + "\(violation.exploredStates) states)\n"
                + "Counterexample trace:\n"
                + traceText(violation.trace),
            exitCode: 1)
    case .actionViolated(let violation):
        return RenderedCheckResult(
            text: "Check: action property "
                + "\"\(violation.property)\" violated (explored "
                + "\(violation.exploredStates) states)\n"
                + "Counterexample trace:\n"
                + traceText(violation.trace),
            exitCode: 1)
    case .crashed(let crash):
        return RenderedCheckResult(
            text: "Check: model crashed: \(crash.message) "
                + "(explored \(crash.exploredStates) states)\n"
                + "Trace to the crash:\n"
                + traceText(crash.trace),
            exitCode: 1)
    case .temporalViolated(let violation):
        var text = "Check: temporal property "
            + "\"\(violation.property)\" violated (explored "
            + "\(violation.exploredStates) states)\n"
            + "Counterexample trace:\n"
            + traceText(violation.trace)
        if let loopBackToState = violation.loopBackToState {
            text += "\n  Back to state \(loopBackToState): "
                + (violation.loopAction ?? "")
        }
        return RenderedCheckResult(text: text, exitCode: 1)
    case .postconditionViolated(let violation):
        return RenderedCheckResult(
            text: "Check: postcondition \"\(violation.name)\" "
                + "violated (explored "
                + "\(violation.exploredStates) states)",
            exitCode: 1)
    case .deadlocked(let deadlock):
        return RenderedCheckResult(
            text: "Check: deadlock reached (explored "
                + "\(deadlock.exploredStates) states)\n"
                + "Trace to the deadlock:\n"
                + traceText(deadlock.trace),
            exitCode: 1)
    case .temporalUndecidedWithinBound(
        let exploredStates, let bound, let properties):
        return RenderedCheckResult(
            text: "Check: no violation within bound of "
                + "\(bound) states (explored \(exploredStates) "
                + "states; search was cut off, this is not a "
                + "proof; temporal properties undecided: "
                + "\(properties.joined(separator: ", ")))",
            exitCode: 0)
    case .noViolationWithinBound(let exploredStates, let bound):
        return RenderedCheckResult(
            text: "Check: no violation within bound of "
                + "\(bound) states (explored \(exploredStates) "
                + "states; search was cut off, this is not a "
                + "proof)",
            exitCode: 0)
    case .noViolationExhausted(let exploredStates):
        return RenderedCheckResult(
            text: "Check: no violation; state space exhausted "
                + "(explored \(exploredStates) states)",
            exitCode: 0)
    }
}

/// Errors thrown by `compile` and `check`.
public enum TLAError: Error, Equatable, Sendable, CustomStringConvertible {
    /// The source is not in the supported Swift subset.
    /// Line and column are 1-based; the column is present
    /// when the frontend knows where the offending token
    /// starts.
    case parse(line: Int, column: Int? = nil, message: String)
    /// The source parses but is not a valid model (unknown name, assignment
    /// to a constant, type mismatch, ...). Line and column
    /// are 1-based when known.
    case semantic(line: Int?, column: Int? = nil, message: String)
    /// Evaluating an expression failed during checking (overflow, ...).
    case evaluation(message: String)
    /// The .cfg is malformed (tla-ts's `TlaConfigError`),
    /// distinct from a spec parse error. Line is the
    /// .cfg's own, 1-based.
    case config(line: Int?, column: Int? = nil, message: String)
    /// An EXTENDS / INSTANCE / import names a module
    /// that is not there (tla-ts's
    /// `TlaMissingModuleError`), distinct from other
    /// semantic errors.
    case missingModule(
        name: String, line: Int? = nil, column: Int? = nil,
        message: String)
    case invalidModuleName(String)
    case invalidBound(Int)
    /// An error in one file of a multi-file model, naming
    /// the file it came from; the inner error's line and
    /// column are that file's.
    indirect case inFile(name: String, error: TLAError)

    /// The stable classification code for this error's
    /// class, mirroring tla-ts's named errors in
    /// `errors.ts` where tla-swift has the same
    /// boundary: `parse` (TlaSyntaxError), `semantic`
    /// (SANY semantic errors), `config`
    /// (TlaConfigError), `missingModule`
    /// (TlaMissingModuleError), `evaluation`
    /// (TlaEvaluationError), and `usage` for an invalid
    /// API argument. JSON output carries the same code
    /// as `error.code` (plus `file` for a CLI file
    /// error, which never reaches the library). The
    /// full mapping, including tla-ts classes with no
    /// counterpart here, is in docs/modeling.md,
    /// "Error taxonomy". The `inFile` wrapper is
    /// transparent: the class is the inner error's.
    public var code: String {
        switch self {
        case .parse: return "parse"
        case .semantic: return "semantic"
        case .config: return "config"
        case .missingModule: return "missingModule"
        case .evaluation: return "evaluation"
        case .invalidModuleName, .invalidBound: return "usage"
        case .inFile(_, let error): return error.code
        }
    }

    public var description: String {
        switch self {
        case .parse(let line, let column, let message):
            return Self.located(
                line: line, column: column, message: message)
        case .semantic(let line, let column, let message):
            guard let line else { return message }
            return Self.located(
                line: line, column: column, message: message)
        case .evaluation(let message):
            return message
        case .config(let line, let column, let message),
             .missingModule(_, let line, let column, let message):
            guard let line else { return message }
            return Self.located(
                line: line, column: column, message: message)
        case .invalidModuleName(let name):
            return "invalid module name: \(name)"
        case .invalidBound(let bound):
            return "maxStates must be positive, got \(bound)"
        case .inFile(let name, let error):
            return "\(name): \(error)"
        }
    }

    private static func located(
        line: Int, column: Int?, message: String
    ) -> String {
        if let column {
            return "line \(line), column \(column): \(message)"
        }
        return "line \(line): \(message)"
    }

    /// The error with its source line and a caret under
    /// the column, in the usual compiler shape:
    ///
    ///     4:5: unknown name 'cuont'; did you mean 'count'?
    ///         cuont < 3
    ///         ^^^^^
    ///
    /// The caret spans the identifier-like token at the
    /// column (one caret when there is none, or when the
    /// column is unknown the line is shown without one).
    /// An error with no line, or a line the source does
    /// not have, renders as its plain `description`.
    public func rendered(source: String) -> String {
        rendered(file: nil, source: source)
    }

    /// `rendered(source:)` for a multi-file model: the
    /// snippet comes from the file the error names, and
    /// the header is `file:line:column: message`. An
    /// error naming no file (or a file not in `sources`)
    /// renders as its plain `description`, except that a
    /// single source is used for an unnamed error.
    public func rendered(sources: [SourceFile]) -> String {
        if case .inFile(let name, let inner) = self {
            guard let file = sources.first(where: {
                $0.name == name
            }) else { return description }
            return inner.rendered(file: name, source: file.source)
        }
        if sources.count == 1 {
            return rendered(file: sources[0].name,
                            source: sources[0].source)
        }
        return description
    }

    private func rendered(file: String?, source: String) -> String {
        let place: (line: Int, column: Int?, message: String)?
        switch self {
        case .parse(let line, let column, let message):
            place = (line, column, message)
        case .semantic(let line, let column, let message),
             .config(let line, let column, let message),
             .missingModule(_, let line, let column, let message):
            place = line.map { ($0, column, message) }
        case .inFile:
            return rendered(sources: [
                SourceFile(name: file ?? "", source: source)])
        case .evaluation, .invalidModuleName, .invalidBound:
            place = nil
        }
        guard let place else { return description }
        let lines = source.split(
            separator: "\n", omittingEmptySubsequences: false)
        guard place.line >= 1, place.line <= lines.count
        else { return description }
        let text = String(lines[place.line - 1])
        let header = [file, String(place.line),
                      place.column.map(String.init)]
            .compactMap { $0 }.joined(separator: ":")
        var out = "\(header): \(place.message)\n\(text)"
        if let column = place.column, column >= 1 {
            // Expand tabs so the caret lines up under the
            // printed line; the column counts characters.
            let characters = Array(text)
            var offset = 0
            for character in characters.prefix(column - 1) {
                offset += character == "\t" ? 4 : 1
            }
            var span = 0
            var at = column - 1
            while at < characters.count,
                  characters[at].isLetter
                    || characters[at].isNumber
                    || characters[at] == "_" {
                span += 1
                at += 1
            }
            out = "\(header): \(place.message)\n"
                + text.replacingOccurrences(
                    of: "\t", with: "    ")
                + "\n" + String(repeating: " ", count: offset)
                + String(repeating: "^", count: max(span, 1))
        }
        return out
    }
}

/// How a check searches, beyond the default exhaustive
/// breadth-first search. These are the modes TLC's CLI flags name
/// (`-continue`, `-dfid`, `-simulate` / `-generate`, `-seed`,
/// `-Dkey=value`); the `tla` CLI maps its flags onto them.
public struct CheckOptions: Equatable, Sendable {
    /// `-continue`: keep searching after a violation or crash is
    /// found (the first one is still the reported outcome), instead
    /// of stopping at it. A deadlock still stops the search, as in
    /// TLC. Deviation from TLC: TLC prints continued violations but
    /// never records them as the run's error, exiting 0; here the
    /// first violation is the outcome.
    public var continueAfterViolation = false
    /// `-dfid N`: depth-first iterative deepening bounded at level
    /// N (initial states are level 1), so states deeper than level
    /// N are never generated. A search that finds nothing reports
    /// no violation within the bound, not a proof.
    public var depthFirstDepth: Int?
    /// `-simulate` / `-generate`: random traces instead of
    /// exhaustive search.
    public var simulation: Simulation?
    /// `-seed N`: the simulation seed (TLC's default is not
    /// deterministic across runs; ours is, so traces reproduce).
    public var seed = 4
    /// `-Dkey=value` system properties, read in the model as
    /// `TLCGet("-Dkey")`.
    public var defines: [String: String] = [:]
    /// `-deadlock` (TLC's flag means do *not* check deadlock,
    /// overriding the .cfg) / `-checkDeadlock`: an explicit
    /// deadlock-checking choice that wins over the other inputs.
    public var deadlockChecking: Bool?
    /// `-coverage N`: `TLCGet("spec")` action records gain a
    /// `coverage` count field.
    public var coverage = false
    /// `-tool`: error messages carry TLC's tool markup, so an
    /// AssertError exact-message match fails, as in TLC.
    public var toolMode = false
    /// `-inv EXPR`: runtime invariants given as TLA+ expressions,
    /// checked like .cfg invariants (TLA+ frontend only).
    public var runtimeInvariants: [String] = []
    /// `-invlevel N`: fail at the first generated state at level
    /// N (initial states are level 1), as if an invariant were
    /// violated there. TLC uses it to probe search depth.
    public var invariantLevel: Int?
    /// `-workers N`: expand each BFS level on up to N worker
    /// threads. The default 1 is the serial search. With more
    /// workers, successor generation and the pure per-successor
    /// evaluations (identity, invariant, constraints, action
    /// properties) run in parallel, but results are committed in
    /// exactly the serial BFS order, so the verdict, the
    /// distinct-state count, and the counterexample trace are
    /// identical for any worker count. A model that can observe
    /// the run-global TLC runtime (registers via `TLCGet` /
    /// `TLCSet`, `Trace`, `PickSuccessor`, `PrintT`, file IO,
    /// ...) or that carries an `@refines` mapping, and a
    /// simulation run, fall back to the serial search: their
    /// semantics are order-dependent by design. Values above 64
    /// are clamped to 64 threads.
    public var workers = 1

    public init() {}

    /// A `-simulate` / `-generate` run: `traces` random traces of
    /// `depth` steps each (`depth` -1 is unbounded, capped by the
    /// state bound). Invariants, action properties, constraints,
    /// and deadlock are checked along each trace, as in TLC's
    /// simulator; temporal properties are not decided by a finite
    /// trace and are ignored, except a state-level property, which
    /// TLC checks in the initial state.
    public struct Simulation: Equatable, Sendable {
        public var traces: Int
        public var depth: Int
        /// `-generate` rather than `-simulate`: TLC generates
        /// successors with a different evaluator; the verdicts
        /// agree, so this only names the mode in `TLCGet("config")`.
        public var generate = false
        /// `stats=basic|full` in the `-simulate` argument: write a
        /// `<module>_actions.dot` action-statistics graph beside
        /// the module (the CLI does the writing).
        public var statistics = false
        /// `sched=rl`: evaluate the `.cfg` `_RL_REWARD` operator in
        /// every simulated state; a non-integer reward is an
        /// evaluation failure, as in TLC.
        public var reinforcementLearning = false
        /// `file=<prefix>` in the `-simulate` argument: write one
        /// trace module per trace, `<prefix>_0_<trace>`, as TLC
        /// does. The CLI does the writing (like `statistics`);
        /// setting it through the API alone writes nothing.
        /// TLC requires `num=` alongside it.
        public var traceFilePrefix: String?

        public init(traces: Int, depth: Int) {
            self.traces = traces
            self.depth = depth
        }
    }
}

/// The traces of the last simulation run, for `-simulate file=`
/// output. Empty after a non-simulation check.
public func lastSimulatedTraces() -> [[TraceStep]] {
    TLCRuntime.shared.simulatedTraces
}

/// Transpiles a Swift model (the supported subset; see README) to a TLA+
/// module with the given name. `files` supplies the abstract
/// contract files an `@refines` mapping names (and their sibling
/// `.cfg` / `.tla` files), keyed by path; the CLI reads the files
/// beside the model file.
public func compile(
    source: String, moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> String {
    try runWithLargeStack { () throws(TLAError) -> String in
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return generateTLA(model: model, moduleName: moduleName)
    }
}

/// One Swift file of a multi-file model: a name for error
/// messages (usually the path) and its source text.
public struct SourceFile: Equatable, Sendable {
    public let name: String
    public let source: String

    public init(name: String, source: String) {
        self.name = name
        self.source = source
    }
}

/// Transpiles a model split over several Swift files to a
/// TLA+ module. The files merge into one module the way
/// swiftc merges them: types, helpers, and constants
/// resolve across files in any order, and declaration
/// order (hence operator order in the module) follows the
/// file order given. A duplicate declaration names both
/// files, a circular constant definition names the cycle,
/// and any other error names the file and line it came
/// from. `files` is the `@refines` contract map, as in
/// `compile(source:moduleName:files:)`.
public func compile(
    sources: [SourceFile], moduleName: String,
    files: [String: String] = [:]
) throws(TLAError) -> String {
    try runWithLargeStack { () throws(TLAError) -> String in
        let (model, _) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: false, maxStates: 100_000)
        return generateTLA(model: model, moduleName: moduleName)
    }
}

/// Model checks a model split over several Swift files,
/// as `compile(sources:moduleName:files:)` merges them.
public func check(
    sources: [SourceFile],
    moduleName: String,
    maxStates: Int = 10_000,
    checkDeadlock: Bool = false,
    options: CheckOptions = CheckOptions(),
    files: [String: String] = [:]
) throws(TLAError) -> CheckResult {
    guard maxStates > 0 else {
        throw TLAError.invalidBound(maxStates)
    }
    return try runWithLargeStack { () throws(TLAError) -> CheckResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        TLCRuntime.shared.seedInternOrder(internOrderNames(
            in: sources.map(\.source).joined(separator: "\n")))
        let (model, _) = try parseAndAnalyze(
            sources: sources, moduleName: moduleName, files: files,
            checkAbstract: true, maxStates: maxStates)
        return try runCheck(
            model: model, maxStates: maxStates,
            checkDeadlock: checkDeadlock, options: options
        )
    }
}

func parseAndAnalyze(
    source: String, moduleName: String,
    files: [String: String] = [:],
    checkAbstract: Bool = false,
    maxStates: Int = 100_000
) throws(TLAError) -> AnalyzedModel {
    guard isValidModuleName(moduleName) else {
        throw TLAError.invalidModuleName(moduleName)
    }
    var lexer = Lexer(source: source)
    let tokens = try lexer.tokenize()
    var parser = Parser(tokens: tokens)
    let model = try parser.parseModel()
    var analyzed = try analyze(model)
    try resolveRefinements(
        in: &analyzed, files: files, checkAbstract: checkAbstract,
        maxStates: maxStates)
    return analyzed
}

/// Where each file of a multi-file model starts in the
/// concatenated source the parser sees (1-based line), so
/// an error's line maps back to its file and line.
struct SourceLayout: Sendable {
    var starts: [(name: String, firstLine: Int)] = []

    func locate(_ line: Int) -> (name: String, line: Int)? {
        var found: (name: String, firstLine: Int)?
        for start in starts where start.firstLine <= line {
            found = start
        }
        guard let found else { return nil }
        return (found.name, line - found.firstLine + 1)
    }

    /// Rewrites an error from concatenated coordinates to
    /// its file's coordinates, naming the file.
    func remap(_ error: TLAError) -> TLAError {
        switch error {
        case .parse(let line, let column, let message):
            guard let place = locate(line) else { return error }
            return .inFile(
                name: place.name,
                error: .parse(
                    line: place.line, column: column,
                    message: message))
        case .semantic(let line, let column, let message):
            guard let line, let place = locate(line) else {
                return error
            }
            return .inFile(
                name: place.name,
                error: .semantic(
                    line: place.line, column: column,
                    message: message))
        case .evaluation, .config, .missingModule,
             .invalidModuleName, .invalidBound, .inFile:
            return error
        }
    }
}

/// Parses and analyses a multi-file model. The files are
/// concatenated with their line offsets recorded (a doc
/// tag at the end of one file therefore cannot annotate a
/// declaration in the next), duplicate declarations and
/// circular constants are diagnosed naming the files, and
/// constants are ordered by dependency so a constant may
/// be used by a file listed before the one defining it.
func parseAndAnalyze(
    sources: [SourceFile], moduleName: String,
    files: [String: String] = [:],
    checkAbstract: Bool = false,
    maxStates: Int = 100_000
) throws(TLAError) -> (model: AnalyzedModel, layout: SourceLayout) {
    guard isValidModuleName(moduleName) else {
        throw TLAError.invalidModuleName(moduleName)
    }
    guard !sources.isEmpty else {
        throw TLAError.semantic(
            line: nil,
            message: "no source files given; pass at least one "
                + ".swift file")
    }
    var layout = SourceLayout()
    var concatenated = ""
    for file in sources {
        layout.starts.append((
            name: file.name,
            firstLine: concatenated.filter { $0 == "\n" }.count + 1))
        concatenated += file.source
        if !concatenated.hasSuffix("\n") { concatenated += "\n" }
    }
    do {
        var lexer = Lexer(source: concatenated)
        let tokens = try lexer.tokenize()
        var parser = Parser(tokens: tokens)
        var model = try parser.parseModel()
        try rejectDuplicateDeclarations(in: model, layout: layout)
        model.constants = try constantsInDependencyOrder(
            model.constants)
        var analyzed = try analyze(model)
        try resolveRefinements(
            in: &analyzed, files: files,
            checkAbstract: checkAbstract, maxStates: maxStates)
        return (analyzed, layout)
    } catch {
        throw layout.remap(error)
    }
}

/// A name declared in two files (or twice in one) is an
/// error naming both declarations, as swiftc reports a
/// redeclaration. Single-file models keep the analyser's
/// own duplicate error; this runs first for several files
/// so both files are named.
private func rejectDuplicateDeclarations(
    in model: Model, layout: SourceLayout
) throws(TLAError) {
    var declared: [String: Int] = [:]
    var declarations: [(name: String, line: Int)] = []
    if let structName = model.structName {
        declarations.append((structName, model.structLine))
    }
    declarations += model.enums.map { ($0.name, $0.line) }
    declarations += model.variables.map { ($0.name, $0.line) }
    declarations += model.constants.map { ($0.name, $0.line) }
    declarations += model.functions.map { ($0.name, $0.line) }
    declarations += model.computed.map { ($0.name, $0.line) }
    for declaration in declarations {
        if let firstLine = declared[declaration.name] {
            let firstPlace = layout.locate(firstLine).map {
                "\($0.name) line \($0.line)"
            } ?? "line \(firstLine)"
            throw TLAError.semantic(
                line: declaration.line,
                message: "'\(declaration.name)' is already "
                    + "declared in \(firstPlace)"
                    + "; a model is one module, so each name is "
                    + "declared once across its files")
        }
        declared[declaration.name] = declaration.line
    }
}

/// Constants ordered so each follows the constants it
/// refers to, whatever file each is in. A cycle is an
/// error naming it. (In one file, constants may refer to
/// earlier constants only, as before; the ordering only
/// relaxes which file may come first.)
private func constantsInDependencyOrder(
    _ constants: [ConstantDecl]
) throws(TLAError) -> [ConstantDecl] {
    var ordered: [ConstantDecl] = []
    var state: [String: Int] = [:] // 1 visiting, 2 done
    var stack: [String] = []
    func visit(_ constant: ConstantDecl) throws(TLAError) {
        if state[constant.name] == 2 { return }
        if state[constant.name] == 1 {
            let cycle = Array(
                stack.drop(while: { $0 != constant.name }))
                + [constant.name]
            throw TLAError.semantic(
                line: constant.line,
                message: "circular constant definitions: "
                    + cycle.joined(separator: " -> ")
                    + "; constants must not refer to each other "
                    + "in a cycle")
        }
        state[constant.name] = 1
        stack.append(constant.name)
        var calls: Set<String> = []
        var identifiers: Set<String> = []
        collectNames(
            in: constant.value, calls: &calls,
            identifiers: &identifiers)
        for dependency in constants
        where identifiers.contains(dependency.name)
            && dependency.name != constant.name {
            try visit(dependency)
        }
        if identifiers.contains(constant.name) {
            try visit(constant)
        }
        stack.removeLast()
        state[constant.name] = 2
        ordered.append(constant)
    }
    for constant in constants { try visit(constant) }
    return ordered
}

func isValidModuleName(_ name: String) -> Bool {
    guard let first = name.first, first.isLetter else { return false }
    return name.allSatisfy { $0.isLetter || $0.isNumber || $0 == "_" }
}

/// Derives a TLA+ module name from a model file name:
/// `counter.swift` and `counter.tla.swift` both become `Counter`,
/// `bounded-counter.swift` becomes `BoundedCounter`.
public func moduleName(fromFileName fileName: String) -> String {
    var base = fileName
    if base.hasSuffix(".swift") {
        base = String(base.dropLast(".swift".count))
    }
    if base.hasSuffix(".tla") {
        base = String(base.dropLast(".tla".count))
    }
    let parts = base.split(whereSeparator: { !$0.isLetter && !$0.isNumber })
    let joined = parts.map { part -> String in
        guard let first = part.first else { return "" }
        return first.uppercased() + part.dropFirst()
    }.joined()
    if joined.isEmpty || joined.first?.isNumber == true {
        return "Main"
    }
    return joined
}

/// Model checks a Swift model by breadth-first search over reachable states,
/// exploring at most `maxStates` distinct states. Invariants are checked
/// in every state; temporal properties (doc-comment tags such as
/// `/// @eventually`) are checked over the whole explored graph, under
/// the fairness tags on actions. Deadlock is reported only when
/// `checkDeadlock` is true, as in tla-ts.
public func check(
    source: String,
    moduleName: String,
    maxStates: Int = 10_000,
    checkDeadlock: Bool = false,
    options: CheckOptions = CheckOptions(),
    files: [String: String] = [:]
) throws(TLAError) -> CheckResult {
    guard maxStates > 0 else {
        throw TLAError.invalidBound(maxStates)
    }
    return try runWithLargeStack { () throws(TLAError) -> CheckResult in
        TLCRuntime.shared.runLock.lock()
        defer { TLCRuntime.shared.runLock.unlock() }
        TLCRuntime.shared.reset()
        TLCRuntime.shared.seedInternOrder(internOrderNames(in: source))
        let model = try parseAndAnalyze(
            source: source, moduleName: moduleName, files: files,
            checkAbstract: true, maxStates: maxStates)
        return try runCheck(
            model: model, maxStates: maxStates,
            checkDeadlock: checkDeadlock, options: options
        )
    }
}
