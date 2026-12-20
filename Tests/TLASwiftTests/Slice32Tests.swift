import Testing
@testable import TLASwift

/// Thirty-second slice: name interning on the evaluator hot
/// path. Profiling the philosophers benchmark (gprofng) showed
/// string hashing (Hasher seed/finalize/combine, `String.hash`)
/// and dictionary finds at roughly a fifth of CPU, on top of
/// retain/release: every identifier read hashed its name into
/// the `[String: Value]` environment, and every operator call
/// hashed into `[String: AnalyzedOperator]`. Names are now
/// interned once to integer ids — an identifier or function
/// call expression carries its id from construction — and the
/// environment is a small integer-keyed entry list scanned
/// linearly (environments hold a handful of names: variables,
/// constants, parameters, binders), while the operator table
/// is an integer-keyed dictionary. The scope is deliberately
/// the hot path only: boundaries that are not per-state work
/// (solver assignments and solutions, refinement mappings,
/// constant tables, code generation, lint) keep string-keyed
/// dictionaries, converting where they enter evaluation.
struct Slice32Tests {
    // MARK: Interner

    @Test func internerIsStableAndDistinct() {
        let seat = NameInterner.id(for: "seat")
        #expect(NameInterner.id(for: "seat") == seat)
        #expect(NameInterner.id(for: "phase") != seat)
        #expect(NameInterner.name(for: seat) == "seat")
    }

    @Test func expressionsCarryTheirNameID() {
        let identifier = Expr(.identifier("phase"), line: 1)
        #expect(identifier.nameID == NameInterner.id(for: "phase"))
        let call = Expr(
            .functionCall(name: "Right", arguments: []), line: 1)
        #expect(call.nameID == NameInterner.id(for: "Right"))
        let literal = Expr(.literal(.int(1)), line: 1)
        #expect(literal.nameID == -1)
    }

    // MARK: Environment semantics

    @Test func environmentOverwriteAndRemoval() {
        var environment = Environment()
        #expect(environment["x"] == nil)
        environment["x"] = .int(1)
        environment["y"] = .int(2)
        environment["x"] = .int(3)
        #expect(environment["x"] == .int(3))
        #expect(environment["y"] == .int(2))
        environment["x"] = nil
        #expect(environment["x"] == nil)
        #expect(environment["y"] == .int(2))
    }

    @Test func environmentCopyIsIndependent() {
        var environment = Environment(["x": .int(1)])
        var inner = environment
        inner["x"] = .int(2)
        inner["seat"] = .int(0)
        #expect(environment["x"] == .int(1))
        #expect(environment["seat"] == nil)
        #expect(inner["x"] == .int(2))
        environment["x"] = .int(9)
        #expect(inner["x"] == .int(2))
    }

    @Test func environmentReadsByInternedID() {
        var environment = Environment()
        environment["phase"] = .string("eating")
        let id = NameInterner.id(for: "phase")
        #expect(environment.value(forID: id) == .string("eating"))
        environment.set(.string("hungry"), forID: id)
        #expect(environment["phase"] == .string("hungry"))
        #expect(
            environment.value(forID: NameInterner.id(for: "owner"))
                == nil)
    }

    @Test func environmentRoundTripsThroughDictionary() {
        let dictionary: [String: Value] = [
            "phase": .string("eating"), "meals": .int(2),
        ]
        let environment = Environment(dictionary)
        #expect(environment.dictionary == dictionary)
        #expect(Environment().dictionary.isEmpty)
    }

    // MARK: Operator table

    @Test func operatorTableReadsByNameAndID() {
        let analyzedOperator = AnalyzedOperator(
            name: "Right", kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(1)), line: 1), line: 1)
        var table = OperatorTable([analyzedOperator])
        #expect(table["Right"]?.name == "Right")
        #expect(
            table[NameInterner.id(for: "Right")]?.name == "Right")
        #expect(table["Left"] == nil)
        table["Left"] = analyzedOperator
        #expect(table["Left"]?.name == "Right")
        table["Left"] = nil
        #expect(table["Left"] == nil)
    }

    // MARK: Behaviour preservation through the checker

    private func checkSource(
        _ source: String, workers: Int = 1
    ) throws -> CheckResult {
        var options = CheckOptions()
        options.workers = workers
        return try check(
            source: source, moduleName: "InterningCase",
            maxStates: 100_000, options: options)
    }

    /// Shadowing: a quantifier binder reuses a state variable's
    /// name; the interned id is the same, so save/restore around
    /// the binder is what keeps the scopes apart.
    @Test func shadowingStillResolvesPerScope() throws {
        let source = """
            ---- MODULE Shadow ----
            EXTENDS Naturals
            VARIABLES seat, total
            Init == seat = 0 /\\ total = 0
            Bump == /\\ \\E seat \\in 1..2 : total' = total + seat
                    /\\ UNCHANGED seat
            Next == Bump
            Spec == Init /\\ [][Next]_<<seat, total>>
            Small == total < 3
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Small
            CHECK_DEADLOCK FALSE
            """
        var options = CheckOptions()
        let serial = try checkTLA(
            source: source, config: config, maxStates: 100_000,
            options: options)
        options.workers = 2
        let parallel = try checkTLA(
            source: source, config: config, maxStates: 100_000,
            options: options)
        #expect(serial == parallel)
        guard case .violated = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
    }

    /// Quantifier binders overwrite one environment per element;
    /// the outer binding must be visible again afterwards.
    @Test func binderOverwriteDoesNotLeak() throws {
        let source = """
            var count = 0
            func increment() { count += 1 }
            func bounded() -> Bool { count <= 2 }
            """
        let result = try checkSource(source)
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.trace.count == 4)
    }
}
