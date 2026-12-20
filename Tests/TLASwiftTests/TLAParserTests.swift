import Foundation
import Testing
@testable import TLASwift

/// The ninth slice: a TLA+ parser (the SANY entry point) and `.cfg`
/// support, lowering to the common IR. The round-trip tests are the
/// acceptance condition: a generated module parses and checks with the
/// same verdict and explored-state count as its Swift source.
struct TLAParserTests {
    private let counterModule = """
        ---- MODULE Counter ----
        EXTENDS Integers, Sequences, FiniteSets, TLC
        VARIABLES count
        vars == <<count>>
        Init == count = 0
        increment == count' = count + 1
        Next == increment
        Spec == /\\ Init
                /\\ [][Next]_vars
        small == count < 3
        ====
        """

    @Test func counterWithCfgViolatesSmall() throws {
        let result = try checkTLA(
            source: counterModule,
            config: """
                SPECIFICATION Spec
                INVARIANT small
                """
        )
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.invariant == "small")
        #expect(violation.exploredStates == 4)
        #expect(violation.actions == ["increment", "increment", "increment"])
        #expect(violation.trace.last?.state.first?.value == Value.int(3))
    }

    @Test func counterWithoutCfgInfersTheInvariant() throws {
        // No .cfg: a parameterless Bool definition that is not part of
        // Spec is inferred as an invariant (a documented deviation
        // from TLC, which would check nothing without a .cfg).
        let result = try checkTLA(source: counterModule)
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.invariant == "small")
        #expect(violation.exploredStates == 4)
    }

    @Test func cfgConstantsAndModelValues() throws {
        // Two-phase-commit shape in miniature: a model-value constant
        // set from the .cfg, a function-valued state variable, a
        // TypeOK invariant over a function set.
        let module = """
            ---- MODULE Commit ----
            EXTENDS Integers, FiniteSets
            CONSTANTS RM
            VARIABLES rmState, tmState
            vars == <<rmState, tmState>>
            Init ==
                /\\ rmState = [r \\in RM |-> "working"]
                /\\ tmState = "init"
            Prepare(r) ==
                /\\ rmState[r] = "working"
                /\\ rmState' = [rmState EXCEPT ![r] = "prepared"]
                /\\ UNCHANGED tmState
            Commit ==
                /\\ tmState = "init"
                /\\ \\A r \\in RM : rmState[r] = "prepared"
                /\\ tmState' = "committed"
                /\\ UNCHANGED rmState
            Next == (\\E r \\in RM : Prepare(r)) \\/ Commit
            Spec == Init /\\ [][Next]_vars
            TypeOK ==
                /\\ rmState \\in [RM -> {"working", "prepared"}]
                /\\ tmState \\in {"init", "committed"}
            ====
            """
        let result = try checkTLA(
            source: module,
            config: """
                SPECIFICATION Spec
                CONSTANTS RM = {rm1, rm2}
                INVARIANT TypeOK
                """
        )
        // 4 rmState combinations with tmState init, plus committed.
        #expect(result == .noViolationExhausted(exploredStates: 5))
    }

    @Test func cfgPropertyAndFairness() throws {
        let module = """
            ---- MODULE Job ----
            VARIABLES status
            vars == <<status>>
            Init == status = "queued"
            Start == status = "queued" /\\ status' = "running"
            Finish == status = "running" /\\ status' = "done"
            Next == Start \\/ Finish
            Spec == /\\ Init
                    /\\ [][Next]_vars
                    /\\ WF_vars(Start)
                    /\\ WF_vars(Finish)
            Finishes == <>(status = "done")
            ====
            """
        let fair = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nPROPERTY Finishes\n"
        )
        #expect(fair == .noViolationExhausted(exploredStates: 3))

        // Without the fairness conjuncts the same property fails by
        // stuttering in the initial state.
        let unfair = try checkTLA(
            source: module.replacingOccurrences(
                of: "        /\\ WF_vars(Start)\n        /\\ WF_vars(Finish)\n",
                with: ""
            ),
            config: "SPECIFICATION Spec\nPROPERTY Finishes\n"
        )
        guard case .temporalViolated = unfair else {
            Issue.record("expected a temporal violation, got \(unfair)")
            return
        }
    }

    @Test func expressionLanguage() throws {
        // One module exercising the expression surface through an
        // invariant that must hold and actions that must be enabled:
        // sets, ranges, tuples, records, CASE, LET, quantifiers,
        // EXCEPT, sequences, Cardinality, comments of both kinds.
        let module = """
            ---- MODULE Exprs ----
            EXTENDS Integers, Sequences, FiniteSets, TLC
            \\* a line comment
            (* a block
               comment *)
            VARIABLES x, seen, queue, rec
            vars == <<x, seen, queue, rec>>
            Double(n) == n * 2
            Init ==
                /\\ x = 0
                /\\ seen = {}
                /\\ queue = <<>>
                /\\ rec = [a |-> 1, b |-> 2]
            Step ==
                LET next == x + 1 IN
                /\\ x < 3
                /\\ x' = next
                /\\ seen' = seen \\cup {next}
                /\\ queue' = Append(queue, next)
                /\\ rec' = [rec EXCEPT !.a = @ + 1]
            Next == Step
            Spec == Init /\\ [][Next]_vars
            TypeOK ==
                /\\ x \\in 0..3
                /\\ seen \\subseteq 1..3
                /\\ Cardinality(seen) = x
                /\\ Len(queue) = x
                /\\ x = 0 \\/ Head(queue) = 1
                /\\ rec.a = x + 1
                /\\ rec \\in [a : 1..4, b : {2}]
                /\\ Double(x) = CASE x = 0 -> 0
                                  [] x = 1 -> 2
                                  [] OTHER -> 2 * x
                /\\ \\E y \\in 0..3 : y >= x
                /\\ \\A y \\in seen : y > 0
                /\\ (x = 3 => seen = {1, 2, 3})
                /\\ ~(x < 0)
                /\\ x \\notin {4, 5}
                /\\ {1, 2} \\cap {2, 3} = {2}
                /\\ {1} \\cup {2} = {1, 2}
                /\\ {1, 2} \\ {2} = {1}
                /\\ <<1, 2>>[2] = 2
                /\\ DOMAIN rec = {"a", "b"}
                /\\ SUBSET {1} = {{}, {1}}
                /\\ UNION {{1}, {2}} = {1, 2}
                /\\ {1} \\X {"a"} = {<<1, "a">>}
                /\\ [n \\in 1..2 |-> n + 1][2] = 3
                /\\ IF x = 0 THEN TRUE ELSE x > 0
                /\\ 7 \\div 2 = 3
                /\\ -7 \\div 2 = -3
                /\\ (-7) \\div 2 = -4
                /\\ -7 % 2 = 1
                /\\ x \\in Nat
                /\\ x \\in Int
            ====
            """
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }

    @Test func deepConjunctionDoesNotOverflowStack() throws {
        // Regression: on macOS the cooperative-thread stack is small
        // and evaluating a long left-deep conjunction recursed once
        // per conjunct through the giant evaluate switch, overflowing
        // the stack (SIGBUS) at roughly a dozen conjuncts. A few
        // hundred conjuncts must evaluate in constant stack.
        let conjuncts = (0..<300).map { _ in "x >= 0" }.joined(separator: " /\\ ")
        let module = """
            ---- MODULE Deep ----
            VARIABLES x
            vars == <<x>>
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_vars
            TypeOK == \(conjuncts)
            ====
            """
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func bulletListsAndInlineOperators() throws {
        // Bullet lists nest by indentation; the same formula written
        // inline with parentheses means the same thing.
        let module = """
            ---- MODULE Bullets ----
            VARIABLES x, y
            vars == <<x, y>>
            Init == x = 0 /\\ y = 0
            IncX ==
                /\\ x < 2
                /\\ x' = x + 1
                /\\ UNCHANGED y
            IncY ==
                /\\ y < 2
                /\\ y' = y + 1
                /\\ UNCHANGED <<x>>
            Next ==
                \\/ IncX
                \\/ IncY
            Spec == Init /\\ [][Next]_vars
            Bounded ==
                /\\ x <= 2
                /\\ y <= 2
                /\\ \\/ x = 0
                   \\/ x > 0
            ====
            """
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT Bounded\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 9))
    }

    @Test func cfgConstraintActionConstraintAndDeadlock() throws {
        let module = """
            ---- MODULE Bounded ----
            VARIABLES count
            vars == <<count>>
            Init == count = 0
            Inc == count' = count + 1
            Next == Inc
            Spec == Init /\\ [][Next]_vars
            Small == count < 3
            Cap == count <= 2
            OneStep == count' - count <= 1
            ====
            """
        // CONSTRAINT cuts the search at the cap, but TLC still
        // checks the invariant on the excluded successor count = 3,
        // where Small fails (conformance corpus, slice 16).
        let constrained = try checkTLA(
            source: module,
            config: """
                SPECIFICATION Spec
                INVARIANT Small
                CONSTRAINT Cap
                """
        )
        guard case .violated(let constrainedViolation) = constrained else {
            Issue.record("expected violation, got \(constrained)")
            return
        }
        #expect(constrainedViolation.invariant == "Small")
        #expect(constrainedViolation.trace.count == 4)

        // ACTION_CONSTRAINT with a primed predicate prunes steps.
        let actionConstrained = try checkTLA(
            source: module,
            config: """
                SPECIFICATION Spec
                INVARIANT Small
                ACTION_CONSTRAINT OneStep
                CONSTRAINT Cap
                """
        )
        guard case .violated = actionConstrained else {
            Issue.record("expected violation, got \(actionConstrained)")
            return
        }

        // CHECK_DEADLOCK in the .cfg, on a terminating spec.
        let job = """
            ---- MODULE Job ----
            VARIABLES done
            vars == <<done>>
            Init == done = FALSE
            Finish == ~done /\\ done' = TRUE
            Next == Finish
            Spec == Init /\\ [][Next]_vars
            ====
            """
        let deadlocked = try checkTLA(
            source: job,
            config: "SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\n"
        )
        guard case .deadlocked = deadlocked else {
            Issue.record("expected deadlock, got \(deadlocked)")
            return
        }
        let notChecked = try checkTLA(
            source: job, config: "SPECIFICATION Spec\n"
        )
        #expect(notChecked == .noViolationExhausted(exploredStates: 2))
    }

    @Test func unsupportedShapesErrorClearly() throws {
        // A Next that is not a disjunction of guarded primed
        // equalities cannot be turned into transitions.
        let relational = """
            ---- MODULE Relational ----
            VARIABLES x
            vars == <<x>>
            Init == x = 0
            Next == x' > x
            Spec == Init /\\ [][Next]_vars
            ====
            """
        #expect(throws: TLAError.self) {
            try checkTLA(source: relational)
        }

        // Enumerating Nat is infinite; membership is fine (above).
        let infinite = """
            ---- MODULE Infinite ----
            VARIABLES x
            vars == <<x>>
            Init == x = 0
            Next == \\E n \\in Nat : x' = n
            Spec == Init /\\ [][Next]_vars
            ====
            """
        #expect(throws: TLAError.self) {
            try checkTLA(source: infinite)
        }

        // Unknown EXTENDS module, unknown cfg invariant, a constant
        // the .cfg does not assign, and a parse error all fail with
        // line numbers where known.
        #expect(throws: TLAError.self) {
            try checkTLA(source: "---- MODULE M ----\nEXTENDS Nope\n====\n")
        }
        #expect(throws: TLAError.self) {
            try checkTLA(
                source: counterModule,
                config: "SPECIFICATION Spec\nINVARIANT missing\n"
            )
        }
        let needsConstant = """
            ---- MODULE Needs ----
            CONSTANTS N
            VARIABLES x
            vars == <<x>>
            Init == x = N
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_vars
            ====
            """
        #expect(throws: TLAError.self) {
            try checkTLA(source: needsConstant, config: "SPECIFICATION Spec\n")
        }
        let assigned = try checkTLA(
            source: needsConstant,
            config: "SPECIFICATION Spec\nCONSTANTS N = 3\n",
            maxStates: 10
        )
        #expect(assigned == .noViolationExhausted(exploredStates: 1))
        #expect(throws: TLAError.self) {
            try checkTLA(source: "---- MODULE M ----\nVARIABLES x\nInit == x =\n====\n")
        }
    }

    /// Round trip: compile a Swift example, parse the generated
    /// module back, and check it. Verdict kind and explored-state
    /// count must match the direct Swift check.
    @Test func generatedModulesRoundTrip() throws {
        let examples = [
            "counter", "bounded-counter", "bank-transfer",
            "bank-transfer-guarded", "bank-transfer-accounts",
            "bank-transfer-accounts-guarded", "bank-transfer-dict",
            "bank-transfer-dict-guarded", "job", "job-fair",
            "bounded-queue", "bounded-queue-guarded",
            "duplicate-delivery", "duplicate-delivery-guarded",
            "flap", "flap-strong-fair", "signal",
            "view-nonce", "symmetric-users",
            "never-decreases", "small-step", "struct-counter",
        ]
        for example in examples {
            let url = URL(fileURLWithPath: #filePath)
                .deletingLastPathComponent()
                .deletingLastPathComponent()
                .deletingLastPathComponent()
                .appendingPathComponent("Examples/\(example).swift")
            let source = try String(contentsOf: url, encoding: .utf8)
            let module = moduleName(fromFileName: "\(example).swift")
            let direct = try check(source: source, moduleName: module)
            let tla = try compile(source: source, moduleName: module)
            let roundTrip = try checkTLA(source: tla)
            #expect(
                verdict(of: roundTrip) == verdict(of: direct),
                "\(example): \(roundTrip) vs \(direct)"
            )
            #expect(
                roundTrip.exploredStates == direct.exploredStates,
                "\(example): \(roundTrip.exploredStates) vs \(direct.exploredStates)"
            )
        }
    }

    @Test func handwrittenTwoPhaseCommitExample() throws {
        let directory = URL(fileURLWithPath: #filePath)
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .deletingLastPathComponent()
            .appendingPathComponent("Examples")
        let module = try String(
            contentsOf: directory.appendingPathComponent("TwoPhaseCommit.tla"),
            encoding: .utf8
        )
        let config = try String(
            contentsOf: directory.appendingPathComponent("TwoPhaseCommit.cfg"),
            encoding: .utf8
        )
        let result = try checkTLA(source: module, config: config)
        guard case .noViolationExhausted = result else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
    }

    @Test func cfgInitNextQuantifiedFairnessAndLeadsTo() throws {
        // INIT/NEXT instead of SPECIFICATION, fairness quantified
        // over an action argument, a leads-to property, CHOOSE and
        // set builders in a definition, Seq membership in TypeOK.
        let module = """
            ---- MODULE Serve ----
            EXTENDS Integers, Sequences, FiniteSets
            VARIABLES queue, served
            vars == <<queue, served>>
            Init == queue = <<>> /\\ served = 0
            Enqueue(n) ==
                /\\ Len(queue) < 2
                /\\ queue' = Append(queue, n)
                /\\ UNCHANGED served
            Serve ==
                /\\ Len(queue) > 0
                /\\ served' = Head(queue)
                /\\ queue' = Tail(queue)
            Next == (\\E n \\in 1..2 : Enqueue(n)) \\/ Serve
            Spec == /\\ Init
                    /\\ [][Next]_vars
                    /\\ \\A n \\in 1..2 : WF_vars(Enqueue(n))
                    /\\ WF_vars(Serve)
            TypeOK ==
                /\\ queue \\in Seq(1..2)
                /\\ served \\in 0..2
                /\\ (CHOOSE n \\in 1..2 : n > 1) = 2
                /\\ {n * 2 : n \\in 1..2} = {2, 4}
                /\\ SubSeq(<<1, 2, 3>>, 2, 3) = <<2, 3>>
            ServedEventually == served = 0 ~> served > 0
            ====
            """
        let result = try checkTLA(
            source: module,
            config: """
                SPECIFICATION Spec
                INVARIANT TypeOK
                PROPERTY ServedEventually
                """
        )
        guard case .noViolationExhausted = result else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        let initNext = try checkTLA(
            source: module,
            config: "INIT Init\nNEXT Next\nINVARIANT TypeOK\n"
        )
        guard case .noViolationExhausted = initNext else {
            Issue.record("expected exhaustion, got \(initNext)")
            return
        }
    }

    @Test func largeFunctionSetMembershipIsDecidedElementwise() throws {
        // [1..10 -> 1..10] has 10^10 functions; membership must not
        // enumerate the function set (the TypeOK shape in the
        // conformance benchmarks). Same for record sets and SUBSET.
        let module = """
            ---- MODULE Membership ----
            VARIABLES f, ok
            vars == <<f, ok>>
            Init == /\\ f = [x \\in 1..10 |-> x]
                    /\\ ok = TRUE
            Next == /\\ f' = [f EXCEPT ![1] = 99]
                    /\\ ok' = ok
            Spec == Init /\\ [][Next]_vars
            TypeOK == /\\ f \\in [1..10 -> 1..10]
                      /\\ [a |-> 1, b |-> 2] \\in [a : 1..10, b : 1..10]
                      /\\ {1, 2} \\in SUBSET (1..10)
                      /\\ ~({99} \\in SUBSET (1..10))
            ====
            """
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"
        )
        // Init satisfies TypeOK; the one Next step breaks it (99).
        guard case .violated(let violation) = result else {
            Issue.record("expected a TypeOK violation, got \(result)")
            return
        }
        #expect(violation.invariant == "TypeOK")
        #expect(violation.exploredStates == 2)
    }

    private func verdict(of result: CheckResult) -> String {
        switch result {
        case .violated: return "violated"
        case .actionViolated: return "actionViolated"
        case .temporalViolated: return "temporalViolated"
        case .deadlocked: return "deadlocked"
        case .postconditionViolated: return "postconditionViolated"
        case .crashed: return "crashed"
        case .noViolationWithinBound: return "withinBound"
        case .temporalUndecidedWithinBound: return "temporalUndecided"
        case .noViolationExhausted: return "exhausted"
        }
    }
}
