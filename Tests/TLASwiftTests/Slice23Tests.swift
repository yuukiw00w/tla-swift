import Testing
@testable import TLASwift

/// Twenty-third slice: performance. The search no longer builds
/// the runtime behavior trace (`Trace`) for every state and every
/// new successor when nothing in the model can read it; these
/// tests pin that models which do read it — directly, through a
/// helper operator, or via `PickSuccessor`'s no-behavior signal —
/// keep the exact semantics.
struct Slice23Tests {
    private func checkModule(
        _ body: String, config: String,
        extends: String = "Integers, Sequences, TLC, TLCExt"
    ) throws -> CheckResult {
        try checkTLA(
            source: """
                ---- MODULE PerfCase ----
                EXTENDS \(extends)
                \(body)
                ====
                """,
            config: config
        )
    }

    @Test func invariantReadingTraceSeesTheWholeBehavior() throws {
        // Len(Trace) is the depth + 1: the invariant fails exactly
        // in the state two steps from Init.
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Inv == Len(Trace) < 3
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.trace.count == 3)
        #expect(violation.trace.last?.state.first?.value == .int(2))
    }

    @Test func traceThroughHelperOperatorStillReadsBehavior() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Depth == Len(Trace)
            Init == x = 0
            Next == x' = x + 1
            Inv == Depth < 2
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        )
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.trace.count == 2)
    }

    @Test func pickSuccessorFalseGuardStillCrashesOnNewSuccessor() throws {
        // PickSuccessor consults its guard only when a behavior
        // exists; a false guard on a new successor is the
        // interactive prompt a checker run cannot answer.
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == /\\ x' = x + 1
                    /\\ PickSuccessor(FALSE)
            """,
            config: "INIT Init\nNEXT Next\n"
        )
        guard case .crashed = result else {
            Issue.record("expected a crash, got \(result)")
            return
        }
    }

    @Test func plainCounterExhaustsWithoutTrace() throws {
        let result = try checkModule(
            """
            VARIABLE x
            Init == x = 0
            Next == x < 3 /\\ x' = x + 1
            Inv == x <= 3
            """,
            config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            extends: "Integers, TLC"
        )
        #expect(result == .noViolationExhausted(exploredStates: 4))
    }
}
