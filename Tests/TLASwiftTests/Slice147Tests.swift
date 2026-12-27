import Testing
@testable import TLASwift

/// Slice 147: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- retain/release
/// about 28% combined, EXCEPT evaluation 64%
/// inclusive, scalar-key search about 3%;
/// GameOfLife N=3 repeated -- retain/release
/// about 33% combined plus the deinit slow path,
/// the operator-table replace/box and the shared
/// cache locks among the callers. The direct
/// operator-call path (score(p), Max(a, b),
/// Min(...)) built an argument-value array, a
/// binding-token array, and a memo-eligibility
/// lock round trip per call; EXCEPT copied its
/// update (path array and value expression) at
/// every path level; and an untyped model-value
/// probe (MCCRDT's nodes) asked whether every
/// scanned entry key was a typed model value
/// before comparing names. These tests pin the
/// semantics: model-value lookup failure order
/// for typed and untyped probes, nested and
/// multi-update EXCEPT, small-arity direct calls
/// shadowing and restoring caller bindings
/// (including a deferred-error argument), and a
/// state-reading operator called past the
/// adaptive memoisation miss limit still reading
/// the current state.
struct Slice147Tests {
    private func function(
        _ entries: [(Value, Value)]
    ) -> Value {
        .dictionary(entries.map {
            DictionaryEntry(key: $0.0, value: $0.1)
        })
    }

    @Test func untypedModelValueProbeScansPastAnyEntry() throws {
        // An untyped probe compares unequal to
        // everything but itself: typed entries and
        // non-model entries before the match do not
        // fail the lookup.
        let f = function([
            (.modelValue("a_x"), .int(1)),
            (.int(7), .int(2)),
            (.string("s"), .int(3)),
            (.modelValue("n2"), .int(4)),
        ])
        #expect(try tlaApply(f, key: .modelValue("n2"))
            == .int(4))
        #expect(throws: TLAError.self) {
            try tlaApply(f, key: .modelValue("n9"))
        }
    }

    @Test func typedModelValueProbeFailureOrder() throws {
        // A typed probe rejects an earlier typed
        // entry of another type and an earlier
        // non-model entry, in scan order, but
        // matches its own type and scans past
        // untyped entries.
        let sameType = function([
            (.modelValue("n1"), .int(1)),
            (.modelValue("a_y"), .int(2)),
            (.modelValue("a_x"), .int(3)),
        ])
        #expect(try tlaApply(
            sameType, key: .modelValue("a_x")) == .int(3))
        let otherTypeFirst = function([
            (.modelValue("b_y"), .int(1)),
            (.modelValue("a_x"), .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(
                otherTypeFirst, key: .modelValue("a_x"))
        }
        let nonModelFirst = function([
            (.int(1), .int(1)),
            (.modelValue("a_x"), .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(
                nonModelFirst, key: .modelValue("a_x"))
        }
        // The match itself is reached before a
        // later incomparable entry.
        let matchFirst = function([
            (.modelValue("a_x"), .int(1)),
            (.modelValue("b_y"), .int(2)),
        ])
        #expect(try tlaApply(
            matchFirst, key: .modelValue("a_x")) == .int(1))
    }

    @Test func nestedAndMultiUpdateExcept() throws {
        // MCCRDT's shapes: a nested EXCEPT reading
        // `@`, a whole-entry replacement built by a
        // function constructor, and several updates
        // in one EXCEPT applied left to right.
        let result = try checkTLA(source: """
            ---- MODULE Slice147Except ----
            EXTENDS Naturals
            CONSTANTS Node, n1, n2
            VARIABLE counter
            TypeOK ==
                /\\ (counter[n2][n1] = 0
                    \\/ counter[n1][n1] = 9)
                /\\ counter[n1][n1] \\in {0, 1, 2, 9}
                /\\ counter[n1][n2] \\in {0, 2, 9}
                /\\ counter[n2][n2] \\in {2, 8}
            Init == counter =
                [n \\in Node |-> [o \\in Node |->
                    IF n = o THEN
                        IF n = n1 THEN 1 ELSE 2
                    ELSE 0]]
            Step1 == counter' =
                [counter EXCEPT ![n1][n1] = @ + 1]
            Step2 == counter' =
                [counter EXCEPT ![n1] =
                    [o \\in Node |-> counter[n2][o]]]
            Step3 == counter' =
                [counter EXCEPT
                    ![n1][n1] = 9, ![n1][n2] = 9,
                    ![n2][n1] = 8, ![n2][n2] = 8]
            Next ==
                \\/ (counter[n1][n1] = 1 /\\ Step1)
                \\/ (counter[n1][n1] = 2
                    /\\ counter[n1][n2] = 0 /\\ Step2)
                \\/ (counter[n1][n2] = 2 /\\ Step3)
                \\/ (counter[n1][n1] = 9
                    /\\ counter' = counter)
            Spec == Init /\\ [][Next]_counter
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANTS Node = {n1, n2}
                      n1 = n1
                      n2 = n2
            INVARIANT TypeOK
            """)
        #expect(
            result == .noViolationExhausted(
                exploredStates: 4),
            "gave \(result)")
    }

    @Test func smallArityDirectCallShadowing() throws {
        // One- and two-parameter operators whose
        // parameters shadow caller bindings: the
        // caller's values are restored after each
        // call, including when an argument defers
        // an evaluation error into the body.
        let result = try checkTLA(source: """
            ---- MODULE Slice147Direct ----
            EXTENDS Naturals
            VARIABLE x
            Max(a, b) == IF a > b THEN a ELSE b
            Inc(a) == a + 1
            TypeOK ==
                /\\ (LET a == 100
                    IN Max(1, 2) = 2 /\\ a = 100
                        /\\ Inc(a) = 101 /\\ a = 100)
                /\\ Max(x, 3) >= 3
                /\\ Inc(x) = x + 1
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: 4),
            "gave \(result)")
    }

    @Test func stateReadingOperatorPastMemoMissLimit() throws {
        // A state-reading operator called with a
        // fresh argument in every state: past the
        // adaptive memoisation miss limit the
        // caches disable, and later calls still
        // read the current state, never a stale
        // memoised value.
        let result = try checkTLA(source: """
            ---- MODULE Slice147Memo ----
            EXTENDS Naturals
            VARIABLE x
            Score(p) == p + x
            TypeOK == Score(x) = 2 * x
            Init == x = 0
            Next == x' = IF x < 600 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: 601),
            "gave \(result)")
    }
}
