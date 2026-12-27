import Testing
@testable import TLASwift

/// Slice 154: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states --
/// retain/release about 22% combined plus the
/// deinit slow path, EXCEPT/control evaluation
/// 68% inclusive; GameOfLife N=3 repeated --
/// retain/release about 30% combined plus the
/// deinit slow path. Every operator call
/// normalised each argument through its
/// declared parameter type even where that
/// type is a scalar the normaliser returns
/// unchanged (the return-type half landed in
/// slice 153; `score(p)`, `Min(...)`, and the
/// LET `Max(a, b)` still paid it per argument),
/// every binder domain that is a plain bound
/// set (MCCRDT's `Node`, GameOfLife's LET
/// `nbrs`) evaluated the identifier generically
/// -- copying the set value out of the
/// environment only to extract its elements --
/// and comparability validation re-walked the
/// same domain element buffer (GameOfLife's
/// `Pos` tuples) at every binder per state.
/// These tests pin the semantics those paths
/// must keep.
struct Slice154Tests {
    private func expectExhausted(
        _ module: String, states: Int,
        config: String = "SPECIFICATION Spec\nINVARIANT TypeOK\n"
    ) throws {
        let result = try checkTLA(
            source: module, config: config)
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    private func expectCrash(
        _ module: String, containing fragment: String
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, gave \(result)")
            return
        }
        #expect(
            crash.message.contains(fragment),
            "message was \(crash.message)")
    }

    @Test func boundSetBinderDomains() throws {
        // A constant set bound in the environment
        // is the domain of a quantifier, a
        // set-builder, and a function constructor
        // alike, in binder order.
        try expectExhausted(
            """
            ---- MODULE BoundDomain ----
            EXTENDS Integers
            CONSTANT Node
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\\A n \\in Node : n = n)
                /\\ {n : n \\in Node} = Node
                /\\ DOMAIN [n \\in Node |-> 1] = Node
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1,
            config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            CONSTANTS Node = {n1, n2, n3}
            """)
    }

    @Test func boundNonSetBinderDomainFails() throws {
        // A bound non-set domain keeps the
        // generic failure, and a deferred
        // argument error bound as the domain
        // rethrows on use.
        try expectCrash(
            """
            ---- MODULE NonSetDomain ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == \\A n \\in g : TRUE
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "is not a set")
        try expectCrash(
            """
            ---- MODULE DeferredDomain ----
            EXTENDS Integers
            VARIABLE g
            F(S) == \\A n \\in S : TRUE
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == F(1 \\div 0)
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "second argument of \\div is 0")
    }

    @Test func letBoundBinderDomain() throws {
        // A LET-bound set is a lazy marker in the
        // environment, not a plain set value: the
        // domain still evaluates through the
        // definition, and a LET shadowing a
        // constant set wins over the constant.
        try expectExhausted(
            """
            ---- MODULE LetDomain ----
            EXTENDS Integers
            CONSTANT Node
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ LET S == {1, 2} IN (\\A n \\in S : n > 0)
                /\\ LET Node == {7} IN
                       (\\A n \\in Node : n = 7)
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1,
            config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            CONSTANTS Node = {n1, n2, n3}
            """)
    }

    @Test func scalarAndWrappedArguments() throws {
        // Scalar arguments pass through, and a
        // non-scalar parameter type still wraps
        // its argument: an optional parameter
        // reads nil where the caller passed a
        // plain value's absence shape.
        try expectExhausted(
            """
            ---- MODULE ScalarArgs ----
            EXTENDS Integers
            VARIABLE g
            Max(a, b) == IF a > b THEN a ELSE b
            Init == g = Max(2, 3)
            Next == UNCHANGED g
            TypeOK == g = 3
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
        let result = try check(
            source: """
            var seen: Int? = 0
            func take(amount: Int?) { seen = amount }
            func present() -> Bool { seen != nil }
            """, moduleName: "Take", maxStates: 100)
        guard case .violated(let violation) = result else {
            Issue.record("expected violation, got \(result)")
            return
        }
        #expect(violation.actions == ["take(amount: nil)"])
    }

    @Test func validatedDomainRevalidatesAfterMutation() throws {
        // A validated element buffer validates
        // again from scratch once a copy-on-write
        // mutation gives it a new buffer: the
        // mutated list's incomparable element
        // still fails, and the original list
        // still passes.
        let elements: [Value] = (1...8).map(Value.int)
        try validateComparableElements(elements)
        try validateComparableElements(elements)
        var mutated = elements
        mutated[0] = .string("a")
        #expect(throws: TLAError.self) {
            try validateComparableElements(mutated)
        }
        try validateComparableElements(elements)
    }

    @Test func incomparableDomainFailsEveryTime() throws {
        // Only successes are memoised: an
        // incomparable domain throws on every
        // validation, not just the first.
        let elements: [Value] =
            (1...7).map(Value.int) + [.string("a")]
        #expect(throws: TLAError.self) {
            try validateComparableElements(elements)
        }
        #expect(throws: TLAError.self) {
            try validateComparableElements(elements)
        }
    }
}
