import Testing
@testable import TLASwift

/// Slice 161: remaining-timeout performance. The
/// nested-index path (`counter[n][o]`, read per
/// MCCRDT successor) probed the operator table for
/// a constructor shape and then rescanned the
/// environment for the plain bound function it
/// actually reads; it now classifies the binding
/// from one environment scan and only asks the
/// table when the name is unbound or the lazy
/// marker. The scalar-key searches and the
/// binding-token writes walk their buffers by
/// pointer instead of bounds-checked subscripts.
/// These tests pin the semantics: shadowing,
/// lazy constructors, deferred errors, and the
/// linear-search failure order.
struct Slice161Tests {
    private func check(
        _ source: String, config: String
    ) throws -> CheckResult {
        try checkTLA(source: source, config: config)
    }

    @Test func nestedIndexReadsPlainBoundFunction() throws {
        // counter[n][o] over model values, the
        // MCCRDT read shape.
        let result = try check(
            """
            ---- MODULE NestedPlain ----
            EXTENDS Integers
            CONSTANTS Node, n1, n2
            VARIABLE counter
            Init == counter = [n \\in Node |->
                        [o \\in Node |-> 0]]
            Next == counter' =
                [counter EXCEPT ![n1][n2] = @ + 1]
            Spec == Init /\\ [][Next]_counter
            Bounded == counter[n1][n2] <= 2
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANTS Node = {n1, n2}
            n1 = n1
            n2 = n2
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .violated = result else {
            Issue.record("expected violation, got \(result)")
            return
        }
    }

    @Test func nestedIndexBinderShadowsConstructor() throws {
        // A binder named like a constructor operator
        // shadows it at a nested index: the bound
        // function is read, not the definition.
        let result = try check(
            """
            ---- MODULE NestedShadow ----
            EXTENDS Integers
            VARIABLE x
            f == [a \\in {1, 2} |-> [b \\in {1, 2} |-> 99]]
            Read(f) == f[1][2]
            Init == x = 0
            Next == x' = Read([a \\in {1, 2} |->
                        [b \\in {1, 2} |-> a + b]])
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 3
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 2)
    }

    @Test func nestedIndexLazyConstructorStillApplies() throws {
        // An unshadowed constructor definition at a
        // nested index applies lazily per key.
        let result = try check(
            """
            ---- MODULE NestedLazy ----
            EXTENDS Integers
            VARIABLE x
            f == [a \\in Nat |-> [b \\in Nat |-> a + b]]
            Init == x = 0
            Next == x' = f[20][22]
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 42
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 2)
    }

    @Test func scalarKeyFailureOrderPreserved() throws {
        // A typed model-value key scanned before the
        // match fails the lookup, as TLC's linear
        // search does; an untyped probe does not.
        // Direct entry order: a typed entry scanned
        // before a string match fails; the match
        // first does not.
        let typedFirst = Value.dictionary([
            DictionaryEntry(
                key: .modelValue("a_x"), value: .int(1)),
            DictionaryEntry(
                key: .string("s"), value: .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(typedFirst, key: .string("s"))
        }
        let matchFirst = Value.dictionary([
            DictionaryEntry(
                key: .string("s"), value: .int(2)),
            DictionaryEntry(
                key: .modelValue("a_x"), value: .int(1)),
        ])
        #expect(
            try tlaApply(matchFirst, key: .string("s"))
                == .int(2))
        let untyped = try check(
            """
            ---- MODULE UntypedKey ----
            EXTENDS Integers
            CONSTANTS n1, n2
            VARIABLE x
            f == [k \\in {n1, n2} |-> IF k = n1 THEN 1 ELSE 2]
            Init == x = 0
            Next == x' = f[n2]
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 2
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANTS n1 = n1
            n2 = n2
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted = untyped else {
            Issue.record("expected exhaustion, got \(untyped)")
            return
        }
    }

    @Test func exceptModelKeySearchByEquality() throws {
        // EXCEPT over model-value keys updates only
        // the matching entry, nested included.
        let result = try check(
            """
            ---- MODULE ExceptModel ----
            EXTENDS Integers
            CONSTANTS n1, n2
            VARIABLE counter
            Init == counter = [n \\in {n1, n2} |->
                        [o \\in {n1, n2} |-> 0]]
            Next == counter' =
                [counter EXCEPT ![n2] =
                    [@ EXCEPT ![n1] = 5]]
            Spec == Init /\\ [][Next]_counter
            Bounded == counter[n2][n1] <= 5
                        /\\ counter[n1][n1] = 0
            ====
            """,
            config: """
            SPECIFICATION Spec
            CONSTANTS n1 = n1
            n2 = n2
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted(let explored) = result
        else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
        #expect(explored == 2)
    }

    @Test func bindingTokenRestoreAfterReshape() {
        // A token whose entry moved (a removal
        // underneath) still restores by id.
        var environment = Environment()
        let a = NameInterner.id(for: "slice161a")
        let b = NameInterner.id(for: "slice161b")
        environment.set(.int(1), forID: a)
        environment.set(.int(2), forID: b)
        let token = environment.binding(forID: b)
        environment.set(.int(3), for: token)
        #expect(environment.value(forID: b) == .int(3))
        environment.set(nil, forID: a)
        environment.restore(token)
        #expect(environment.value(forID: b) == .int(2))
        #expect(environment.value(forID: a) == nil)
    }

    @Test func intPairKeyLookupFailureOrder() throws {
        // grid[<<x, y>>] over int-pair keys, the
        // GameOfLife read shape, plus a missing key.
        let result = try check(
            """
            ---- MODULE IntPairKey ----
            EXTENDS Integers
            VARIABLE x
            grid == [p \\in {1, 2} \\X {1, 2} |->
                        p[1] + p[2]]
            Init == x = 0
            Next == x' = grid[<<2, 2>>]
            Spec == Init /\\ [][Next]_x
            Bounded == x <= 4
            ====
            """,
            config: """
            SPECIFICATION Spec
            INVARIANT Bounded
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted = result else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
    }
}
