import Testing
@testable import TLASwift

/// Slice 139: remaining timeout performance.
/// Profiling MCCRDT (gprofng, bounded run) showed
/// retain/release throughout, EXCEPT evaluation the
/// largest inclusive cost, and Environment reads
/// next. The operator-call path also re-interned
/// every identifier argument's name (lock plus string
/// hash) and copied the whole operator just to ask
/// whether its definition is a function constructor,
/// and took the memoisation lock twice per call.
/// These tests pin the semantics the faster paths
/// must keep: lazy constructor arguments (by name
/// and by call) still apply at a point over an
/// infinite domain, an indexed identifier still
/// reads the environment (including a deferred
/// argument error and a LET lazy function), EXCEPT
/// no-op / missing-key / multiple updates keep
/// their values, and the new box/environment
/// queries answer what the old paths answered.
struct Slice139Tests {
    private func expectExhausted(
        _ module: String, states: Int
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    @Test func lazyConstructorIdentifierArgument() throws {
        // Inc is a constructor over Nat: passing it by
        // name must stay lazy and apply at 41 alone.
        try expectExhausted(
            """
            ---- MODULE Slice139LazyName ----
            EXTENDS Naturals
            VARIABLE x
            Inc == [n \\in Nat |-> n + 1]
            Apply(f) == f[41]
            TypeOK == x \\in 0..1 /\\ Apply(Inc) = 42
            Init == x = 0
            Next == x' = 1 \\/ (x = 1 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 2)
    }

    @Test func lazyConstructorCallArgument() throws {
        // The same through a call whose definition is
        // a constructor: the argument substitution
        // still happens, the domain is not enumerated.
        try expectExhausted(
            """
            ---- MODULE Slice139LazyCall ----
            EXTENDS Naturals
            VARIABLE x
            Inc(k) == [n \\in Nat |-> n + k]
            Apply(f) == f[41]
            TypeOK == x \\in 0..1 /\\ Apply(Inc(1)) = 42
            Init == x = 0
            Next == x' = 1 \\/ (x = 1 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 2)
    }

    @Test func indexedIdentifierAndExceptUpdates() throws {
        // f[a] reads the state function; a two-update
        // EXCEPT and a nested EXCEPT build the next
        // state without disturbing the other entries.
        try expectExhausted(
            """
            ---- MODULE Slice139Except ----
            EXTENDS Naturals
            VARIABLE f
            TypeOK == f.a + f.b + f.c.x <= 6
            Init == f = [a |-> 0, b |-> 0, c |-> [x |-> 0]]
            Next ==
                \\/ (f.a = 0
                    /\\ f' = [f EXCEPT !.a = @ + 1, !.b = @ + 2])
                \\/ (f.c.x = 0
                    /\\ f' = [f EXCEPT !.c.x = @ + 3])
                \\/ UNCHANGED f
            Spec == Init /\\ [][Next]_f
            ====
            """,
            states: 4)
    }

    @Test func exceptNoOpAndMissingKey() throws {
        // @ alone and a missing key leave the function
        // unchanged, at both nesting levels.
        try expectExhausted(
            """
            ---- MODULE Slice139ExceptNoOp ----
            EXTENDS Naturals
            VARIABLE f
            TypeOK ==
                [f EXCEPT !.a = @, !.missing = 9] = f
                /\\ [f EXCEPT !.c.x = @] = f
                /\\ f.a = 1
            Init == f = [a |-> 1, c |-> [x |-> 2]]
            Next == UNCHANGED f
            Spec == Init /\\ [][Next]_f
            ====
            """,
            states: 1)
    }

    @Test func deferredAndLazyIndexedIdentifier() throws {
        // An unused argument whose evaluation fails
        // stays deferred; a LET lazy function indexed
        // at a point still applies its constructor.
        try expectExhausted(
            """
            ---- MODULE Slice139Deferred ----
            EXTENDS Naturals
            VARIABLE x
            Ignore(g) == TRUE
            TypeOK ==
                x \\in 0..1
                /\\ Ignore(1 \\div 0)
                /\\ (LET f == [n \\in Nat |-> n + 1]
                    IN f[41] = 42)
            Init == x = 0
            Next == x' = 1 \\/ (x = 1 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 2)
    }

    @Test func boxKnowsConstructorDefinition() {
        let constructor = OperatorBox(AnalyzedOperator(
            name: "Ctor139", kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(
                .functionConstructor(
                    binders: [],
                    body: Expr(.literal(.int(1)), line: 1)),
                line: 1),
            line: 1))
        #expect(constructor.isFunctionConstructorDefinition)
        let plain = OperatorBox(AnalyzedOperator(
            name: "Plain139", kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(1)), line: 1),
            line: 1))
        #expect(!plain.isFunctionConstructorDefinition)
    }

    @Test func environmentIndexTracksEntries() {
        var environment = Environment()
        let first = NameInterner.id(for: "slice139First")
        let second = NameInterner.id(for: "slice139Second")
        #expect(environment.index(ofID: first) == nil)
        environment.set(.int(1), forID: first)
        environment.set(.int(2), forID: second)
        let firstIndex = environment.index(ofID: first)
        #expect(firstIndex != nil)
        #expect(
            firstIndex.map { environment.entries[$0].value }
                == .int(1))
        // Rebinding in place keeps the index; removal
        // drops it; the other entry stays readable.
        environment.set(.int(3), forID: first)
        #expect(environment.index(ofID: first) == firstIndex)
        #expect(environment.value(forID: first) == .int(3))
        environment.set(nil, forID: first)
        #expect(environment.index(ofID: first) == nil)
        #expect(environment.value(forID: second) == .int(2))
    }
}
