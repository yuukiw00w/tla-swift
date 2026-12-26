import Testing
@testable import TLASwift

/// Slice 140: remaining timeout performance.
/// Profiling (gprofng, bounded runs) showed
/// YoYoAllGraphs spending about a third of its time
/// in the predicate solver's `collectDomains` --
/// which rebuilt a substituted tree and re-walked
/// its target mentions for every conjunct at every
/// successor, and evaluated a singleton equality's
/// right-hand side twice -- plus Hasher work in
/// assignment deduplication, and MCCRDT in EXCEPT
/// evaluation with retain/release throughout. These
/// tests pin the semantics the faster paths must
/// keep: singleton substitution into membership,
/// bounds, and equalities; a definition mentioning
/// a primed variable still blocks domain inference
/// through it; duplicate assignments from a
/// disjunction still collapse; and interval-domain
/// function application / EXCEPT keep TLC's
/// linear-search failure order for incomparable
/// earlier keys.
struct Slice140Tests {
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

    @Test func singletonSubstitutesIntoBounds() throws {
        // y' is bounded through x', which the spine
        // fixes: y' \in {x'+1, x'+2} with x' = x + 1.
        try expectExhausted(
            """
            ---- MODULE Slice140SingletonBounds ----
            EXTENDS Naturals
            VARIABLES x, y
            TypeOK == x \\in 0..2 /\\ y \\in 0..4
            Init == x = 0 /\\ y = 0
            Next == (x < 2 /\\ x' = x + 1
                     /\\ y' \\in {x' + 1, x' + 2})
                    \\/ (x = 2 /\\ UNCHANGED <<x, y>>)
            Spec == Init /\\ [][Next]_<<x, y>>
            ====
            """,
            states: 5)
    }

    @Test func singletonEqualityDomain() throws {
        // Both primed equalities on the spine: each
        // right-hand side is the other's domain.
        try expectExhausted(
            """
            ---- MODULE Slice140SingletonEqual ----
            EXTENDS Naturals
            VARIABLES x, y
            TypeOK == x \\in 0..3 /\\ y = 2 * x
            Init == x = 0 /\\ y = 0
            Next == (x < 3 /\\ x' = x + 1 /\\ y' = 2 * x')
                    \\/ (x = 3 /\\ UNCHANGED <<x, y>>)
            Spec == Init /\\ [][Next]_<<x, y>>
            ====
            """,
            states: 4)
    }

    @Test func membershipDomainWithoutTargets() throws {
        // A membership domain reading only the current
        // state, beside a singleton equality.
        try expectExhausted(
            """
            ---- MODULE Slice140Membership ----
            EXTENDS Naturals
            VARIABLES x, s
            TypeOK == x \\in 0..2 /\\ s \\subseteq 1..2
            Init == x = 0 /\\ s = {}
            Next == (x < 2 /\\ x' = x + 1
                     /\\ s' \\in SUBSET (1..x))
                    \\/ (x = 2 /\\ UNCHANGED <<x, s>>)
            Spec == Init /\\ [][Next]_<<x, s>>
            ====
            """,
            states: 4)
    }

    @Test func singletonSubstitutesThroughCallArgument() throws {
        // The domain expression passes x' to a
        // definition: substituting the singleton at
        // the call site reaches the argument, so y'
        // is determined through the call.
        try expectExhausted(
            """
            ---- MODULE Slice140DefinitionDomain ----
            EXTENDS Naturals
            VARIABLES x, y
            Big(k) == k + 10
            TypeOK == x \\in 0..1 /\\ y \\in 0..11
            Init == x = 0 /\\ y = 0
            Next == (x = 0 /\\ x' = 1
                     /\\ y' \\in {Big(x') - 10})
                    \\/ (x = 1 /\\ UNCHANGED <<x, y>>)
            Spec == Init /\\ [][Next]_<<x, y>>
            ====
            """,
            states: 2)
    }

    @Test func duplicateAssignmentsCollapse() throws {
        // Overlapping disjuncts generate the same
        // successor twice; it is one state.
        try expectExhausted(
            """
            ---- MODULE Slice140Duplicates ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x \\in 0..2
            Init == x = 0
            Next == (x' = 1 \\/ x' \\in {1, 2})
                    \\/ (x = 2 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 3)
    }

    @Test func intervalFunctionApplyAndExcept() throws {
        // A function over 1..3 applied and updated at
        // interior and boundary keys.
        try expectExhausted(
            """
            ---- MODULE Slice140Interval ----
            EXTENDS Naturals
            VARIABLE f
            TypeOK == f \\in [1..3 -> 0..9]
            Init == f = [i \\in 1..3 |-> i]
            Next == (f[2] < 9
                     /\\ f' = [f EXCEPT ![2] = @ + 1,
                                        ![3] = f[1] + f[2]])
                    \\/ (f[2] = 9 /\\ UNCHANGED f)
            Spec == Init /\\ [][Next]_f
            ====
            """,
            states: 8)
    }

    @Test func incomparableEarlierKeyStillFails() throws {
        // TLC searches a function's domain linearly:
        // a string key before the integer match is an
        // evaluation failure, not a direct-index hit.
        let module = """
            ---- MODULE Slice140Incomparable ----
            EXTENDS Naturals
            VARIABLE x
            F == ("a" :> 1) @@ (2 :> 3)
            TypeOK == x \\in 0..1
            Init == x = F[2]
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """
        #expect(throws: TLAError.self) {
            try checkTLA(
                source: module,
                config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        }
    }
}
