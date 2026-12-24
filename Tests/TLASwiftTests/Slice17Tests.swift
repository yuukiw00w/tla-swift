import Testing
@testable import TLASwift

/// Seventeenth slice: VIEW and SYMMETRY, from the .cfg and from the
/// Swift `@view` / `@symmetric` tags. Semantics from the TLC corpus
/// cases in checker/view and checker/symmetry: state identity is the
/// view value (permuted, when a symmetry is also given), a merged
/// successor is seen -- not explored and its invariant not checked.
struct Slice17Tests {
    private func tlaCheck(
        _ module: String, _ config: String, maxStates: Int = 10_000,
        checkDeadlock: Bool = false
    ) throws -> CheckResult {
        try checkTLA(
            source: module, config: config,
            maxStates: maxStates, checkDeadlock: checkDeadlock
        )
    }

    // MARK: .cfg VIEW

    @Test func viewMergesStates() throws {
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 4
            V == x % 2
            ====
            """, "INIT Init\nNEXT Next\nVIEW V\n")
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func constantViewMergesEverything() throws {
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 4
            V == 0
            ====
            """, "INIT Init\nNEXT Next\nVIEW V\n")
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func mergedSuccessorSkipsInvariantAndExploration() throws {
        // TLC: a successor whose view was seen counts as seen, so
        // the invariant is not checked on it and it is not explored.
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = IF x = 0 THEN 2 ELSE 3
            Inv == x # 2
            V == x % 2
            ====
            """, "INIT Init\nNEXT Next\nVIEW V\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func viewErrorsAreClear() throws {
        let module = """
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            CONSTANT C
            VARIABLE x
            Init == x = 0
            Next == x' = x
            V(a) == a
            ====
            """
        #expect(throws: TLAError.self) {
            try tlaCheck(module, "INIT Init\nNEXT Next\nCONSTANT C = 1\nVIEW Nope\n")
        }
        #expect(throws: TLAError.self) {
            try tlaCheck(module, "INIT Init\nNEXT Next\nCONSTANT C = 1\nVIEW V\n")
        }
        #expect(throws: TLAError.self) {
            try tlaCheck(module, "INIT Init\nNEXT Next\nCONSTANT C = 1\nVIEW C\n")
        }
    }

    @Test func viewEvaluationFailureCrashes() throws {
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 4
            V == 1 \\div (1 - x)
            ====
            """, "INIT Init\nNEXT Next\nVIEW V\n")
        #expect(result.isCrash)
    }

    @Test func viewWithLivenessAndDeadlock() throws {
        let module = """
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 2
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            Prop == []<>(x = 1)
            V == x
            ====
            """
        let result = try tlaCheck(
            module, "SPECIFICATION Spec\nPROPERTY Prop\nVIEW V\n"
        )
        #expect(result == .noViolationExhausted(exploredStates: 2))

        // A view that merges the only successor into the initial
        // state leaves a graph whose one node still has an enabled
        // action, so no deadlock is reported for it.
        let merged = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            V == 0
            ====
            """, "INIT Init\nNEXT Next\nVIEW V\n", checkDeadlock: true)
        #expect(merged == .noViolationExhausted(exploredStates: 1))
    }

    // MARK: .cfg SYMMETRY

    @Test func permutationsAreFunctions() throws {
        // TLC's Permutations(S) is the set of permutation functions
        // on S, not the set of sequences.
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Inv == Permutations({1, 2})
                     = {f \\in [{1, 2} -> {1, 2}]
                        : \\A w \\in {1, 2} : \\E v \\in {1, 2} : f[v] = w}
            ====
            """, "INIT Init\nNEXT Next\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func symmetryMergesSuccessorsAndInitialStates() throws {
        let successors = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC, FiniteSets
            CONSTANTS A, B, C
            VARIABLE x
            Perms == Permutations({A, B, C})
            Init == x = {}
            Next == \\E m \\in {A, B, C} : x' = x \\cup {m}
            ====
            """, """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            SYMMETRY Perms
            """)
        // One state per cardinality 0...3.
        #expect(successors == .noViolationExhausted(exploredStates: 4))

        let initials = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC, FiniteSets
            CONSTANTS A, B, C
            VARIABLE x
            Perms == Permutations({A, B, C})
            Init == x \\in {A, B, C}
            Next == x' = x
            ====
            """, """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            SYMMETRY Perms
            """)
        #expect(initials == .noViolationExhausted(exploredStates: 1))
    }

    @Test func symmetryPermutesStructuredValues() throws {
        let config = """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            SYMMETRY Perms
            """
        // Records, tuples, function domains and ranges, sets: the
        // corpus counts are 2, 2, 4, 2, 4 distinct initial states.
        let shapes: [(String, Int)] = [
            ("[a : {A, B, C}, b : {A, B, C}]", 2),
            ("{A, B, C} \\X {A, B, C}", 2),
            ("[{A, B, C} -> {0, 1}]", 4),
            ("[1..2 -> {A, B, C}]", 2),
            ("SUBSET {A, B, C}", 4),
            ("0..2", 3),
        ]
        for (shape, distinct) in shapes {
            let result = try tlaCheck("""
                ---- MODULE M ----
                EXTENDS Naturals, TLC, FiniteSets
                CONSTANTS A, B, C
                VARIABLE x
                Perms == Permutations({A, B, C})
                Init == x \\in \(shape)
                Next == x' = x
                ====
                """, config)
            #expect(
                result == .noViolationExhausted(exploredStates: distinct),
                "\(shape): \(result)"
            )
        }
    }

    @Test func symmetricSuccessorSkipsInvariant() throws {
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC, FiniteSets
            CONSTANTS A, B, C
            VARIABLE x
            Perms == Permutations({A, B, C})
            Init == x = A
            Next == x' = IF x = A THEN B ELSE C
            Inv == x = A
            ====
            """, """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            SYMMETRY Perms
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func twoSymmetrySetsUnion() throws {
        // Permutations({A, B}) \\cup Permutations({C, D}): the
        // orbits {A, B} and {C, D} stay apart either way; the
        // set is closed under composition (slice 103, the
        // German protocol count).
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            CONSTANTS A, B, C, D
            VARIABLE x
            Perms == Permutations({A, B}) \\cup Permutations({C, D})
            Init == x \\in {A, B, C, D}
            Next == x' = x
            ====
            """, """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            D = D
            SYMMETRY Perms
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2))
    }

    @Test func viewAndSymmetryTogether() throws {
        // The view value is what gets permuted: x = A and x = B have
        // views A and B, which the symmetry identifies.
        let result = try tlaCheck("""
            ---- MODULE M ----
            EXTENDS Naturals, TLC
            CONSTANTS A, B
            VARIABLE x
            Init == x \\in {A, B}
            Next == x' = x
            Perms == Permutations({A, B})
            V == x
            ====
            """, """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            VIEW V
            SYMMETRY Perms
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1))
    }

    @Test func symmetryErrorsAreClear() throws {
        func module(_ bad: String) -> String {
            """
            ---- MODULE M ----
            EXTENDS Naturals, TLC, FiniteSets
            CONSTANTS A, B, C
            VARIABLE x
            Perms == Permutations({A, B, C})
            Init == x = A
            Next == x' = x
            Bad == \(bad)
            ====
            """
        }
        let config = { (name: String) in
            """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            SYMMETRY \(name)
            """
        }
        #expect(throws: TLAError.self) { try tlaCheck(module("1"), config("Nope")) }
        #expect(throws: TLAError.self) { try tlaCheck(module("1"), config("Bad")) }
        #expect(throws: TLAError.self) { try tlaCheck(module("{1, 2}"), config("Bad")) }
        #expect(throws: TLAError.self) {
            try tlaCheck(module("Permutations({1, 2})"), config("Bad"))
        }
        #expect(throws: TLAError.self) { try tlaCheck(module("1"), config("A")) }
    }

    // MARK: Swift tags

    @Test func swiftViewCollapsesIrrelevantState() throws {
        let withView = """
            var count = 0
            var nonce = false
            func commit(flag: Bool) {
                guard count < 2 else { return }
                count += 1
                nonce = flag
            }
            /// @view
            var view: Int { count }
            func bounded() -> Bool { count <= 2 }
            """
        let result = try check(source: withView, moduleName: "ViewNonce")
        #expect(result == .noViolationExhausted(exploredStates: 3))

        let withoutView = withView.replacingOccurrences(
            of: "/// @view\n", with: ""
        )
        let plain = try check(source: withoutView, moduleName: "ViewNonce")
        #expect(plain == .noViolationExhausted(exploredStates: 5))

        let tla = try compile(source: withView, moduleName: "ViewNonce")
        #expect(tla.contains("\\* VIEW view"))
        // Round trip: the generated module checks the same way.
        let roundTrip = try checkTLA(source: tla)
        #expect(roundTrip == result)
    }

    @Test func swiftSymmetricEnumCollapsesOrbits() throws {
        let source = """
            /// @symmetric
            enum User { case u1, u2, u3 }
            var active: Set<User> = []
            func activate(user: User) {
                guard active.count < 3 else { return }
                active.insert(user)
            }
            func maxThree() -> Bool { active.count <= 3 }
            """
        let result = try check(source: source, moduleName: "UserStore")
        // One state per cardinality 0...3, not 2^3 subsets.
        #expect(result == .noViolationExhausted(exploredStates: 4))

        let plain = try check(
            source: source.replacingOccurrences(of: "/// @symmetric\n", with: ""),
            moduleName: "UserStore"
        )
        #expect(plain == .noViolationExhausted(exploredStates: 8))

        let tla = try compile(source: source, moduleName: "UserStore")
        #expect(tla.contains("SYMMETRY"))
        let roundTrip = try checkTLA(source: tla)
        #expect(roundTrip == result)
    }

    @Test func swiftTagErrorsAreClear() throws {
        // @view on an action, two views, @view with parameters,
        // @symmetric away from an enum, duplicate @symmetric.
        let bad = [
            """
            var count = 0
            /// @view
            func increment() { count += 1 }
            """,
            """
            var count = 0
            /// @view
            var first: Int { count }
            /// @view
            var second: Int { count }
            func increment() { count += 1 }
            """,
            """
            var count = 0
            /// @view
            func view(extra: Int) -> Int { count + extra }
            func increment() { count += 1 }
            """,
            """
            var count = 0
            /// @symmetric
            func increment() { count += 1 }
            """,
            """
            /// @symmetric
            /// @symmetric
            enum User { case u1, u2 }
            var active: Set<User> = []
            func activate(user: User) { active.insert(user) }
            """,
        ]
        for source in bad {
            #expect(throws: TLAError.self, "\(source)") {
                try check(source: source, moduleName: "Bad")
            }
        }
    }
}
