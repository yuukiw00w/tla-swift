import Testing
@testable import TLASwift

/// Twenty-seventh slice: generated TLA+ verified against the real
/// SANY parser and TLC checker (Conformance/verify_with_tlc.py).
/// TLC rejected the @symmetric emission: a SYMMETRY set must permute
/// model values, not strings ("Symmetry function must have model
/// values as domain and range"). Symmetric enum cases therefore
/// print as model-value constants; other enums keep printing as
/// strings, as tla-ts prints a literal union.
struct Slice27Tests {
    private let symmetricUsers = """
        /// @symmetric
        enum User { case u1, u2, u3 }
        var active: Set<User> = []
        func activate(user: User) {
            guard active.count < 3 else { return }
            active.insert(user)
        }
        func maxThree() -> Bool { active.count <= 3 }
        """

    @Test func symmetricCasesPrintAsModelValues() throws {
        let tla = try compile(
            source: symmetricUsers, moduleName: "SymmetricUsers")
        #expect(tla.contains("CONSTANTS u1, u2, u3"))
        #expect(tla.contains("\\E user \\in {u1, u2, u3} : activate(user)"))
        #expect(tla.contains("UserSymmetry == Permutations({u1, u2, u3})"))
        #expect(!tla.contains("\"u1\""))
    }

    @Test func symmetricModuleRoundTrips() throws {
        // The generated module, read back by the TLA+ frontend with
        // no .cfg, still collapses the 8 subsets to 4 orbits: the
        // model-value constants are assigned from the SYMMETRY hint.
        let tla = try compile(
            source: symmetricUsers, moduleName: "SymmetricUsers")
        let result = try checkTLA(source: tla, config: nil, maxStates: 100)
        guard case .noViolationExhausted(let states) = result else {
            Issue.record("expected exhausted, got \(result)")
            return
        }
        #expect(states == 4)
    }

    @Test func symmetricDictionaryKeysUseFunctionForm() throws {
        // A record [u1 |-> 0] has the string "u1" as its field, so a
        // dictionary over a symmetric enum cannot print as a record;
        // it prints as a CASE function over the model values.
        let source = """
            /// @symmetric
            enum User { case u1, u2 }
            var scores: [User: Int] = [.u1: 0, .u2: 0]
            func bump(user: User) {
                guard scores[user] < 1 else { return }
                scores[user] += 1
            }
            func bounded() -> Bool { scores[.u1] <= 1 && scores[.u2] <= 1 }
            """
        let tla = try compile(source: source, moduleName: "Scores")
        #expect(tla.contains("CONSTANTS u1, u2"))
        #expect(!tla.contains("[u1 |->"))
        #expect(tla.contains("key \\in {u1, u2}"))
        let direct = try check(
            source: source, moduleName: "Scores", maxStates: 100)
        let roundTrip = try checkTLA(source: tla, config: nil, maxStates: 100)
        #expect(direct == roundTrip)
    }

    @Test func symmetricCaseNameCollisionIsSemanticError() throws {
        // A case prints as a TLA+ constant, so it cannot share a name
        // with a declaration.
        let source = """
            /// @symmetric
            enum User { case count, other }
            var count = 0
            func inc() { count += 1 }
            func small() -> Bool { count < 3 }
            """
        #expect(throws: TLAError.self) {
            try compile(source: source, moduleName: "Collision")
        }
    }

    @Test func plainEnumCasesStayStrings() throws {
        let source = """
            enum Account { case alice, bob }
            var owner: Account = .alice
            func flip() { owner = .bob }
            func ok() -> Bool { owner == .alice || owner == .bob }
            """
        let tla = try compile(source: source, moduleName: "Owner")
        #expect(tla.contains("owner = \"alice\""))
        #expect(!tla.contains("CONSTANTS"))
    }
}
