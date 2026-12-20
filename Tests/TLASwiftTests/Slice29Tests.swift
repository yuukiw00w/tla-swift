import Testing
@testable import TLASwift

/// Twenty-ninth slice: `tla lint`, a conservative static check of
/// the analysed model. The tla-ts lint-plugin is a code-style
/// plugin for that repository's own TypeScript; the Swift analogue
/// for a model file is a small set of model smells that are
/// decidable without exploring the state space and, by design,
/// have no false positives on a model that means what it says.
struct Slice29Tests {
    private func rules(_ source: String) throws -> [String] {
        try lint(source: source, moduleName: "Lint").map(\.rule)
    }

    @Test func cleanModelHasNoDiagnostics() throws {
        let source = """
        var count = 0
        func increment() { if count < 3 { count += 1 } }
        func bounded() -> Bool { count >= 0 && count <= 3 }
        """
        #expect(try rules(source).isEmpty)
    }

    @Test func noInvariantWarnsNothingIsChecked() throws {
        let source = """
        var count = 0
        func increment() { count += 1 }
        """
        #expect(try rules(source) == ["no-invariant"])
    }

    @Test func temporalPropertyCountsAsChecked() throws {
        // A liveness property with fairness is a check, even with
        // no invariant, and must not trip no-invariant or
        // liveness-without-fairness.
        let source = """
        var done = false
        /// @fair
        func finish() { done = true }
        /// @eventually
        func finishes() -> Bool { done }
        """
        #expect(try rules(source).isEmpty)
    }

    @Test func livenessWithoutFairnessWarns() throws {
        let source = """
        var done = false
        func finish() { done = true }
        /// @eventually
        func finishes() -> Bool { done }
        """
        #expect(try rules(source) == ["liveness-without-fairness"])
    }

    @Test func unusedVariableAndConstantWarn() throws {
        let source = """
        let limit = 3
        var count = 0
        var spare = 0
        func increment() { count += 1 }
        func bounded() -> Bool { count <= 3 }
        """
        let found = try lint(source: source, moduleName: "Lint")
        #expect(found.map(\.rule) == ["unused-constant", "unused-variable"])
        #expect(found[0].message.contains("limit"))
        #expect(found[1].message.contains("spare"))
        #expect(found[1].line == 3)
    }

    @Test func variableReadOnlyByInvariantIsUsed() throws {
        // Never assigned is its own warning; being read by the
        // invariant means it is not unused.
        let source = """
        var count = 0
        func bounded() -> Bool { count <= 3 }
        """
        #expect(try rules(source) == ["no-actions", "never-assigned-variable"])
    }

    @Test func assignedButNeverReadVariableWarnsUnused() throws {
        let source = """
        var count = 0
        var shadow = 0
        func increment() { count += 1; shadow = count }
        func bounded() -> Bool { count <= 3 }
        """
        #expect(try rules(source) == ["unused-variable"])
    }

    @Test func unusedHelperWarnsButUsedHelperDoesNot() throws {
        let source = """
        var count = 0
        func fee(_ amount: Int) -> Int { amount + 1 }
        func tax(_ amount: Int) -> Int { amount + 2 }
        func increment() { count += fee(1) }
        func bounded() -> Bool { count <= 3 }
        """
        let found = try lint(source: source, moduleName: "Lint")
        #expect(found.map(\.rule) == ["unused-helper"])
        #expect(found[0].message.contains("tax"))
    }

    @Test func stutteringActionWarns() throws {
        let source = """
        var count = 0
        func increment() { count += 1 }
        func observe() { if count > 0 { return } }
        func bounded() -> Bool { count <= 3 }
        """
        let found = try lint(source: source, moduleName: "Lint")
        #expect(found.map(\.rule) == ["stuttering-action"])
        #expect(found[0].message.contains("observe"))
    }

    @Test func literallyFalseGuardWarnsNeverEnabled() throws {
        let source = """
        var count = 0
        func increment() { count += 1 }
        func reset() { guard false else { return }; count = 0 }
        func bounded() -> Bool { count <= 3 }
        """
        let found = try lint(source: source, moduleName: "Lint")
        #expect(found.map(\.rule) == ["never-enabled-action"])
        #expect(found[0].message.contains("reset"))
    }

    @Test func unusedParameterWarns() throws {
        let source = """
        var count = 0
        func deposit(amount: Int, note: Int) { count += amount }
        func bounded() -> Bool { count <= 3 }
        """
        let found = try lint(source: source, moduleName: "Lint")
        #expect(found.map(\.rule) == ["unused-parameter"])
        #expect(found[0].message.contains("note"))
    }

    @Test func wideParameterBoundsWarn() throws {
        // Two [Int] parameters enumerate 400 x 400 combinations
        // per step.
        let source = """
        var count = 0
        func load(first: [Int], second: [Int]) {
            count += first.count + second.count
        }
        func bounded() -> Bool { count <= 3 }
        """
        #expect(try rules(source) == ["wide-parameter-bounds"])
    }

    @Test func duplicateActionPathWarns() throws {
        let source = """
        var count = 0
        func step() {
            if count < 3 { count += 1 } else { count += 1 }
        }
        func bounded() -> Bool { count <= 3 }
        """
        #expect(try rules(source) == ["duplicate-action-path"])
    }

    @Test func literalTrueInvariantWarns() throws {
        let source = """
        var count = 0
        func increment() { count += 1 }
        func always() -> Bool { true }
        """
        #expect(try rules(source) == ["trivial-invariant"])
    }

    @Test func lintTLAFindsUnusedVariable() throws {
        let source = """
        ---- MODULE Lint ----
        VARIABLES count, spare
        Init == count = 0 /\\ spare = 0
        Next == count' = count + 1 /\\ UNCHANGED spare
        Bounded == count <= 3
        Spec == Init /\\ [][Next]_<<count, spare>>
        ====
        """
        let config = """
        SPECIFICATION Spec
        INVARIANT Bounded
        """
        let found = try lintTLA(source: source, config: config)
        #expect(found.map(\.rule) == ["unused-variable"])
        #expect(found[0].message.contains("spare"))
    }

    @Test func lintErrorsAreSemanticErrors() {
        #expect(throws: TLAError.self) {
            try lint(source: "var count = ", moduleName: "Lint")
        }
    }
}
