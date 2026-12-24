import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eighty-first slice: an explicit parameter domain in the
// source frontend, closing the slice-78 parity table's last
// one-sided spelling. The DSL spells it `Param(..., in:)` and
// the macros `@Bounded("amount", 1...2)`; the source frontend
// now spells it as a doc-comment tag beside the action,
// `/// @bounded amount 1...2` or `/// @bounded amount [1, 3]`,
// repeatable once per parameter and combinable with fairness.
// The default bounds table is unchanged -- the tag is the
// explicit opt-in the other frontends already had, landing on
// the same `domainOverride` in the IR, so the same model
// written three ways generates byte-identical TLA+ and
// identical check results. A misplaced, duplicated, or
// ill-typed tag is a semantic error, never silently ignored.

private let boundedDepositSource = """
    var balance = 0
    /// @bounded amount 1...2
    func deposit(amount: Int) {
        balance += amount
    }
    func small() -> Bool { balance < 3 }
    """

@Model
private struct S81MacroBoundedDeposit {
    var balance = 0

    @Bounded("amount", 1...2)
    mutating func deposit(amount: Int) {
        balance += amount
    }

    func small() -> Bool { balance < 3 }
}

@Test func sourceBoundedRangeMatchesDSLAndMacros() throws {
    let model = TLAModel {
        let balance = Var("balance", initial: 0)
        Action("deposit", Param<Int>("amount", in: 1...2)) { amount in
            Assign(balance, balance + amount)
        }
        Invariant("small", balance < 3)
    }
    let tla = try compile(source: boundedDepositSource, moduleName: "Deposit")
    #expect(tla.contains("Next == \\E amount \\in {1, 2} : deposit(amount)"))
    #expect(try tla == compile(model, moduleName: "Deposit"))
    #expect(
        try tla == compile(S81MacroBoundedDeposit.tlaModel, moduleName: "Deposit"))
    #expect(
        try check(source: boundedDepositSource, moduleName: "Deposit", maxStates: 100)
            == check(model, moduleName: "Deposit", maxStates: 100))
    #expect(
        try check(source: boundedDepositSource, moduleName: "Deposit", maxStates: 100)
            == check(
                S81MacroBoundedDeposit.tlaModel,
                moduleName: "Deposit", maxStates: 100))
}

@Test func sourceBoundedListReachesOutsideTheDefaultBounds() throws {
    // The tla-ts literal-union reach (`amount: 0 | 5 | 100`):
    // values the Int bounds table never tries.
    let source = """
        var balance = 0
        /// @bounded amount [0, 5, 100]
        func deposit(amount: Int) {
            balance += amount
        }
        func small() -> Bool { balance < 50 }
        """
    let model = TLAModel {
        let balance = Var("balance", initial: 0)
        Action("deposit", Param<Int>("amount", in: [0, 5, 100])) { amount in
            Assign(balance, balance + amount)
        }
        Invariant("small", balance < 50)
    }
    let tla = try compile(source: source, moduleName: "Deposit")
    #expect(tla.contains("\\E amount \\in {0, 5, 100} : deposit(amount)"))
    #expect(try tla == compile(model, moduleName: "Deposit"))
    let result = try check(source: source, moduleName: "Deposit", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions == ["deposit(amount: 100)"])
}

@Test func sourceBoundedCombinesWithFairnessPerParameter() throws {
    // One tag per parameter, beside @fair: fairness instances
    // quantify over the narrowed domains, as in the DSL.
    let source = """
        var done = false
        var total = 0
        /// @fair
        /// @bounded step 1...2
        /// @bounded finish [true]
        func advance(step: Int, finish: Bool) {
            if finish {
                done = true
            } else {
                total += step
            }
        }
        func small() -> Bool { total <= 4 }
        /// @eventually
        func finishes() -> Bool { done }
        """
    let model = TLAModel {
        let done = Var("done", initial: false)
        let total = Var("total", initial: 0)
        Action(
            "advance",
            Param<Int>("step", in: 1...2),
            Param<Bool>("finish", in: [true]),
            fairness: .weak
        ) { step, finish in
            If(finish) {
                Assign(done, Term(true))
            } else: {
                Assign(total, total + step)
            }
        }
        Invariant("small", total <= 4)
        Eventually("finishes", done.term)
    }
    #expect(
        try compile(source: source, moduleName: "Advance")
            == compile(model, moduleName: "Advance"))
    #expect(
        try check(source: source, moduleName: "Advance", maxStates: 100)
            == check(model, moduleName: "Advance", maxStates: 100))
}

@Test func sourceBoundedEnumAndStringDomains() throws {
    let source = """
        enum Account { case alice, bob, carol }
        var owner: Account = .alice
        var label = ""
        /// @bounded next [.bob, .carol]
        /// @bounded name ["x", "y"]
        func handOver(next: Account, name: String) {
            owner = next
            label = name
        }
        func known() -> Bool { owner != .alice || label == "" }
        """
    let tla = try compile(source: source, moduleName: "HandOver")
    #expect(tla.contains(
        "\\E next \\in {\"bob\", \"carol\"}, name \\in {\"x\", \"y\"} "
            + ": handOver(next, name)"))
    #expect(
        try check(source: source, moduleName: "HandOver", maxStates: 100)
            == .noViolationExhausted(exploredStates: 5))
}

@Test func sourceBoundedDomainMayReadConstants() throws {
    // The domain is a constant expression: model constants and
    // arithmetic over them, as a macro domain is evaluated by
    // the Swift compiler. State is not readable there.
    let source = """
        let limit = 2
        var balance = 0
        /// @bounded amount 1...limit + 1
        func deposit(amount: Int) {
            balance += amount
        }
        func small() -> Bool { balance < 4 }
        """
    let tla = try compile(source: source, moduleName: "Deposit")
    #expect(tla.contains("\\E amount \\in {1, 2, 3} : deposit(amount)"))
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 1...balance
            func deposit(amount: Int) {
                balance += amount
            }
            """, moduleName: "Deposit")
    }
}

@Test func sourceBoundedNarrowsWideSetParameter() throws {
    // A Set<Int> parameter's subsets explode past the cap; an
    // explicit domain of a few subsets is the narrowing the
    // cap's error message asks for.
    let source = """
        var seen: Set<Int> = []
        /// @bounded picks [[1], [2, 3]]
        func choose(picks: Set<Int>) {
            seen = picks
        }
        func small() -> Bool { seen.count <= 2 }
        """
    let tla = try compile(source: source, moduleName: "Choose")
    #expect(tla.contains("\\E picks \\in {{1}, {2, 3}} : choose(picks)"))
    #expect(
        try check(source: source, moduleName: "Choose", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3))
}

@Test func sourceBoundedErrorsAreSemantic() {
    // Unknown parameter name.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amont 1...2
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // The same parameter bounded twice.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 1...2
            /// @bounded amount [1, 3]
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // A value of the wrong type in the list.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount [1, "two"]
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // A reversed range, which Swift's ClosedRange would trap on.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 2...1
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // A half-open range: the DSL and macro spellings take a
    // ClosedRange or a list, so the source spelling does too.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 1..<3
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // No domain at all.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount
            func deposit(amount: Int) { balance += amount }
            """, moduleName: "Deposit")
    }
    // On a predicate, a helper, and a state variable: the tag
    // only annotates an action.
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 1...2
            func small() -> Bool { balance < 3 }
            """, moduleName: "Deposit")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            var balance = 0
            /// @bounded amount 1...2
            func twice(amount: Int) -> Int { amount * 2 }
            func deposit() { balance = twice(amount: 1) }
            """, moduleName: "Deposit")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            /// @bounded amount 1...2
            var balance = 0
            """, moduleName: "Deposit")
    }
}

@Test func boundedDepositExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("bounded-deposit.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(source: source, moduleName: "BoundedDeposit", maxStates: 100)
            == .noViolationExhausted(exploredStates: 4))
}
