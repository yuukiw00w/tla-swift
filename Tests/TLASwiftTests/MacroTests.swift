import Testing
@testable import TLASwift
import TLASwiftMacros

// The Swift Macros frontend generates DSL construction code from
// annotated real declarations, so it lowers to the same IR as the
// source and DSL frontends. The contract is the same equivalence:
// the same model written each way generates identical TLA+ and
// identical check results.

@Model
private struct MacroCounter {
    var count = 0

    mutating func increment() {
        count += 1
    }

    func small() -> Bool {
        count < 3
    }
}

@Test func macroCounterMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        func increment() { count += 1 }
        func small() -> Bool { count < 3 }
        """
    #expect(
        try compile(MacroCounter.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(MacroCounter.tlaModel, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Model
private struct MacroStructCounter {
    var count = 0
    var small: Bool { count < 3 }

    mutating func increment() {
        count += 1
    }

    func staysSmall() -> Bool {
        small
    }
}

@Test func macroComputedMatchesStructSourceFrontend() throws {
    // Examples/struct-counter.swift, verbatim in shape.
    let source = """
        struct Counter {
            var count = 0
            var small: Bool { count < 3 }
            mutating func increment() {
                count += 1
            }
            func staysSmall() -> Bool {
                small
            }
        }
        """
    #expect(
        try compile(MacroStructCounter.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(MacroStructCounter.tlaModel, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@ModelEnum
private enum MacroAccount { case alice, bob }

// Annotated code is real Swift, so a dictionary read carries the
// `default:` Swift requires; the model dictionary is total over
// its key domain, so the macro drops the default and the model
// matches the source spelling below.
@Model
private struct MacroBank {
    var balances: [MacroAccount: Int] = [.alice: 2, .bob: 2]

    mutating func transfer(from: MacroAccount, to: MacroAccount, amount: Int) {
        guard amount > 0 else { return }
        guard balances[from, default: 0] >= amount else { return }
        balances[from, default: 0] -= amount
        balances[to, default: 0] += amount
    }

    func noOverdraft() -> Bool {
        balances[.alice, default: 0] >= 0 && balances[.bob, default: 0] >= 0
    }
}

@Test func macroBankTransferMatchesSourceFrontend() throws {
    let source = """
        enum MacroAccount { case alice, bob }
        var balances: [MacroAccount: Int] = [.alice: 2, .bob: 2]
        func transfer(from: MacroAccount, to: MacroAccount, amount: Int) {
            guard amount > 0 else { return }
            guard balances[from] >= amount else { return }
            balances[from] -= amount
            balances[to] += amount
        }
        func noOverdraft() -> Bool {
            balances[.alice] >= 0 && balances[.bob] >= 0
        }
        """
    #expect(
        try compile(MacroBank.tlaModel, moduleName: "Bank")
            == compile(source: source, moduleName: "Bank")
    )
    let result = try check(MacroBank.tlaModel, moduleName: "Bank", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 5))
    #expect(result == (try check(source: source, moduleName: "Bank", maxStates: 100)))
}

@ModelEnum
private enum MacroStatus { case queued, running, done }

@Model
private struct MacroJob {
    var status: MacroStatus = .queued

    @Fair
    mutating func start() {
        guard status == .queued else { return }
        status = .running
    }

    @Fair
    mutating func finish() {
        guard status == .running else { return }
        status = .done
    }

    @Eventually
    func finishes() -> Bool { status == .done }

    @LeadsTo("finishes")
    func queuedLeadsToDone() -> Bool { status == .queued }
}

@Test func macroFairJobMatchesSourceFrontend() throws {
    let source = """
        enum MacroStatus { case queued, running, done }
        var status: MacroStatus = .queued
        /// @fair
        func start() {
            guard status == .queued else { return }
            status = .running
        }
        /// @fair
        func finish() {
            guard status == .running else { return }
            status = .done
        }
        /// @eventually
        func finishes() -> Bool { status == .done }
        /// @leadsTo finishes
        func queuedLeadsToDone() -> Bool { status == .queued }
        """
    #expect(
        try compile(MacroJob.tlaModel, moduleName: "Job")
            == compile(source: source, moduleName: "Job")
    )
    #expect(
        try check(MacroJob.tlaModel, moduleName: "Job", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )
}

@Model
private struct MacroViewNonce {
    var count = 0
    var nonce = false

    mutating func commit(flag: Bool) {
        guard count < 2 else { return }
        count += 1
        nonce = flag
    }

    @View
    var view: Int { count }

    func bounded() -> Bool {
        count <= 2
    }
}

@ModelEnum
private enum MacroUser { case u1, u2, u3 }

@Model(symmetric: MacroUser.self)
private struct MacroSymmetricUsers {
    var active: Set<MacroUser> = []

    mutating func activate(user: MacroUser) {
        guard active.count < 3 else { return }
        active.insert(user)
    }

    func maxThree() -> Bool {
        active.count <= 3
    }
}

@Test func macroViewAndSymmetricMatchSourceFrontend() throws {
    let viewSource = """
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
    #expect(
        try compile(MacroViewNonce.tlaModel, moduleName: "ViewNonce")
            == compile(source: viewSource, moduleName: "ViewNonce")
    )
    #expect(
        try check(MacroViewNonce.tlaModel, moduleName: "ViewNonce", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )

    let symmetricSource = """
        /// @symmetric
        enum MacroUser { case u1, u2, u3 }
        var active: Set<MacroUser> = []
        func activate(user: MacroUser) {
            guard active.count < 3 else { return }
            active.insert(user)
        }
        func maxThree() -> Bool {
            active.count <= 3
        }
        """
    #expect(
        try compile(MacroSymmetricUsers.tlaModel, moduleName: "Users")
            == compile(source: symmetricSource, moduleName: "Users")
    )
    #expect(
        try check(MacroSymmetricUsers.tlaModel, moduleName: "Users", maxStates: 100)
            == .noViolationExhausted(exploredStates: 4)
    )
}

@Model
private struct MacroBoundedDeposit {
    var balance = 0

    @Bounded("amount", 1...2)
    mutating func deposit(amount: Int) {
        balance += amount
    }

    func small() -> Bool {
        balance < 3
    }
}

@Test func macroBoundedNarrowsParameterDomain() throws {
    // The explicit bound (the source frontend's @bounded tag),
    // as a type-safe attribute instead of a comment tag: `Next`
    // quantifies over
    // {1, 2}, and the first violation is deposit(amount: 1) thrice
    // or 2 then 1 -- never a negative amount.
    let tla = try compile(MacroBoundedDeposit.tlaModel, moduleName: "Deposit")
    #expect(tla.contains("\\E amount \\in {1, 2} : deposit(amount)"))
    let result = try check(
        MacroBoundedDeposit.tlaModel, moduleName: "Deposit", maxStates: 100)
    guard case .violated(let violation) = result else {
        Issue.record("expected violation, got \(result)")
        return
    }
    #expect(violation.actions.allSatisfy { !$0.contains("-") })
}

@ModelEnum
private enum MacroItem { case a, b }

@Model
private struct MacroQueue {
    var queue: [MacroItem] = []
    var received: [MacroItem] = []

    mutating func produce(item: MacroItem) {
        let room = 2 - queue.count
        if room > 0 && queue.count + received.count < 3 {
            queue.append(item)
        } else {
            return
        }
    }

    mutating func consume() {
        guard let head = queue.first else { return }
        received.append(head)
        queue.removeFirst()
    }

    func receivedIsBounded() -> Bool {
        received.count <= 3 && queue.count <= 2
    }
}

@Test func macroLocalsAndBranchesMatchSourceFrontend() throws {
    let source = """
        enum MacroItem { case a, b }
        var queue: [MacroItem] = []
        var received: [MacroItem] = []
        func produce(item: MacroItem) {
            let room = 2 - queue.count
            if room > 0 && queue.count + received.count < 3 {
                queue.append(item)
            } else {
                return
            }
        }
        func consume() {
            guard let head = queue.first else { return }
            received.append(head)
            queue.removeFirst()
        }
        func receivedIsBounded() -> Bool {
            received.count <= 3 && queue.count <= 2
        }
        """
    #expect(
        try compile(MacroQueue.tlaModel, moduleName: "Queue")
            == compile(source: source, moduleName: "Queue")
    )
    #expect(
        try check(MacroQueue.tlaModel, moduleName: "Queue", maxStates: 1_000)
            == check(source: source, moduleName: "Queue", maxStates: 1_000)
    )
}

// MARK: - Expansion and diagnostics

import SwiftSyntaxMacros
import SwiftSyntaxMacrosTestSupport
@testable import TLASwiftMacrosPlugin

private let macroImplementations: [String: Macro.Type] = [
    "Model": ModelMacro.self,
    "ModelEnum": ModelEnumMacro.self,
    "Fair": TagMacro.self,
    "Bounded": TagMacro.self,
]

@Test func macroExpansionGeneratesDSLConstruction() {
    assertMacroExpansion(
        """
        @Model
        struct Counter {
            var count = 0
            mutating func increment() {
                count += 1
            }
            func small() -> Bool {
                count < 3
            }
        }
        """,
        expandedSource: """
        struct Counter {
            var count = 0
            mutating func increment() {
                count += 1
            }
            func small() -> Bool {
                count < 3
            }

            static var tlaModel: TLASwift.TLAModel {
                TLASwift.TLAModel {
                    let count = TLASwift.Var("count", initial: 0, line: 1)
                    TLASwift.Declare(count)
                    TLASwift.Action("increment", line: 2) {
                        TLASwift.Assign(count, (count.term + TLASwift.Term(1)))
                    }
                    TLASwift.Invariant("small", (count.term < TLASwift.Term(3)), line: 3)
                }
            }
        }
        """,
        macros: macroImplementations
    )
}

@Test func macroEnumExpansionGeneratesConformance() {
    assertMacroExpansion(
        """
        @ModelEnum
        enum Account {
            case alice, bob
        }
        """,
        expandedSource: """
        enum Account {
            case alice, bob
        }

        extension Account: TLASwift.ModelEnum {
        }
        """,
        macros: macroImplementations
    )
}

@Test func macroDiagnosesUnsupportedStatement() {
    assertMacroExpansion(
        """
        @Model
        struct Counter {
            var count = 0
            mutating func spin() {
                while count < 3 {
                    count += 1
                }
            }
        }
        """,
        expandedSource: """
        struct Counter {
            var count = 0
            mutating func spin() {
                while count < 3 {
                    count += 1
                }
            }
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "this statement is not supported in a @Model "
                    + "struct; the macros frontend covers the model "
                    + "subset (see docs/modeling.md), and the source "
                    + "frontend covers the rest",
                line: 5, column: 9
            )
        ],
        macros: macroImplementations
    )
}

// Helper methods landed in the thirty-fourth slice; what is
// still diagnosed is recursion, which the source frontend also
// rejects.
@Test func macroDiagnosesRecursiveHelper() {
    assertMacroExpansion(
        """
        @Model
        struct Counter {
            var count = 0
            func doubled(_ value: Int) -> Int {
                doubled(value)
            }
        }
        """,
        expandedSource: """
        struct Counter {
            var count = 0
            func doubled(_ value: Int) -> Int {
                doubled(value)
            }
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "recursion is not supported in helpers; "
                    + "'doubled' calls itself",
                line: 5, column: 9
            )
        ],
        macros: macroImplementations
    )
}
