import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// The tla-ts @refines examples in Swift spelling: the tagged
// function returns a dictionary literal, the refinement mapping from
// concrete state to the abstract module's variables. Concrete
// steps that leave the mapped state unchanged are stuttering.

private let abstractBankTLA = """
---- MODULE AbstractBank ----
EXTENDS Integers
VARIABLES balances
vars == <<balances>>
Init == balances = [a |-> 2, b |-> 2]
Transfer(from, to, amt) ==
  /\\ from # to
  /\\ balances[from] >= amt
  /\\ balances' = [balances EXCEPT ![from] = @ - amt, ![to] = @ + amt]
Next == \\E f \\in {"a", "b"}, t \\in {"a", "b"}, amt \\in 1..2 : Transfer(f, t, amt)
Spec == Init /\\ [][Next]_vars
====
"""

private let twoPhaseBank = """
enum Account { case a, b }
var balances: [Account: Int] = [.a: 2, .b: 2]
var pendingFrom: Account? = nil
var pendingTo: Account? = nil
var pendingAmount: Int = 0
func begin(from: Account, to: Account, amount: Int) {
    guard pendingFrom == nil else { return }
    guard from != to else { return }
    guard amount >= 1 && amount <= 2 else { return }
    guard balances[from] >= amount else { return }
    pendingFrom = from
    pendingTo = to
    pendingAmount = amount
}
func commit() {
    guard let from = pendingFrom else { return }
    guard let to = pendingTo else { return }
    balances[from] -= pendingAmount
    balances[to] += pendingAmount
    pendingFrom = nil
    pendingTo = nil
    pendingAmount = 0
}
func rollback() {
    guard pendingFrom != nil else { return }
    pendingFrom = nil
    pendingTo = nil
    pendingAmount = 0
}
/// @refines ./AbstractBank.tla
func refinesBank() -> [String: Any] {
    ["balances": balances]
}
"""

@Test func twoPhaseBankRefinesAbstractBank() throws {
    let result = try check(
        source: twoPhaseBank, moduleName: "BankImpl", maxStates: 10_000,
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    guard case .noViolationExhausted = result else {
        Issue.record("expected refinement to hold, got \(result)")
        return
    }
}

@Test func buggyCommitBreaksRefinement() throws {
    // Mints money: credits `to` without debiting `from`, a step
    // the abstract Transfer cannot take.
    let buggy = twoPhaseBank.replacingOccurrences(
        of: "balances[from] -= pendingAmount\n    balances[to] += pendingAmount",
        with: "balances[to] += pendingAmount"
    )
    let result = try check(
        source: buggy, moduleName: "BankImpl", maxStates: 10_000,
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected refinement violation, got \(result)")
        return
    }
    #expect(violation.property == "refinesBank")
    #expect(violation.kind == .refines)
    #expect(violation.actions.contains { $0.hasPrefix("begin") })
    #expect(violation.actions.contains("commit"))
    // The concrete trace ends in the state money was minted in:
    // balances sum to more than the abstract 4.
    let lastBalances = violation.trace.last?.state
        .first { $0.name == "balances" }?.value
    #expect(lastBalances != nil)
}

@Test func wrongInitialStateBreaksRefinement() throws {
    let source = """
    var a: Int = 99
    var b: Int = 2
    func noop() {
        guard a < 0 else { return }
        a = 0
    }
    /// @refines ./AbstractBank.tla
    func refinesBank() -> [String: Any] {
        ["balances": ["a": a, "b": b]]
    }
    """
    let result = try check(
        source: source, moduleName: "WrongInit", maxStates: 100,
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    guard case .temporalViolated(let violation) = result else {
        Issue.record("expected refinement violation, got \(result)")
        return
    }
    #expect(violation.property == "refinesBank")
    #expect(violation.trace.count >= 1)
}

@Test func refinesAbstractSwiftModel() throws {
    let abstract = """
    var count: Int = 0
    /// @fair
    func inc() {
        guard count < 3 else { return }
        count += 1
    }
    /// @eventually
    func done() -> Bool { count == 3 }
    func bounded() -> Bool { count <= 3 }
    """
    let concrete = """
    var count: Int = 0
    var pending: Bool = false
    func prepare() {
        guard !pending && count < 3 else { return }
        pending = true
    }
    func commit() {
        guard pending else { return }
        count += 1
        pending = false
    }
    /// @refines ./abstract-counter.swift
    func refinesCounter() -> [String: Any] {
        ["count": count]
    }
    """
    let result = try check(
        source: concrete, moduleName: "ConcreteCounter",
        maxStates: 1_000,
        files: ["abstract-counter.swift": abstract]
    )
    guard case .noViolationExhausted = result else {
        Issue.record("expected refinement to hold, got \(result)")
        return
    }
}

@Test func refinesEmitsInstanceAndRoundTrips() throws {
    let tla = try compile(
        source: twoPhaseBank, moduleName: "BankImpl",
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    #expect(tla.contains("INSTANCE AbstractBank WITH balances <- refinesBank.balances"))
    #expect(tla.contains("refinesBankProperty =="))
    // The generated module, checked as TLA+ with the abstract
    // module beside it, reaches the same verdict.
    let result = try checkTLA(
        source: tla, maxStates: 10_000,
        modules: ["AbstractBank": abstractBankTLA]
    )
    guard case .noViolationExhausted = result else {
        Issue.record("expected round-trip to hold, got \(result)")
        return
    }
}

@Test func refinesErrorsAreSemantic() throws {
    // No target named.
    #expect(throws: TLAError.self) {
        try check(
            source: """
            var count: Int = 0
            func inc() { count += 1 }
            /// @refines
            func mapping() -> [String: Any] { ["count": count] }
            """,
            moduleName: "M", maxStates: 10
        )
    }
    // Target file not supplied.
    #expect(throws: TLAError.self) {
        try check(
            source: twoPhaseBank, moduleName: "BankImpl",
            maxStates: 10
        )
    }
    // Mapping misses an abstract variable.
    #expect(throws: TLAError.self) {
        try check(
            source: """
            var count: Int = 0
            func inc() { count += 1 }
            /// @refines ./AbstractBank.tla
            func mapping() -> [String: Any] { ["count": count] }
            """,
            moduleName: "M", maxStates: 10,
            files: ["AbstractBank.tla": abstractBankTLA]
        )
    }
}

@Test func dslRefinesMatchesSource() throws {
    enum Account: ModelEnum { case a, b }
    let balances = Var<[Account: Int]>(
        "balances", initial: [.a: 2, .b: 2])
    let model = TLAModel {
        Action(
            "transfer", Param<Account>("from"), Param<Account>("to"),
            Param<Int>("amount")
        ) { from, to, amount in
            Guard(amount >= 1 && amount <= 2)
            Guard(from != to)
            Guard(balances[from] >= amount)
            Assign(balances, from, balances[from] - amount)
            Assign(balances, to, balances[to] + amount)
        }
        Refines(
            "refinesBank", "./AbstractBank.tla",
            fields: [MappingField("balances", balances)]
        )
    }
    let result = try check(
        model, moduleName: "Bank", maxStates: 10_000,
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    guard case .noViolationExhausted = result else {
        Issue.record("expected DSL refinement to hold, got \(result)")
        return
    }
    let tla = try compile(
        model, moduleName: "Bank",
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    #expect(tla.contains("INSTANCE AbstractBank WITH balances <- refinesBank.balances"))
}

@ModelEnum
private enum MacroAccount { case a, b }

@Model
private struct MacroBank {
    var balances: [MacroAccount: Int] = [.a: 2, .b: 2]

    mutating func transfer(from: MacroAccount, to: MacroAccount, amount: Int) {
        guard amount >= 1 && amount <= 2 else { return }
        guard from != to else { return }
        guard balances[from, default: 0] >= amount else { return }
        balances[from, default: 0] -= amount
        balances[to, default: 0] += amount
    }

    @Refines("./AbstractBank.tla")
    func refinesBank() -> [String: Any] {
        ["balances": balances]
    }
}

@Test func macroRefinesMatchesSource() throws {
    let result = try check(
        MacroBank.tlaModel, moduleName: "Bank", maxStates: 10_000,
        files: ["AbstractBank.tla": abstractBankTLA]
    )
    guard case .noViolationExhausted = result else {
        Issue.record("expected macro refinement to hold, got \(result)")
        return
    }
}

@Test func refinesLoadsSiblingCfgConstantsAndSpecName() throws {
    let abstract = """
    ---- MODULE AbstractBounded ----
    EXTENDS Integers
    CONSTANT MaxVal
    VARIABLE x
    vars == <<x>>
    Init == x = 0
    Next == x < MaxVal /\\ x' = x + 1
    Spec == Init /\\ [][Next]_vars
    ====
    """
    let concrete = """
    var x: Int = 0
    var retries: Int = 0
    func retry() {
        guard retries < 2 else { return }
        retries += 1
    }
    func advance() {
        guard x < 3 else { return }
        x += 1
        retries = 0
    }
    /// @view
    func view() -> Int { x }
    /// @refines ./AbstractBounded.tla Spec
    func refinesBounded() -> [String: Any] {
        ["x": x]
    }
    """
    let files = [
        "AbstractBounded.tla": abstract,
        "AbstractBounded.cfg": "CONSTANT MaxVal = 3\n",
    ]
    let result = try check(
        source: concrete, moduleName: "BoundedImpl",
        maxStates: 1_000, files: files)
    #expect(result == .noViolationExhausted(exploredStates: 4))
    let tla = try compile(
        source: concrete, moduleName: "BoundedImpl", files: files)
    #expect(tla.contains("MaxVal <- 3"))
    #expect(tla.contains("RefinementInstance1!Spec"))
}

@Test func refinesAbstractSwiftView() throws {
    let abstract = """
    var count: Int = 0
    var internalSeq: Int = 0
    func inc() {
        guard count < 3 else { return }
        count += 1
        internalSeq += 1
    }
    /// @view
    func view() -> [String: Any] {
        ["count": count]
    }
    func bounded() -> Bool { count <= 3 }
    """
    // A view returning a dictionary literal is the observable
    // state; the concrete model maps to its fields.
    let concrete = """
    var count: Int = 0
    var pending: Bool = false
    func prepare() {
        guard !pending && count < 3 else { return }
        pending = true
    }
    func commit() {
        guard pending else { return }
        count += 1
        pending = false
    }
    /// @refines ./abstract-counter.swift Spec
    func refinesCounter() -> [String: Any] {
        ["count": count]
    }
    """
    let result = try check(
        source: concrete, moduleName: "ConcreteCounter",
        maxStates: 1_000,
        files: ["abstract-counter.swift": abstract])
    guard case .noViolationExhausted = result else {
        Issue.record("expected view refinement to hold, got \(result)")
        return
    }
}

@Test func refinesSpecFairnessAndTemporalTransfer() throws {
    // The abstract Spec is fair and eventually done. Weak
    // fairness is an assumption on the behavior: a concrete
    // model that merely can stall still refines, because the
    // stalling execution does not satisfy WF(Inc). A concrete
    // model that cycles 0 -> 1 -> 0 forever takes Inc infinitely
    // often (fair) yet never reaches 2, violating the
    // transferred liveness.
    let abstract = """
    ---- MODULE AbstractJob ----
    EXTENDS Integers
    VARIABLE count
    vars == <<count>>
    Init == count = 0
    Inc == count < 2 /\\ count' = count + 1
    Reset == count = 1 /\\ count' = 0
    Next == Inc \\/ Reset
    Spec == Init /\\ [][Next]_vars /\\ WF_vars(Inc) /\\ <>(count = 2)
    ====
    """
    let files = ["AbstractJob.tla": abstract]
    let plain = """
    var count: Int = 0
    func inc() {
        guard count < 2 else { return }
        count += 1
    }
    /// @refines ./AbstractJob.tla Spec
    func refinesJob() -> [String: Any] {
        ["count": count]
    }
    """
    let held = try check(
        source: plain, moduleName: "Job", maxStates: 100, files: files)
    guard case .noViolationExhausted = held else {
        Issue.record("expected fair refinement to hold, got \(held)")
        return
    }
    let cycling = plain.replacingOccurrences(
        of: "/// @refines",
        with: """
        func reset() {
            guard count == 1 else { return }
            count = 0
        }
        /// @refines
        """)
    let violated = try check(
        source: cycling, moduleName: "Job", maxStates: 100,
        files: files)
    guard case .temporalViolated(let violation) = violated else {
        Issue.record("expected liveness violation, got \(violated)")
        return
    }
    #expect(violation.property == "refinesJob")
}
