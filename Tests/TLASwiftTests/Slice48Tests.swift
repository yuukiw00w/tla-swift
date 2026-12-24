import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Forty-eighth slice: user-supplied intermediate predicates
// for leads-to proof chains. The automatic candidates are
// Bool operators and variable/literal comparisons; a
// staging predicate over a dictionary subscript (Alice's
// balance reaching zero before Bob's drains) is neither,
// so no automatic chain spans the property and only finite
// exhaustion proves it. Naming the intermediate (`@via`
// tag, API `via:`, DSL `via:` terms, `@Via` macro) puts it
// in the chain ahead of the automatic candidates. A wrong
// intermediate proves nothing: the property stays unproven
// (or exhaustion-labelled), never proved by the naming.

private let sequentialBank = """
    enum Account { case alice, bob }
    var balances: [Account: Int] = [.alice: 2, .bob: 1]
    var aliceBalance: Int { balances[.alice] }
    var bobBalance: Int { balances[.bob] }
    /// @fair
    func settle() {
        if balances[.alice] > 0 {
            balances[.alice] -= 1
            balances[.bob] += 1
        } else if balances[.bob] > 0 {
            balances[.bob] -= 1
        }
    }
    func nonNegative() -> Bool {
        balances[.alice] >= 0 && balances[.bob] >= 0
    }
    /// @eventually
    func drained() -> Bool {
        balances[.alice] == 0 && balances[.bob] == 0
    }
    """

@Test func userViaTagProvesWhatCandidatesCannot() throws {
    let tagged = sequentialBank.replacingOccurrences(
        of: "/// @eventually",
        with: "/// @eventually\n/// @via aliceBalance == 0")
    let results = try proveTemporal(
        source: tagged, moduleName: "SequentialBank")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected via proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user intermediate"))
    #expect(method.contains("aliceBalance == 0"))
    #expect(!method.contains("exhaustive"))
}

@Test func withoutUserViaOnlyExhaustionProves() throws {
    let results = try proveTemporal(
        source: sequentialBank, moduleName: "SequentialBank")
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected exhaustion proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("exhaustive finite graph"))
}

@Test func wrongUserViaDoesNotProve() throws {
    // Bob's balance reaching zero first is not a staging
    // predicate: transfers refill it while Alice still
    // holds funds. With a constraint cutting the search
    // the exhaustion fallback is off, so the property must
    // stay unproven rather than borrow the naming.
    let constrained = sequentialBank.replacingOccurrences(
        of: "/// @eventually",
        with: """
            /// @constraint
            func bounded() -> Bool { balances[.alice] <= 2 }
            /// @eventually
            /// @via bobBalance == 0
            """)
    let results = try proveTemporal(
        source: constrained, moduleName: "SequentialBank")
    #expect(results.count == 1)
    #expect(results.first?.isProved == false)
    if case .unproven = results.first?.status {} else {
        Issue.record(
            "expected unproven, got \(String(describing: results.first?.status))")
    }
}

@Test func apiViaOverridesCandidates() throws {
    let results = try proveTemporal(
        source: sequentialBank, moduleName: "SequentialBank",
        via: ["aliceBalance == 0"])
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected via proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user intermediate"))
}

@Test func apiViaRejectsNonBooleanAndUnknownNames() throws {
    #expect(throws: TLAError.self) {
        try proveTemporal(
            source: sequentialBank, moduleName: "SequentialBank",
            via: ["aliceBalance"])
    }
    #expect(throws: TLAError.self) {
        try proveTemporal(
            source: sequentialBank, moduleName: "SequentialBank",
            via: ["missing == 0"])
    }
}

@Test func viaTagWithoutTemporalTagIsAnError() throws {
    let source = """
        var count = 1
        /// @via count == 0
        func small() -> Bool { count < 3 }
        """
    #expect(throws: TLAError.self) {
        try proveTemporal(source: source, moduleName: "Bad")
    }
    #expect(throws: TLAError.self) {
        try compile(source: source, moduleName: "Bad")
    }
}

@Test func orderedViaChainIsTriedInOrder() throws {
    // Two named intermediates: the chain visits them in
    // the order given, ahead of any automatic candidate.
    // A leads-to from a broad source predicate, so each
    // named leg discharges directly in order.
    let tagged = sequentialBank.replacingOccurrences(
        of: "/// @eventually",
        with: """
            /// @leadsTo drained
            /// @via aliceBalance <= 1
            /// @via aliceBalance == 0
            func solvent() -> Bool {
                balances[.alice] >= 0 && balances[.bob] >= 0
            }
            /// @eventually
            """)
    let results = try proveTemporal(
        source: tagged, moduleName: "SequentialBank",
        properties: ["solvent"])
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected via chain proof, got \(String(describing: results.first?.status))")
        return
    }
    let first = method.range(of: "aliceBalance <= 1")
    let second = method.range(of: "aliceBalance == 0")
    #expect(first != nil && second != nil)
    if let first, let second {
        #expect(first.lowerBound < second.lowerBound)
    }
}

private enum DSLAccount: ModelEnum { case alice, bob }

@Test func dslViaAndTemporalProofEntry() throws {
    let model = TLAModel {
        let balances = Var(
            "balances", initial: [DSLAccount.alice: 2, .bob: 1])
        Computed("aliceBalance", balances[.alice])
        Computed("bobBalance", balances[.bob])
        Action("settle", fairness: .weak) {
            If(balances[.alice] > 0) {
                Assign(balances, Term(DSLAccount.alice), balances[.alice] - 1)
                Assign(balances, Term(DSLAccount.bob), balances[.bob] + 1)
            } else: {
                If(balances[.bob] > 0) {
                    Assign(balances, Term(DSLAccount.bob), balances[.bob] - 1)
                }
            }
        }
        Invariant(
            "nonNegative",
            balances[.alice] >= 0 && balances[.bob] >= 0)
        Eventually(
            "drained",
            balances[.alice] == 0 && balances[.bob] == 0,
            via: [balances[.alice] == 0])
    }
    let results = try proveTemporal(
        model, moduleName: "SequentialBank")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected via proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user intermediate"))
    #expect(!method.contains("exhaustive"))
}

@ModelEnum
private enum MacroAccount { case alice, bob }

@Model
private struct MacroSequentialBank {
    var balances: [MacroAccount: Int] = [.alice: 2, .bob: 1]
    var aliceBalance: Int { balances[.alice, default: 0] }
    var bobBalance: Int { balances[.bob, default: 0] }

    @Fair
    mutating func settle() {
        if balances[.alice, default: 0] > 0 {
            balances[.alice, default: 0] -= 1
            balances[.bob, default: 0] += 1
        } else if balances[.bob, default: 0] > 0 {
            balances[.bob, default: 0] -= 1
        }
    }

    func nonNegative() -> Bool {
        balances[.alice, default: 0] >= 0
            && balances[.bob, default: 0] >= 0
    }

    @Eventually
    @Via("aliceBalance == 0")
    func drained() -> Bool {
        balances[.alice, default: 0] == 0
            && balances[.bob, default: 0] == 0
    }
}

@Test func macroViaAndTemporalProofEntry() throws {
    let results = try proveTemporal(
        MacroSequentialBank.tlaModel,
        moduleName: "SequentialBank")
    #expect(results.count == 1)
    guard case .proved(let method) = results.first?.status else {
        Issue.record(
            "expected via proof, got \(String(describing: results.first?.status))")
        return
    }
    #expect(method.contains("user intermediate"))
    #expect(!method.contains("exhaustive"))
}
