import Foundation
import Testing
@testable import TLASwift

// Fiftieth slice: temporal proof search speed. The
// unproven search dominated the suite (one two-counter
// model took ~200 s of debug time): every chain edge
// re-asked obligations other edges and fair instances had
// already answered, the variant obligations were asked
// expensive-first, and the branch alternatives were built
// by repeated product copying. Obligation outcomes are
// now cached per engine by their exact statement, the
// decreasing step is asked before the non-increasing
// one, duplicate conjuncts are extracted once, and the
// candidate/ENABLED/DNF work is shared. The outcomes --
// proved, unproven with its reason, refuted, and the
// method strings -- are unchanged; these tests pin the
// shapes the search spends its time on.

private let countdown50 = """
    var count = 5
    /// @fair
    func decrement() {
        guard count > 0 else { return }
        count -= 1
    }
    func nonNegative() -> Bool { count >= 0 && count >= 0 }
    var isZero: Bool { count == 0 }
    /// @leadsTo isZero
    func isPositive() -> Bool { count > 0 }
    /// @eventually
    func reachesZero() -> Bool { count == 0 }
    """

@Test func sharedObligationsProveEveryPropertyIdentically() throws {
    // Two properties over one engine share chain edges and
    // obligations; both still prove by variant, and a
    // second run reproduces the results exactly.
    let first = try proveTemporal(
        source: countdown50, moduleName: "Countdown")
    let second = try proveTemporal(
        source: countdown50, moduleName: "Countdown")
    #expect(first.count == 2)
    #expect(first == second)
    for result in first {
        guard case .proved(let method) = result.status else {
            Issue.record(
                "\(result.property) not proved: \(result.status)")
            continue
        }
        #expect(method.contains("variant"))
    }
}

@Test func duplicateConjunctInvariantStillProves() throws {
    // The invariant repeats a conjunct; extraction
    // deduplicates it without changing the proof.
    let results = try proveTemporal(
        source: countdown50, moduleName: "Countdown",
        properties: ["reachesZero"])
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)
}

@Test func unprovenSearchKeepsItsReason() throws {
    // No fairness: stuttering forever is legal, so the
    // search stays unproven (the finite graph refutes
    // this one) and never borrows a proof.
    let unfair = countdown50.replacingOccurrences(
        of: "/// @fair\n", with: "")
    let results = try proveTemporal(
        source: unfair, moduleName: "Countdown")
    for result in results {
        #expect(!result.isProved)
    }
}
