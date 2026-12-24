import Foundation
import Testing
@testable import TLASwift

// Hundredth slice: `tla prove` over a while-unrolled
// invariant. A pure-body loop unrolls to a nested
// conditional 100 levels deep, and an action loop to a
// hundred paths, so the step search multiplied invariant
// branches by negated branches by paths and solved every
// combination from scratch -- proving
// `Examples/while-loops.swift` did not finish. The search
// now prunes combinations whose interval facts already
// contradict each other (the invariant branch fixes the
// loop count; only the matching negated branch agrees),
// drops redundant bounds on one form before elimination,
// decides a conditional goal by its condition first
// instead of re-evaluating the taken subtree at every
// level, shares branch facts along common conjunct
// prefixes, and does not prove the invariants again for
// a temporal engine with no properties to prove. The
// verdicts are the ones the unpruned search reached:
// the consume model stays undecided (the cap branch's
// witness traps in the invariant), and the fill model
// still proves.

private let smallInvariant = """
    func small() -> Bool {
        var remaining = count
        var sum = total
        while remaining > 0 {
            sum += remaining
            remaining -= 1
        }
        return sum <= 14
    }
    """

@Test func proveWhileUnrolledInvariantDecidesQuickly() throws {
    let source = """
        var count = 0
        var total = 0
        var pending: Int? = nil
        func consume() {
            while let value = pending {
                total += value
                pending = nil
            }
        }
        \(smallInvariant)
        """
    let start = ContinuousClock.now
    let result = try prove(source: source, moduleName: "Consume")
    let elapsed = ContinuousClock.now - start
    guard case .undecided(_, let obligation) = result else {
        Issue.record("expected undecided, got \(result)")
        return
    }
    #expect(obligation == "consume")
    #expect(elapsed < .seconds(60))
}

@Test func proveWhileUnrolledInvariantStillProves() throws {
    let source = """
        var count = 0
        var total = 0
        func fill() {
            if count < 3 && total < 6 { count += 1 }
        }
        \(smallInvariant)
        """
    let result = try prove(source: source, moduleName: "Fill")
    guard case .proved(let invariants, _) = result else {
        Issue.record("expected proved, got \(result)")
        return
    }
    #expect(invariants == ["small"])
}

@Test func proveWhileUnrolledDrainHitsWorkBudget() throws {
    // A hundred drain paths against a hundred invariant
    // branches is a million combinations: past the work
    // budget the search stops and says so, undecided,
    // instead of running until killed.
    let source = """
        var count = 0
        var total = 0
        func drain() {
            while count > 0 {
                let step = count
                total += step
                count -= 1
            }
        }
        \(smallInvariant)
        """
    let start = ContinuousClock.now
    let result = try prove(source: source, moduleName: "Drain")
    let elapsed = ContinuousClock.now - start
    guard case .undecided(let reason, let obligation) = result
    else {
        Issue.record("expected undecided, got \(result)")
        return
    }
    #expect(obligation == "drain")
    #expect(reason.contains("work budget"))
    #expect(elapsed < .seconds(60))
}

@Test func proveTemporalWithNoPropertiesIsEmpty() throws {
    // No temporal properties: the temporal engine must
    // not prove the invariants for a hypothesis nobody
    // reads (that proof is the expensive part).
    let source = """
        var count = 0
        var total = 0
        func fill() {
            if count < 3 && total < 6 { count += 1 }
        }
        \(smallInvariant)
        """
    let start = ContinuousClock.now
    let results = try proveTemporal(
        source: source, moduleName: "Fill")
    let elapsed = ContinuousClock.now - start
    #expect(results.isEmpty)
    #expect(elapsed < .seconds(10))
}
