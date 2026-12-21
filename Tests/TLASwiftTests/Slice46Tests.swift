import Foundation
import Testing
@testable import TLASwift

// Forty-sixth slice: temporal proof. `proveTemporal` discharges
// `@leadsTo` / `@eventually` / `@alwaysEventually` /
// `@eventuallyAlways` properties by proof obligations, not by
// exploring the state graph: a WF1 step (a fair action that is
// enabled until the target and reaches it), a variant step (a
// natural-number ranking that no step increases and a fair
// action decreases), and chains of those through intermediate
// predicates. What the obligations cannot discharge stays
// unproven unless the finite checker refutes it with a lasso
// or exhausts the graph; a proof is never guessed.

private let fairJob = """
    enum Status { case queued, running, done }
    var status: Status = .queued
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
    var isDone: Bool { status == .done }
    /// @leadsTo isDone
    func isRunning() -> Bool { status == .running }
    """

private let unfairJob = """
    enum Status { case queued, running, done }
    var status: Status = .queued
    func start() {
        guard status == .queued else { return }
        status = .running
    }
    func finish() {
        guard status == .running else { return }
        status = .done
    }
    /// @eventually
    func finishes() -> Bool { status == .done }
    """

@Test func fairJobEventuallyAndLeadsToAreProvedByObligations() throws {
    let results = try proveTemporal(source: fairJob, moduleName: "Job")
    #expect(results.count == 2)
    for result in results {
        guard case .proved(let method) = result.status else {
            Issue.record(
                "\(result.property) not proved: \(result.status)")
            continue
        }
        // The obligation proof, not finite exhaustion: the
        // method names the fair actions it relied on.
        #expect(method.contains("WF1") || method.contains("variant"))
    }
}

@Test func jobWithoutFairnessIsRefutedNotProved() throws {
    let results = try proveTemporal(source: unfairJob, moduleName: "Job")
    #expect(results.count == 1)
    guard case .refuted(let violation) = results.first?.status else {
        Issue.record("expected refutation, got \(String(describing: results.first?.status))")
        return
    }
    #expect(violation.property == "finishes")
    #expect(violation.isStuttering)
}

private let countdown = """
    var count = 5
    /// @fair
    func decrement() {
        guard count > 0 else { return }
        count -= 1
    }
    func tick() {
        guard count > 0 else { return }
        count = count
    }
    var isZero: Bool { count == 0 }
    /// @leadsTo isZero
    func isPositive() -> Bool { count > 0 }
    /// @eventually
    func reachesZero() -> Bool { count == 0 }
    """

@Test func countdownLeadsToIsProvedByVariant() throws {
    let results = try proveTemporal(
        source: countdown, moduleName: "Countdown")
    #expect(results.count == 2)
    for result in results {
        guard case .proved(let method) = result.status else {
            Issue.record(
                "\(result.property) not proved: \(result.status)")
            continue
        }
        #expect(method.contains("variant"))
    }
}

@Test func countdownWithoutFairnessIsNotProved() throws {
    let unfair = countdown.replacingOccurrences(
        of: "/// @fair\n", with: "")
    let results = try proveTemporal(
        source: unfair, moduleName: "Countdown")
    for result in results {
        #expect(!result.isProved)
    }
}

@Test func falseLeadsToOnUnboundedModelStaysUnproven() throws {
    // x only grows; x >= 0 ~> x < 0 is false, but the graph is
    // infinite so the checker cannot refute it either. The
    // prover must say unproven, never proved.
    let source = """
        var x = 0
        /// @fair
        func increment() { x += 1 }
        var isNegative: Bool { x < 0 }
        /// @leadsTo isNegative
        func isNonNegative() -> Bool { x >= 0 }
        """
    let results = try proveTemporal(source: source, moduleName: "Grow")
    #expect(results.count == 1)
    guard case .unproven = results.first?.status else {
        Issue.record("expected unproven, got \(String(describing: results.first?.status))")
        return
    }
}

@Test func alwaysEventuallySignalIsProved() throws {
    let source = """
        enum Light { case red, green }
        var light: Light = .red
        /// @fair
        func toggle() {
            light = light == .red ? .green : .red
        }
        /// @alwaysEventually
        func turnsGreen() -> Bool { light == .green }
        /// @eventuallyAlways
        func staysGreen() -> Bool { light == .green }
        """
    let results = try proveTemporal(source: source, moduleName: "Signal")
    #expect(results.count == 2)
    let green = results.first { $0.property == "turnsGreen" }
    #expect(green?.isProved == true)
    // The light never settles: refuted by the finite checker,
    // not proved.
    let stays = results.first { $0.property == "staysGreen" }
    #expect(stays?.isProved == false)
    if case .refuted = stays?.status {} else {
        Issue.record("staysGreen should be refuted, got \(String(describing: stays?.status))")
    }
}

@Test func eventuallyAlwaysSettlingJobIsProved() throws {
    let source = fairJob.replacingOccurrences(
        of: "/// @eventually\nfunc finishes() -> Bool { status == .done }",
        with: "/// @eventuallyAlways\nfunc finishes() -> Bool { status == .done }")
    let results = try proveTemporal(
        source: source, moduleName: "Job",
        properties: ["finishes"])
    #expect(results.count == 1)
    #expect(results.first?.isProved == true)
}

private let jobTheorem = """
    ---- MODULE JobTheorem ----
    VARIABLE status
    Init == status = "queued"
    Start == status = "queued" /\\ status' = "running"
    Finish == status = "running" /\\ status' = "done"
    Next == Start \\/ Finish
    Spec == Init /\\ [][Next]_status
            /\\ WF_status(Start) /\\ WF_status(Finish)
    Done == status = "done"
    Running == status = "running"
    THEOREM Finishes == Spec => <>Done
    THEOREM RunningLeadsToDone == Spec => (Running ~> Done)
    ====
    """

@Test func theoremLeadsToAndEventuallyAreProved() throws {
    let results = try proveTheoremsTLA(source: jobTheorem)
    #expect(results.count == 2)
    for result in results {
        #expect(result.isProved, "\(result.name): \(result.obligations)")
    }
}

@Test func theoremWithoutFairnessInSpecStaysUnproven() throws {
    // The same module with the fairness conjuncts removed from
    // Spec: the theorem as stated is false (stuttering), and
    // the prover must not borrow fairness from anywhere else.
    let source = jobTheorem.replacingOccurrences(
        of: "\n        /\\ WF_status(Start) /\\ WF_status(Finish)",
        with: "")
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    for result in results {
        #expect(!result.isProved, "\(result.name) must not be proved")
    }
}

@Test func countdownTheoremVariantIsProved() throws {
    let source = """
        ---- MODULE CountdownTheorem ----
        EXTENDS Integers
        VARIABLE count
        Init == count = 5
        Decrement == count > 0 /\\ count' = count - 1
        Next == Decrement
        Spec == Init /\\ [][Next]_count /\\ WF_count(Decrement)
        THEOREM Spec => <> (count = 0)
        THEOREM Spec => ((count > 0) ~> (count = 0))
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    for result in results {
        #expect(result.isProved, "\(result.obligations)")
    }
}

@Test func temporalProofExamplesProve() throws {
    let swiftSource = try temporalExampleSource("prove-temporal.swift")
    let swiftResults = try proveTemporal(
        source: swiftSource, moduleName: "ProveTemporal")
    #expect(swiftResults.count == 2)
    #expect(swiftResults.allSatisfy { $0.isProved })

    let tlaSource = try temporalExampleSource("prove-temporal.tla")
    let theoremResults = try proveTheoremsTLA(source: tlaSource)
    #expect(theoremResults.count == 2)
    #expect(theoremResults.allSatisfy { $0.isProved })
}

private func temporalExampleSource(_ name: String) throws -> String {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent(name)
    return try String(contentsOf: examples, encoding: .utf8)
}
