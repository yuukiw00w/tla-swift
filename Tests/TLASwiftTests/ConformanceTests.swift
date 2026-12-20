import Foundation
import Testing
@testable import TLASwift

/// The tenth slice: conformance/benchmark reconciliation against the
/// three models tla-ts reports (two-phase commit, dining philosophers,
/// bounded queue), imported under Conformance/ from tla-ts (MIT).
///
/// The recorded distinct-state counts are tla-ts's README numbers,
/// where TLC and TLA-ts agree: Commit 282,251, Philosophers 128,889,
/// Queue 44,044. The small variants below shrink the constants so the
/// counts can be pinned in the regular test run; their expected counts
/// were derived by an independent brute-force enumeration of each
/// model's transition relation, not from this checker. The full-size
/// models are opt-in (they take seconds and hundreds of thousands of
/// states): TLA_CONFORMANCE_FULL=1 swift test --filter Conformance
private func conformanceSource(_ directory: String, _ name: String) throws -> String {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Conformance")
        .appendingPathComponent(directory)
        .appendingPathComponent(name)
    return try String(contentsOf: url, encoding: .utf8)
}

private func conformanceConfig(_ directory: String, _ name: String) throws -> String {
    try conformanceSource(directory, name)
}

struct ConformanceTests {
    @Test func commitWithTwoParticipants() throws {
        let result = try checkTLA(
            source: try conformanceSource("commit", "Commit.tla"),
            config: """
                SPECIFICATION Spec
                CONSTANT Participants = {p1, p2}
                INVARIANTS TypeOK Consistent
                CHECK_DEADLOCK FALSE
                """,
            maxStates: 100_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 49))
    }

    @Test func philosophersWithTwoSeats() throws {
        let result = try checkTLA(
            source: try conformanceSource("philosophers", "Philosophers.tla"),
            config: """
                SPECIFICATION Spec
                CONSTANT Count = 2
                INVARIANTS TypeOK NoSharedFork
                CHECK_DEADLOCK FALSE
                """,
            maxStates: 100_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 113))
    }

    @Test func queueWithTwoItemsCapacityTwo() throws {
        let result = try checkTLA(
            source: try conformanceSource("queue", "Queue.tla"),
            config: """
                SPECIFICATION Spec
                CONSTANTS
                  Items = {a, b}
                  Capacity = 2
                CONSTRAINT ReceivedIsBounded
                INVARIANT TypeOK
                CHECK_DEADLOCK FALSE
                """,
            maxStates: 100_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 441))
    }

    private static var fullConformanceEnabled: Bool {
        ProcessInfo.processInfo.environment["TLA_CONFORMANCE_FULL"] == "1"
    }

    @Test(.enabled(if: ConformanceTests.fullConformanceEnabled))
    func commitFullSizeMatchesRecordedCount() throws {
        let result = try checkTLA(
            source: try conformanceSource("commit", "Commit.tla"),
            config: try conformanceConfig("commit", "Commit.cfg"),
            maxStates: 1_000_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 282_251))
    }

    @Test(.enabled(if: ConformanceTests.fullConformanceEnabled))
    func philosophersFullSizeMatchesRecordedCount() throws {
        let result = try checkTLA(
            source: try conformanceSource("philosophers", "Philosophers.tla"),
            config: try conformanceConfig("philosophers", "Philosophers.cfg"),
            maxStates: 1_000_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 128_889))
    }

    @Test(.enabled(if: ConformanceTests.fullConformanceEnabled))
    func queueFullSizeMatchesRecordedCount() throws {
        let result = try checkTLA(
            source: try conformanceSource("queue", "Queue.tla"),
            config: try conformanceConfig("queue", "Queue.cfg"),
            maxStates: 1_000_000
        )
        #expect(result == .noViolationExhausted(exploredStates: 44_044))
    }
}
