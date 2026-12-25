import Foundation
import Testing
@testable import TLASwift

/// Slice 116: timeout performance. The remaining Examples
/// mismatches are all 60 s timeouts on small state spaces:
/// SimplifiedFastPaxos canonicalises every successor over a
/// 144-permutation symmetry group, TestGraphs re-evaluates
/// its IOEnv-derived Workers definition, and
/// EWD998ChanTrace re-reads its trace file (and rebuilds
/// IOEnv) per action-constraint evaluation. These tests pin
/// the semantics the optimisations must preserve.
struct Slice116Tests {
    // MARK: Symmetry canonicalisation

    /// The least permuted form, computed the slow way:
    /// build every candidate and compare sort keys.
    private func bruteForceIdentity(
        of base: [Value], permutations: [Permutation]
    ) -> [Value] {
        var best: [Value]?
        var bestKey: [UInt8] = []
        for permutation in permutations {
            let candidate = base.map { permuted($0, by: permutation) }
            var key: [UInt8] = []
            for value in candidate {
                appendSortKey(value, into: &key)
                key.append(UInt8(ascii: ";"))
            }
            if best == nil || key.lexicographicallyPrecedes(bestKey) {
                best = candidate
                bestKey = key
            }
        }
        return best ?? base
    }

    @Test func canonicalIdentityMatchesBruteForce() {
        // SimplifiedFastPaxos shape: functions over replicas
        // holding values, a set of message records, ballots.
        let replicas: [Value] = ["r1", "r2", "r3", "r4"]
            .map { .modelValue($0) }
        let values: [Value] = ["v1", "v2", "v3"]
            .map { .modelValue($0) }
        let group = symmetryGroupClosure(
            of: allPermutations(of: values)
                + allPermutations(of: replicas))!
        #expect(group.count == 144)
        func function(_ pairs: [(Value, Value)]) -> Value {
            .dictionary(pairs.map {
                DictionaryEntry(key: $0.0, value: $0.1)
            })
        }
        let bases: [[Value]] = [
            [
                function(zip(replicas, [
                    values[2], values[0], .int(-1), values[2],
                ]).map { $0 }),
                .set([
                    function([
                        (.string("from"), replicas[3]),
                        (.string("val"), values[1]),
                        (.string("bal"), .int(2)),
                    ]),
                    function([
                        (.string("from"), replicas[0]),
                        (.string("val"), values[2]),
                        (.string("bal"), .int(0)),
                    ]),
                ]),
                .int(2),
            ],
            [
                .set(replicas),
                function(zip(values, replicas).map { $0 }),
                .optional(values[1]),
                .array([replicas[2], .string("x"), .bool(true)]),
            ],
            [.dictionary([]), .set([]), .optional(nil)],
        ]
        for base in bases {
            #expect(
                canonicalIdentity(of: base, permutations: group)
                    == bruteForceIdentity(
                        of: base, permutations: group),
                "base \(base)")
            // Every orbit member canonicalises to the same
            // identity.
            let identity = canonicalIdentity(
                of: base, permutations: group)
            for permutation in group {
                let moved = base.map {
                    permuted($0, by: permutation)
                }
                #expect(
                    canonicalIdentity(
                        of: moved, permutations: group)
                        == identity)
            }
        }
    }

    @Test func permutedDictionaryEntriesAreCanonical() {
        // A permuted function's entries come out in key
        // order, so it equals the same function written
        // canonically.
        let permutation: Permutation = [
            DictionaryEntry(
                key: .modelValue("a"), value: .modelValue("b")),
            DictionaryEntry(
                key: .modelValue("b"), value: .modelValue("a")),
        ]
        let function = Value.dictionary([
            DictionaryEntry(
                key: .modelValue("a"), value: .int(1)),
            DictionaryEntry(
                key: .modelValue("b"), value: .int(2)),
        ])
        #expect(permuted(function, by: permutation)
            == .dictionary([
                DictionaryEntry(
                    key: .modelValue("a"), value: .int(2)),
                DictionaryEntry(
                    key: .modelValue("b"), value: .int(1)),
            ]))
    }

    // MARK: IOEnv-derived definitions

    @Test func ioEnvDerivedWorkersDefinition() throws {
        // TestGraphs: Workers reads IOEnv; the model checks
        // the same whether or not the definition folds.
        let result = try checkTLA(source: """
            ---- MODULE Workers ----
            EXTENDS IOUtils, Integers
            Workers == IF "TLA_SWIFT_SLICE116_UNSET" \\in DOMAIN IOEnv
                       THEN atoi(IOEnv.TLA_SWIFT_SLICE116_UNSET)
                       ELSE 2
            VARIABLE x
            Init == x = Workers
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x <= 4
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        // x reaches 5, violating x <= 4: a safety failure,
        // reported as a violation either way.
        #expect(result != .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    // MARK: Deserialize caching

    @Test func ndJsonDeserializeSeesEditedFile() throws {
        // The stat-keyed cache must not serve a stale trace
        // after the file changes.
        let directory = FileManager.default.temporaryDirectory
            .appendingPathComponent(
                "slice116-\(UUID().uuidString)")
        try FileManager.default.createDirectory(
            at: directory, withIntermediateDirectories: true)
        defer { try? FileManager.default.removeItem(at: directory) }
        let trace = directory.appendingPathComponent("trace.ndjson")
        func check(expected: Int) throws -> CheckResult {
            try checkTLA(source: """
                ---- MODULE Trace ----
                EXTENDS IOUtils, Integers, Sequences
                Log == ndJsonDeserialize("\(trace.path)")
                VARIABLE x
                Init == x = Len(Log)
                Next == UNCHANGED x
                Spec == Init /\\ [][Next]_x
                Inv == x = \(expected)
                ====
                """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        }
        try "{\"a\": 1}\n".write(
            to: trace, atomically: true, encoding: .utf8)
        #expect(try check(expected: 1)
            == .noViolationExhausted(exploredStates: 1))
        try "{\"a\": 1}\n{\"a\": 2}\n{\"a\": 3}\n".write(
            to: trace, atomically: true, encoding: .utf8)
        #expect(try check(expected: 3)
            == .noViolationExhausted(exploredStates: 1))
    }
}
