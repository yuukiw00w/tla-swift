import Testing
@testable import TLASwift

/// Thirty-first slice: the state-fingerprint store. Explored
/// states are deduplicated by a 128-bit fingerprint of their
/// identity (the concrete state, its VIEW value, and/or its
/// SYMMETRY canonical form) instead of retaining every identity
/// key, and in a pure model the concrete state bodies are
/// dropped once expanded — only the BFS frontier, the initial
/// states, parent links (parent / action / argument-combination
/// indices), and per-state concrete fingerprints stay. A
/// counterexample trace is reconstructed by replaying the parent
/// chain from an initial state and matching each step's concrete
/// fingerprint, so verdicts, distinct-state counts, and traces
/// (including the concrete representative a VIEW or SYMMETRY
/// merge kept) are identical to the retaining search, for any
/// worker count. Temporal predicate values are evaluated at
/// insertion in a pure model, so liveness needs only the graph
/// (edges, enabled fair instances) plus those values. Models
/// that can observe the run-global runtime (the parallel
/// search's purity scan) and `@refines` models retain bodies,
/// because replay would re-run their side effects and mapped
/// states are evaluated over the whole graph.
struct Slice31Tests {
    private func checkSource(
        _ source: String, workers: Int = 1,
        maxStates: Int = 100_000, checkDeadlock: Bool = false
    ) throws -> CheckResult {
        var options = CheckOptions()
        options.workers = workers
        return try check(
            source: source, moduleName: "FingerprintCase",
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options)
    }

    // MARK: Fingerprint and table

    @Test func fingerprintAgreesWithEqualityOnSamples() {
        let samples: [[Value]] = [
            [.int(0)],
            [.int(1)],
            [.bool(true)],
            [.bool(false)],
            [.string("a")],
            [.string("b")],
            [.enumeration(typeName: "User", caseName: "u1")],
            [.dictionary([
                DictionaryEntry(key: .string("a"), value: .int(1)),
                DictionaryEntry(key: .string("b"), value: .int(2)),
            ])],
            [.array([.int(1), .int(2)])],
            [.array([.int(2), .int(1)])],
            [.set([.int(1), .int(2)])],
            [.optional(nil)],
            [.optional(.int(0))],
            [.modelValue("Null")],
            [.int(0), .bool(false)],
            [.bool(false), .int(0)],
            [],
        ]
        let fingerprints = samples.map { stateFingerprint(of: $0) }
        #expect(Set(fingerprints).count == samples.count)
        for (state, fingerprint) in zip(samples, fingerprints) {
            #expect(stateFingerprint(of: state) == fingerprint)
        }
        // The 64-bit half is the existing fast hash, so the
        // fingerprint only ever refines the old bucket key.
        #expect(fingerprints[0].hi == fastStateHash(samples[0]))
    }

    @Test func fingerprintTableGrowsAndLooksUp() {
        var table = FingerprintTable()
        var inserted: [StateFingerprint] = []
        for value in 0..<5_000 {
            let fingerprint = stateFingerprint(of: [.int(value)])
            inserted.append(fingerprint)
            #expect(table.index(of: fingerprint) == nil)
            table.insert(fingerprint, index: value)
            #expect(table.index(of: fingerprint) == value)
        }
        #expect(table.count == 5_000)
        for (value, fingerprint) in inserted.enumerated() {
            #expect(table.index(of: fingerprint) == value)
        }
        #expect(table.index(
            of: stateFingerprint(of: [.int(5_000)])) == nil)
    }

    // MARK: Trace reconstruction by replay

    @Test func violationTraceIsReconstructedExactly() throws {
        let source = """
            var count = 0
            func increment() {
                count += 1
            }
            func small() -> Bool {
                count <= 2
            }
            """
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.invariant == "small")
        #expect(violation.exploredStates == 4)
        #expect(violation.trace.map(\.action)
            == [nil, "increment", "increment", "increment"])
        #expect(violation.trace.map { $0.state.map(\.value) }
            == [[.int(0)], [.int(1)], [.int(2)], [.int(3)]])
    }

    @Test func viewViolationKeepsTheConcreteRepresentative() throws {
        // The view merges nonce variants; the representative the
        // search kept (flag: true first, the Bool domain order)
        // is what the trace must
        // show, even though the ancestor bodies were dropped and
        // the trace is replayed.
        let source = """
            var count = 0
            var nonce = false
            func commit(flag: Bool) {
                guard count < 3 else { return }
                count += 1
                nonce = flag
            }
            /// @view
            var view: Int { count }
            func bounded() -> Bool {
                count <= 1
            }
            """
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.trace.map(\.action)
            == [nil, "commit(flag: true)", "commit(flag: true)"])
        #expect(violation.trace.map { $0.state.map(\.value) } == [
            [.int(0), .bool(false)],
            [.int(1), .bool(true)],
            [.int(2), .bool(true)],
        ])
    }

    @Test func symmetryViolationTraceIsReconstructed() throws {
        let source = """
            /// @symmetric
            enum User { case u1, u2, u3 }
            var active: Set<User> = []
            func activate(user: User) {
                guard active.count < 3 else { return }
                active.insert(user)
            }
            func atMostOne() -> Bool {
                active.count <= 1
            }
            """
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.trace.count == 3)
        #expect(violation.trace.last?.state.map(\.value)
            == [.set([
                .enumeration(typeName: "User", caseName: "u1"),
                .enumeration(typeName: "User", caseName: "u2"),
            ])])
    }

    @Test func deadlockTraceIsReconstructed() throws {
        let source = """
            var stage = 0
            func advance() {
                guard stage < 2 else { return }
                stage += 1
            }
            func bounded() -> Bool {
                stage <= 2
            }
            """
        let serial = try checkSource(source, checkDeadlock: true)
        let parallel = try checkSource(
            source, workers: 2, checkDeadlock: true)
        #expect(serial == parallel)
        guard case .deadlocked(let deadlock) = serial else {
            Issue.record("expected a deadlock, got \(serial)")
            return
        }
        #expect(deadlock.exploredStates == 3)
        #expect(deadlock.trace.map { $0.state.map(\.value) }
            == [[.int(0)], [.int(1)], [.int(2)]])
    }

    @Test func relationalNextTraceIsReconstructed() throws {
        // A relational Next: one action instance has several
        // successors, so replay must pick the step whose concrete
        // fingerprint is the child's, not just any successor of
        // the parent instance.
        let source = """
            ---- MODULE Relational ----
            EXTENDS Integers
            VARIABLE x
            Init == x = 0
            Next == x' \\in {x + 1, x + 2} /\\ x' <= 5
            Spec == Init /\\ [][Next]_x
            Small == x <= 3
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Small
            """
        var options = CheckOptions()
        let serial = try checkTLA(
            source: source, config: config,
            maxStates: 100_000, options: options)
        options.workers = 2
        let parallel = try checkTLA(
            source: source, config: config,
            maxStates: 100_000, options: options)
        #expect(serial == parallel)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        // BFS: 0 -> 2 -> 4 is the shortest path past 3.
        #expect(violation.trace.map { $0.state.map(\.value) }
            == [[.int(0)], [.int(2)], [.int(4)]])
    }

    // MARK: Liveness over the fingerprint graph

    @Test func temporalViolationTraceIsReconstructed() throws {
        let source = """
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
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .temporalViolated(let violation) = serial else {
            Issue.record("expected a temporal violation, got \(serial)")
            return
        }
        #expect(violation.property == "finishes")
        #expect(violation.exploredStates == 3)
        #expect(violation.trace.map { $0.state.map(\.value) } == [
            [.enumeration(typeName: "Status", caseName: "queued")],
            [.enumeration(typeName: "Status", caseName: "queued")],
        ])
        #expect(violation.trace.last?.action == "Stuttering")
    }

    @Test func temporalPredicateCrashKeepsItsTraceAndCount() throws {
        // The predicate crashes in the initial state; the crash
        // is still reported from the liveness phase, after the
        // whole graph is explored, with the explored count of
        // the finished search.
        let source = """
            var count = 0
            func increment() {
                guard count < 2 else { return }
                count += 1
            }
            /// @eventually
            func positive() -> Bool { 10 / count > 0 }
            """
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .crashed(let crash) = serial else {
            Issue.record("expected a crash, got \(serial)")
            return
        }
        #expect(crash.message.contains("predicate 'positive' crashed"))
        #expect(crash.exploredStates == 3)
        #expect(crash.trace.map { $0.state.map(\.value) }
            == [[.int(0)]])
    }

    @Test func leadsToOverDroppedBodies() throws {
        let source = """
            var stage = 0
            func advance() {
                guard stage < 2 else { return }
                stage += 1
            }
            var done: Bool { stage == 2 }
            /// @leadsTo done
            func started() -> Bool { stage >= 1 }
            """
        // No fairness: stuttering at stage 1 breaks leadsTo.
        let serial = try checkSource(source)
        let parallel = try checkSource(source, workers: 2)
        #expect(serial == parallel)
        guard case .temporalViolated(let violation) = serial else {
            Issue.record("expected a temporal violation, got \(serial)")
            return
        }
        #expect(violation.trace.map { $0.state.map(\.value) } == [
            [.int(0)], [.int(1)], [.int(1)],
        ])
    }

    // MARK: Retention fallbacks still behave

    @Test func impureModelKeepsSerialSemantics() throws {
        // PrintT makes the model impure: bodies are retained and
        // replay never re-runs the print. The verdict and trace
        // are the serial ones at any worker count.
        let source = """
            ---- MODULE Impure ----
            EXTENDS Integers, TLC
            VARIABLE count
            Init == count = 0
            Next == count' = count + 1
            Spec == Init /\\ [][Next]_count
            Small == PrintT(count) /\\ count <= 1
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT Small
            """
        var options = CheckOptions()
        let serial = try checkTLA(
            source: source, config: config,
            maxStates: 100_000, options: options)
        options.workers = 2
        let parallel = try checkTLA(
            source: source, config: config,
            maxStates: 100_000, options: options)
        #expect(serial == parallel)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.trace.map { $0.state.map(\.value) }
            == [[.int(0)], [.int(1)], [.int(2)]])
    }
}
