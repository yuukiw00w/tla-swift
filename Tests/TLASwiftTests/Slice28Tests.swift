import Testing
@testable import TLASwift

/// Twenty-eighth slice: parallel checking across workers with
/// deterministic results. Successor generation and the pure
/// per-successor evaluations run on worker threads level by level;
/// the results are committed in exactly the serial BFS order, so
/// the verdict, the distinct-state count, and the counterexample
/// trace (including `exploredStates`) are identical for any worker
/// count. Models that can observe the run-global TLC runtime
/// (registers, `Trace`, `PrintT`, file IO, ...) fall back to the
/// serial search, so their semantics do not change either.
struct Slice28Tests {
    private func options(workers: Int) -> CheckOptions {
        var options = CheckOptions()
        options.workers = workers
        return options
    }

    private func checkSource(
        _ source: String, workers: Int, maxStates: Int = 100_000,
        checkDeadlock: Bool = false,
        configure: (inout CheckOptions) -> Void = { _ in }
    ) throws -> CheckResult {
        var options = options(workers: workers)
        configure(&options)
        return try check(
            source: source, moduleName: "ParallelCase",
            maxStates: maxStates, checkDeadlock: checkDeadlock,
            options: options)
    }

    /// The same model checked with 1 and 4 workers must produce
    /// the identical result value, trace included; repeated
    /// 4-worker runs must agree with each other too.
    private func expectDeterministic(
        _ source: String, maxStates: Int = 100_000,
        checkDeadlock: Bool = false,
        configure: (inout CheckOptions) -> Void = { _ in }
    ) throws -> CheckResult {
        let serial = try checkSource(
            source, workers: 1, maxStates: maxStates,
            checkDeadlock: checkDeadlock, configure: configure)
        for _ in 0..<3 {
            let parallel = try checkSource(
                source, workers: 4, maxStates: maxStates,
                checkDeadlock: checkDeadlock, configure: configure)
            #expect(parallel == serial)
        }
        return serial
    }

    @Test func wideGridViolationIsIdenticalAcrossWorkers() throws {
        // Level widths up to 7: several states expand in parallel,
        // and the first violation in serial order must win.
        let result = try expectDeterministic("""
            var x = 0
            var y = 0
            func incX() {
                guard x < 6 else { return }
                x += 1
            }
            func incY() {
                guard y < 6 else { return }
                y += 1
            }
            func smallSum() -> Bool { x + y < 9 }
            """)
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        #expect(violation.invariant == "smallSum")
        #expect(violation.trace.count == 10)
    }

    @Test func exhaustedBankIsIdenticalAcrossWorkers() throws {
        let result = try expectDeterministic("""
            enum Account { case alice, bob }
            var balances: [Account: Int] = [.alice: 2, .bob: 2]
            func transfer(from: Account, to: Account, amount: Int) {
                guard amount > 0 else { return }
                guard balances[from] >= amount else { return }
                balances[from] -= amount
                balances[to] += amount
            }
            func noOverdraft() -> Bool {
                balances[.alice] >= 0 && balances[.bob] >= 0
            }
            """)
        guard case .noViolationExhausted = result else {
            Issue.record("expected exhaustion, got \(result)")
            return
        }
    }

    @Test func boundedQueueViolationIsIdenticalAcrossWorkers() throws {
        let result = try expectDeterministic("""
            enum Item { case a, b }
            var queue: [Item] = []
            var received: [Item] = []
            func produce(item: Item) {
                guard queue.count < 2 else { return }
                queue.append(item)
            }
            func consume() {
                guard let head = queue.first else { return }
                received.append(head)
                queue.removeFirst()
            }
            func receivedIsShort() -> Bool { received.count < 3 }
            """)
        guard case .violated = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
    }

    @Test func crashIsIdenticalAcrossWorkers() throws {
        // A trap in one branch of a wide level: the crashing call
        // reported is the first in serial order.
        let result = try expectDeterministic("""
            var x = 0
            var y = 0
            var items: [Int] = [10, 20]
            func incX() {
                guard x < 4 else { return }
                x += 1
            }
            func incY() {
                guard y < 4 else { return }
                y += 1
            }
            func peek() {
                guard x + y == 5 else { return }
                y = items[x + y]
            }
            func bounded() -> Bool { x <= 4 && y <= 4 }
            """)
        guard case .crashed = result else {
            Issue.record("expected a crash, got \(result)")
            return
        }
    }

    @Test func boundCutoffIsIdenticalAcrossWorkers() throws {
        let result = try expectDeterministic(
            """
            var x = 0
            var y = 0
            func incX() { x += 1 }
            func incY() { y += 1 }
            func bounded() -> Bool { x >= 0 && y >= 0 }
            """,
            maxStates: 25)
        #expect(result == .noViolationWithinBound(
            exploredStates: 25, bound: 25))
    }

    @Test func deadlockIsIdenticalAcrossWorkers() throws {
        let result = try expectDeterministic(
            """
            var x = 0
            var y = 0
            func incX() {
                guard x < 3 else { return }
                x += 1
            }
            func incY() {
                guard y < 3 else { return }
                y += 1
            }
            func bounded() -> Bool { x <= 3 && y <= 3 }
            """,
            checkDeadlock: true)
        guard case .deadlocked(let deadlock) = result else {
            Issue.record("expected a deadlock, got \(result)")
            return
        }
        #expect(deadlock.trace.count == 7)
    }

    @Test func continueAfterViolationIsIdenticalAcrossWorkers() throws {
        let result = try expectDeterministic(
            """
            var x = 0
            var y = 0
            func incX() {
                guard x < 4 else { return }
                x += 1
            }
            func incY() {
                guard y < 4 else { return }
                y += 1
            }
            func smallSum() -> Bool { x + y < 5 }
            """,
            configure: { $0.continueAfterViolation = true })
        guard case .violated(let violation) = result else {
            Issue.record("expected a violation, got \(result)")
            return
        }
        // -continue explores the whole 5x5 grid; the recorded
        // violation carries the final explored count.
        #expect(violation.exploredStates == 25)
    }

    @Test func viewAndSymmetryAreIdenticalAcrossWorkers() throws {
        let view = try expectDeterministic("""
            var count = 0
            var nonce = false
            func commit(flag: Bool) {
                guard count < 4 else { return }
                count += 1
                nonce = flag
            }
            /// @view
            var view: Int { count }
            func bounded() -> Bool { count <= 4 }
            """)
        #expect(view == .noViolationExhausted(exploredStates: 5))

        let symmetric = try expectDeterministic("""
            /// @symmetric
            enum User { case u1, u2, u3, u4 }
            var active: Set<User> = []
            func activate(user: User) {
                guard active.count < 4 else { return }
                active.insert(user)
            }
            func maxFour() -> Bool { active.count <= 4 }
            """)
        #expect(symmetric == .noViolationExhausted(exploredStates: 5))
    }

    @Test func fairTemporalModelIsIdenticalAcrossWorkers() throws {
        // The liveness graph (edges, enabled fair instances) is
        // built in commit order, so the lasso is identical too.
        let result = try expectDeterministic("""
            enum Status { case queued, running, done }
            var status: Status = .queued
            var ticks = 0
            /// @fair
            func start() {
                guard status == .queued else { return }
                status = .running
            }
            func tick() {
                guard ticks < 3 else { return }
                ticks += 1
            }
            func finish() {
                guard status == .running else { return }
                status = .done
            }
            /// @eventually
            func finishes() -> Bool { status == .done }
            """)
        guard case .temporalViolated = result else {
            Issue.record("expected a temporal violation, got \(result)")
            return
        }
    }

    @Test func tlaModelWithConstraintIsIdenticalAcrossWorkers() throws {
        let source = """
            ---- MODULE ParallelTLA ----
            EXTENDS Integers
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            IncX == x < 5 /\\ x' = x + 1 /\\ UNCHANGED y
            IncY == y < 5 /\\ y' = y + 1 /\\ UNCHANGED x
            Next == IncX \\/ IncY
            Inv == x + y < 8
            Bound == x + y <= 9
            ====
            """
        let config = """
            INIT Init
            NEXT Next
            INVARIANT Inv
            CONSTRAINT Bound
            """
        let serial = try checkTLA(
            source: source, config: config, options: options(workers: 1))
        let parallel = try checkTLA(
            source: source, config: config, options: options(workers: 4))
        #expect(parallel == serial)
        guard case .violated = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
    }

    @Test func registerModelFallsBackToSerialSemantics() throws {
        // TLCSet during successor generation writes a run-global
        // register the invariant reads: parallel evaluation would
        // race it, so the search must stay serial and the result
        // must match the one-worker run exactly.
        let source = """
            ---- MODULE Registers ----
            EXTENDS Integers, TLC
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1 /\\ TLCSet(1, x')
            Inv == TLCGetOrDefault(1, 0) <= 2
            ====
            """
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        let serial = try checkTLA(
            source: source, config: config, options: options(workers: 1))
        let parallel = try checkTLA(
            source: source, config: config, options: options(workers: 4))
        #expect(parallel == serial)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.trace.last?.state.first?.value == .int(3))
    }

    @Test func traceReadingModelFallsBackToSerialSemantics() throws {
        let source = """
            ---- MODULE TraceCase ----
            EXTENDS Integers, Sequences, TLCExt
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            IncX == x' = x + 1 /\\ UNCHANGED y
            IncY == y' = y + 1 /\\ UNCHANGED x
            Next == IncX \\/ IncY
            Inv == Len(Trace) < 4
            ====
            """
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\n"
        let serial = try checkTLA(
            source: source, config: config, options: options(workers: 1))
        let parallel = try checkTLA(
            source: source, config: config, options: options(workers: 4))
        #expect(parallel == serial)
        guard case .violated(let violation) = serial else {
            Issue.record("expected a violation, got \(serial)")
            return
        }
        #expect(violation.trace.count == 4)
    }

    @Test func workersMustBePositive() throws {
        #expect(throws: TLAError.self) {
            _ = try checkSource(
                "var count = 0\nfunc increment() { count += 1 }\n",
                workers: 0)
        }
    }
}
