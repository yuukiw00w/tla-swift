import Testing
@testable import TLASwift

/// Forty-second slice: borrow state bodies (and the model,
/// action, combinations, and environment) through successor
/// generation instead of copying them per action and per
/// combination. These tests pin the semantics the borrowing
/// must not move: a parameter binding that shadows a constant
/// is restored before the next action reads the constant,
/// crash traces still name the crashing call's arguments, and
/// serial and parallel searches agree.
struct Slice42Tests {
    @Test func parameterBindingsDoNotLeakAcrossActions() throws {
        // Both actions bind a parameter named `value`, with
        // different guards. Successor generation shares one
        // environment across actions and combinations, binding
        // parameters by trail; each action must see its own
        // combination's value, so `y` only ever becomes 2 and
        // the reachable states are exactly the four below.
        // (A parameter shadowing a top-level declaration is
        // rejected by analysis, so cross-action leakage of the
        // same name is the observable case.)
        let source = """
            var x = 0
            var y = 0
            func setX(value: Int) {
                guard value == 0 || value == 1 else { return }
                x = value
            }
            func setY(value: Int) {
                guard value == 2 else { return }
                y = value
            }
            func yIsNeverOne() -> Bool { y != 1 }
            """
        var options = CheckOptions()
        let serial = try check(
            source: source, moduleName: "Shadow",
            maxStates: 100_000, options: options)
        options.workers = 2
        let parallel = try check(
            source: source, moduleName: "Shadow",
            maxStates: 100_000, options: options)
        #expect(serial == parallel)
        #expect(serial == .noViolationExhausted(exploredStates: 4))
    }

    @Test func crashTraceNamesTheCrashingCall() throws {
        let source = """
            var items: [Int] = [1]
            func pop(amount: Int) {
                guard amount > 0 else { return }
                items.removeFirst()
            }
            func ok() -> Bool { items.count <= 1 }
            """
        var options = CheckOptions()
        let serial = try check(
            source: source, moduleName: "Pop",
            maxStates: 100_000, options: options)
        options.workers = 2
        let parallel = try check(
            source: source, moduleName: "Pop",
            maxStates: 100_000, options: options)
        #expect(serial == parallel)
        guard case .crashed(let crash) = serial else {
            Issue.record("expected a crash, got \(serial)")
            return
        }
        #expect(crash.trace.last?.action == "pop(amount: 1)")
    }

    @Test func dictionaryStateWorkersAgree() throws {
        // The philosophers shape: dictionary state variables
        // read through subscript guards, one parameterised
        // action per seat.
        let source = """
            ---- MODULE Seats ----
            EXTENDS Integers
            VARIABLES phase, meals
            Seats == 0..2
            Init == phase = [s \\in Seats |-> "thinking"]
                 /\\ meals = [s \\in Seats |-> 0]
            Hunger(seat) == phase[seat] = "thinking"
                         /\\ meals[seat] < 2
                         /\\ phase' = [phase EXCEPT ![seat] = "hungry"]
                         /\\ UNCHANGED meals
            Eat(seat) == phase[seat] = "hungry"
                      /\\ phase' = [phase EXCEPT ![seat] = "thinking"]
                      /\\ meals' = [meals EXCEPT ![seat] = meals[seat] + 1]
            Next == \\E seat \\in Seats : Hunger(seat) \\/ Eat(seat)
            Spec == Init /\\ [][Next]_<<phase, meals>>
            MealsBounded == \\A s \\in Seats : meals[s] <= 2
            ====
            """
        let config = """
            SPECIFICATION Spec
            INVARIANT MealsBounded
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
        guard case .noViolationExhausted = serial else {
            Issue.record("expected exhausted, got \(serial)")
            return
        }
    }
}
