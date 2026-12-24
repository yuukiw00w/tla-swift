import Testing
@testable import TLASwift
import TLASwiftMacros

// Thirty-fourth slice: the DSL/macros gaps -- step predicates
// (Always/ActionConstraint), helper functions, wider action arity,
// and switch/for-in in actions. The contract is the same
// equivalence: the same model written in the source frontend and
// in the DSL or with macros generates identical TLA+ and
// identical check results.

private enum S34Account: ModelEnum { case alice, bob }
private enum S34Phase: ModelEnum { case idle, running, done }

// MARK: - DSL step predicates

@Test func dslAlwaysMatchesSourceFrontend() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        Action("step", Param<Int>("amount", label: "by")) { amount in
            Guard(amount == 1 || amount == 2)
            If(count < 4) {
                Assign(count, count + amount)
            }
        }
        Action("reset") {
            Guard(count == 5)
            Assign(count, 0)
        }
        Always("neverDecreases") { before in
            count >= before.count
        }
    }
    // Examples/never-decreases.swift.
    let source = """
        var count = 0
        func step(by amount: Int) {
            guard amount == 1 || amount == 2 else { return }
            if count < 4 { count += amount }
        }
        func reset() {
            guard count == 5 else { return }
            count = 0
        }
        /// @always
        func neverDecreases(before: (count: Int)) -> Bool {
            count >= before.count
        }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Test func dslActionConstraintMatchesSourceFrontend() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        Action("jump", Param<Int>("delta")) { delta in
            Guard(delta > 0 && count + delta <= 5)
            Assign(count, count + delta)
        }
        ActionConstraint("smallStep") { before in
            count - before(count) <= 1
        }
        Invariant("maxFive", count <= 5)
    }
    // Examples/small-step.swift.
    let source = """
        var count = 0
        func jump(delta: Int) {
            guard delta > 0 && count + delta <= 5 else { return }
            count += delta
        }
        /// @actionConstraint
        func smallStep(before: (count: Int)) -> Bool {
            count - before.count <= 1
        }
        func maxFive() -> Bool { count <= 5 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    let result = try check(model, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 6))
    #expect(
        result == (try check(source: source, moduleName: "Counter", maxStates: 100))
    )
}

@Test func dslActionConstraintWithoutBeforeMatchesSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        Action("increment") {
            Assign(count, count + 1)
        }
        ActionConstraint("atMostThree", count <= 3)
    }
    let source = """
        var count = 0
        func increment() { count += 1 }
        /// @actionConstraint
        func atMostThree() -> Bool { count <= 3 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

// MARK: - DSL helpers

@Test func dslHelperMatchesSourceFrontend() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let doubled = Helper(
            "doubled", Param<Int>("value", unlabeled: true)
        ) { value in
            value * 2
        }
        let capped = Helper(
            "capped", Param<Int>("value", unlabeled: true),
            Param<Int>("limit")
        ) { value, limit in
            Conditional(value < limit, then: value, else: limit)
        }
        Action("grow") {
            Guard(count < 3)
            Assign(count, capped(doubled(count + 1), Term(5)))
        }
        Invariant("bounded", count <= 5)
    }
    let source = """
        var count = 0
        func doubled(_ value: Int) -> Int { value * 2 }
        func capped(_ value: Int, limit: Int) -> Int {
            value < limit ? value : limit
        }
        func grow() {
            guard count < 3 else { return }
            count = capped(doubled(count + 1), limit: 5)
        }
        func bounded() -> Bool { count <= 5 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Test func dslHelperReadingStateIsSemanticError() {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let peek = Helper(
            "peek", Param<Int>("value", unlabeled: true)
        ) { value in
            value + count
        }
        Action("increment") {
            Assign(count, peek(count))
        }
        Invariant("small", count < 3)
    }
    #expect(throws: TLAError.self) {
        try check(model, moduleName: "Counter", maxStates: 100)
    }
}

@Test func dslBoolHelperWithParametersMatchesSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let isSmall = Helper(
            "isSmall", Param<Int>("value", unlabeled: true)
        ) { value in
            value < 3
        }
        Action("increment") {
            Guard(isSmall(count))
            Assign(count, count + 1)
        }
        Invariant("bounded", count <= 3)
    }
    let source = """
        var count = 0
        func isSmall(_ value: Int) -> Bool { value < 3 }
        func increment() {
            guard isSmall(count) else { return }
            count += 1
        }
        func bounded() -> Bool { count <= 3 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

// MARK: - DSL wider arity, switch, for-in

@Test func dslSixParameterActionMatchesSource() throws {
    let model = TLAModel {
        let total = Var("total", initial: 0)
        Action(
            "add",
            Param<Int>("a"), Param<Int>("b"), Param<Int>("c"),
            Param<Int>("d"), Param<Int>("e"), Param<Int>("f")
        ) { a, b, c, d, e, f in
            Guard(a == 1 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0)
            Guard(total < 3)
            Assign(total, total + a)
        }
        Invariant("small", total < 3)
    }
    let source = """
        var total = 0
        func add(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int) {
            guard a == 1 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0
            else { return }
            guard total < 3 else { return }
            total += a
        }
        func small() -> Bool { total < 3 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Test func dslSwitchMatchesSourceFrontend() throws {
    let model = TLAModel {
        let phase = Var("phase", initial: S34Phase.idle)
        let ticks = Var("ticks", initial: 0)
        Action("step") {
            Switch(phase.term) {
                Case(Term(S34Phase.idle)) {
                    Assign(phase, .running)
                }
                Case(Term(S34Phase.running)) {
                    Assign(ticks, ticks + 1)
                    Assign(phase, .done)
                }
                Case(Term(S34Phase.done)) {
                    Assign(ticks, ticks + 10)
                }
            }
        }
        Invariant("small", ticks < 10)
    }
    let source = """
        enum S34Phase { case idle, running, done }
        var phase: S34Phase = .idle
        var ticks = 0
        func step() {
            switch phase {
            case .idle:
                phase = .running
            case .running:
                ticks += 1
                phase = .done
            case .done:
                ticks += 10
            }
        }
        func small() -> Bool { ticks < 10 }
        """
    #expect(
        try compile(model, moduleName: "Phase")
            == compile(source: source, moduleName: "Phase")
    )
    #expect(
        try check(model, moduleName: "Phase", maxStates: 100)
            == check(source: source, moduleName: "Phase", maxStates: 100)
    )
}

@Test func dslSwitchDefaultMatchesSourceFrontend() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let label = Var("label", initial: "none")
        Action("classify") {
            Switch(count.term) {
                Case(Term(0)) {
                    Assign(label, "zero")
                }
                Case(Term(1), Term(2)) {
                    Assign(label, "small")
                }
                DefaultCase {
                    Assign(label, "big")
                }
            }
            Assign(count, count + 1)
        }
        Invariant("neverBig", label != "big")
    }
    let source = """
        var count = 0
        var label = "none"
        func classify() {
            switch count {
            case 0:
                label = "zero"
            case 1, 2:
                label = "small"
            default:
                label = "big"
            }
            count += 1
        }
        func neverBig() -> Bool { label != "big" }
        """
    #expect(
        try compile(model, moduleName: "Classify")
            == compile(source: source, moduleName: "Classify")
    )
    #expect(
        try check(model, moduleName: "Classify", maxStates: 100)
            == check(source: source, moduleName: "Classify", maxStates: 100)
    )
}

@Test func dslForEachAllCasesMatchesSourceFrontend() throws {
    let model = TLAModel {
        let balances = Var(
            "balances", initial: [S34Account.alice: 1, .bob: 1])
        let total = Var("total", initial: 0)
        Declare(balances)
        Declare(total)
        Action("sum") {
            Guard(total == 0)
            ForEach("account", in: AllCases(S34Account.self)) { account in
                Assign(total, total + balances[account])
            }
        }
        Invariant("bounded", total <= 2)
    }
    let source = """
        enum S34Account { case alice, bob }
        var balances: [S34Account: Int] = [.alice: 1, .bob: 1]
        var total = 0
        func sum() {
            guard total == 0 else { return }
            for account in S34Account.allCases {
                total += balances[account]
            }
        }
        func bounded() -> Bool { total <= 2 }
        """
    #expect(
        try compile(model, moduleName: "Bank")
            == compile(source: source, moduleName: "Bank")
    )
    #expect(
        try check(model, moduleName: "Bank", maxStates: 100)
            == check(source: source, moduleName: "Bank", maxStates: 100)
    )
}

@Test func dslForEachRangeAndSetMatchesSourceFrontend() throws {
    let model = TLAModel {
        let pending = Var("pending", initial: Set<S34Account>([.alice, .bob]))
        let total = Var("total", initial: 0)
        Declare(pending)
        Declare(total)
        Action("count") {
            Guard(total == 0)
            ForEach("step", in: 1...2) { step in
                Assign(total, total + step)
            }
            ForEach("account", in: pending.term) { _ in
                Assign(total, total + 1)
            }
        }
        Invariant("bounded", total <= 5)
    }
    let source = """
        enum S34Account { case alice, bob }
        var pending: Set<S34Account> = [.alice, .bob]
        var total = 0
        func count() {
            guard total == 0 else { return }
            for step in 1...2 {
                total += step
            }
            for account in pending {
                total += 1
            }
        }
        func bounded() -> Bool { total <= 5 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

// MARK: - Macros

@Model
private struct S34MacroCounter {
    var count = 0

    mutating func step(by amount: Int) {
        guard amount == 1 || amount == 2 else { return }
        if count < 4 { count += amount }
    }

    mutating func reset() {
        guard count == 5 else { return }
        count = 0
    }

    @Always
    func neverDecreases(before: BeforeState) -> Bool {
        count >= before.count
    }
}

@Test func macroAlwaysMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        func step(by amount: Int) {
            guard amount == 1 || amount == 2 else { return }
            if count < 4 { count += amount }
        }
        func reset() {
            guard count == 5 else { return }
            count = 0
        }
        /// @always
        func neverDecreases(before: (count: Int)) -> Bool {
            count >= before.count
        }
        """
    #expect(
        try compile(S34MacroCounter.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(S34MacroCounter.tlaModel, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Model
private struct S34MacroSmallStep {
    var count = 0

    mutating func jump(delta: Int) {
        guard delta > 0 && count + delta <= 5 else { return }
        count += delta
    }

    @ActionConstraint
    func smallStep(before: BeforeState) -> Bool {
        count - before.count <= 1
    }

    func maxFive() -> Bool { count <= 5 }
}

@Test func macroActionConstraintMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        func jump(delta: Int) {
            guard delta > 0 && count + delta <= 5 else { return }
            count += delta
        }
        /// @actionConstraint
        func smallStep(before: (count: Int)) -> Bool {
            count - before.count <= 1
        }
        func maxFive() -> Bool { count <= 5 }
        """
    #expect(
        try compile(S34MacroSmallStep.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    let result = try check(
        S34MacroSmallStep.tlaModel, moduleName: "Counter", maxStates: 100)
    #expect(result == .noViolationExhausted(exploredStates: 6))
    #expect(
        result == (try check(source: source, moduleName: "Counter", maxStates: 100))
    )
}

@Model
private struct S34MacroHelper {
    var count = 0

    func doubled(_ value: Int) -> Int { value * 2 }

    func capped(_ value: Int, limit: Int) -> Int {
        value < limit ? value : limit
    }

    mutating func grow() {
        guard count < 3 else { return }
        count = capped(doubled(count + 1), limit: 5)
    }

    func bounded() -> Bool { count <= 5 }
}

@Test func macroHelperMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        func doubled(_ value: Int) -> Int { value * 2 }
        func capped(_ value: Int, limit: Int) -> Int {
            value < limit ? value : limit
        }
        func grow() {
            guard count < 3 else { return }
            count = capped(doubled(count + 1), limit: 5)
        }
        func bounded() -> Bool { count <= 5 }
        """
    #expect(
        try compile(S34MacroHelper.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(S34MacroHelper.tlaModel, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Model
private struct S34MacroWide {
    var total = 0

    mutating func add(
        a: Int, b: Int, c: Int, d: Int, e: Int, f: Int
    ) {
        guard a == 1 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0
        else { return }
        guard total < 3 else { return }
        total += a
    }

    func small() -> Bool { total < 3 }
}

@Test func macroSixParameterActionMatchesSource() throws {
    let source = """
        var total = 0
        func add(a: Int, b: Int, c: Int, d: Int, e: Int, f: Int) {
            guard a == 1 && b == 0 && c == 0 && d == 0 && e == 0 && f == 0
            else { return }
            guard total < 3 else { return }
            total += a
        }
        func small() -> Bool { total < 3 }
        """
    #expect(
        try compile(S34MacroWide.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(S34MacroWide.tlaModel, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@ModelEnum
private enum S34MacroPhase { case idle, running, done }

@Model
private struct S34MacroSwitch {
    var phase: S34MacroPhase = .idle
    var ticks = 0

    mutating func step() {
        switch phase {
        case .idle:
            phase = .running
        case .running:
            ticks += 1
            phase = .done
        case .done:
            ticks += 10
        }
    }

    func small() -> Bool { ticks < 10 }
}

@Test func macroSwitchMatchesSourceFrontend() throws {
    let source = """
        enum S34MacroPhase { case idle, running, done }
        var phase: S34MacroPhase = .idle
        var ticks = 0
        func step() {
            switch phase {
            case .idle:
                phase = .running
            case .running:
                ticks += 1
                phase = .done
            case .done:
                ticks += 10
            }
        }
        func small() -> Bool { ticks < 10 }
        """
    #expect(
        try compile(S34MacroSwitch.tlaModel, moduleName: "Phase")
            == compile(source: source, moduleName: "Phase")
    )
    #expect(
        try check(S34MacroSwitch.tlaModel, moduleName: "Phase", maxStates: 100)
            == check(source: source, moduleName: "Phase", maxStates: 100)
    )
}

@ModelEnum
private enum S34MacroAccount { case alice, bob }

@Model
private struct S34MacroFor {
    var balances: [S34MacroAccount: Int] = [.alice: 1, .bob: 1]
    var pending: Set<S34MacroAccount> = [.alice, .bob]
    var total = 0

    mutating func sum() {
        guard total == 0 else { return }
        for account in S34MacroAccount.allCases {
            total += balances[account, default: 0]
        }
        for step in 1...2 {
            total += step
        }
        for _ in pending {
            total += 1
        }
    }

    func bounded() -> Bool { total <= 7 }
}

@Test func macroForInMatchesSourceFrontend() throws {
    let source = """
        enum S34MacroAccount { case alice, bob }
        var balances: [S34MacroAccount: Int] = [.alice: 1, .bob: 1]
        var pending: Set<S34MacroAccount> = [.alice, .bob]
        var total = 0
        func sum() {
            guard total == 0 else { return }
            for account in S34MacroAccount.allCases {
                total += balances[account]
            }
            for step in 1...2 {
                total += step
            }
            for account in pending {
                total += 1
            }
        }
        func bounded() -> Bool { total <= 7 }
        """
    #expect(
        try compile(S34MacroFor.tlaModel, moduleName: "Bank")
            == compile(source: source, moduleName: "Bank")
    )
    #expect(
        try check(S34MacroFor.tlaModel, moduleName: "Bank", maxStates: 100)
            == check(source: source, moduleName: "Bank", maxStates: 100)
    )
}

@Test func dslHelperThreeAndFourParametersMatchSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let sum3 = Helper(
            "sum3", Param<Int>("a", unlabeled: true),
            Param<Int>("b", unlabeled: true),
            Param<Int>("c", unlabeled: true)
        ) { a, b, c in
            a + b + c
        }
        let sum4 = Helper(
            "sum4", Param<Int>("a", unlabeled: true),
            Param<Int>("b", unlabeled: true),
            Param<Int>("c", unlabeled: true),
            Param<Int>("d", unlabeled: true)
        ) { a, b, c, d in
            sum3(a, b, c) + d
        }
        Action("grow") {
            Guard(count < 2)
            Assign(count, sum4(count, Term(1), Term(0), Term(0)))
        }
        Invariant("bounded", count <= 2)
    }
    let source = """
        var count = 0
        func sum3(_ a: Int, _ b: Int, _ c: Int) -> Int { a + b + c }
        func sum4(_ a: Int, _ b: Int, _ c: Int, _ d: Int) -> Int {
            sum3(a, b, c) + d
        }
        func grow() {
            guard count < 2 else { return }
            count = sum4(count, 1, 0, 0)
        }
        func bounded() -> Bool { count <= 2 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Test func dslEightParameterActionMatchesSource() throws {
    // Eight Int parameters would exceed the analyser's argument
    // combination limit (7^8); Bool parameters stay inside it.
    let model = TLAModel {
        let total = Var("total", initial: 0)
        Action(
            "add",
            Param<Bool>("a"), Param<Bool>("b"), Param<Bool>("c"),
            Param<Bool>("d"), Param<Bool>("e"), Param<Bool>("f"),
            Param<Bool>("g"), Param<Bool>("h")
        ) { a, b, c, d, e, f, g, h in
            Guard(total < 3 && a && !b && !c && !d && !e && !f && !g && !h)
            Assign(total, total + 1)
        }
        Invariant("small", total < 3)
    }
    let source = """
        var total = 0
        func add(
            a: Bool, b: Bool, c: Bool, d: Bool,
            e: Bool, f: Bool, g: Bool, h: Bool
        ) {
            guard total < 3 && a && !b && !c && !d && !e && !f && !g && !h
            else { return }
            total += 1
        }
        func small() -> Bool { total < 3 }
        """
    #expect(
        try compile(model, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(model, moduleName: "Counter", maxStates: 100)
            == check(source: source, moduleName: "Counter", maxStates: 100)
    )
}

@Model
private struct S34MacroClassify {
    var count = 0
    var label = "none"

    mutating func classify() {
        switch count {
        case 0:
            label = "zero"
        case 1, 2:
            label = "small"
        default:
            label = "big"
        }
        count += 1
    }

    func neverBig() -> Bool { label != "big" }
}

@Test func macroSwitchDefaultMatchesSourceFrontend() throws {
    let source = """
        var count = 0
        var label = "none"
        func classify() {
            switch count {
            case 0:
                label = "zero"
            case 1, 2:
                label = "small"
            default:
                label = "big"
            }
            count += 1
        }
        func neverBig() -> Bool { label != "big" }
        """
    #expect(
        try compile(S34MacroClassify.tlaModel, moduleName: "Classify")
            == compile(source: source, moduleName: "Classify")
    )
    #expect(
        try check(S34MacroClassify.tlaModel, moduleName: "Classify", maxStates: 100)
            == check(source: source, moduleName: "Classify", maxStates: 100)
    )
}
