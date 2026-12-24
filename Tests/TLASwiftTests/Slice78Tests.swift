import Testing
@testable import TLASwift
import TLASwiftMacros

// Seventy-eighth slice: frontend parity audit. The source
// frontend could spell collection literals built from terms,
// optional promotion, constant/initial expressions, a record
// view, and predicate tags on a computed Bool; the DSL and
// macros could not (and macro predicate tags on a computed
// property were silently ignored). Each filled gap is pinned
// by byte-identical TLA+ and identical check results.

@ModelEnum
private enum S78Account { case alice, bob }

private let s78Source = """
    enum S78Account { case alice, bob }
    let limit = 1 + 1
    var count = limit
    var queue: [Int] = []
    var seen: Set<Int> = []
    var balances: [S78Account: Int] = [.alice: 1, .bob: 1]
    var pending: Int? = nil
    func reset(amount: Int) {
        queue = [amount, amount + 1]
        seen = [amount, 3]
        balances = [.alice: amount, .bob: 0]
        pending = amount
    }
    func small() -> Bool { count <= limit && queue.count <= 2 }
    """

@Test func dslCollectionLiteralsAndInitialTermsMatchSource() throws {
    let model = TLAModel {
        let limit = Constant("limit", term: Term(1) + Term(1))
        let count = Var("count", initialTerm: limit.term)
        let queue = Var("queue", initial: [Int]())
        let seen = Var("seen", initial: Set<Int>())
        let balances = Var(
            "balances", initial: [S78Account.alice: 1, .bob: 1])
        let pending = Var<Int?>("pending", initial: nil)
        Declare(count)
        Declare(queue)
        Declare(seen)
        Declare(balances)
        Declare(pending)
        Action("reset", Param<Int>("amount")) { amount in
            Assign(queue, Term([amount, amount + 1]))
            Assign(seen, Term(setElements: [amount, Term(3)]))
            Assign(
                balances,
                Term(dictionaryEntries: [
                    (Term<S78Account>(.alice), amount),
                    (Term<S78Account>(.bob), Term(0)),
                ]))
            Assign(pending, amount)
        }
        Invariant("small", count <= limit && queue.count <= 2)
    }
    #expect(
        try compile(model, moduleName: "Reset")
            == compile(source: s78Source, moduleName: "Reset"))
    #expect(
        try check(model, moduleName: "Reset", maxStates: 100)
            == check(source: s78Source, moduleName: "Reset", maxStates: 100))
}

@Model
private struct S78MacroReset {
    let limit = 1 + 1
    var count = 2
    var queue: [Int] = []
    var seen: Set<Int> = []
    var balances: [S78Account: Int] = [.alice: 1, .bob: 1]
    var pending: Int? = nil

    mutating func reset(amount: Int) {
        queue = [amount, amount + 1]
        seen = [amount, 3]
        balances = [.alice: amount, .bob: 0]
        pending = amount
    }

    func small() -> Bool { count <= limit && queue.count <= 2 }
}

@Test func macroCollectionLiteralsMatchSource() throws {
    // A stored property's initial value cannot read another
    // member in real Swift, so `count` starts at the literal
    // the source spelling reaches through `limit`; the
    // constant expression itself is the model's.
    let source = s78Source.replacingOccurrences(
        of: "var count = limit", with: "var count = 2")
    #expect(
        try compile(S78MacroReset.tlaModel, moduleName: "Reset")
            == compile(source: source, moduleName: "Reset"))
    #expect(
        try check(S78MacroReset.tlaModel, moduleName: "Reset", maxStates: 100)
            == check(source: source, moduleName: "Reset", maxStates: 100))
}

@Test func dslRecordViewMatchesSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let nonce = Var("nonce", initial: false)
        Action("commit", Param<Bool>("flag")) { flag in
            Guard(count < 2)
            Assign(count, count + 1)
            Assign(nonce, flag)
        }
        View("view", fields: [MappingField("count", count)])
        Invariant("bounded", count <= 2)
    }
    let source = """
        struct M {
            var count = 0
            var nonce = false
            mutating func commit(flag: Bool) {
                guard count < 2 else { return }
                count += 1
                nonce = flag
            }
            /// @view
            var view: [String: Any] { ["count": count] }
            func bounded() -> Bool { count <= 2 }
        }
        """
    #expect(
        try compile(model, moduleName: "ViewNonce")
            == compile(source: source, moduleName: "ViewNonce"))
    #expect(
        try check(model, moduleName: "ViewNonce", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3))
}

@Model
private struct S78MacroRecordView {
    var count = 0
    var nonce = false

    mutating func commit(flag: Bool) {
        guard count < 2 else { return }
        count += 1
        nonce = flag
    }

    @View
    var view: [String: Any] { ["count": count] }

    func bounded() -> Bool { count <= 2 }
}

@Test func macroRecordViewMatchesSource() throws {
    let source = """
        struct M {
            var count = 0
            var nonce = false
            mutating func commit(flag: Bool) {
                guard count < 2 else { return }
                count += 1
                nonce = flag
            }
            /// @view
            var view: [String: Any] { ["count": count] }
            func bounded() -> Bool { count <= 2 }
        }
        """
    #expect(
        try compile(S78MacroRecordView.tlaModel, moduleName: "ViewNonce")
            == compile(source: source, moduleName: "ViewNonce"))
    #expect(
        try check(
            S78MacroRecordView.tlaModel, moduleName: "ViewNonce",
            maxStates: 100)
            == .noViolationExhausted(exploredStates: 3))
}

@Model
private struct S78MacroComputedTags {
    var count = 0

    @Fair
    mutating func inc() {
        guard count < 2 else { return }
        count += 1
    }

    @Invariant
    var small: Bool { count <= 2 }

    @Eventually
    var done: Bool { count >= 2 }

    @Constraint
    var nonnegative: Bool { count >= 0 }
}

@Test func macroComputedPredicateTagsMatchSource() throws {
    let source = """
        struct M {
            var count = 0
            /// @fair
            mutating func inc() {
                guard count < 2 else { return }
                count += 1
            }
            /// @invariant
            var small: Bool { count <= 2 }
            /// @eventually
            var done: Bool { count >= 2 }
            /// @constraint
            var nonnegative: Bool { count >= 0 }
        }
        """
    // The macro's @Invariant on the computed property is the
    // source frontend's @invariant on the same property.
    let macroTLA = try compile(
        S78MacroComputedTags.tlaModel, moduleName: "ComputedTags")
    #expect(macroTLA.contains("small == count <= 2"))
    #expect(macroTLA.contains("doneProperty == <>done"))
    #expect(macroTLA.contains("CONSTRAINT nonnegative"))
    #expect(
        try check(
            S78MacroComputedTags.tlaModel, moduleName: "ComputedTags",
            maxStates: 100)
            == check(source: source, moduleName: "ComputedTags", maxStates: 100))
}

@Test func dslLintMatchesSourceLint() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let unused = Var("unused", initial: 0)
        Declare(unused)
        Action("inc") {
            Assign(count, count + 1)
        }
        Invariant("small", count < 3)
    }
    let source = """
        var count = 0
        var unused = 0
        func inc() { count += 1 }
        func small() -> Bool { count < 3 }
        """
    #expect(
        try lint(model, moduleName: "Lint").map(\.rule)
            == lint(source: source, moduleName: "Lint").map(\.rule))
}

@Model
private struct S78MacroBoundedList {
    var balance = 0

    @Bounded("amount", [1, 3])
    mutating func deposit(amount: Int) {
        balance += amount
    }

    func small() -> Bool { balance < 4 }
}

@Test func macroBoundedListNarrowsParameterDomain() throws {
    let tla = try compile(
        S78MacroBoundedList.tlaModel, moduleName: "Deposit")
    #expect(tla.contains("\\E amount \\in {1, 3} : deposit(amount)"))
}

@Model
private struct S78MacroAllCases {
    var total = 0

    mutating func reset() {
        total = S78Account.allCases.count
    }

    func small() -> Bool { total <= 2 }
}

@Test func macroAllCasesExpressionMatchesSource() throws {
    let source = """
        enum S78Account { case alice, bob }
        var total = 0
        func reset() { total = S78Account.allCases.count }
        func small() -> Bool { total <= 2 }
        """
    #expect(
        try compile(S78MacroAllCases.tlaModel, moduleName: "AllCases")
            == compile(source: source, moduleName: "AllCases"))
}

// MARK: - Diagnostics for tags in the wrong place

import SwiftSyntaxMacros
import SwiftSyntaxMacrosTestSupport
@testable import TLASwiftMacrosPlugin

// Only @Model itself: the tag peer macros expand to nothing
// and would strip their attributes before @Model reads them,
// which is the opposite of what these diagnostics pin.
private let s78MacroImplementations: [String: Macro.Type] = [
    "Model": ModelMacro.self,
    "ModelEnum": ModelEnumMacro.self,
]

@Test func macroDiagnosesFairOnStoredProperty() {
    assertMacroExpansion(
        """
        @Model
        struct Counter {
            @Fair
            var count = 0
            mutating func increment() {
                count += 1
            }
            func small() -> Bool {
                count < 3
            }
        }
        """,
        expandedSource: """
        struct Counter {
            @Fair
            var count = 0
            mutating func increment() {
                count += 1
            }
            func small() -> Bool {
                count < 3
            }
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "@Fair can only annotate an action; "
                    + "'count' is a stored property",
                line: 3, column: 5
            )
        ],
        macros: s78MacroImplementations
    )
}

@Test func macroDiagnosesAlwaysOnComputedProperty() {
    assertMacroExpansion(
        """
        @Model
        struct Counter {
            var count = 0
            @Always
            var small: Bool { count < 3 }
            mutating func increment() {
                count += 1
            }
        }
        """,
        expandedSource: """
        struct Counter {
            var count = 0
            @Always
            var small: Bool { count < 3 }
            mutating func increment() {
                count += 1
            }
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "@Always on 'small' needs the state "
                    + "before the step, which a computed "
                    + "property cannot take; write a method, "
                    + "e.g. 'func small(before: BeforeState) "
                    + "-> Bool'",
                line: 4, column: 5
            )
        ],
        macros: s78MacroImplementations
    )
}

@Model
private struct S78MacroLiteralEquality {
    var seen: Set<Int> = []
    var balances: [S78Account: Int] = [.alice: 1, .bob: 1]

    mutating func reset() {
        seen = [1, 3]
    }

    func isReset(_ values: Set<Int>) -> Bool {
        values == [1, 3]
    }

    func small() -> Bool {
        seen == [1, 3]
            && balances == [.alice: 1, .bob: 1]
            && isReset(seen)
    }
}

@Test func macroLiteralEqualityAndHelperArgumentMatchSource() throws {
    let source = """
        enum S78Account { case alice, bob }
        var seen: Set<Int> = []
        var balances: [S78Account: Int] = [.alice: 1, .bob: 1]
        func reset() { seen = [1, 3] }
        func isReset(_ values: Set<Int>) -> Bool { values == [1, 3] }
        func small() -> Bool {
            seen == [1, 3]
                && balances == [.alice: 1, .bob: 1]
                && isReset(seen)
        }
        """
    #expect(
        try compile(S78MacroLiteralEquality.tlaModel, moduleName: "Eq")
            == compile(source: source, moduleName: "Eq"))
}

@Test func dslDerivedPredicateTagsMatchSource() throws {
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let small = Derived("small", count <= 2)
        let done = Derived("done", count >= 2)
        let nonnegative = Derived("nonnegative", count >= 0)
        Declare(count)
        Action("inc", fairness: .weak) {
            Guard(count < 2)
            Assign(count, count + 1)
        }
        Invariant(small)
        Eventually(done)
        Constraint(nonnegative)
    }
    let source = """
        struct M {
            var count = 0
            /// @fair
            mutating func inc() {
                guard count < 2 else { return }
                count += 1
            }
            /// @invariant
            var small: Bool { count <= 2 }
            /// @eventually
            var done: Bool { count >= 2 }
            /// @constraint
            var nonnegative: Bool { count >= 0 }
        }
        """
    #expect(
        try compile(model, moduleName: "ComputedTags")
            == compile(source: source, moduleName: "ComputedTags"))
    #expect(
        try check(model, moduleName: "ComputedTags", maxStates: 100)
            == check(source: source, moduleName: "ComputedTags", maxStates: 100))
}
