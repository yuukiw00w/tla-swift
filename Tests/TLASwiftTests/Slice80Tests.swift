import Foundation
import Testing
@testable import TLASwift
import TLASwiftMacros

// Eightieth slice: nested enums. A struct may declare its enum
// inside itself, as real Swift code does, instead of beside it:
// the source frontend accepts the declaration in the struct and
// both the plain (`Phase`) and qualified (`Job.Phase`) spellings
// of the type and its cases, the macros frontend accepts a
// `@ModelEnum` nested enum in a `@Model` struct, and the DSL
// takes the nested type directly. The IR names enums flatly, so
// all three spellings of the same model generate byte-identical
// TLA+ and identical check results; a name collision with a
// top-level enum is a duplicate declaration, as the flat name
// is the identity.

private let nestedJobSource = """
    struct Job {
        enum Phase { case idle, running, done }
        var phase: Phase = .idle
        var seen: Set<Phase> = []
        mutating func start() {
            guard phase == .idle else { return }
            phase = Phase.running
            seen.insert(phase)
        }
        mutating func finish(to: Job.Phase) {
            guard phase == .running else { return }
            phase = to
        }
        func known() -> Bool {
            phase == .idle || phase == Job.Phase.running
                || phase == Self.Phase.done
        }
    }
    """

@Test func sourceNestedEnumMatchesTopLevelEnum() throws {
    let topLevel = """
        enum Phase { case idle, running, done }
        var phase: Phase = .idle
        var seen: Set<Phase> = []
        func start() {
            guard phase == .idle else { return }
            phase = Phase.running
            seen.insert(phase)
        }
        func finish(to: Phase) {
            guard phase == .running else { return }
            phase = to
        }
        func known() -> Bool {
            phase == .idle || phase == Phase.running
                || phase == .done
        }
        """
    #expect(
        try compile(source: nestedJobSource, moduleName: "Job")
            == compile(source: topLevel, moduleName: "Job")
    )
    #expect(
        try check(source: nestedJobSource, moduleName: "Job", maxStates: 100)
            == check(source: topLevel, moduleName: "Job", maxStates: 100)
    )
}

private struct S80Holder {
    enum Phase: ModelEnum { case idle, running, done }
}

@Test func dslNestedEnumMatchesSource() throws {
    let model = TLAModel {
        let phase = Var<S80Holder.Phase>("phase", initial: .idle)
        let seen = Var<Set<S80Holder.Phase>>("seen", initial: [])
        Action("start") {
            Guard(phase == Term(.idle))
            Assign(phase, Term(.running))
            Insert(seen, phase.term)
        }
        Action("finish", Param<S80Holder.Phase>("to")) { to in
            Guard(phase == Term(.running))
            Assign(phase, to)
        }
        Invariant(
            "known",
            phase == Term(.idle) || phase == Term(.running)
                || phase == Term(.done))
    }
    #expect(
        try compile(model, moduleName: "Job")
            == compile(source: nestedJobSource, moduleName: "Job")
    )
    #expect(
        try check(model, moduleName: "Job", maxStates: 100)
            == check(source: nestedJobSource, moduleName: "Job", maxStates: 100)
    )
}

@Model
private struct S80MacroJob {
    @ModelEnum
    enum Phase { case idle, running, done }

    var phase: Phase = .idle
    var seen: Set<Phase> = []

    mutating func start() {
        guard phase == .idle else { return }
        phase = Phase.running
        seen.insert(phase)
    }

    mutating func finish(to: S80MacroJob.Phase) {
        guard phase == .running else { return }
        phase = to
    }

    func known() -> Bool {
        phase == .idle || phase == S80MacroJob.Phase.running
            || phase == Self.Phase.done
    }
}

@Test func macroNestedEnumMatchesSource() throws {
    #expect(
        try compile(S80MacroJob.tlaModel, moduleName: "Job")
            == compile(source: nestedJobSource, moduleName: "Job")
    )
    #expect(
        try check(S80MacroJob.tlaModel, moduleName: "Job", maxStates: 100)
            == check(source: nestedJobSource, moduleName: "Job", maxStates: 100)
    )
}

@Test func sourceNestedEnumSwitchAllCasesAndCollections() throws {
    let source = """
        struct Queue {
            enum Item { case a, b }
            var current: Queue.Item = .a
            var byItem: [Item: Int] = [.a: 0, .b: 0]
            var history: [Queue.Item] = []
            var maybe: Self.Item? = nil
            var picked = 0
            mutating func pick(item: Queue.Item) {
                guard history.count < 2 else { return }
                switch item {
                case .a:
                    picked = 1
                case Queue.Item.b:
                    picked = 2
                }
                current = item
                history.append(item)
                maybe = item
            }
            mutating func sweep() {
                guard picked == 0 else { return }
                for item in Queue.Item.allCases {
                    byItem[item] += 1
                }
                picked = Item.allCases.count
            }
            func bounded() -> Bool { picked <= 2 }
        }
        """
    let result = try check(source: source, moduleName: "Queue", maxStates: 1_000)
    guard case .noViolationExhausted = result else {
        Issue.record("expected exhaustion, got \(result)")
        return
    }
    let tla = try compile(source: source, moduleName: "Queue")
    // `Item.allCases.count` is the array's length, not the
    // array itself.
    #expect(tla.contains("picked' = Len(<<\"a\", \"b\">>)"))
}

@Model
private struct S80MacroQueue {
    @ModelEnum
    enum Item { case a, b }

    var current: Item = .a
    var picked = 0

    mutating func pick(item: S80MacroQueue.Item) {
        switch item {
        case .a:
            picked = 1
        case .b:
            picked = 2
        }
        current = item
    }

    mutating func sweep() {
        guard picked == 0 else { return }
        for _ in Item.allCases {
            picked += 1
        }
    }

    func bounded() -> Bool { picked <= 2 }
}

@Test func macroNestedEnumSwitchAndAllCasesMatchSource() throws {
    let source = """
        struct Queue {
            enum Item { case a, b }
            var current: Item = .a
            var picked = 0
            mutating func pick(item: Queue.Item) {
                switch item {
                case .a:
                    picked = 1
                case .b:
                    picked = 2
                }
                current = item
            }
            mutating func sweep() {
                guard picked == 0 else { return }
                for _ in Item.allCases {
                    picked += 1
                }
            }
            func bounded() -> Bool { picked <= 2 }
        }
        """
    #expect(
        try compile(S80MacroQueue.tlaModel, moduleName: "Queue")
            == compile(source: source, moduleName: "Queue")
    )
    #expect(
        try check(S80MacroQueue.tlaModel, moduleName: "Queue", maxStates: 100)
            == check(source: source, moduleName: "Queue", maxStates: 100)
    )
}

@Test func sourceNestedSymmetricEnumMatchesTopLevel() throws {
    let nested = """
        struct Users {
            /// @symmetric
            enum User { case u1, u2, u3 }
            var active: Set<User> = []
            mutating func activate(user: Users.User) {
                guard active.count < 3 else { return }
                active.insert(user)
            }
            func maxThree() -> Bool { active.count <= 3 }
        }
        """
    let topLevel = """
        /// @symmetric
        enum User { case u1, u2, u3 }
        var active: Set<User> = []
        func activate(user: User) {
            guard active.count < 3 else { return }
            active.insert(user)
        }
        func maxThree() -> Bool { active.count <= 3 }
        """
    #expect(
        try compile(source: nested, moduleName: "Users")
            == compile(source: topLevel, moduleName: "Users")
    )
    #expect(
        try check(source: nested, moduleName: "Users", maxStates: 100)
            == check(source: topLevel, moduleName: "Users", maxStates: 100)
    )
}

@Model
private struct S80MacroUsers {
    // `@Model(symmetric:)` cannot name a type nested in the
    // struct it annotates, so the tag sits on the enum itself.
    @ModelEnum
    @Symmetric
    enum Phase { case u1, u2, u3 }

    var active: Set<Phase> = []

    mutating func activate(user: Phase) {
        guard active.count < 3 else { return }
        active.insert(user)
    }

    func maxThree() -> Bool { active.count <= 3 }
}

@Test func macroNestedSymmetricEnumMatchesSource() throws {
    // The nested enum is named Phase here, as the DSL holder's
    // is; the source spelling names it the same, so the
    // generated symmetry definition matches byte for byte.
    let source = """
        struct Users {
            /// @symmetric
            enum Phase { case u1, u2, u3 }
            var active: Set<Phase> = []
            mutating func activate(user: Phase) {
                guard active.count < 3 else { return }
                active.insert(user)
            }
            func maxThree() -> Bool { active.count <= 3 }
        }
        """
    #expect(
        try compile(S80MacroUsers.tlaModel, moduleName: "Users")
            == compile(source: source, moduleName: "Users")
    )
    #expect(
        try check(S80MacroUsers.tlaModel, moduleName: "Users", maxStates: 100)
            == check(source: source, moduleName: "Users", maxStates: 100)
    )
}

@Test func nestedEnumExampleExhausts() throws {
    let examples = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent() // TLASwiftTests
        .deletingLastPathComponent() // Tests
        .deletingLastPathComponent() // package root
        .appendingPathComponent("Examples")
        .appendingPathComponent("nested-enum.swift")
    let source = try String(contentsOf: examples, encoding: .utf8)
    #expect(
        try check(source: source, moduleName: "NestedEnum", maxStates: 100)
            == .noViolationExhausted(exploredStates: 3)
    )
}

@Test func nestedEnumErrorsAreSemantic() throws {
    // A nested enum and a top-level enum of the same name are
    // one flat name declared twice.
    #expect(throws: TLAError.self) {
        try compile(source: """
            enum Phase { case idle, done }
            struct Job {
                enum Phase { case idle, running, done }
                var phase: Phase = .idle
            }
            """, moduleName: "Job")
    }
    // Two nested enums of the same name likewise.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                enum Phase { case idle, done }
                enum Phase { case idle, running, done }
                var phase: Phase = .idle
            }
            """, moduleName: "Job")
    }
    // A wrong qualifier does not silently read the nested enum.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                enum Phase { case idle, done }
                var phase: Other.Phase = .idle
            }
            """, moduleName: "Job")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                enum Phase { case idle, done }
                var phase: Phase = .idle
                mutating func finish() { phase = Other.Phase.done }
            }
            """, moduleName: "Job")
    }
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                enum Phase { case idle, done }
                var phase: Phase = .idle
                mutating func finish() { phase = Job.Phase.bogus }
            }
            """, moduleName: "Job")
    }
    // Raw values landed in slice 96, nested enums
    // included, so the nested String-raw enum compiles
    // (this expectation replaces slice 80's error
    // expectation, which the new semantics supersedes);
    // a Double raw type stays a semantic error nested.
    // Associated values landed in slice 94 likewise.
    _ = try compile(source: """
        struct Job {
            enum Phase: String { case idle, done }
            var phase: Phase = .idle
        }
        """, moduleName: "Job")
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                enum Phase: Double { case idle, done }
                var phase: Phase = .idle
            }
            """, moduleName: "Job")
    }
    _ = try compile(source: """
        struct Job {
            enum Phase { case idle, failed(code: Int) }
            var phase: Phase = .failed(code: 1)
        }
        """, moduleName: "Job")
    // A tag other than @symmetric cannot annotate a nested enum.
    #expect(throws: TLAError.self) {
        try compile(source: """
            struct Job {
                /// @fair
                enum Phase { case idle, done }
                var phase: Phase = .idle
            }
            """, moduleName: "Job")
    }
}

// MARK: - Macro expansion and diagnostics

import SwiftSyntaxMacros
import SwiftSyntaxMacrosTestSupport
@testable import TLASwiftMacrosPlugin

private let slice80MacroImplementations: [String: Macro.Type] = [
    "Model": ModelMacro.self,
    "ModelEnum": ModelEnumMacro.self,
    "Fair": TagMacro.self,
    "Bounded": TagMacro.self,
    "Symmetric": TagMacro.self,
]

@Test func macroNestedEnumWithoutModelEnumIsDiagnosed() {
    assertMacroExpansion(
        """
        @Model
        struct Job {
            enum Phase {
                case idle, done
            }
            var phase: Phase = .idle
        }
        """,
        expandedSource: """
        struct Job {
            enum Phase {
                case idle, done
            }
            var phase: Phase = .idle
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "nested enum 'Phase' needs '@ModelEnum' so "
                    + "it conforms to ModelEnum, as a top-level "
                    + "model enum does",
                line: 3, column: 5
            )
        ],
        macros: slice80MacroImplementations
    )
}

// String/Int raw values landed in the ninety-sixth
// slice; a Double raw type is still diagnosed.
@Test func macroNestedEnumRawValueIsDiagnosed() {
    assertMacroExpansion(
        """
        @Model
        struct Job {
            @ModelEnum
            enum Phase: Double {
                case idle, done
            }
            var phase: Phase = .idle
        }
        """,
        expandedSource: """
        struct Job {
            enum Phase: Double {
                case idle, done
            }
            var phase: Phase = .idle

            static var tlaModel: TLASwift.TLAModel {
                TLASwift.TLAModel {
                    let phase = TLASwift.Var<Phase>("phase", initial: .idle, line: 2)
                    TLASwift.Declare(phase)
                }
            }
        }
        """,
        diagnostics: [
            DiagnosticSpec(
                message: "enum 'Phase' has raw type 'Double'; "
                    + "only Int and String raw values are supported",
                // The extension macro's declaration syntax has
                // the attribute stripped, shifting its lines.
                line: 3, column: 5
            )
        ],
        macros: slice80MacroImplementations
    )
}
