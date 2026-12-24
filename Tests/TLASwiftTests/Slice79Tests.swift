import Testing
@testable import TLASwift
import TLASwiftMacros

// Seventy-ninth slice: helper/action arity. The DSL spelled
// arity with overloads (helpers one to four parameters, actions
// up to eight) and the macros diagnosed past those caps, while
// the source frontend has no cap. Parameter packs spell any
// arity in one declaration, so the caps are gone; the
// analyser's argument-combination limit (1,000,000) is the only
// remaining bound, common to all three frontends. Each shape is
// pinned by byte-identical TLA+ and identical check results.

@Test func dslHelperAndActionBeyondOldCapsMatchSource() throws {
    // Twelve Bool parameters stay inside the combination limit
    // (2^12); twelve Int parameters would not (7^12).
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let flag = Var("flag", initial: false)
        let sum7 = Helper(
            "sum7", Param<Int>("a", unlabeled: true),
            Param<Int>("b", unlabeled: true),
            Param<Int>("c", unlabeled: true),
            Param<Int>("d", unlabeled: true),
            Param<Int>("e", unlabeled: true),
            Param<Int>("f", unlabeled: true),
            Param<Int>("g", unlabeled: true)
        ) { a, b, c, d, e, f, g in
            a + b + c + d + e + f + g
        }
        Action(
            "set",
            Param<Bool>("a"), Param<Bool>("b"), Param<Bool>("c"),
            Param<Bool>("d"), Param<Bool>("e"), Param<Bool>("f"),
            Param<Bool>("g"), Param<Bool>("h"), Param<Bool>("i"),
            Param<Bool>("j"), Param<Bool>("k"), Param<Bool>("l"),
            fairness: .weak
        ) { a, b, c, d, e, f, g, h, i, j, k, l in
            Guard(
                count < 2 && a && !b && !c && !d && !e && !f && !g
                    && !h && !i && !j && !k)
            Assign(
                count,
                sum7(count, Term(1), Term(0), Term(0), Term(0), Term(0),
                     Term(0)))
            Assign(flag, l)
        }
        Invariant("bounded", count <= 2)
    }
    let source = """
        var count = 0
        var flag = false
        func sum7(
            _ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int,
            _ f: Int, _ g: Int
        ) -> Int { a + b + c + d + e + f + g }
        /// @fair
        func set(
            a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
            g: Bool, h: Bool, i: Bool, j: Bool, k: Bool, l: Bool
        ) {
            guard count < 2 && a && !b && !c && !d && !e && !f && !g
                && !h && !i && !j && !k
            else { return }
            count = sum7(count, 1, 0, 0, 0, 0, 0)
            flag = l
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

@Test func dslDeclaredWideHelperMatchesSource() throws {
    // `Declare` pins a helper no term calls, at any arity, and
    // labels survive the pack spelling.
    let model = TLAModel {
        let count = Var("count", initial: 0)
        let blend = Helper(
            "blend", Param<Int>("base"), Param<Bool>("boost"),
            Param<Int>("step"), Param<String>("tag"),
            Param<Int>("cap"), Param<Bool>("floor")
        ) { base, boost, step, tag, cap, floor in
            base + step + cap
        }
        Declare(blend)
        Action("grow") {
            Guard(count < 2)
            Assign(count, count + 1)
        }
        Invariant("bounded", count <= 2)
    }
    let source = """
        var count = 0
        func blend(
            base: Int, boost: Bool, step: Int, tag: String,
            cap: Int, floor: Bool
        ) -> Int { base + step + cap }
        func grow() {
            guard count < 2 else { return }
            count += 1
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

@Model
private struct S79MacroWide {
    var count = 0
    var flag = false

    func sum6(
        _ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int, _ f: Int
    ) -> Int { a + b + c + d + e + f }

    @Fair
    mutating func set(
        a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
        g: Bool, h: Bool, i: Bool, j: Bool
    ) {
        guard count < 2 && a && !b && !c && !d && !e && !f && !g
            && !h && !i
        else { return }
        count = sum6(count, 1, 0, 0, 0, 0)
        flag = j
    }

    func bounded() -> Bool { count <= 2 }
}

@Test func macroHelperAndActionBeyondOldCapsMatchSource() throws {
    let source = """
        struct M {
            var count = 0
            var flag = false
            func sum6(
                _ a: Int, _ b: Int, _ c: Int, _ d: Int, _ e: Int,
                _ f: Int
            ) -> Int { a + b + c + d + e + f }
            /// @fair
            mutating func set(
                a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool,
                g: Bool, h: Bool, i: Bool, j: Bool
            ) {
                guard count < 2 && a && !b && !c && !d && !e && !f && !g
                    && !h && !i
                else { return }
                count = sum6(count, 1, 0, 0, 0, 0)
                flag = j
            }
            func bounded() -> Bool { count <= 2 }
        }
        """
    #expect(
        try compile(S79MacroWide.tlaModel, moduleName: "Counter")
            == compile(source: source, moduleName: "Counter")
    )
    #expect(
        try check(S79MacroWide.tlaModel, moduleName: "Counter",
                  maxStates: 100)
            == check(source: source, moduleName: "Counter",
                     maxStates: 100)
    )
}
