import Testing
@testable import TLASwift

/// Slice 151: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- retain/release
/// about 25% combined plus the deinit slow path,
/// EXCEPT evaluation 66% inclusive; GameOfLife
/// N=3 repeated -- retain/release about 37%
/// combined. Both models repeat two-plain-binder
/// forms per successor (MCCRDT's `\A n, o \in
/// Node` invariants and `{counter[n][o] : n, o
/// \in Node}`, GameOfLife's `Pos` set-builder),
/// and the general multi-binder paths allocated
/// binding-token arrays and recursed through a
/// capturing closure per binder node. These tests
/// pin the semantics a direct two-binder loop must
/// keep: binder order and short-circuiting, an
/// empty domain (the second domain still
/// evaluates), domains evaluated
/// before either binder binds, shadowing restored
/// after (also on a throw), and the tuple-binder
/// fallback beside a plain binder.
struct Slice151Tests {
    private func expectExhausted(
        _ module: String, states: Int
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    private func expectCrash(
        _ module: String, containing fragment: String
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, gave \(result)")
            return
        }
        #expect(
            crash.message.contains(fragment),
            "message was \(crash.message)")
    }

    @Test func twoBinderQuantifiers() throws {
        try expectExhausted(
            """
            ---- MODULE TwoQuant ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\\A n, o \\in {1, 2} : n + o >= 2)
                /\\ (\\E n, o \\in {1, 2} : n * 10 + o = 21)
                /\\ ~(\\A n, o \\in {1, 2} : n + o > 2)
                /\\ ~(\\E n, o \\in {1, 2} : n + o > 4)
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func twoBinderQuantifierShortCircuits() throws {
        // The deciding combination comes before the
        // one whose body would fail, in binder order
        // (first binder slowest), for both quantifiers.
        // (Slice 155 rewrote the first body: it used
        // 1 \div (n - 2), whose negative divisor TLC
        // now rejects before the deciding rows.)
        try expectExhausted(
            """
            ---- MODULE TwoQuantShort ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ ~(\\A n, o \\in {1, 2} :
                        n + o > 2
                            \\/ -(1 \\div (2 - n)) > 0)
                /\\ (\\E n, o \\in {1, 2} :
                        n + o = 2
                            \\/ 1 \\div (n - 1) > 0)
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func twoBinderEmptyDomain() throws {
        try expectExhausted(
            """
            ---- MODULE TwoEmpty ----
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\\A n \\in {}, o \\in {1} : FALSE)
                /\\ ~(\\E n \\in {1}, o \\in {} : TRUE)
                /\\ {n + o : n \\in {}, o \\in {1}} = {}
                /\\ [n \\in {}, o \\in {1} |-> n]
                        = [x \\in {} |-> x]
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func twoBinderSetBuilderAndConstructor() throws {
        try expectExhausted(
            """
            ---- MODULE TwoBuild ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ {n * 10 + o : n, o \\in {1, 2}}
                        = {11, 12, 21, 22}
                /\\ {IF n < o THEN n * 10 + o ELSE 0 :
                        n, o \\in {1, 2, 3}}
                        = {0, 12, 13, 23}
                /\\ [n, o \\in {1, 2} |-> n * 10 + o]
                        [<<2, 1>>] = 21
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func secondDomainEvaluatesWhenFirstEmpty() throws {
        // Domains evaluate up front in binder order:
        // an empty first domain does not skip the
        // second domain's failure.
        try expectCrash(
            """
            ---- MODULE TwoDomainFail ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                \\A n \\in {}, o \\in {1 \\div 0} : TRUE
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "div")
    }

    @Test func domainsEvaluateBeforeBinding() throws {
        // Both domains read the outer `n`, not the
        // first binder's element: the second domain
        // is {100} either way only if it is read
        // before `n` binds to 1 or 2 (it would be
        // {1} or {2} under the binder).
        try expectExhausted(
            """
            ---- MODULE TwoDomain ----
            EXTENDS Integers
            VARIABLE g
            n == 100
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                {o : n \\in {1, 2}, o \\in {n}} = {100}
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func binderShadowingRestored() throws {
        // After the quantifier, the state variable
        // of the binder's name reads as itself.
        try expectExhausted(
            """
            ---- MODULE TwoRestore ----
            EXTENDS Integers
            VARIABLE n
            Init == n = 7
            Next == UNCHANGED n
            TypeOK ==
                /\\ (\\A n, o \\in {1, 2} : n + o <= 4)
                /\\ n = 7
                /\\ {n + o : n, o \\in {1, 2}} = {2, 3, 4}
                /\\ n = 7
            Spec == Init /\\ [][Next]_n
            ====
            """, states: 1)
    }

    @Test func tupleBinderBesidePlainBinder() throws {
        try expectExhausted(
            """
            ---- MODULE TwoTuple ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                /\\ (\\A <<x, y>> \\in {<<1, 2>>, <<3, 4>>},
                        o \\in {10} : x + y + o >= 13)
                /\\ {x + o : <<x, y>> \\in {<<1, 2>>},
                        o \\in {10}} = {11}
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func twoBinderBodyFailurePropagates() throws {
        try expectCrash(
            """
            ---- MODULE TwoFail ----
            EXTENDS Integers
            VARIABLE g
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                \\A n, o \\in {1, 2} : 1 \\div (n - 1) > 0
            Spec == Init /\\ [][Next]_g
            ====
            """, containing: "div")
    }
}
