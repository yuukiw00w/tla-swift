import Foundation
import Testing
@testable import TLASwift

/// The 101st slice: corpus expansion to the public
/// tlaplus/Examples specifications (MIT-licensed; fetched to a
/// temp directory, not vendored). Running the manifest models
/// against their recorded results found shapes real-world
/// specs use that the tla-ts corpus did not: prose before the
/// module header and after `====`, the `\union` / `\intersect`
/// / `\times` operator spellings, a `.cfg` override of a
/// definition (`Sentinel = Sentinel`, the model-value idiom),
/// quantified temporal properties, fairness over a disjunction
/// of actions, TLAPS-style proofs without the `PROOF` keyword,
/// and refinement through an INSTANCE whose variable
/// substitution is primed. Each case below is a small module
/// written for this slice, reduced from those shapes.
struct Slice101Tests {
    private func checkModule(
        _ body: String, config: String
    ) throws -> CheckResult {
        try checkTLA(source: body, config: config)
    }

    @Test func proseBeforeAndAfterModule() throws {
        // Text before `---- MODULE ----` and after `====` is
        // comment in TLA+, whatever characters it contains.
        let result = try checkModule("""
            Some prose about the puzzle.
            See https://example.com/a?b & c for background.
            ---- MODULE Prose ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 0
            Bound == x <= 3
            ====
            Trailing notes & remarks ? /
            THEOREM Whatever == TRUE
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CONSTRAINT Bound
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func unionIntersectTimesSpellings() throws {
        let result = try checkModule("""
            ---- MODULE Spellings ----
            VARIABLE x
            Init == x \\in {1} \\union {2}
            Next == x' \\in {1, 2} \\intersect {2, 3}
            Spec == Init /\\ [][Next]_x
            Pairs == {1, 2} \\times {3}
            Inv == x \\in {1, 2} /\\ <<2, 3>> \\in Pairs
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func cfgOverridesDefinitionWithModelValue() throws {
        // `Sentinel = Sentinel` in the .cfg replaces the
        // CHOOSE definition with an uninterpreted model value,
        // the standard idiom for a value outside a set.
        let result = try checkModule("""
            ---- MODULE Override ----
            CONSTANT N
            Sentinel == CHOOSE c : c \\notin 1..N
            VARIABLE x
            Init == x = Sentinel
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            Inv == x = Sentinel \\/ x = 1
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CONSTANTS
              N = 2
              Sentinel = Sentinel
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func quantifiedTemporalProperty() throws {
        let result = try checkModule("""
            ---- MODULE Quantified ----
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            AllTimes == \\A n \\in 0..2 : []<>(x = n)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY AllTimes\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
        // The same shape with a value that never occurs is a
        // temporal violation, not a parse error.
        let violated = try checkModule("""
            ---- MODULE QuantifiedBad ----
            VARIABLE x
            Init == x = 0
            Next == x' = (x + 1) % 3
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            AllTimes == \\A n \\in 0..3 : []<>(x = n)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY AllTimes\n")
        guard case .temporalViolated = violated else {
            Issue.record("gave \(violated), expected temporal violation")
            return
        }
    }

    @Test func fairnessOverDisjunctionOfActions() throws {
        // SF_vars(Take(p) \/ Release(p)) under a quantifier, the
        // dining-philosophers shape: fairness on the disjunction
        // is weaker than fairness on each action separately.
        let result = try checkModule("""
            ---- MODULE FairDisjunction ----
            EXTENDS Naturals
            VARIABLE x
            Inc == x < 2 /\\ x' = x + 1
            Stay == x = 2 /\\ x' = x
            Init == x = 0
            Next == Inc \\/ Stay
            Spec == Init /\\ [][Next]_x /\\ SF_x(Inc \\/ Stay)
            Done == []<>(x = 2)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Done\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func proofStepsWithoutProofKeyword() throws {
        // TLAPS style: steps follow the theorem directly, with
        // unnamed `<1> USE` and anonymous `<1>.` steps.
        let source = """
            ---- MODULE ProofStyle ----
            EXTENDS Naturals
            CONSTANT N
            ASSUME NAssump == N \\in Nat \\ {0}
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 0
            THEOREM Spec => []Inv
            <1> USE NAssump
            <1>1. Init => Inv
              OBVIOUS
            <1>2. Inv /\\ [Next]_x => Inv'
              OBVIOUS
            <1> QED
              BY <1>1, <1>2
            ====
            """
        let results = try proveTheoremsTLA(
            source: source, config: "CONSTANTS N = 2\n")
        #expect(results.count == 1, "gave \(results)")
        #expect(results.first?.isProved == true, "gave \(results)")
    }

    @Test func instanceRefinementWithPrimedSubstitution() throws {
        // A refinement mapping substitutes an expression for the
        // abstract variable; the abstract Next primes it, which
        // reads the expression in the after state.
        let result = try checkModule("""
            ---- MODULE Concrete ----
            VARIABLE pc, counter, tmp
            vars == <<pc, counter, tmp>>
            ---- MODULE abstract ----
            VARIABLE pc, counter
            avars == <<pc, counter>>
            AInit == pc = "start" /\\ counter = 0
            ANext == pc = "start" /\\ pc' = "done"
                     /\\ counter' = counter + 1
            ASpec == AInit /\\ [][ANext]_avars
            ====
            Init == pc = "start" /\\ counter = 0 /\\ tmp = 0
            Next == \\/ (pc = "start" /\\ pc' = "inc"
                        /\\ UNCHANGED <<counter, tmp>>)
                    \\/ (pc = "inc" /\\ pc' = "done"
                        /\\ counter' = counter + 1 /\\ UNCHANGED tmp)
            Spec == Init /\\ [][Next]_vars
            Mapping == INSTANCE abstract WITH counter <- counter,
                pc <- IF pc = "inc" THEN "start" ELSE pc
            Refinement == Mapping!ASpec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Refinement
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func instanceRefinementWithParameterizedAction() throws {
        // The abstract Next calls a parameterized action
        // definition; the refinement property must expand the
        // call so its primes are rewritten.
        let result = try checkModule("""
            ---- MODULE ConcreteParam ----
            VARIABLE pc, counter, tmp
            vars == <<pc, counter, tmp>>
            ---- MODULE abstract ----
            VARIABLE pc, counter
            avars == <<pc, counter>>
            Trans(from, to) == pc = from /\\ pc' = to
            AInit == pc = "start" /\\ counter = 0
            ANext == Trans("start", "done")
                     /\\ counter' = counter + 1
            ASpec == AInit /\\ [][ANext]_avars
            ====
            Init == pc = "start" /\\ counter = 0 /\\ tmp = 0
            Next == \\/ (pc = "start" /\\ pc' = "inc"
                        /\\ UNCHANGED <<counter, tmp>>)
                    \\/ (pc = "inc" /\\ pc' = "done"
                        /\\ counter' = counter + 1 /\\ UNCHANGED tmp)
            Spec == Init /\\ [][Next]_vars
            Mapping == INSTANCE abstract WITH counter <- counter,
                pc <- IF pc = "inc" THEN "start" ELSE pc
            Refinement == Mapping!ASpec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Refinement
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func quantifiedFairnessOverDisjunction() throws {
        // `\A p \in P : SF_vars(Inc(p) \/ Stay(p))` with
        // `Next == \E p \in P : Inc(p) \/ Stay(p)`: the
        // disjuncts under the quantifier keep their names, so
        // fairness can name them.
        let result = try checkModule("""
            ---- MODULE QuantifiedFair ----
            EXTENDS Naturals
            CONSTANT N
            P == 1..N
            VARIABLE x
            Init == x = 0
            Inc(p) == x < 2 /\\ x' = x + 1
            Stay(p) == x = 2 /\\ x' = x
            Next == \\E p \\in P: Inc(p) \\/ Stay(p)
            Spec == Init /\\ [][Next]_x
                    /\\ \\A p \\in P: SF_x(Inc(p) \\/ Stay(p))
            Done == []<>(x = 2)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Done
            CONSTANTS N = 2
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func namedQEDStepAndLetChooseRebinding() throws {
        // `<1>3. QED` is a named QED step; `LET x == CHOOSE
        // x \in S : ...` rebinds the LET name inside the
        // CHOOSE, which SANY allows (the LET name is a
        // definition, not a bound variable).
        let source = """
            ---- MODULE NamedQED ----
            EXTENDS Naturals, FiniteSets
            RECURSIVE Sum(_, _)
            Sum(f, S) == IF S = {} THEN 0
                         ELSE LET x == CHOOSE x \\in S : TRUE
                              IN f[x] + Sum(f, S \\ {x})
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 0
            THEOREM Spec => []Inv
            <1>1. Init => Inv
              OBVIOUS
            <1>2. Inv /\\ [Next]_x => Inv'
              OBVIOUS
            <1>3. QED
              BY <1>1, <1>2
            ====
            """
        let results = try proveTheoremsTLA(source: source)
        #expect(results.first?.isProved == true, "gave \(results)")
        let checked = try checkModule(source, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CONSTRAINT Inv
            """)
        #expect(checked.isViolation == false, "gave \(checked)")
    }

    @Test func extendsTLAPS() throws {
        // TLAPS is the proof module; checking a spec that
        // extends it must not fail for want of the module.
        let result = try checkModule("""
            ---- MODULE WithTLAPS ----
            EXTENDS Naturals, TLAPS
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            Inv == x \\in {0, 1}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }
}
