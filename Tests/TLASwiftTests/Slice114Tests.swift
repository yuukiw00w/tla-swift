import Foundation
import Testing
@testable import TLASwift

/// Slice 114: Examples residual clusters. EWD998ChanTrace's
/// trace search stopped after its five initial states because
/// the VIEW (`<<vars, TLCGet("level")>>`) was evaluated at
/// the wrong runtime level: the first initial state saw
/// level 0, later initials level 1, and a successor saw its
/// source state's level, so the stuttering successor of the
/// matching initial merged with that initial and was never
/// explored. Slice 113's single-initial test passed only
/// because the shifted levels stayed distinct.
struct Slice114Tests {
    @Test func viewLevelWithSeveralInitialStates() throws {
        // Two initials; only x = 1 may stutter (the action
        // constraint reads the source level, as
        // TraceNextConstraint indexes TraceLog[level]).
        // The x = 1 successor at level 2 is a new state,
        // and its successor at level 3 makes the diameter
        // reach 3. Before the fix the successor merged
        // with its own initial and the postcondition failed
        // after 2 explored states.
        let result = try checkTLA(source: """
            ---- MODULE LevelView2 ----
            EXTENDS TLC
            VARIABLE x
            Init == x \\in {0, 1}
            Next == x' = x + 1
            Spec == Init /\\ [][Next \\/ UNCHANGED x]_x
            LevelView == <<x, TLCGet("level")>>
            TraceConstraint ==
                x = 1 /\\ x' = x /\\ TLCGet("level") <= 2
            Accepted == TLCGet("stats").diameter >= 3
            ====
            """, config: """
            SPECIFICATION Spec
            VIEW LevelView
            ACTION_CONSTRAINT TraceConstraint
            POSTCONDITION Accepted
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func unchangedDefinitionInRelationalAction() throws {
        // SDP_Attack_Spec: `UNCHANGED user_vars` where
        // user_vars is a definition naming a tuple. The
        // relational-action extraction (the existential's
        // domain reads state) did not expand the definition
        // when deciding which variables the action
        // constrains, and reported them unconstrained.
        let result = try checkTLA(source: """
            ---- MODULE UnchangedDef ----
            VARIABLES a, b, c, d
            uv == <<b, d>>
            Init == a = {1, 2} /\\ b = 0 /\\ c = 0 /\\ d = 0
            Timeout == \\E r \\in a :
                /\\ a' = a \\ {r}
                /\\ c' = c + 1
                /\\ UNCHANGED uv
            Next == Timeout \\/ UNCHANGED <<a, b, c, d>>
            Spec == Init /\\ [][Next]_<<a, b, c, d>>
            Inv == c <= 2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func initCandidateBudgetCountsIncrements() throws {
        // MCBinarySearch's Init was rejected as over the
        // 1,000,000-combination candidate budget although it
        // has far fewer initial states: the conjunction
        // solver charged the cumulative assignment count
        // after every assignment, so the charge grew
        // quadratically. 500 x 5 = 2,500 initials must pass.
        let result = try checkTLA(source: """
            ---- MODULE InitBudget ----
            VARIABLES a, b, c
            Init == a \\in 1..500 /\\ b \\in 1..5 /\\ c = 0
            Next == UNCHANGED <<a, b, c>>
            Spec == Init /\\ [][Next]_<<a, b, c>>
            Inv == c = 0
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 2500),
                "gave \(result)")
    }

    @Test func ifThenEventuallyProperty() throws {
        // CoffeeCan's TerminationHypothesis:
        // IF white % 2 = 0 THEN <>(...) ELSE <>(...). The
        // condition is read in the initial state.
        let result = try checkTLA(source: """
            ---- MODULE IfEventually ----
            VARIABLE x
            Init == x \\in {0, 1}
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            Hyp == IF x = 0 THEN <>(x = 1) ELSE <>(x = 2)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Hyp\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
        // The else branch binds when the initial state
        // takes it: from x = 1 the search never reaches 3.
        let violated = try checkTLA(source: """
            ---- MODULE IfEventuallyBad ----
            VARIABLE x
            Init == x = 1
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            Hyp == IF x = 0 THEN <>(x = 1) ELSE <>(x = 3)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Hyp\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
    }

    @Test func impliesAlwaysProperty() throws {
        // nbacg's AbortValidityLtl: P => []Q, with P read
        // in the initial state only. From x = 0 the search
        // reaches x = 2, so (x = 0) => [](x # 2) fails...
        let violated = try checkTLA(source: """
            ---- MODULE ImpliesAlways ----
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            P1 == (x = 0) => [](x # 2)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY P1\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
        // ...while (x = 1) => [](x # 2) holds vacuously
        // from the same initial state, even though x = 2
        // is reached (this is not [](P => []Q)).
        let holds = try checkTLA(source: """
            ---- MODULE ImpliesAlwaysVacuous ----
            VARIABLE x
            Init == x = 0
            Next == x' = IF x < 2 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            P1 == (x = 1) => [](x # 2)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY P1\n")
        #expect(holds == .noViolationExhausted(exploredStates: 3),
                "gave \(holds)")
    }

    @Test func alwaysImpliesEventuallyProperty() throws {
        // nbacg's TerminationLtl shape: ([]P) => <>Q is
        // <>(~P \\/ Q). Stuttering at x = 0 keeps []P true
        // and never reaches Q: violated.
        let violated = try checkTLA(source: """
            ---- MODULE AlwaysImpliesEventually ----
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            P2 == ([](x # 2)) => <>(x = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY P2\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
        // From x = 2, []P is false, so the implication
        // holds vacuously.
        let holds = try checkTLA(source: """
            ---- MODULE AlwaysImpliesEventuallyVacuous ----
            VARIABLE x
            Init == x = 2
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            P2 == ([](x # 2)) => <>(x = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY P2\n")
        #expect(holds == .noViolationExhausted(exploredStates: 1),
                "gave \(holds)")
    }

    @Test func alwaysEventuallyDisjunctionWithStep() throws {
        // MCLiveWriteThroughCache's liveness shape, the
        // expansion of weak fairness:
        // []<>~Enabled \\/ []<><<Do>>_vars. A cycle that
        // stays at x = 0 without a Do step violates it;
        // forcing Do reaches x = 1, where ~(x = 0) holds.
        let violated = try checkTLA(source: """
            ---- MODULE FairDisjunction ----
            VARIABLE x
            Do == x' = 1
            Init == x = 0
            Next == x' = x \\/ Do
            Spec == Init /\\ [][Next]_x
            Fair == []<>~(x = 0) \\/ []<><<Do>>_x
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Fair\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
        let holds = try checkTLA(source: """
            ---- MODULE FairDisjunctionForced ----
            VARIABLE x
            Do == x' = 1
            Init == x = 0
            Next == Do \\/ (x = 1 /\\ x' = x)
            Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
            Fair == []<>~(x = 0) \\/ []<><<Do>>_x
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Fair\n")
        #expect(holds == .noViolationExhausted(exploredStates: 2),
                "gave \(holds)")
    }

    @Test func binderDomainReadsStateThroughDefinition() throws {
        // SimplifiedFastPaxos / allocator: the existential's
        // binder domain is a definition that reads a state
        // variable (`\E m \in p1aMessages`, where p1aMessages
        // filters `messages`). Only the definition name is
        // syntactically in the domain, so it was enumerated
        // in the constant environment and `messages` was an
        // unknown name. It is a relational constraint, as
        // the inlined domain already was.
        let result = try checkTLA(source: """
            ---- MODULE DomainThroughDef ----
            VARIABLES messages, decision
            p1a == {m \\in messages : m > 0}
            Init == messages = {1, 2} /\\ decision = 0
            Pick == \\E m \\in p1a :
                /\\ decision' = m
                /\\ UNCHANGED messages
            Next == Pick \\/ UNCHANGED <<messages, decision>>
            Spec == Init /\\ [][Next]_<<messages, decision>>
            Inv == decision \\in {0, 1, 2}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func definableBackslashInfixFromExtends() throws {
        // LeastCircularSubstring: `a \preceq b` is defined
        // in the EXTENDed ZSequences module, so this
        // parser has not seen the definition when it reads
        // the use. Definable backslash infix symbols read
        // as user operators, as `&` already did.
        let zseq = """
            ---- MODULE ZSeq ----
            a \\preceq b == a <= b
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE UsesPreceq ----
            EXTENDS ZSeq
            VARIABLE x
            Init == x = 0
            Next == x' = IF x \\preceq 1 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            Inv == x <= 2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            modules: ["ZSeq": zseq])
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func scopedStandardOperatorOverride() throws {
        // LeastCircularSubstring's cfg: `Nat <-[ZSequences]
        // ZSeqNat`. Nat reaches the model through the
        // EXTENDed module's LOCAL INSTANCE Naturals, so
        // there is no `!Nat` definition to replace; the
        // scoped override falls back to the standard
        // operator override when the scoped module was
        // merged by EXTENDS.
        let zseq = """
            ---- MODULE ZSeq ----
            LOCAL INSTANCE Naturals
            Small == {n \\in Nat : n <= 2}
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE ScopedNat ----
            EXTENDS ZSeq
            VARIABLE x
            ZSeqNat == 0..2
            Init == x \\in Small
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x <= 2
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CONSTANTS
              Nat <- [ZSeq]ZSeqNat
            """, modules: ["ZSeq": zseq])
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func atoiBuiltin() throws {
        // TestGraphs reads Workers from IOEnv via IOUtils'
        // atoi. Non-numeric input is an evaluation failure,
        // as in TLC's override.
        let result = try checkTLA(source: """
            ---- MODULE Atoi ----
            EXTENDS IOUtils
            VARIABLE x
            Init == x = atoi("42")
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x = 42
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func byDefOperatorName() throws {
        // MCQuicksort's proofs cite the infix definition
        // itself: `BY DEF Automorphisms, **`.
        let results = try proveTheoremsTLA(source: """
            ---- MODULE ByDefOp ----
            EXTENDS Integers
            f ** g == f + g
            THEOREM T == 1 ** 2 = 3
            PROOF BY DEF **
            ====
            """)
        #expect(results.count == 1 && results[0].isProved,
                "gave \(results)")
    }

    @Test func wellFoundedInductionExtends() throws {
        // byzpaxos EXTENDS WellFoundedInduction, a
        // proof-only theorem library like TLAPS.
        let result = try checkTLA(source: """
            ---- MODULE WFI ----
            EXTENDS WellFoundedInduction
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x = 0
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func quantifiedConjunctionFairnessPerInstance() throws {
        // MCLiveWriteThroughCache's Liveness:
        // \A p : /\ WF_vars(Rsp(p) \/ DoRd(p))
        //        /\ SF_vars(RdMiss(p) \/ DoWr(p))
        // The quantified conjunction is expanded per
        // processor, so each fairness entry names a
        // combined action over one instance. Both entries
        // produced a synthetic action named "Do\/Rsp", and
        // the second overwrote the first's fairness
        // instead of adding its own action, leaving p2
        // with no fairness at all.
        let result = try checkTLA(source: """
            ---- MODULE QuantifiedFairness ----
            CONSTANT Proc
            VARIABLE ctl
            vars == <<ctl>>
            Do(p) == ctl[p] = "busy"
                /\\ ctl' = [ctl EXCEPT ![p] = "done"]
            Rsp(p) == ctl[p] = "done"
                /\\ ctl' = [ctl EXCEPT ![p] = "rdy"]
            Req(p) == ctl[p] = "rdy"
                /\\ ctl' = [ctl EXCEPT ![p] = "busy"]
            Next == \\E p \\in Proc : Req(p) \\/ Do(p) \\/ Rsp(p)
            Init == ctl = [p \\in Proc |-> "rdy"]
            Liveness == \\A p \\in Proc :
                /\\ WF_vars(Do(p) \\/ Rsp(p))
                /\\ WF_vars(Req(p))
            Spec == Init /\\ [][Next]_vars /\\ Liveness
            Fair == \\A p \\in Proc :
                \\/ []<>~(ctl[p] = "busy" \\/ ctl[p] = "done")
                \\/ []<><<Do(p) \\/ Rsp(p)>>_vars
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Fair
            CONSTANTS Proc = {p1, p2}
            """)
        #expect(result == .noViolationExhausted(exploredStates: 9),
                "gave \(result)")
    }

    @Test func actionDiamondInActionConstraint() throws {
        // EWD998ChanTrace's TraceNextConstraint disjoins
        // IsInitiateToken / IsPassToken / ..., whose bodies
        // contain `<<InitiateProbe>>_vars`. In a step
        // predicate the diamond is A /\\ vars changed; it
        // was left unconverted and crashed evaluation as a
        // temporal formula once the trace search reached
        // the second log line.
        let result = try checkTLA(source: """
            ---- MODULE DiamondConstraint ----
            VARIABLES x, y
            Step == \\/ (x' = x /\\ y' = 1)
                    \\/ (x' = x + 1 /\\ y' = y)
            Init == x = 0 /\\ y = 0
            Next == Step
            Spec == Init /\\ [][Next]_<<x, y>>
            OnlyStep == <<Step>>_x /\\ x' <= 2
            ====
            """, config: """
            SPECIFICATION Spec
            ACTION_CONSTRAINT OnlyStep
            """, maxStates: 10)
        // The diamond's changed-subscript half prunes the
        // step that only sets y (Step itself allows it),
        // and the bound prunes the step to x = 3, so only
        // (0,0), (1,0), (2,0) are explored. Without the
        // diamond conversion this crashed; without its
        // changed-subscript half, the y = 1 states would
        // be explored too.
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

}
