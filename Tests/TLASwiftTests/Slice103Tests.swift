import Foundation
import Testing
@testable import TLASwift

/// The 103rd slice: the remaining tlaplus/Examples clusters
/// from slices 101-102. The YoYo models exposed two defects
/// (LET bindings substituted in declaration order, so a later
/// binding's value kept an earlier binding's name; and the
/// predicate solver expanding a definition reference only one
/// layer, so `ENABLED Next` with `Next == Up` never reached
/// the action). The Moving Cat, kvstore, and AlternatingBit
/// models need fairness over a variable-subset subscript
/// (`WF_cat_box(Move_Cat)`, where Move_Cat is not a Next
/// disjunct), nbacc and spanning need fairness over a general
/// action formula, and Hanoi needs the `&` infix operator
/// definition from its Bits module. CarTalk's RECURSIVE
/// declaration sits in an EXTENDed module, QueensPluscal's
/// LET binding shadows its own definition's name, the German
/// protocol's INSTANCE substitution captures a binder, and
/// Chang-Roberts / LiveHourClock write temporal properties
/// as `P => <>Q` and `[]<><<A>>_hr`.
struct Slice103Tests {
    private func check(
        _ source: String, config: String,
        modules: [String: String] = [:]
    ) throws -> CheckResult {
        try checkTLA(
            source: source, config: config, modules: modules)
    }

    @Test func letBindingsReferToEarlierBindings() throws {
        // The YoYo UpOther shape: noSndrs is defined from
        // upMsgs, and both are read in the IF branches.
        let result = try check("""
            ---- MODULE YoYoShape ----
            EXTENDS Naturals
            VARIABLES phase, mailbox, incoming, outgoing
            vars == <<phase, mailbox, incoming, outgoing>>
            Init == phase = "up" /\\ mailbox = {1, 2}
                    /\\ incoming = {} /\\ outgoing = {2}
            UpOther ==
                /\\ phase = "up"
                /\\ LET upMsgs == {m \\in mailbox : m > 1}
                       noSndrs == {m : m \\in upMsgs}
                   IN  /\\ upMsgs = outgoing
                       /\\ IF noSndrs = {}
                          THEN /\\ mailbox' = mailbox \\ upMsgs
                               /\\ incoming' = upMsgs
                               /\\ outgoing' = outgoing
                          ELSE /\\ mailbox' = mailbox \\ upMsgs
                               /\\ incoming' = noSndrs
                               /\\ outgoing' = outgoing
                /\\ phase' = "down"
            Next == UpOther
            Spec == Init /\\ [][Next]_vars
            TypeOK == phase \\in {"up", "down"}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func parameterizedLetInExistentialDomain() throws {
        // The YoYoPruning UpOther shape: a parameterized LET
        // operator (senders) read inside an existential's
        // domain, under WF_vars(Next). The combined fairness
        // action's paths must substitute the action parameter
        // into the prime constraints too, and the solver must
        // register the LET operator to decide ENABLED.
        let result = try check("""
            ---- MODULE YoYoPruningShape ----
            EXTENDS Naturals, FiniteSets
            VARIABLES active, mailbox, incoming
            Nodes == 1..3
            vars == <<active, mailbox, incoming>>
            Init == active = [n \\in Nodes |-> TRUE]
                    /\\ mailbox = [n \\in Nodes |-> {}]
                    /\\ incoming = [n \\in Nodes |-> Nodes]
            UpOther(n) ==
                /\\ active[n]
                /\\ LET downMsgs == {msg \\in mailbox[n] :
                                        msg.phase = "down"}
                       valsRcvd == {msg.val : msg \\in downMsgs}
                       senders(v) == {m \\in incoming[n] :
                                         m \\in valsRcvd}
                   IN  \\E keep \\in {f \\in [valsRcvd -> incoming[n]] :
                                      \\A v \\in valsRcvd :
                                          f[v] \\in senders(v)} :
                          /\\ mailbox' = [m \\in Nodes |-> mailbox[m]]
                          /\\ active' = active
                          /\\ incoming' = incoming
            Down(n) == /\\ mailbox' = [mailbox EXCEPT ![n] =
                            mailbox[n] \\union
                              {[phase |-> "down", sndr |-> n,
                                val |-> n]}]
                       /\\ UNCHANGED <<active, incoming>>
            Next == \\E n \\in Nodes : Down(n) \\/ UpOther(n)
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
            Finish == ~(ENABLED Next) <=> FALSE
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Finish
            CHECK_DEADLOCK FALSE
            """)
        // Each node's mailbox either has its down message or
        // not: 2^3 states, ENABLED Next everywhere.
        #expect(result == .noViolationExhausted(exploredStates: 8),
                "gave \(result)")
    }

    @Test func enabledNextThroughDefinitionChain() throws {
        // ENABLED Next where Next == Up: the solver must follow
        // the reference chain to the action conjunction.
        let result = try check("""
            ---- MODULE EnabledChain ----
            VARIABLES active, phase, mailbox
            vars == <<active, phase, mailbox>>
            Init == active = TRUE /\\ phase = "up" /\\ mailbox = {}
            Up == /\\ mailbox' = {1} /\\ active' = ~active
                  /\\ phase' = "down"
            Next == Up
            Spec == Init /\\ [][Next]_vars
            Finish == ~(ENABLED Next) <=> phase = "done"
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Finish\n")
        // Init, then mailbox={1} active=FALSE phase="down"
        // (Up fires again there: active flips back), then
        // active=TRUE phase="down": 3 states. Finish holds
        // only if ENABLED Next is true in every state, which
        // it is (Up never disables), so the invariant as
        // written is FALSE everywhere: ~(ENABLED Next) is
        // false and phase = "done" is false, so the iff
        // holds. 
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func sequenceRebuiltAsFunctionIsSameState() throws {
        // The AlternatingBit Lose shape: a queue rebuilt as
        // `[j \in 1..Len(q)-1 |-> ...]` is the same state as
        // the Append-built queue, so dedup must not split it.
        let result = try check("""
            ---- MODULE LoseShape ----
            EXTENDS Naturals, Sequences
            VARIABLE q
            Init == q = <<1, 2>>
            Lose == q # <<>>
                    /\\ q' = [j \\in 1..(Len(q) - 1) |-> q[j + 1]]
            Shrink == q # <<>> /\\ q' = Tail(q)
            Next == Lose \\/ Shrink
            Spec == Init /\\ [][Next]_q
            TypeOK == q \\in Seq(Nat)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        // <<1,2>>, <<2>>, <<>>: Lose and Shrink agree.
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \\(result)")
    }

    @Test func symmetrySetClosedUnderComposition() throws {
        // The German protocol shape: Permutations of two
        // disjoint sets, unioned. States are identified up to
        // both permutations together.
        let result = try check("""
            ---- MODULE SymmetryUnion ----
            EXTENDS TLC
            CONSTANTS A, B, C, D
            VARIABLES x, y
            Perms == Permutations({A, B}) \\union Permutations({C, D})
            Init == x \\in {A, B} /\\ y \\in {C, D}
            Next == UNCHANGED <<x, y>>
            ====
            """, config: """
            INIT Init
            NEXT Next
            CONSTANTS A = A
            B = B
            C = C
            D = D
            SYMMETRY Perms
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \\(result)")
    }

    @Test func subsetSubscriptFairness() throws {
        // WF_x(Move) where Move is a conjunct of Next, not a
        // disjunct, and the box subscript is the subset {x}.
        let result = try check("""
            ---- MODULE CatShape ----
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Move == x' = 1 - x
            Next == Move /\\ y' = 1 - y
            Spec == Init /\\ [][Next]_x /\\ WF_x(Move)
            Victory == <>(x = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Victory\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")

        // The same fairness over a step that leaves x unchanged
        // is never enabled as <<A>>_x, so stuttering is fair
        // and the property fails: the subscript, not _vars,
        // decides what counts as taking the action.
        let violated = try check("""
            ---- MODULE CatShape2 ----
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Toggle == y' = 1 - y /\\ x' = x
            Next == Toggle
            Spec == Init /\\ [][Next]_<<x, y>> /\\ WF_x(Toggle)
            Victory == <>(y = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Victory\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
    }

    @Test func fairnessOverGeneralActionFormula() throws {
        // The nbacc shape: WF over an existential whose body is
        // a conjunction with a disjunction inside.
        let result = try check("""
            ---- MODULE FairFormula ----
            EXTENDS Naturals
            VARIABLES pc, done
            vars == <<pc, done>>
            Init == pc = [i \\in 1..2 |-> "no"] /\\ done = FALSE
            Receive(i) == pc[i] = "no"
                          /\\ pc' = [pc EXCEPT ![i] = "yes"]
                          /\\ UNCHANGED done
            Finish == pc = [i \\in 1..2 |-> "yes"]
                      /\\ done' = TRUE /\\ UNCHANGED pc
            Next == (\\E i \\in 1..2 : Receive(i)) \\/ Finish
            Spec == Init /\\ [][Next]_vars
                    /\\ WF_vars(\\E i \\in 1..2 :
                                  Receive(i) /\\ pc'[i] = "yes")
                    /\\ WF_vars(Finish)
            Done == <>done
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Done\n")
        // no/no, yes/no, no/yes, yes/yes, yes/yes+done.
        #expect(result == .noViolationExhausted(exploredStates: 5),
                "gave \(result)")
    }

    @Test func infixOperatorDefinitions() throws {
        let result = try check("""
            ---- MODULE Infix ----
            EXTENDS Naturals
            x & y == x * y
            A ** B == {a + b : a \\in A, b \\in B}
            B1 ++ B2 == B1 \\cup B2
            VARIABLE v
            Init == v = 0
            Next == v' = v
            Spec == Init /\\ [][Next]_v
            Inv == /\\ 3 & 4 = 12
                   /\\ (2 + 3) & 4 = 20
                   /\\ {1, 2} ** {10} = {11, 12}
                   /\\ {1} ++ {2} = {1, 2}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func recursiveDeclarationThroughExtends() throws {
        let result = try check("""
            ---- MODULE Main ----
            EXTENDS Helper, Naturals
            VARIABLE v
            Init == v = Sum(<<1, 2, 3>>, 1..3)
            Next == v' = v
            Spec == Init /\\ [][Next]_v
            Inv == v = 6
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            modules: ["Helper": """
                ---- MODULE Helper ----
                EXTENDS Naturals, Sequences
                RECURSIVE Sum(_, _)
                Sum(f, S) == IF S = {} THEN 0
                             ELSE LET x == CHOOSE x \\in S : TRUE
                                  IN f[x] + Sum(f, S \\ {x})
                ====
                """])
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func letBindingShadowsDefinitionName() throws {
        // The QueensPluscal shape: nxtQ's body binds nxtQ.
        let result = try check("""
            ---- MODULE Shadow ----
            EXTENDS Naturals
            VARIABLES pc, queens
            vars == <<pc, queens>>
            Init == pc = "nxt" /\\ queens = 0
            nxtQ == /\\ pc = "nxt"
                    /\\ LET nxtQ == queens + 1
                       IN queens' = nxtQ
                    /\\ pc' = "done"
            Next == nxtQ
            Spec == Init /\\ [][Next]_vars
            Inv == queens \\in 0..1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func instanceSubstitutionBinderCapture() throws {
        // The German protocol shape: the substitution value
        // binds i, and the abstract definition quantifies
        // over i around the substituted name.
        let result = try check("""
            ---- MODULE Concrete ----
            EXTENDS Naturals
            VARIABLES cache, chan
            vars == <<cache, chan>>
            Node == {1, 2}
            Init == cache = [i \\in Node |-> "I"]
                    /\\ chan = [i \\in Node |-> "none"]
            Next == UNCHANGED vars
            Spec == Init /\\ [][Next]_vars
            Abstract == INSTANCE AbstractSpec WITH
                cache <- [i \\in Node |-> cache[i]],
                chan <- [i \\in Node |-> chan[i]]
            Coherence == Abstract!Coherence
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Coherence\n",
            modules: ["AbstractSpec": """
                ---- MODULE AbstractSpec ----
                VARIABLES cache, chan
                Node == {1, 2}
                Coherence == \\A i, j \\in Node :
                    i # j => cache[i] = "I" \\/ cache[j] = "I"
                ====
                """])
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func implicationEventuallyProperty() throws {
        // The Chang-Roberts shape: P => <>Q, checked as
        // written (P at the initial state only).
        let holds = try check("""
            ---- MODULE Implies ----
            VARIABLES state, won
            vars == <<state, won>>
            Init == state = "cand" /\\ won = FALSE
            Next == /\\ state' = "won" /\\ won' = TRUE
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
            Liveness == (state = "cand") => <>won
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Liveness\n")
        #expect(holds == .noViolationExhausted(exploredStates: 2),
                "gave \(holds)")

        // P false initially: the implication holds even though
        // Q never happens.
        let vacuous = try check("""
            ---- MODULE Implies2 ----
            VARIABLES state, won
            vars == <<state, won>>
            Init == state = "idle" /\\ won = FALSE
            Next == UNCHANGED vars
            Spec == Init /\\ [][Next]_vars
            Liveness == (state = "cand") => <>won
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Liveness\n")
        #expect(vacuous == .noViolationExhausted(exploredStates: 1),
                "gave \(vacuous)")

        // P true initially and Q never: violated, even though
        // P later becomes false (this is not <>(~P \\/ Q)).
        let violated = try check("""
            ---- MODULE Implies3 ----
            VARIABLES state, won
            vars == <<state, won>>
            Init == state = "cand" /\\ won = FALSE
            Next == /\\ state' = "idle" /\\ UNCHANGED won
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
            Liveness == (state = "cand") => <>won
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Liveness\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
    }

    @Test func alwaysEventuallyActionDiamond() throws {
        // The LiveHourClock shape: []<><<Tick>>_hr.
        let result = try check("""
            ---- MODULE Clock ----
            EXTENDS Naturals
            VARIABLE hr
            Init == hr \\in 1..3
            Tick == hr' = IF hr # 3 THEN hr + 1 ELSE 1
            Spec == Init /\\ [][Tick]_hr /\\ WF_hr(Tick)
            AlwaysTick == []<><<Tick>>_hr
            AllTimes == \\A n \\in 1..3 : []<>(hr = n)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTIES AlwaysTick AllTimes
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")

        // Without fairness, stuttering forever takes no Tick
        // step: violated.
        let violated = try check("""
            ---- MODULE Clock2 ----
            EXTENDS Naturals
            VARIABLE hr
            Init == hr = 1
            Tick == hr' = IF hr # 3 THEN hr + 1 ELSE 1
            Spec == Init /\\ [][Tick]_hr
            AlwaysTick == []<><<Tick>>_hr
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY AlwaysTick\n")
        guard case .temporalViolated = violated else {
            Issue.record("expected temporal violation, gave \(violated)")
            return
        }
    }
}
