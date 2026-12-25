import Foundation
import Testing
@testable import TLASwift

/// The 104th slice: INSTANCE shapes and the Paxos-family
/// parser gaps left after slice 103's Examples run (67/90).
/// The acp and InnerSequential models write fairness and
/// step subscripts as tuple literals (`WF_<<x, y>>(A)`,
/// `[A]_<<x>>`), and acp's .cfg has a PROPERTIES section
/// whose entries are all commented out. bcastByz quantifies
/// over several unbounded binders at once (`\A X, Y, Z :`),
/// byzpaxos and locks write `ENABLED <<Next>>_vars`, the
/// LearnProofs / sums_even proofs use lettered step labels
/// (`<1>a.`, `<1>a TAKE ...`) and `BY DEFS`, SDP EXTENDS
/// the CommunityModules Bitwise module (`d ^^ k`), Paxos's
/// .cfg overrides a definition inside an instantiated
/// module (`Ballot <-[Voting] MCBallot`) and its MCVoting
/// reads a theorem statement as `QuorumNonEmpty!:`, the
/// CachingMemory .cfg substitutes parameterized operators
/// (`Reply <- MCReply`), and glowingRaccoon / PaxosHow
/// instantiate a module that itself contains an INSTANCE
/// (nested INSTANCE expansion). The SyncTerminationDetection
/// property `[](terminated => []terminated)` and
/// SpanTreeTest's `[]((~ ENABLED Next) => PostCondition)`
/// read state through a nested temporal operator.
struct Slice104Tests {
    private func check(
        _ source: String, config: String,
        modules: [String: String] = [:]
    ) throws -> CheckResult {
        try checkTLA(
            source: source, config: config, modules: modules)
    }

    @Test func tupleLiteralSubscripts() throws {
        // WF_<<x, y>>, [Next]_<<x, y>>, and a step property
        // subscripted by a one-variable tuple.
        let result = try check("""
            ---- MODULE TupleSubscript ----
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            IncX == x' = 1 /\\ UNCHANGED y
            IncY == y' = 1 /\\ UNCHANGED x
            Next == IncX \\/ IncY
            Spec == Init /\\ [][Next]_<<x, y>>
                    /\\ WF_<<x, y>>(IncX)
                    /\\ WF_<<y>>(IncY)
            StepProp == [][x = 1 => x' = 1]_<<x>>
            Live == <>(x = 1 /\\ y = 1)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY StepProp Live
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func emptyConfigSection() throws {
        // A PROPERTIES section whose entries are commented
        // out, followed by another entry (acp's .cfg).
        let result = try check("""
            ---- MODULE EmptySection ----
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTIES
            \\*  Live
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func unboundedMultiBinderQuantifier() throws {
        // \A X, Y, Z : with no domains (bcastByz's theorem).
        let result = try check("""
            ---- MODULE MultiBinder ----
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            THEOREM T == \\A X, Y, Z :
                /\\ X = Y
                => X = Z \\/ X # Z
            ====
            """, config: "SPECIFICATION Spec\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func angleActionEnabled() throws {
        // ENABLED <<Next>>_vars: the angle action requires
        // the subscript to change (byzpaxos / locks).
        let result = try check("""
            ---- MODULE AngleEnabled ----
            VARIABLE x
            vars == <<x>>
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_vars
            Inv == (ENABLED <<Next>>_vars) <=> (x = 0)
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func letteredProofStepsAndByDefs() throws {
        // <1>a. / <1>b labels, <1>a without the dot before
        // TAKE, and BY DEFS (LearnProofs / sums_even).
        let source = """
            ---- MODULE LetteredSteps ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 0
            THEOREM Spec => []Inv
            PROOF
              <1>a. Init => Inv
                BY DEFS Init, Inv
              <1>b. Inv /\\ UNCHANGED x => Inv'
                BY DEFS Inv
              <1>c. Inv /\\ Next => Inv'
                BY DEFS Inv, Next
              <1> QED BY PTL, <1>a, <1>b, <1>c DEF Spec
            THEOREM \\A n \\in Nat : n + n >= 0
            <1>a TAKE n \\in Nat
            <1>1 n + n >= 0
              <2> ((n + n) >= 0) BY DEF Inv
              <2> QED BY DEF Inv
            <1> QED BY <1>1
            THEOREM x >= 0 => x + 1 >= 1
            <1>. DEFINE P == x >= 0
                        Q == x + 1 >= 1
                        R[n \\in Nat] == n
            <1>1. P => Q BY DEF P, Q
            <1> QED BY <1>1 DEF P, Q
            ====
            """
        let results = try proveTheoremsTLA(source: source)
        #expect(results.count == 3)
        #expect(results.allSatisfy { $0.isProved },
                "gave \(results)")
    }

    @Test func bitwiseModule() throws {
        // EXTENDS Bitwise: ^^ is xor (SDP's Encrypt).
        let result = try check("""
            ---- MODULE BitwiseShape ----
            EXTENDS Bitwise, Naturals
            VARIABLE x
            Init == x = (5 ^^ 3)
            Next == x' = (x & 6) | 8
            Spec == Init /\\ [][Next]_x
            Inv == x \\in {6, 14}
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CHECK_DEADLOCK FALSE
            """)
        // 5 xor 3 = 6; (6 & 6) | 8 = 14, and 14 maps to
        // itself: two states.
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func cfgScopedDefinitionOverride() throws {
        // Ballot <-[Voting] MCBallot: override a definition
        // of the instantiated module only (Paxos's .cfg).
        let inner = """
            ---- MODULE InnerBallot ----
            CONSTANT Value
            Ballot == Nat
            VARIABLE chosen
            Init == chosen \\in Ballot
            Next == UNCHANGED chosen
            Spec == Init /\\ [][Next]_chosen
            ====
            """
        let result = try check("""
            ---- MODULE ScopedOverride ----
            EXTENDS Naturals
            CONSTANT v1
            VARIABLE chosen
            MCValue == {v1}
            MCBallot == 0..1
            V == INSTANCE InnerBallot WITH Value <- MCValue
            Spec == V!Spec
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANTS v1 = v1
              Ballot <-[InnerBallot] MCBallot
            """, modules: ["InnerBallot": inner])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func theoremStatementReference() throws {
        // QuorumNonEmpty!: reads the theorem's statement
        // (Paxos's MCVoting ASSUME and invariant).
        let result = try check("""
            ---- MODULE StatementRef ----
            EXTENDS Naturals
            CONSTANT Quorum
            VARIABLE x
            THEOREM QuorumNonEmpty == \\A Q \\in Quorum : Q # {}
            ASSUME QuorumNonEmpty!:
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            Inv == /\\ QuorumNonEmpty!:
                   /\\ x \\in {0, 1}
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANTS Quorum = {{1}}
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func cfgParameterizedOperatorSubstitution() throws {
        // Reply <- MCReply where MCReply is a parameterized
        // operator (CachingMemory's .cfg).
        let inner = """
            ---- MODULE InnerMem ----
            CONSTANT Proc, Send, Reply
            VARIABLE mem
            Init == mem = 0
            Step == \\E p \\in Proc :
                      /\\ Send(p, mem, mem')
                      \\/ Reply(p, mem, mem')
            Spec == Init /\\ [][Step]_mem
            ====
            """
        let result = try check("""
            ---- MODULE OperatorSubst ----
            EXTENDS InnerMem
            MCSend(p, old, new) == new = p
            MCReply(p, old, new) == new = p + 10
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANTS
              Send <- MCSend
              Reply <- MCReply
              Proc = {1, 2}
            CHECK_DEADLOCK FALSE
            """, modules: ["InnerMem": inner])
        // mem in {0, 1, 2, 11, 12}.
        #expect(result == .noViolationExhausted(exploredStates: 5),
                "gave \(result)")
    }

    @Test func nestedInstanceExpansion() throws {
        // Instantiating a module that itself contains an
        // INSTANCE (glowingRaccoon's stages/clean, PaxosHow's
        // Voting/Consensus).
        let clean = """
            ---- MODULE Clean ----
            VARIABLE stage
            Init == stage = "init"
            Next == stage' = "done"
            Spec == Init /\\ [][Next]_stage
            Done == stage = "done"
            ====
            """
        let stages = """
            ---- MODULE Stages ----
            VARIABLE cycle
            cleanInstance == INSTANCE Clean WITH stage <- cycle
            Init == cycle = "init"
            Next == cycle' = "done"
            Spec == Init /\\ [][Next]_cycle
            cleanSpec == cleanInstance!Spec
            Done == cleanInstance!Done
            ====
            """
        let result = try check("""
            ---- MODULE NestedInstance ----
            VARIABLE phase
            stagesInstance == INSTANCE Stages WITH cycle <- phase
            Spec == stagesInstance!Spec
            Refinement == stagesInstance!cleanSpec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Refinement
            CHECK_DEADLOCK FALSE
            """, modules: ["Clean": clean, "Stages": stages])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func instanceOfExtendedModuleDefinition() throws {
        // C!Spec read from a module that EXTENDS the module
        // defining C (PaxosHow's MCVoting EXTENDS Voting).
        let consensus = """
            ---- MODULE Consensus ----
            VARIABLE chosen
            Init == chosen = {}
            Next == chosen' = {1}
            Spec == Init /\\ [][Next]_chosen
            ====
            """
        let voting = """
            ---- MODULE Voting ----
            VARIABLE votes
            C == INSTANCE Consensus WITH chosen <- votes
            Init == votes = {}
            Next == votes' = {1}
            Spec == Init /\\ [][Next]_votes
            ====
            """
        let result = try check("""
            ---- MODULE MCVotingShape ----
            EXTENDS Voting
            ConsensusSpecBar == C!Spec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY ConsensusSpecBar
            CHECK_DEADLOCK FALSE
            """, modules: [
                "Consensus": consensus, "Voting": voting,
            ])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func nestedTemporalProperty() throws {
        // [](terminated => []terminated): a nested [] inside
        // a [] property (SyncTerminationDetection), and
        // []((~ ENABLED Next) => Post) (SpanTreeTest).
        let result = try check("""
            ---- MODULE NestedTemporal ----
            EXTENDS Naturals
            VARIABLE active
            Node == 0..1
            terminated == \\A n \\in Node : ~ active[n]
            Init == active \\in [Node -> BOOLEAN]
            Terminate(i) == /\\ active[i]
                            /\\ active' = [active EXCEPT ![i] = FALSE]
            Next == \\E i \\in Node : Terminate(i)
            vars == <<active>>
            Spec == Init /\\ [][Next]_vars
                    /\\ WF_vars(Next)
            Quiescence == [](terminated => []terminated)
            Safety == []((~ ENABLED Next) => terminated)
            Liveness == terminated ~> terminated
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Quiescence Safety Liveness
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func universalGuardDomainReadsState() throws {
        // VoteFor's `\A vt \in votes[a] : ...` and
        // `\A c \in Acceptor \ {a} : ...` are guards, not
        // path expansions: their domains read state and the
        // action parameter, so they cannot be enumerated at
        // lowering time.
        let result = try check("""
            ---- MODULE UniversalGuard ----
            EXTENDS Integers
            CONSTANT Acceptor
            VARIABLE votes, maxBal
            Init == /\\ votes = [a \\in Acceptor |-> {}]
                    /\\ maxBal = [a \\in Acceptor |-> -1]
            VoteFor(a, b) ==
                /\\ maxBal[a] <= b
                /\\ \\A vt \\in votes[a] : vt # b
                /\\ \\A c \\in Acceptor \\ {a} :
                     \\A vt \\in votes[c] : vt # b
                /\\ votes' = [votes EXCEPT ![a] = @ \\cup {b}]
                /\\ maxBal' = [maxBal EXCEPT ![a] = b]
            Next == \\E a \\in Acceptor, b \\in 0..1 : VoteFor(a, b)
            Spec == Init /\\ [][Next]_<<votes, maxBal>>
            ====
            """, config: """
            CONSTANTS Acceptor = {a1, a2}
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 9),
                "gave \(result)")
    }

    @Test func initDomainThroughDefinition() throws {
        // SyncTerminationDetection's Init:
        // `terminationDetected \in {FALSE, terminated}` where
        // terminated reads the other variable. The domain
        // depends on a target through a definition, so it is
        // not collected (and evaluated) before active is
        // assigned.
        let result = try check("""
            ---- MODULE InitThroughDef ----
            EXTENDS Naturals
            VARIABLES active, detected
            Node == 0..1
            terminated == \\A n \\in Node : ~ active[n]
            Init == /\\ active \\in [Node -> BOOLEAN]
                    /\\ detected \\in {FALSE, terminated}
            Next == UNCHANGED <<active, detected>>
            Spec == Init /\\ [][Next]_<<active, detected>>
            ====
            """, config: """
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 5),
                "gave \(result)")
    }

    @Test func builtinOperatorOverride() throws {
        // LearnProofs' .cfg: `Nat <- MCNat` and
        // `Seq <- MCSeq` override standard operators.
        let result = try check("""
            ---- MODULE BuiltinOverride ----
            EXTENDS Naturals, Sequences
            CONSTANT MaxNat
            MCNat == 0..MaxNat
            MCSeq(S) == UNION {[1..n -> S] : n \\in Nat}
            VARIABLE x
            Init == x \\in Seq({1})
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            TypeOK == x \\in Seq({1}) /\\ Len(x) <= MaxNat
            ====
            """, config: """
            CONSTANTS MaxNat = 2
              Nat <- MCNat
              Seq <- MCSeq
            SPECIFICATION Spec
            INVARIANT TypeOK
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func actionBoxSubexpressionReference() throws {
        // MCPaxos's `MCIProp == [][V!Next]_<<votes, maxBal>>`:
        // a subexpression reference inside an action box.
        let result = try check("""
            ---- MODULE BoxSubexpr ----
            EXTENDS Inner
            V == INSTANCE Inner
            MCIProp == [][V!Next]_x
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY MCIProp
            CHECK_DEADLOCK FALSE
            """, modules: [
            "Inner": """
            ---- MODULE Inner ----
            VARIABLE x
            Init == x = 0
            Next == x' = 1 - x
            Spec == Init /\\ [][Next]_x
            ====
            """])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func cfgUndeclaredConstantIgnored() throws {
        // ACP_NB_WRONG_TLC's .cfg assigns `timeout = timeout`
        // although no module declares it; TLC proceeds.
        let result = try check("""
            ---- MODULE UndeclaredCfg ----
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            CONSTANTS timeout = timeout
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func quantifiedFairnessExistentialAction() throws {
        // acp's `\\A i : WF_vars(\\E j : parProgNB(i, j))`:
        // fairness quantifies over one binder while the
        // named action takes two arguments, the second
        // existentially bound inside the fairness formula.
        let result = try check("""
            ---- MODULE FairExistential ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Step(i, j) == x' = 10 * i + j
            Next == \\E i \\in 0..1, j \\in 0..1 : Step(i, j)
            Spec == Init /\\ [][Next]_x
                    /\\ \\A i \\in 0..1 :
                         WF_x(\\E j \\in 0..1 : Step(i, j))
            Live == <>(x >= 10)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Live
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func anonymousProofSteps() throws {
        // sums_even's `<2> A = 0 => ...` and bcastByz's
        // `<6>2 <<i, "ECHO">> \\in ...`: anonymous steps whose
        // statement starts with an identifier or a tuple.
        let result = try proveTheoremsTLA(source: """
            ---- MODULE AnonSteps ----
            EXTENDS Naturals
            THEOREM T1 == \\A x \\in Nat : x + x >= 0
            <1>a TAKE x \\in Nat
            <1>1 CASE x = 0
              <2> USE <1>1
              <2> x = 0 => x + x = 0 BY <1>1
              <2> <<x, x>> \\in Nat \\X Nat OBVIOUS
              <2> QED BY <1>1
            <1>2 CASE x # 0
              <2> USE <1>2
              <2> QED OBVIOUS
            <1> QED BY <1>1, <1>2
            ====
            """)
        #expect(result.count == 1, "gave \(result)")
        #expect(result[0].obligations.allSatisfy {
            if case .proved = $0.status { return true }
            return false
        }, "gave \(result[0].obligations)")
    }

    @Test func instanceSubstitutionValueScope() throws {
        // LockHS substitutes `pc <- [... pc_translation(p,
        // pc[p], s)]` where pc_translation is the outer
        // module's 3-argument operator, although Peterson
        // also defines a 1-argument pc_translation. The
        // substitution value is read in the outer scope.
        let result = try check("""
            ---- MODULE SubstScope ----
            VARIABLE pc, s
            translate(self, label, stutter) == 1
            P == INSTANCE Inner WITH
              pc <- [p \\in {1} |-> translate(p, pc[p], s)]
            Init == pc = [p \\in {1} |-> 0] /\\ s = 0
            Next == pc' = [p \\in {1} |-> 1] /\\ UNCHANGED s
            Spec == Init /\\ [][Next]_<<pc, s>>
            Prop == P!Spec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Prop
            CHECK_DEADLOCK FALSE
            """, modules: [
            "Inner": """
            ---- MODULE Inner ----
            VARIABLE pc
            translate(label) == label
            Init == pc = [p \\in {1} |-> 1]
            Next == UNCHANGED pc
            Spec == Init /\\ [][Next]_pc
            ====
            """])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func nestedInstanceDefaultParameter() throws {
        // glowingRaccoon: clean's dna is not substituted by
        // cleanInstance inside stages, so it defaults to
        // stages' dna, which stagesInstance substitutes.
        let result = try check("""
            ---- MODULE NestedDefault ----
            VARIABLE dna, stage
            S == INSTANCE Stages WITH dna <- 7
            Init == dna = 0 /\\ stage = 0
            Next == dna' = 7 /\\ stage' = 1
            Spec == Init /\\ [][Next]_<<dna, stage>>
            Prop == S!Spec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Prop
            CHECK_DEADLOCK FALSE
            """, modules: [
            "Stages": """
            ---- MODULE Stages ----
            VARIABLES dna, stage
            C == INSTANCE Clean
            Init == dna = 7 /\\ stage = 0
            Next == UNCHANGED dna /\\ stage' = 1
            Spec == Init /\\ [][Next]_<<dna, stage>> /\\ C!Spec
            ====
            """,
            "Clean": """
            ---- MODULE Clean ----
            VARIABLE dna
            Init == dna = 7
            Next == UNCHANGED dna
            Spec == Init /\\ [][Next]_dna
            ====
            """])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func subscriptTupleOfTuples() throws {
        // SDP's vars == <<user_vars, sdpsvr_vars, ...>>
        // where each component is itself a tuple of
        // variables.
        let result = try check("""
            ---- MODULE TupleOfTuples ----
            VARIABLES x, y, z
            left == <<x, y>>
            vars == <<left, z>>
            Init == x = 0 /\\ y = 0 /\\ z = 0
            Next == x' = 1 - x /\\ UNCHANGED <<y, z>>
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
            ====
            """, config: """
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func numberedParenProofStep() throws {
        // bcastByz's `<3>1 (sent \cup ByzMsgs) \subseteq ...`:
        // a numbered label before a parenthesised statement
        // is a named step, not an anonymous one.
        let result = try proveTheoremsTLA(source: """
            ---- MODULE NumberedParen ----
            EXTENDS Naturals
            THEOREM T == \\A x \\in Nat : x >= 0
            <1>a TAKE x \\in Nat
            <1>1 CASE x \\in Nat
              <2>1 (x + 1) >= 1 OBVIOUS
              <2> QED BY <1>1
            <1> QED BY <1>1
            ====
            """)
        #expect(result.count == 1, "gave \(result)")
        #expect(result[0].obligations.allSatisfy {
            if case .proved = $0.status { return true }
            return false
        }, "gave \(result[0].obligations)")
    }

    @Test func qualifiedCallFromExtendedInstance() throws {
        // MCPaxos EXTENDS Paxos and may read V!ShowsSafeAt
        // although V is instantiated in Paxos, not in the
        // module being parsed.
        let result = try check("""
            ---- MODULE QualifiedCall ----
            EXTENDS Base
            Inv2 == V!Positive(1)
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv2
            CHECK_DEADLOCK FALSE
            """, modules: [
            "Base": """
            ---- MODULE Base ----
            VARIABLE x
            V == INSTANCE Inner
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """,
            "Inner": """
            ---- MODULE Inner ----
            Positive(n) == n > 0
            ====
            """])
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func assumeTheoremName() throws {
        // MC_sums_even's `ASSUME T1` where T1 is a theorem
        // of the EXTENDed module.
        let result = try check("""
            ---- MODULE AssumeTheorem ----
            EXTENDS Naturals
            CONSTANT MaxNat
            NatOverride == 0..MaxNat
            THEOREM T1 == \\A x \\in NatOverride : x + x >= 0
            ASSUME T1
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: """
            CONSTANTS MaxNat = 2
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func unionBuilderMembership() throws {
        // MCSeq(S) == UNION {[1..n -> S] : n \in Nat} under
        // the Seq override: membership must not enumerate
        // every function set in the union.
        let result = try check("""
            ---- MODULE UnionBuilder ----
            EXTENDS Naturals, Sequences
            MCNat == 0..3
            MCSeq(S) == UNION {[1..n -> S] : n \\in Nat}
            VARIABLE x
            Init == x = <<1, 2>>
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            TypeOK == x \\in Seq(Nat)
            ====
            """, config: """
            CONSTANTS Nat <- MCNat
              Seq <- MCSeq
            SPECIFICATION Spec
            INVARIANT TypeOK
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func subsetBuilderDomain() throws {
        // SpanTreeTest's Init domain
        // {E \in SUBSET (SUBSET Nodes) :
        //    \A e \in E : Cardinality(e) = 2}
        // is SUBSET {e \in SUBSET Nodes : Cardinality(e) = 2};
        // enumerating SUBSET (SUBSET Nodes) is the blowup.
        let result = try check("""
            ---- MODULE SubsetBuilder ----
            EXTENDS FiniteSets
            CONSTANT Nodes
            VARIABLE Edges
            Init == Edges \\in {E \\in SUBSET (SUBSET Nodes) :
                                  \\A e \\in E : Cardinality(e) = 2}
            Next == UNCHANGED Edges
            Spec == Init /\\ [][Next]_Edges
            ====
            """, config: """
            CONSTANTS Nodes = {n1, n2, n3, n4}
            SPECIFICATION Spec
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 64),
                "gave \(result)")
    }

    @Test func alwaysPropertyIsSafety() throws {
        // acp's AC1 == []P is a safety property; a violation
        // is reported as an invariant violation, as the
        // Examples manifest records it.
        let result = try check("""
            ---- MODULE AlwaysSafety ----
            VARIABLE x
            Init == x = 0
            Next == x' = 1
            Spec == Init /\\ [][Next]_x
            AC1 == [](x = 0)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY AC1
            CHECK_DEADLOCK FALSE
            """)
        guard case .violated(let violation) = result else {
            Issue.record("gave \(result)")
            return
        }
        #expect(violation.invariant == "AC1")
    }

    @Test func bulletListImplication() throws {
        // Paxos's Inv:
        //   \A mm \in msgs :  /\ mm.type = "2a"
        //                    /\ mm.bal = m.bal
        //                    => mm.val = m.val
        // The => aligned with the bullets takes the whole
        // conjunction as its antecedent.
        let result = try check("""
            ---- MODULE BulletImplies ----
            VARIABLE msgs
            Init == msgs = {[type |-> "1b", bal |-> 0],
                            [type |-> "2a", bal |-> 0, val |-> 1]}
            Next == UNCHANGED msgs
            Spec == Init /\\ [][Next]_msgs
            Inv == \\A m \\in msgs :
                     (m.type = "2a") =>
                       \\A mm \\in msgs :  /\\ mm.type = "2a"
                                         /\\ mm.bal = m.bal
                                         => mm.val = m.val
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func refinementFairnessMappedDefinition() throws {
        // EWD840's TDSpec: WF over an abstract action whose
        // mapped variable is a definition
        // (terminationDetected == tpos = 0 /\ color[0] = ...)
        // and whose other concrete variables are
        // unconstrained by the abstract action. Enabledness
        // must be decided without enumerating color'.
        let result = try check("""
            ---- MODULE RefFairMapped ----
            EXTENDS Naturals
            VARIABLES active, color, tpos
            detected == tpos = 0 /\\ color[0] = "white"
            terminated == ~ active
            Init == active = FALSE /\\ tpos = 1
                    /\\ color = [i \\in 0..1 |-> "black"]
            Next == tpos' = 0
                    /\\ color' = [color EXCEPT ![0] = "white"]
                    /\\ UNCHANGED active
            Spec == Init /\\ [][Next]_<<active, color, tpos>>
                    /\\ WF_<<active, color, tpos>>(Next)
            AbstractSpec == terminated
                            /\\ [][detected' = TRUE
                                  /\\ UNCHANGED active]_<<active, detected>>
                            /\\ WF_<<active, detected>>(
                                 detected' = TRUE
                                 /\\ UNCHANGED active)
            Live == <>detected
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY AbstractSpec Live
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func unchangedInForall() throws {
        // Corpus unchanged_in_forall: UNCHANGED under a
        // universal is an assignment shape, not a guard.
        let result = try check("""
            ---- MODULE UnchangedForall ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == \\A i \\in 1..2 : UNCHANGED x
            ====
            """, config: """
            INIT Init
            NEXT Next
            CHECK_DEADLOCK FALSE
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func existentialDomainThroughDefinition() throws {
        // SpanTreeTest's Next: \E m \in Nbrs(n) where
        // Nbrs reads the variable Edges through a
        // definition, so the binder domain cannot be
        // enumerated at lowering time.
        let result = try check("""
            ---- MODULE ExistentialDomainDef ----
            EXTENDS Naturals
            VARIABLES dist, Edges
            Nodes == {1, 2}
            Nbrs(n) == {m \\in Nodes : {m, n} \\in Edges}
            Init == dist = [n \\in Nodes |-> 0]
                    /\\ Edges = {{1, 2}}
            Next == \\E n \\in Nodes :
                      \\E m \\in Nbrs(n) :
                        /\\ dist' = [dist EXCEPT ![n] = 1]
                        /\\ Edges' = Edges
            Spec == Init /\\ [][Next]_<<dist, Edges>>
            TypeOK == dist \\in [Nodes -> Nat]
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeOK
            CHECK_DEADLOCK FALSE
            """)
        guard case .noViolationExhausted = result else {
            Issue.record("gave \(result)")
            return
        }
    }
}
