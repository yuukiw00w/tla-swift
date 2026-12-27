import Foundation
import Testing
@testable import TLASwift

/// Slice 115: the Examples residual thirteen. Parse gaps
/// (FiniteMonotonic's `\cdot` action composition,
/// MCQuicksort/byzpaxos subexpression `!(args)`,
/// NanoBlockchain's cfg `= [Module]` scoped override),
/// unknown names (EWD998ChanID's nested INSTANCE chain,
/// TestGraphs' operator-constant INSTANCE substitution),
/// MCBinarySearch's function-set enumeration, and the five
/// 60 s timeouts.
struct Slice115Tests {
    // MARK: Action composition

    @Test func actionComposition() throws {
        // FiniteMonotonic: Increment(n) \cdot Reduction.
        // The intermediate state is existential: Inc takes
        // x to x + 1, then Reset reads that intermediate
        // value (not the current one) and zeroes it once
        // it reaches 2. States {0, 1} only; reading the
        // current x in Reset would reach 2 as well.
        let result = try checkTLA(source: """
            ---- MODULE Compose ----
            VARIABLE x
            Init == x = 0
            Inc == x' = x + 1
            Reset == x' = IF x >= 2 THEN 0 ELSE x
            Next == Inc \\cdot Reset
            Spec == Init /\\ [][Next]_x
            Inv == x <= 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func actionCompositionGuardsAndDisjunction() throws {
        // A guard in the second action reads the
        // intermediate state; a disjunction in the first
        // action gives one composed path per disjunct.
        let guarded = try checkTLA(source: """
            ---- MODULE ComposeGuard ----
            VARIABLE x
            Init == x \\in {0, 1}
            Inc == x' = x + 1
            Finish == /\\ x = 2
                      /\\ x' = 99
            Next == (Inc \\cdot Finish) \\/ UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x \\in {0, 1, 99}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(guarded == .noViolationExhausted(exploredStates: 3),
                "gave \(guarded)")
        let disjunct = try checkTLA(source: """
            ---- MODULE ComposeDisj ----
            VARIABLE x
            Init == x = 0
            Step == \\/ x' = x + 1
                    \\/ x' = x + 2
            Scale == x' = x * 10
            Next == IF x < 10 THEN Step \\cdot Scale
                    ELSE UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x \\in {0, 10, 20}
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            maxStates: 100)
        #expect(disjunct == .noViolationExhausted(exploredStates: 3),
                "gave \(disjunct)")
    }

    @Test func actionCompositionUnchangedAndEnabled() throws {
        // MCReplicatedLog: ExecuteTx assigns executed and
        // leaves log UNCHANGED, then Reduction reads both
        // intermediate values. ENABLED of a composition
        // is the existential reading too. (The invariant's
        // product-over-two is parenthesised: SANY rejects
        // adjacent * and \div, both precedence 13, as
        // ambiguous; slice 157.)
        let result = try checkTLA(source: """
            ---- MODULE ComposeVars ----
            EXTENDS Naturals
            VARIABLES a, b
            Init == a = 0 /\\ b = 5
            Bump == /\\ a' = a + 1
                    /\\ UNCHANGED b
            Drain == /\\ b' = b - a
                     /\\ UNCHANGED a
            Next == IF a < 2 THEN Bump \\cdot Drain
                    ELSE UNCHANGED <<a, b>>
            Spec == Init /\\ [][Next]_<<a, b>>
            Inv == /\\ a <= 2
                   /\\ b = 5 - ((a * (a - 1)) \\div 2) - a
                   /\\ ENABLED (Bump \\cdot Drain)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        // (0,5) -> mid (1,5) -> (1,4) -> mid (2,4) -> (2,2)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func actionCompositionAssumeAndProofDefinition() throws {
        // FiniteMonotonic guards its model with
        // ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot")
        // = "true": composition is implemented, so the
        // flag reads "true". byzpaxos' VoteProof defines
        // a proof-local operator with a bare definition
        // step, `<1> P(b) == ...`, no DEFINE keyword.
        let result = try checkTLA(source: """
            ---- MODULE ComposeAssume ----
            EXTENDS TLC
            ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot") = "true"
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x = 0
            THEOREM VT0 == x >= 0
            <1> P(b) == b >= 0
            <1>1. P(0)
              OBVIOUS
            <1>2. QED
              BY <1>1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func actionCompositionBinderCapture() throws {
        // MCReplicatedLog: ExecuteTx(n) assigns
        // executed' = [executed EXCEPT ![n] = @ + 1]
        // (free action parameter n), then Reduction
        // assigns executed' = [n \in Node |->
        // executed[n] - m]. Substituting the intermediate
        // executed under Reduction's binder n must not
        // capture the parameter n: only node n's count
        // rises, not every node's. (Reduction here is
        // the identity m = 0, with a sum guard bounding
        // the state space.)
        let result = try checkTLA(source: """
            ---- MODULE ComposeCapture ----
            EXTENDS Naturals
            Node == {1, 2, 3}
            VARIABLE executed
            Sum == executed[1] + executed[2] + executed[3]
            Init == executed = [n \\in Node |-> 0]
            ExecuteTx(n) ==
                /\\ Sum < 2
                /\\ executed' = [executed EXCEPT ![n] = @ + 1]
            Reduction ==
                executed' = [n \\in Node |-> executed[n]]
            Next == \\E n \\in Node :
                      (ExecuteTx(n) \\cdot Reduction)
                      \\/ UNCHANGED executed
            Spec == Init /\\ [][Next]_executed
            Inv == Sum <= 2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            maxStates: 100)
        // Nonnegative triples with sum <= 2: C(5, 3) = 10.
        // Capture would increment every node at once and
        // break the invariant in one step.
        #expect(result == .noViolationExhausted(exploredStates: 10),
                "gave \(result)")
    }

    // MARK: Subexpression instantiation !(args)

    @Test func subexpressionInstantiation() throws {
        // byzpaxos: SafeAtProp!(b, v) instantiates the
        // theorem statement's bound variables;
        // LiveAssumption!(Q, b) instantiates an
        // existential definition's binders.
        let result = try checkTLA(source: """
            ---- MODULE SubexprApply ----
            EXTENDS Naturals
            VARIABLE x
            THEOREM NonNeg == \\A n \\in Nat : n >= 0
            Picked == \\E n \\in 1..3 : x = n
            Init == x = 2
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == NonNeg!(x) /\\ Picked!(2) /\\ ~Picked!(1)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func subexpressionSelectionShapes() throws {
        // MCQuicksort's a!2!2!1!(I): conjunct 2 is an IF,
        // its subexpression 2 is the THEN branch, whose
        // conjunct 1 is the existential being
        // instantiated. SafeLemma!2!(c): subexpression 2
        // of an implication is its consequent.
        let result = try checkTLA(source: """
            ---- MODULE SubexprShapes ----
            VARIABLES x, y
            A == /\\ x = 0
                 /\\ IF x = 0
                      THEN /\\ \\E n \\in 1..3 : y = n
                           /\\ y >= 1
                      ELSE y = 9
                 /\\ y <= 3
            THEOREM Lemma == x >= 0 => \\A n \\in 1..3 : n + x >= 1
            Init == x = 0 /\\ y = 2
            Next == UNCHANGED <<x, y>>
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == A!2!2!1!(2) /\\ Lemma!2!(1) /\\ A!2!1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func subexpressionThroughLetAndCall() throws {
        // KnowsSafeAt(ac, b, v)!1!1!(BQ): the definition
        // body is a LET whose subexpression 1 is the IN
        // body (a disjunction); selecting into it keeps
        // the LET bindings in scope.
        let result = try checkTLA(source: """
            ---- MODULE SubexprLet ----
            VARIABLE x
            P(k) == LET base == k + 1
                    IN \\/ \\E n \\in 1..3 : x = base + n
                       \\/ x = 0
            Init == x = 4
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == P(1)!1!1!(2) /\\ ~P(1)!1!2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func proofStepReferenceAsExpression() throws {
        // VoteProof: `<4>6. SafeAt(e, w)' <=> <4>4`
        // uses an earlier proof step's statement as an
        // expression operand. The step reference must
        // parse (and the following BY must not make it
        // look like a new step start).
        let result = try checkTLA(source: """
            ---- MODULE StepRef ----
            VARIABLE x
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == x = 0
            THEOREM T == x >= 0
            <1>1. x >= 0
              OBVIOUS
            <1>2. x >= 0 <=> <1>1
              BY <1>1
            <1>3. QED
              BY <1>2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func membershipInHugeFunctionSetDefinition() throws {
        // NanoBlockchain TypeInvariant:
        // distributedLedger \in [Node -> Ledger] where
        // Ledger == [Hash -> SignedBlock \cup {NoBlock}]
        // and SignedBlock is a record set of 318 blocks.
        // The Ledger function set has 319^3 elements and
        // must never be enumerated to decide membership
        // of one ledger value; membership is structural.
        let result = try checkTLA(source: """
            ---- MODULE HugeLedger ----
            Hash == {1, 2, 3}
            Block == [previous : Hash, balance : 0..3,
                      destination : {1, 2}]
            SignedBlock == [block : Block,
                            signature : [data : Hash,
                                         signedWith : {1, 2}]]
            NoBlock == 99
            Ledger == [Hash -> SignedBlock \\cup {NoBlock}]
            Node == {1, 2}
            VARIABLE distributedLedger
            Init == distributedLedger =
                      [n \\in Node |->
                         [h \\in Hash |-> NoBlock]]
            Next == UNCHANGED distributedLedger
            Spec == Init /\\ [][Next]_distributedLedger
            TypeInvariant ==
                distributedLedger \\in [Node -> Ledger]
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT TypeInvariant
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func recursiveLetFunctionDefinition() throws {
        // VoteProof's SafeAt: LET SA[bb \in Ballot] ==
        // ... SA[c] ... IN SA[b], a recursive function
        // definition. SA[c] is evaluated on demand with
        // SA still in scope, not by constructing the
        // whole function eagerly (which reads SA before
        // it is bound).
        let result = try checkTLA(source: """
            ---- MODULE RecursiveLet ----
            EXTENDS Naturals
            VARIABLE x
            Safe(b) ==
              LET SA[bb \\in 0..3] ==
                    \\/ bb = 0
                    \\/ \\E c \\in 0..(bb - 1) : SA[c] /\\ x >= c
              IN SA[b]
            Init == x = 2
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == Safe(3) /\\ Safe(0)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func definitionExpansionLetCapture() throws {
        // NanoBlockchain ProcessBlock: \E block \in
        // received[node] : ProcessOpenBlock(node, block),
        // whose body is LET block == signedBlock.block
        // IN ... Substituting signedBlock := block into
        // that LET must not capture the existential's
        // block by the LET's block.
        let result = try checkTLA(source: """
            ---- MODULE LetCapture ----
            EXTENDS Sequences
            VARIABLES received, done
            Process(signedBlock) ==
              LET block == signedBlock.block
              IN received' = <<block.type>>
            Init == /\\ received =
                      <<[block |-> [type |-> "send"],
                         signature |-> 1]>>
                    /\\ done = FALSE
            Next == IF done
                      THEN UNCHANGED <<received, done>>
                      ELSE /\\ \\E block \\in {received[1]} :
                                 Process(block)
                           /\\ done' = TRUE
            Spec == Init /\\ [][Next]_<<received, done>>
            Inv == Len(received) = 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    // MARK: cfg = [Module] scoped override

    @Test func cfgScopedOverrideEqualsForm() throws {
        // NanoBlockchain's cfg: `NoHash = [Nano]NoHashVal`
        // overrides Nano's NoHash definition (a CHOOSE
        // over an unbounded set) with the model value,
        // scoped to the instantiated module.
        let inner = """
            ---- MODULE InnerVal ----
            CONSTANT Hash
            NoHash == CHOOSE h : h \\notin Hash
            VARIABLE x
            Init == x = NoHash
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE ScopedEquals ----
            CONSTANTS Hash, NoHashVal
            VARIABLE x
            I == INSTANCE InnerVal
            Inv == x = NoHashVal
            ====
            """, config: """
            CONSTANTS
              Hash = {h1, h2}
              NoHashVal = NoHashVal
              NoHash = [InnerVal]NoHashVal
            SPECIFICATION I!Spec
            INVARIANT Inv
            """, modules: ["InnerVal": inner])
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    // MARK: Nested INSTANCE chain

    @Test func nestedInstanceChainReference() throws {
        // EWD998ChanID: EWD998Chan!EWD998!TD!Safe, three
        // INSTANCE levels deep, read as one qualified
        // name (and the call form likewise).
        let leaf = """
            ---- MODULE Leaf ----
            VARIABLE x
            Safe == x >= 0
            AtLeast(n) == x >= n
            ====
            """
        let mid = """
            ---- MODULE Mid ----
            VARIABLE x
            TD == INSTANCE Leaf
            ====
            """
        let outer = """
            ---- MODULE Outer ----
            VARIABLE x
            EWD998 == INSTANCE Mid
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE NestedChain ----
            VARIABLE x
            E == INSTANCE Outer
            Init == x = 0
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == E!EWD998!TD!Safe /\\ E!EWD998!TD!AtLeast(0)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            modules: ["Leaf": leaf, "Mid": mid, "Outer": outer])
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    // MARK: Operator-constant INSTANCE substitution

    @Test func operatorConstantLambdaSubstitution() throws {
        // TestGraphs: INSTANCE TLCMC WITH Constraint <-
        // LAMBDA s, l : TRUE, where Constraint(_, _) is
        // an operator constant of the instantiated
        // module. Calls to it become the lambda body.
        let inner = """
            ---- MODULE InnerOp ----
            CONSTANT Constraint(_, _)
            VARIABLE x
            Init == x = 0
            Next == x' = IF Constraint(x, 0) THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE OpLambda ----
            VARIABLE x
            INSTANCE InnerOp WITH
                Constraint <- LAMBDA s, l : s < 2
            Inv == x <= 2
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            modules: ["InnerOp": inner])
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func operatorConstantDefinitionSubstitution() throws {
        // The same substitution by a definition name:
        // Constraint <- MyConstraint renames the calls.
        let inner = """
            ---- MODULE InnerOp2 ----
            CONSTANT Constraint(_, _)
            VARIABLE x
            Init == x = 0
            Next == x' = IF Constraint(x, 0) THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE OpDef ----
            VARIABLE x
            MyConstraint(s, l) == s < 1
            INSTANCE InnerOp2 WITH Constraint <- MyConstraint
            Inv == x <= 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            modules: ["InnerOp2": inner])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func fairnessEnabledPlusCalNext() throws {
        // TestGraphs: WF_vars(Next) over a PlusCal-style
        // Next (a disjunction of label actions, each an
        // IF assigning some variables and UNCHANGED the
        // rest). The fairness enabled check solves
        // Next /\ vars' /= vars in each state; a label
        // whose pc guard is false must contribute no
        // solutions, not a domain error for the variables
        // its IF branch would assign.
        let result = try checkTLA(source: """
            ---- MODULE FairNext ----
            EXTENDS Naturals, Sequences
            VARIABLES S, pc, i
            vars == <<S, pc, i>>
            Init == /\\ S = <<1>>
                    /\\ pc = "init"
                    /\\ i = 1
            init == /\\ pc = "init"
                    /\\ IF i <= Len(S)
                          THEN /\\ i' = i + 1
                               /\\ pc' = "scsr"
                          ELSE /\\ pc' = "Done"
                               /\\ UNCHANGED i
                    /\\ UNCHANGED S
            scsr == /\\ pc = "scsr"
                    /\\ IF Len(S) # 0
                          THEN /\\ \\E idx \\in 1..Len(S) :
                                     S' = SubSeq(S, idx + 1, Len(S))
                               /\\ pc' = "Done"
                          ELSE /\\ pc' = "Done"
                               /\\ UNCHANGED S
                    /\\ UNCHANGED i
            Terminating == pc = "Done" /\\ UNCHANGED vars
            Next == init \\/ scsr \\/ Terminating
            Spec == /\\ Init
                    /\\ [][Next]_vars
                    /\\ WF_vars(Next)
            Termination == <>(pc = "Done")
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Termination
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    @Test func refinementFairnessEnabled() throws {
        // TestGraphs' Refinement property: MCR!Spec
        // where MCR maps S <- SeqToSet(S) etc. The
        // abstract WF's enabled check reads the abstract
        // action over the mapped state: (SeqToSet(S))'
        // is the abstract next value, an unknown to
        // solve for, not a domain to enumerate for the
        // concrete S'.
        let abstract = """
            ---- MODULE AbstractFair ----
            VARIABLES S, done
            vars == <<S, done>>
            Init == S = {1} /\\ done = FALSE
            Next == /\\ ~done
                    /\\ S' = {}
                    /\\ done' = TRUE
            Spec == /\\ Init
                    /\\ [][Next]_vars
                    /\\ WF_vars(Next)
            ====
            """
        let result = try checkTLA(source: """
            ---- MODULE RefineFair ----
            EXTENDS Sequences
            VARIABLES S, done
            SeqToSet(s) == {s[i] : i \\in 1..Len(s)}
            M == INSTANCE AbstractFair WITH
                   S <- SeqToSet(S),
                   done <- done # <<>>
            Init == S = <<1>> /\\ done = <<>>
            Next == /\\ S' = <<>>
                    /\\ done' = <<1>>
            Spec == Init /\\ [][Next]_<<S, done>>
            Refinement == M!Spec
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Refinement
            """, modules: ["AbstractFair": abstract])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func specEventuallyAlwaysActionAssumption() throws {
        // FiniteMonotonic FairSpec: WF_vars(Gossip) /\
        // <>[][Gossip]_vars -- from some point only
        // Gossip steps (or stuttering) occur. That is a
        // spec assumption restricting fair cycles, not
        // a property to prove: without it the cycle
        // Increment forever violates Convergence, with
        // it every fair cycle stutters at a synced
        // counter or gossips to one.
        let result = try checkTLA(source: """
            ---- MODULE FairAssumption ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Increment == x' = x + 1
            Sync == x' = 0
            Next == Increment \\/ Sync
            Spec == /\\ Init
                    /\\ [][Next]_x
                    /\\ WF_x(Sync)
                    /\\ <>[][Sync]_x
            Convergence == []<>(x = 0)
            Constraint == x <= 2
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY Convergence
            CONSTRAINT Constraint
            """)
        #expect(result == .noViolationExhausted(exploredStates: 3),
                "gave \(result)")
    }

    // MARK: Lazy function-set enumeration

    @Test func lazyFunctionSetFilter() throws {
        // MCBinarySearch: SortedSeqs filters
        // UNION {[1..n -> Values] : n \in 1..8}; the
        // n = 8 function set alone has 5^8 = 390,625
        // elements, over the enumeration cap, but the
        // sorted survivors are few. Filtering must
        // generate candidates lazily instead of
        // materialising each function set.
        // Sorted sequences of length 1...9 over 1..4:
        // sum C(n+3, 3) = 714.
        let result = try checkTLA(source: """
            ---- MODULE LazySorted ----
            EXTENDS Sequences
            VARIABLE seq
            Sorted == {ss \\in UNION {[1..n -> 1..4] : n \\in 1..9} :
                         \\A i, j \\in 1..Len(ss) :
                           i < j => ss[i] <= ss[j]}
            Init == seq \\in Sorted
            Next == UNCHANGED seq
            Spec == Init /\\ [][Next]_seq
            Inv == Len(seq) >= 1
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n",
            maxStates: 10_000)
        #expect(result == .noViolationExhausted(exploredStates: 714),
                "gave \(result)")
    }

    // MARK: Regression fixes (Examples 106/120 -> 107/120)

    @Test func binderShadowingConstantsNotFolded() throws {
        // Paxos' OneValuePerBallot quantifies over binders
        // named v1, v2, which are also the cfg's model
        // values: `\A v1, v2 \in Value : ... => v1 = v2`.
        // Constant folding must not evaluate `v1 = v2`
        // under the binders in the constant environment,
        // where the model values are distinct, and fold
        // the consequent to FALSE. The same holds for an
        // operator's parameters shadowing constants, and
        // for a LET binding shadowing a constant.
        let result = try checkTLA(source: """
            ---- MODULE ShadowFold ----
            CONSTANTS v1, v2
            Value == {v1, v2}
            VARIABLE x
            Same(v1, v2) == v1 = v2
            Init == x = v1
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == /\\ \\A v1, v2 \\in Value :
                         (x = v1 /\\ x = v2) => v1 = v2
                   /\\ Same(v1, v1)
                   /\\ ~Same(v1, v2)
                   /\\ (LET v1 == v2 IN v1 = v2)
            ====
            """, config: """
            CONSTANTS v1 = v1 v2 = v2
            SPECIFICATION Spec
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func enabledSearchKeepsPartialAssignments() throws {
        // ENABLED / fairness-enabled solving needs one
        // solution, but truncating the partial assignments
        // of an early conjunct to one is unsound: the
        // first `x' \\in {0, 1}` assignment (x' = 0) fails
        // the later `x' # x`, while x' = 1 satisfies both.
        // ACP_NB's fairness enabled check lost its action
        // this way and AC3_2 was reported violated.
        let result = try checkTLA(source: """
            ---- MODULE EnabledPartial ----
            VARIABLE x
            Init == x = 0
            Next == x' \\in {0, 1}
            Spec == /\\ Init
                    /\\ [][Next]_x
                    /\\ WF_x(\\E n \\in {0, 1} : x' = n)
            Inv == ENABLED (/\\ x' \\in {0, 1}
                            /\\ x' # x)
            EventuallyOne == <>(x = 1)
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            PROPERTY EventuallyOne
            """)
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func setBuilderUnderParameterNotFolded() throws {
        // A set builder under an operator parameter is
        // closed modulo that parameter, but folding it by
        // evaluating in the constant environment reads
        // the constant of the same name instead of the
        // parameter: with an infinite binder domain
        // that evaluation never returns (the tcp /
        // EWD998 / FiniteMonotonic segfaults). The
        // builder must stay symbolic and evaluate per
        // call.
        let result = try checkTLA(source: """
            ---- MODULE BuilderFold ----
            CONSTANTS v1
            VARIABLE x
            Pick(v1) == {y \\in 0..3 : y = v1}
            Init == x = 1
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == Pick(1) = {1} /\\ Pick(2) = {2}
            ====
            """, config: """
            CONSTANTS v1 = v1
            SPECIFICATION Spec
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func fairnessEnabledCacheDefinitionScope() throws {
        // The fairness-enabled cache key is the variables
        // the enabled check reads, transitively through
        // definitions. A definition body resolves its
        // free names in its own scope: the binder `y` in
        // the fairness action does not shadow the
        // variable `y` that Act reads, so `y` belongs in
        // the key. Without it the enabled result at
        // (0, 0) was reused at (0, 1) and the strong
        // fairness instance looked disabled everywhere.
        let result = try checkTLA(source: """
            ---- MODULE FairScope ----
            VARIABLE x, y
            Init == x = 0 /\\ y \\in {0, 1}
            Act == x' = y /\\ UNCHANGED y
            Next == \\/ Act
                    \\/ (y' = 1 - y /\\ UNCHANGED x)
                    \\/ UNCHANGED <<x, y>>
            Spec == /\\ Init
                    /\\ [][Next]_<<x, y>>
                    /\\ SF_<<x, y>>(\\E y \\in {0} : Act)
                    /\\ WF_<<x, y>>(y' = 1 - y /\\ UNCHANGED x)
            EventuallyOne == <>(x = 1)
            ====
            """, config: """
            SPECIFICATION Spec
            PROPERTY EventuallyOne
            """)
        #expect(result == .noViolationExhausted(exploredStates: 4),
                "gave \(result)")
    }

    @Test func letValueCacheBinderShadow() throws {
        // A LET binding's free names resolve where the
        // LET is written: a binder in the body
        // shadowing `x` captures neither the value nor
        // its memoised first evaluation.
        let result = try checkTLA(source: """
            ---- MODULE LetShadow ----
            VARIABLE x
            Init == x = 1
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            Inv == LET v == x
                   IN (\\A x \\in {2} : v = 1) /\\ v = 1
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func lazyConstructorParameterShadow() throws {
        // A lazy function-constructor argument bound to
        // a parameter named like a LET binding the
        // constructor reads: applying it must resolve
        // the constructor's free names in its captured
        // scope, not apply the parameter to itself
        // forever (SequencesExt's Interleave, whose
        // Last(u) binds the constructor to Last's
        // parameter `s`).
        let result = try checkTLA(source: """
            ---- MODULE LazyShadow ----
            EXTENDS SequencesExt
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv == /\\ Interleave(<<1, 2>>, <<3, 4>>)
                        = << <<1>>, <<3>>, <<2>>, <<4>> >>
                   /\\ (LET s == <<1, 2>>
                          u == [i \\in 1..Len(s) |-> s[i]]
                       IN Last(u) = 2)
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            """)
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }
}
