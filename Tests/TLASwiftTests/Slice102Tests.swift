import Foundation
import Testing
@testable import TLASwift

/// The 102nd slice: a CommunityModules subset. The
/// tlaplus/Examples run of slice 101 left seven models failing
/// only because `EXTENDS Functions` / `SequencesExt` / `SVG` /
/// `UndirectedGraphs` / `VectorClocks` had no module to load.
/// Those modules (and their Folds / FiniteSetsExt dependencies)
/// are plain TLA+ definitions upstream, so they are bundled as
/// definition modules the way Reals / Toolbox already are, with
/// equivalent formulations. SVGSerialize is the exception: TLC
/// overrides it to write a file; here it evaluates to TRUE and
/// writes nothing, which keeps verdicts and state counts but
/// produces no animation frames. Each test below pins
/// hand-computed values of the operators.
struct Slice102Tests {
    private func expectHolds(
        _ extends: String, _ assertions: String
    ) throws {
        let result = try checkTLA(source: """
            ---- MODULE Community ----
            EXTENDS \(extends)
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv == \(assertions)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func functionsModule() throws {
        try expectHolds("Functions", """
            /\\ Range([a |-> 1, b |-> 2]) = {1, 2}
            /\\ Restrict([a |-> 1, b |-> 2], {"a"}) = [a |-> 1]
            /\\ RestrictDomain([a |-> 1, b |-> 2],
                              LAMBDA k : k = "b") = [b |-> 2]
            /\\ RestrictValues([a |-> 1, b |-> 2],
                              LAMBDA v : v > 1) = [b |-> 2]
            /\\ IsRestriction([a |-> 1], [a |-> 1, b |-> 2])
            /\\ ~IsRestriction([a |-> 9], [a |-> 1, b |-> 2])
            /\\ Pointwise(<<1, 2>>, <<10, 20>>,
                         LAMBDA u, v : u + v) = <<11, 22>>
            /\\ AntiFunction([a |-> 1, b |-> 2])[2] = "b"
            /\\ IsInjective([a |-> 1, b |-> 2])
            /\\ ~IsInjective([a |-> 1, b |-> 1])
            /\\ Cardinality(Injection({1, 2}, {3, 4, 5})) = 6
            /\\ Cardinality(Surjection({1, 2}, {3, 4})) = 2
            /\\ Cardinality(Bijection({1, 2}, {3, 4})) = 2
            /\\ ExistsInjection({1}, {3, 4})
            /\\ ~ExistsSurjection({1}, {3, 4})
            /\\ ExistsBijection({1, 2}, {3, 4})
            /\\ SumFunction(<<1, 2, 3>>) = 6
            /\\ SumFunctionOnSet(<<1, 2, 3>>, {2, 3}) = 5
            /\\ FoldFunction(LAMBDA u, v : u * v, 1, <<2, 3>>) = 6
            """)
    }

    @Test func foldsAndFiniteSetsExtModules() throws {
        try expectHolds("FiniteSetsExt", """
            /\\ MapThenFoldSet(+, 0, LAMBDA v : v * v,
                              LAMBDA s : CHOOSE v \\in s : TRUE,
                              {1, 2, 3}) = 14
            /\\ FoldSet(+, 0, {1, 2, 3}) = 6
            /\\ SumSet({1, 2, 3}) = 6
            /\\ ProductSet({2, 3, 4}) = 24
            /\\ ReduceSet(+, {1, 2}, 10) = 13
            /\\ MapThenSumSet(LAMBDA v : v + 1, {1, 2}) = 5
            /\\ FlattenSet({{1, 2}, {3}}) = {1, 2, 3}
            /\\ SymDiff({1, 2}, {2, 3}) = {1, 3}
            /\\ Quantify({1, 2, 3}, LAMBDA v : v > 1) = 2
            /\\ kSubset(2, {1, 2, 3}) = {{1, 2}, {1, 3}, {2, 3}}
            /\\ Max({1, 7, 3}) = 7
            /\\ Min({1, 7, 3}) = 1
            /\\ Choices({{1, 2}, {3}}) = {{1, 3}, {2, 3}}
            /\\ ChooseUnique({1, 2, 3}, LAMBDA v : v = 2) = 2
            """)
    }

    @Test func sequencesExtModule() throws {
        try expectHolds("SequencesExt", """
            /\\ ToSet(<<1, 2, 1>>) = {1, 2}
            /\\ ToBag(<<1, 2, 1>>) = (1 :> 2 @@ 2 :> 1)
            /\\ Cardinality(SetToSeqs({1, 2})) = 2
            /\\ SetToSortSeq({3, 1, 2}, <) = <<1, 2, 3>>
            /\\ Cardinality(SetToAllKPermutations({1, 2})) = 5
            /\\ TupleOf({1, 2}, 2) = {<<1, 1>>, <<1, 2>>,
                                     <<2, 1>>, <<2, 2>>}
            /\\ Cardinality(SeqOf({1, 2}, 2)) = 7
            /\\ BoundedSeq({1}, 2) = {<<>>, <<1>>, <<1, 1>>}
            /\\ Contains(<<1, 2>>, 2) /\\ ~Contains(<<1, 2>>, 3)
            /\\ IsSorted(<<1, 2, 3>>, =<)
            /\\ Reverse(<<1, 2, 3>>) = <<3, 2, 1>>
            /\\ Remove(<<1, 2, 1>>, 1) = <<2>>
            /\\ ReplaceAll(<<1, 2, 1>>, 1, 9) = <<9, 2, 9>>
            /\\ SelectInSeq(<<5, 6, 7>>, LAMBDA v : v > 5) = 2
            /\\ SelectInSeq(<<5>>, LAMBDA v : v > 9) = 0
            /\\ SelectInSubSeq(<<5, 6, 7>>, 2, 3,
                              LAMBDA v : v > 6) = 3
            /\\ SelectLastInSeq(<<5, 6, 5>>, LAMBDA v : v = 5) = 3
            /\\ SelectLastInSubSeq(<<5, 6, 5>>, 1, 2,
                                  LAMBDA v : v = 5) = 1
            /\\ InsertAt(<<1, 3>>, 2, 2) = <<1, 2, 3>>
            /\\ ReplaceAt(<<1, 2>>, 2, 9) = <<1, 9>>
            /\\ RemoveAt(<<1, 2, 3>>, 2) = <<1, 3>>
            /\\ RemoveFirst(<<1, 2, 1>>, 1) = <<2, 1>>
            /\\ RemoveFirst(<<2>>, 1) = <<2>>
            /\\ RemoveFirstMatch(<<1, 2, 3>>,
                                LAMBDA v : v > 1) = <<1, 3>>
            /\\ Cons(0, <<1>>) = <<0, 1>>
            /\\ Snoc(1, <<0>>) = <<0, 1>>
            /\\ Front(<<1, 2, 3>>) = <<1, 2>>
            /\\ Last(<<1, 2, 3>>) = 3
            /\\ IsPrefix(<<1, 2>>, <<1, 2, 3>>)
            /\\ ~IsPrefix(<<1, 3>>, <<1, 2, 3>>)
            /\\ IsStrictPrefix(<<1>>, <<1, 2>>)
            /\\ IsSuffix(<<2, 3>>, <<1, 2, 3>>)
            /\\ IsStrictSuffix(<<3>>, <<1, 2, 3>>)
            /\\ Prefixes(<<1, 2>>) = {<<>>, <<1>>, <<1, 2>>}
            /\\ LongestCommonPrefix({<<1, 2, 3>>, <<1, 2, 9>>})
                   = <<1, 2>>
            /\\ Suffixes(<<1, 2>>) = {<<>>, <<2>>, <<1, 2>>}
            /\\ SeqMod(7, 3) = 1 /\\ SeqMod(6, 3) = 3
            """)
    }

    @Test func sequencesExtFoldsAndSubSeqs() throws {
        try expectHolds("SequencesExt", """
            /\\ FoldSeq(+, 0, <<1, 2, 3>>) = 6
            /\\ FoldLeft(LAMBDA u, v : u - v, 0, <<1, 2, 3>>) = -6
            /\\ FoldRight(LAMBDA u, v : u - v, <<1, 2, 3>>, 0) = 2
            /\\ FoldLeftDomain(+, 0, <<9, 9>>) = 3
            /\\ FoldRightDomain(+, <<9, 9>>, 0) = 3
            /\\ FlattenSeq(<< <<1, 2>>, <<3>> >>) = <<1, 2, 3>>
            /\\ FlattenSeq(<<>>) = <<>>
            /\\ Zip(<<1, 2>>, <<3, 4, 5>>) = << <<1, 3>>, <<2, 4>> >>
            /\\ Interleave(<<1, 2>>, <<3, 4>>)
                   = << <<1>>, <<3>>, <<2>>, <<4>> >>
            /\\ SubSeqs(<<1, 2>>) = {<<>>, <<1>>, <<2>>, <<1, 2>>}
            /\\ AllSubSeqs(<<1, 2>>) = {<<>>, <<1>>, <<2>>, <<1, 2>>}
            /\\ IndexFirstSubSeq(<<2, 3>>, <<1, 2, 3, 2, 3>>) = 2
            /\\ ReplaceSubSeqAt(2, <<9>>, <<2>>, <<1, 2, 3>>)
                   = <<1, 9, 3>>
            /\\ ReplaceFirstSubSeq(<<9>>, <<2>>, <<1, 2, 2>>)
                   = <<1, 9, 2>>
            /\\ ReplaceFirstSubSeq(<<9>>, <<7>>, <<1, 2>>) = <<1, 2>>
            /\\ ReplaceAllSubSeqs(<<9>>, <<1>>, <<1, 2, 1>>)
                   = <<9, 2, 9>>
            """)
    }

    @Test func undirectedGraphsModule() throws {
        // Two disjoint edges: {1,2} and {3,4}.
        try expectHolds("UndirectedGraphs", """
            LET G == [node |-> {1, 2, 3, 4},
                      edge |-> {{1, 2}, {3, 4}}]
                H == [node |-> {1, 2}, edge |-> {{1, 2}}]
            IN  /\\ IsUndirectedGraph(G)
                /\\ IsLoopFreeUndirectedGraph(G)
                /\\ ~IsUndirectedGraph(
                        [node |-> {1}, edge |-> {{1, 2}}])
                /\\ H \\in UndirectedSubgraph(G)
                /\\ <<1, 2>> \\in Path(G)
                /\\ <<1, 2, 1>> \\in Path(G)
                /\\ <<1, 2, 1>> \\notin SimplePath(G)
                /\\ AreConnectedIn(1, 2, G)
                /\\ ~AreConnectedIn(1, 3, G)
                /\\ ConnectedComponents(G) = {{1, 2}, {3, 4}}
                /\\ ~IsStronglyConnected(G)
                /\\ IsStronglyConnected(H)
                /\\ H \\in UndirectedGraphs({1, 2})
            """)
    }

    @Test func vectorClocksModule() throws {
        // Log entries carry a clock; entry 2 happened after
        // entry 1, entry 3 is concurrent with entry 2 but
        // after entry 1, so the log is causally ordered. The
        // reversed pair is not.
        try expectHolds("VectorClocks", """
            LET Log == << [clock |-> <<1, 0>>],
                          [clock |-> <<2, 0>>],
                          [clock |-> <<1, 1>>] >>
                Clock(e) == e.clock
            IN  /\\ IsCausalOrder(Log, Clock)
                /\\ ~IsCausalOrder(<<Log[2], Log[1]>>, Clock)
                /\\ IsCausalOrder(
                        CausalOrder(<<Log[2], Log[1]>>, Clock,
                                    LAMBDA e : 1,
                                    LAMBDA e : {1, 2}),
                        Clock)
            """)
    }

    @Test func letBindingShadowsStateVariable() throws {
        // A LET binding named like a state variable shadows it
        // in the LET body (MapThenFoldSet's `LET x == choose(s)`
        // is exactly this shape when the model has a variable
        // x). Before this slice the environment entry for the
        // variable won over the LET operator, so the fold read
        // the variable, never shrank its set, and recursed
        // until the stack overflowed.
        try expectHolds("Naturals", """
            /\\ (LET x == 5 IN x) = 5
            /\\ x = 0
            /\\ (LET f[s \\in SUBSET {1, 2}] ==
                    IF s = {} THEN 0
                    ELSE LET x == CHOOSE v \\in s : TRUE
                         IN  1 + f[s \\ {x}]
                IN  f[{1, 2}]) = 2
            """)
    }

    @Test func inliningDoesNotCaptureLetArguments() throws {
        // PreparedModel inlines a small operator at identifier
        // arguments. A LET-bound argument identifier is not a
        // plain read: its lazy definition may reference an
        // enclosing binder that a binder inside the callee
        // would capture after substitution (IsCausalOrder
        // passes LET-bound clocks to a helper quantifying over
        // `i`, the same name as the enclosing binder). The
        // same holds for an argument naming a definition whose
        // body references a name the callee binds.
        let result = try checkTLA(source: """
            ---- MODULE Capture ----
            EXTENDS Naturals, Sequences
            VARIABLE x
            I == 20
            B == I
            AllEqual(v) == \\A I \\in {10} : v = 20
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv ==
                /\\ AllEqual(B)
                /\\ \\A i \\in {2} :
                       LET a == <<1, 0>>
                           b == <<i, 0>>
                       IN  (\\A k \\in {1} : b[1] = 2)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
        // The VectorClocks shape itself, reduced: the helper
        // quantifies over i, and the LET-bound argument's
        // definition reads the enclosing i.
        try expectHolds("VectorClocks, Sequences", """
            LET Log == << [clock |-> <<1, 0>>],
                          [clock |-> <<2, 0>>] >>
            IN  \\A i \\in {2} :
                    \\A j \\in {1} :
                        LET a == Log[j].clock
                            b == Log[i].clock
                        IN  VectorClocksHappenedBefore(a, b)
            """)
    }

    @Test func operatorArgumentsCaptureTheirScope() throws {
        // An operator argument's body resolves names where it
        // was written, not where the callee invokes it:
        // FoldLeft passes `LAMBDA x, y : op(y, x)` to a callee
        // whose operator parameter is also `op`, and
        // FoldLeftDomain passes a lazy constructor mentioning
        // its own `seq` to a callee whose parameter is also
        // `seq`. Dynamic resolution recursed forever on both.
        try expectHolds("SequencesExt", """
            /\\ FoldLeft(LAMBDA u, v : u - v, 0, <<1, 2, 3>>) = -6
            /\\ FoldLeftDomain(+, 0, <<9, 9>>) = 3
            /\\ FoldRightDomain(+, <<9, 9>>, 0) = 3
            """)
        // Membership in a definition that returns a set
        // builder substitutes the argument into the body; a
        // binder in the body must not capture the argument's
        // free names (SubSeqs binds i and j, and the argument
        // here reads the enclosing i).
        try expectHolds("SequencesExt", """
            \\A i \\in {1} :
                <<2, 3>> \\notin SubSeqs(SubSeq(<<1, 2, 3>>, 1, i))
            """)
    }

    @Test func cfgSubstitutionMayUseAssignedConstants() throws {
        // MCtcp's shape: `Peers <- peers` where `peers == {A, B}`
        // and A, B are model values assigned in the same .cfg.
        // Resolving substitutions before assignments evaluated
        // `peers` with A still unknown.
        let result = try checkTLA(
            source: """
                ---- MODULE Main ----
                EXTENDS Sub
                CONSTANTS A, B
                peers == {A, B}
                ====
                """,
            config: """
                CONSTANTS
                    A = A
                    B = B
                CONSTANT
                    Peers <- peers
                SPECIFICATION Spec
                INVARIANT Inv
                """,
            modules: ["Sub": """
                ---- MODULE Sub ----
                CONSTANT Peers
                VARIABLE x
                Init == x \\in Peers
                Next == x' = x
                Spec == Init /\\ [][Next]_x
                Inv == TRUE
                ====
                """])
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func fairnessOverNextItself() throws {
        // WF_vars(Next): fairness on the whole next-state
        // relation, which is fairness on the disjunction of
        // its actions (YoYo's Spec). The counter must reach 1
        // under weak fairness even though stuttering forever
        // is otherwise allowed.
        let result = try checkTLA(source: """
            ---- MODULE FairNext ----
            EXTENDS Naturals
            VARIABLE x
            vars == <<x>>
            Init == x = 0
            Inc == x' = 1
            Stay == x' = x
            Next == Inc \\/ Stay
            Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
            Prop == <>(x = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Prop\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func fairnessOverDefinitionAndExistential() throws {
        // tcp's Spec: WF_vars(System) where System is a
        // disjunction of actions, and WF_vars(\E p \in Peers :
        // Close(p)), fairness on the combined action over all
        // instances, not per instance.
        let result = try checkTLA(source: """
            ---- MODULE FairShapes ----
            EXTENDS Naturals
            VARIABLE x
            vars == <<x>>
            Init == x = 0
            Inc(p) == x' = p
            Stay == x' = x
            System == (\\E p \\in {1} : Inc(p)) \\/ Stay
            Next == System
            Spec == Init /\\ [][Next]_vars
                        /\\ WF_vars(System)
                        /\\ WF_vars(\\E p \\in {1} : Inc(p))
            Prop == <>(x = 1)
            ====
            """, config: "SPECIFICATION Spec\nPROPERTY Prop\n")
        #expect(result == .noViolationExhausted(exploredStates: 2),
                "gave \(result)")
    }

    @Test func subsetCodomainMembershipDoesNotEnumerate() throws {
        // YoYo's TypeOK: mailbox \in [Nodes -> SUBSET Messages]
        // with 35 messages. Membership in SUBSET S is symbolic
        // (subset check); evaluating the codomain enumerated
        // the powerset and crashed.
        try expectHolds("Naturals", """
            /\\ (LET f == [n \\in {1, 2} |-> {1}]
                 IN  f \\in [{1, 2} -> SUBSET (1..35)])
            /\\ [edge |-> {{1, 2}}]
                   \\in [edge : SUBSET {{a, b} :
                       <<a, b>> \\in (1..6) \\X (1..6)}]
            """)
    }

    @Test func ioEnvIsARecord() throws {
        // IOUtils' IOEnv is the process environment as a
        // record; trace-validation specs branch on
        // `"JSON" \\in DOMAIN IOEnv`.
        try expectHolds("IOUtils", """
            /\\ DOMAIN IOEnv \\subseteq STRING
            /\\ "TLA_SWIFT_SLICE102_UNSET" \\notin DOMAIN IOEnv
            """)
    }

    @Test func svgModule() throws {
        // Element constructors build records; SVGSerialize
        // evaluates to TRUE without writing a file (TLC's
        // override writes one), so animation specs check with
        // the same verdicts and state counts.
        try expectHolds("SVG", """
            LET C == Circle(10, 20, 5, ("fill" :> "red"))
                Doc == SVGDoc(Group(<<C>>, <<>>), 0, 0, 100, 50,
                              <<>>)
            IN  /\\ C.name = "circle"
                /\\ C.attrs.cx = "10" /\\ C.attrs.cy = "20"
                /\\ C.attrs.r = "5" /\\ C.attrs.fill = "red"
                /\\ C.children = <<>> /\\ C.innerText = ""
                /\\ Line(1, 2, 3, 4, <<>>).name = "line"
                /\\ Rect(1, 2, 3, 4, <<>>).attrs.width = "3"
                /\\ Text(1, 2, "hi", <<>>).innerText = "hi"
                /\\ Image(1, 2, 3, 4, "a.png", <<>>).name = "image"
                /\\ Svg(<<C>>, <<>>).children = <<C>>
                /\\ Doc.name = "svg"
                /\\ Doc.attrs.viewBox = "0 0 100 50"
                /\\ PointOnLine([x |-> 0, y |-> 0],
                               [x |-> 10, y |-> 20], 2)
                       = [x |-> 5, y |-> 10]
                /\\ SVGSerialize(Doc, "frame_", 0)
            """)
    }
}
