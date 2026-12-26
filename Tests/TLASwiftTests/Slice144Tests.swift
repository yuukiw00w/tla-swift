import Testing
@testable import TLASwift

/// Slice 144: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- EXCEPT
/// evaluation 65% inclusive, retain/release
/// about 31% combined; GameOfLife full run
/// (65,536 states) -- function application 89%
/// inclusive, retain/release about 32%
/// combined, with the AnalyzedOperator copy
/// witness among the retain callers and the
/// structural order walks (scalarContainerOrder,
/// chooseOrdered, validateComparableElements)
/// re-walking tuple leaves per neighbour point.
/// The order walks now borrow their operands
/// instead of copying arrays out of them, the
/// operator box caches the call-path fields the
/// evaluator read through `box.value` (copying
/// the whole operator struct per read), and
/// LET evaluation builds its binding-id list
/// once. These tests pin the semantics: order
/// decisions (including the nil shapes),
/// CHOOSE order, comparability failures, LET
/// capture, and the box's cached fields.
struct Slice144Tests {
    private func tuple(_ values: [Value]) -> Value {
        .array(values)
    }

    @Test func scalarTupleOrderShapes() {
        // Decided by the first differing scalar,
        // bool before int, length before elements.
        #expect(
            scalarTupleOrder(
                tuple([.int(1), .int(9)]),
                tuple([.int(2), .int(0)])) == -1)
        #expect(
            scalarTupleOrder(
                tuple([.bool(true)]),
                tuple([.int(-5)])) == -1)
        #expect(
            scalarTupleOrder(
                tuple([.int(9)]),
                tuple([.int(0), .int(0)])) == -1)
        #expect(
            scalarTupleOrder(
                tuple([.int(1), .bool(false)]),
                tuple([.int(1), .bool(false)])) == 0)
        // A non-scalar leaf anywhere makes the
        // order undecidable here, even past a
        // prefix that already differs: callers
        // read nil as "not a scalar tuple".
        #expect(
            scalarTupleOrder(
                tuple([.int(1), .string("x")]),
                tuple([.int(2), .int(0)])) == nil)
        #expect(
            scalarTupleOrder(
                tuple([.int(1)]),
                tuple([.string("x")])) == nil)
        #expect(scalarTupleOrder(.int(1), .int(2)) == nil)
        #expect(
            isScalarTuple(tuple([.int(1), .bool(true)])))
        #expect(!isScalarTuple(tuple([.int(1), .string("x")])))
        #expect(!isScalarTuple(.int(1)))
        #expect(isScalarTuple(tuple([])))
    }

    @Test func scalarContainerOrderShapes() {
        // Nested containers order by rank, count,
        // then elements; a decided prefix returns
        // before a variable-shape leaf is reached,
        // exactly as before.
        #expect(
            scalarContainerOrder(
                tuple([.int(1), .string("x")]),
                tuple([.int(2), .int(0)])) == -1)
        #expect(
            scalarContainerOrder(
                .set([tuple([.int(1), .int(2)])]),
                .set([tuple([.int(1), .int(3)])])) == -1)
        #expect(
            scalarContainerOrder(
                .dictionary([
                    DictionaryEntry(
                        key: tuple([.int(1), .int(1)]),
                        value: .bool(false)),
                    DictionaryEntry(
                        key: tuple([.int(1), .int(2)]),
                        value: .bool(true)),
                ]),
                .dictionary([
                    DictionaryEntry(
                        key: tuple([.int(1), .int(1)]),
                        value: .bool(false)),
                    DictionaryEntry(
                        key: tuple([.int(1), .int(2)]),
                        value: .bool(false)),
                ])) == 1)
        #expect(
            scalarContainerOrder(
                .string("a"), .string("b")) == nil)
        #expect(isScalarContainer(tuple([.int(1), .int(2)])))
        #expect(
            !isScalarContainer(tuple([.int(1), .string("x")])))
    }

    @Test func chooseOrderAndComparability() throws {
        let small = tuple([.int(0), .int(1)])
        let tall = tuple([.int(1), .int(0)])
        let wide = tuple([.int(1), .int(2)])
        #expect(
            chooseOrdered([wide, small, tall])
                == [small, tall, wide])
        #expect(
            chooseOrdered([small, tall, wide])
                == [small, tall, wide])
        // String tuples keep the intern-aware
        // order path: the order is by intern
        // rank (first appearance), so pin that
        // it is a permutation and idempotent
        // rather than alphabetical.
        let a = tuple([.string("a"), .int(2)])
        let b = tuple([.string("b"), .int(1)])
        let ordered = chooseOrdered([b, a])
        #expect(Set(ordered) == Set([a, b]))
        #expect(chooseOrdered(ordered) == ordered)
        // Comparability: scalar tuples and one
        // scalar kind pass; mixed kinds and typed
        // model values of two types fail.
        try validateComparableElements([small, tall])
        try validateComparableElements(
            [.modelValue("n1"), .modelValue("n2")])
        #expect(throws: TLAError.self) {
            try validateComparableElements(
                [.int(1), .string("a")])
        }
        #expect(throws: TLAError.self) {
            try validateComparableElements(
                [.modelValue("t_1"), .modelValue("u_1")])
        }
    }

    @Test func operatorBoxCachesCallPathFields() {
        var analyzed = AnalyzedOperator(
            name: "Slice144F", kind: .helper,
            parameters: [
                AnalyzedParameter(
                    label: nil, name: "n", type: .int,
                    line: 1)
            ],
            returnType: .int,
            expression: Expr(.identifier("n"), line: 1),
            line: 1)
        analyzed.capturedEnvironment = [
            CapturedValue(
                id: NameInterner.id(for: "x"), value: .int(3))
        ]
        analyzed.cacheFirstValue = true
        let box = OperatorBox(analyzed)
        #expect(box.parameters == analyzed.parameters)
        #expect(
            box.capturedEnvironment
                == analyzed.capturedEnvironment)
        #expect(box.capturedOperators.isEmpty)
        #expect(box.cacheFirstValue)
        #expect(box.hasCaptures)
    }

    @Test func letInStateScope() throws {
        // A LET function reads its sibling, and a
        // parameterless LET value is fixed for
        // the scope.
        let result = try checkTLA(source: """
            ---- MODULE Slice144LetState ----
            EXTENDS Naturals, FiniteSets
            VARIABLE x
            F(v) ==
                LET a == v + 1
                    Max(m, n) == IF m > n THEN m ELSE n
                    b == Max(a, 10)
                IN Cardinality({y \\in {1, 2} : y + a > 0})
                   + b
            TypeOK == F(x) = 12
            Init == x = 1
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }

    @Test func exceptAndGossipShape() throws {
        // MCCRDT's shape in miniature: nested
        // EXCEPT over model-value keys and a LET
        // Max in a function constructor.
        let result = try checkTLA(source: """
            ---- MODULE Slice144Except ----
            EXTENDS Naturals
            CONSTANT Node
            VARIABLE counter
            TypeOK ==
                \\A n, o \\in Node :
                    counter[n][n] >= counter[o][n]
            Init ==
                counter = [n \\in Node |->
                    [o \\in Node |-> 0]]
            Increment(n) ==
                counter' =
                    [counter EXCEPT ![n][n] = @ + 1]
            Gossip(n, o) ==
                LET Max(a, b) ==
                    IF a > b THEN a ELSE b
                IN counter' =
                    [counter EXCEPT ![o] =
                        [v \\in Node |->
                            Max(counter[n][v],
                                counter[o][v])]]
            Next ==
                \\/ \\E n \\in Node : Increment(n)
                \\/ \\E n, o \\in Node : Gossip(n, o)
            Spec == Init /\\ [][Next]_counter
            ====
            """, config: """
            SPECIFICATION Spec
            CONSTANT Node = {n1, n2}
            INVARIANT TypeOK
            """)
        // Unbounded increments: the check is
        // bounded by the default state cap, so a
        // bounded no-violation is the verdict.
        if case .noViolationWithinBound = result {
        } else {
            Issue.record("gave \(result)")
        }
    }

    @Test func neighbourSumShape() throws {
        // GameOfLife's shape in miniature: a lazy
        // constructor argument, CHOOSE over a set
        // of tuples, and set difference recursion.
        let result = try checkTLA(source: """
            ---- MODULE Slice144Sum ----
            EXTENDS Naturals
            VARIABLE x
            RECURSIVE Sum(_, _)
            Sum(f, S) ==
                IF S = {} THEN 0
                ELSE LET p == CHOOSE p \\in S : TRUE
                     IN f[p] + Sum(f, S \\ {p})
            sc[p \\in {<<0, 0>>, <<0, 1>>,
                       <<1, 0>>, <<1, 1>>}] ==
                p[1] * 2 + p[2]
            TypeOK == x = 6
            Init == x = Sum(sc, {<<0, 0>>, <<0, 1>>,
                                 <<1, 0>>, <<1, 1>>})
            Next == UNCHANGED x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }
}
