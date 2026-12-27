import Testing
@testable import TLASwift

/// Slice 145: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- EXCEPT
/// evaluation 66% inclusive, retain/release
/// about 31% combined; GameOfLife full run
/// (65,536 states, 97 s) -- retain/release
/// about 33% combined, with LET evaluation,
/// operator-box allocation, and environment /
/// operator-table installs among the retain
/// callers. Every `score(p)` evaluation built
/// fresh operator boxes for its LET bindings
/// (`nbrs`, `points`), so the parameterless
/// bindings' memoised values died with the
/// scope and `nbrs` rebuilt its set per cell
/// per state; every MCCRDT Gossip attempt
/// likewise rebuilt the LET `Max` box. A
/// capture-free LET binding's box is now kept
/// on the LET node and reused across
/// evaluations when the captured operator
/// boxes and the sibling boxes it mentions
/// are the very same boxes (retained in the
/// entry: identity alone is an ABA hazard the
/// full suite caught), so a memoised LET
/// value survives the scope that computed it
/// exactly when nothing it read has changed.
/// A binding capturing environment values is
/// not reused: keying on the captures cost
/// more than rebuilding saved. These tests pin the semantics
/// that reuse must not break: sibling chains
/// over varying state, captures that change,
/// forward and recursive siblings, shadowing,
/// and a LET value reading a name the body
/// rebinds.
struct Slice145Tests {
    @Test func letSiblingChainOverVaryingState() throws {
        // `b` reads its sibling `a`, which reads
        // the state: a reused `b` box must not
        // serve the first state's value.
        let result = try checkTLA(source: """
            ---- MODULE Slice145Sibling ----
            EXTENDS Naturals
            VARIABLE x
            F(v) ==
                LET a == v + 1
                    Max(m, n) == IF m > n THEN m ELSE n
                    b == Max(a, 10) + a
                IN b
            TypeOK == F(x) = 11 + x
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func letNeighbourSetPerPoint() throws {
        // GameOfLife's shape: a closed sibling
        // set and a point-dependent sibling set
        // built from it, read for every point.
        let result = try checkTLA(source: """
            ---- MODULE Slice145Points ----
            EXTENDS Integers, FiniteSets
            VARIABLE x
            Score(p) ==
                LET nbrs == {-1, 0, 1}
                    points == {p + d : d \\in nbrs}
                IN Cardinality(points)
            TypeOK == Score(x) = 3 /\\ Score(x + 10) = 3
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func letParameterizedCaptureChanges() throws {
        // A parameterised LET operator capturing
        // the state: the capture is part of what
        // a reused box must key on.
        let result = try checkTLA(source: """
            ---- MODULE Slice145Capture ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK ==
                LET Add(a) == a + x
                IN Add(1) = x + 1 /\\ Add(2) = x + 2
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func letForwardAndRecursiveSiblings() throws {
        // A forward sibling reference and a
        // recursive LET operator: neither may
        // serve a stale box.
        let result = try checkTLA(source: """
            ---- MODULE Slice145Forward ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK ==
                LET a == x
                    b == a + 1
                    F(n) == IF n = 0 THEN 0
                            ELSE F(n - 1) + 1
                IN b = x + 1 /\\ F(x) = x
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func letShadowingAndRebinding() throws {
        // A LET binding shadows the state
        // variable of the same name, and a LET
        // value reading a name the body rebinds
        // reads the binder's value at each read,
        // never a memoised one.
        let result = try checkTLA(source: """
            ---- MODULE Slice145Shadow ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK ==
                /\\ (LET x == 5 IN x = 5)
                /\\ (LET a == x
                    IN \\A y \\in {1, 2} : a + y = x + y)
                /\\ (LET a == x
                    IN LET x == 99 IN a /= 99)
                /\\ (LET a == x
                    IN LET b == x + 1 IN b = x + 1)
            Init == x = 0
            Next == x' = IF x < 3 THEN x + 1 ELSE x
            Spec == Init /\\ [][Next]_x
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 4),
            "gave \(result)")
    }

    @Test func operatorBoxEmptyFields() {
        let analyzed = AnalyzedOperator(
            name: "Slice145F", kind: .helper,
            parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(1)), line: 1),
            line: 1)
        let box = OperatorBox(analyzed)
        #expect(box.operatorParameterArities.isEmpty)
        #expect(box.parameterIDs.isEmpty)
        #expect(box.parameterTypes.isEmpty)
        #expect(!box.hasCaptures)
        #expect(box.cachedValue() == nil)
        box.storeCachedValue(.int(1))
        #expect(box.cachedValue() == .int(1))
    }
}
