import Foundation
import Testing
@testable import TLASwift

// Seventy-third slice: sequence membership closure.
// `s \in Seq(S)` was read as no constraint at all, so
// the Sequences closure facts (Append/Tail/concat/empty
// tuple/SubSeq/update preserve the element type) could
// not discharge and stayed out of the library registry.
// Now a Seq membership is an abstract 0/1 proposition
// keyed by the sequence and element-set expressions,
// with the sound decomposition direction: a negated
// closure shape splits over the premises that would
// close it (`~(Append(s, x) \in Seq(S))` is `s` out or
// `x` out), a holding tuple literal bounds each element,
// and a holding membership widens along Nat <= Int and
// constant integer element sets. The converse is not
// claimed: `Append(s, x) \in Seq(S)` does not prove
// `s \in Seq(S)` (Len of a non-sequence is unspecified
// in TLA+, so TLAPM could not prove it either), and
// shapes outside the reading stay undecided.

private func module73(body: String) -> String {
    """
    ---- MODULE SeqClosure ----
    EXTENDS Integers, Sequences
    VARIABLE queue
    Init == queue = <<>>
    Next == queue' = Append(queue, 1)
    Spec == Init /\\ [][Next]_queue
    \(body)
    ====
    """
}

@Test func sequenceClosureProves() throws {
    let results = try proveTheoremsTLA(source: module73(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Int), n \in Int
                PROVE Append(s, n) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Int)
                PROVE Tail(s) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int)
                PROVE s \o t \in Seq(Int)
        PROOF OBVIOUS
        THEOREM <<>> \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Nat
                PROVE <<a, b, 3>> \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n,
                       s \in Seq(Int), m \in Int, n \in Int
                PROVE SubSeq(s, m, n) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Int), n \in Int
                PROVE [s EXCEPT ![1] = n] \in Seq(Int)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 7)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func sequenceClosureComposes() throws {
    // Closure shapes nest, conditionals split, and the
    // element type is preserved through each step: a
    // Nat sequence stays Nat under Append/Tail/concat.
    let results = try proveTheoremsTLA(source: module73(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Nat), n \in Nat
                PROVE Append(Tail(s), n) \o <<n>> \in Seq(Nat)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       NEW CONSTANT c,
                       s \in Seq(Int), n \in Int
                PROVE (IF c THEN Append(s, n)
                       ELSE Tail(s)) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Nat)
                PROVE s \in Seq(Int)
                      /\ Tail(s) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(1..3)
                PROVE Append(s, 2) \in Seq(Nat)
                      /\ s \in Seq(Int)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func sequenceClosureNeedsItsPremises() throws {
    // Without the element (or sequence) premise the
    // closure does not close, and a wrong element type
    // is not guessed into the sequence.
    let results = try proveTheoremsTLA(source: module73(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s
                PROVE Tail(s) \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int)
                PROVE s \o t \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Int), n \in Int
                PROVE Append(s, n) \in Seq(Nat)
        PROOF OBVIOUS
        THEOREM <<1, 0 - 1>> \in Seq(Nat)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Int)
                PROVE s \in Seq(Nat)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 5)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func sequenceMembershipConverseStaysUnproven() throws {
    // The decomposition is one-directional: a closure
    // shape in Seq(S) does not prove its parts are,
    // because Len of a non-sequence is unspecified.
    let results = try proveTheoremsTLA(source: module73(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       Append(s, n) \in Seq(Int)
                PROVE s \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       Tail(s) \in Seq(Int)
                PROVE s \in Seq(Int)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \o t \in Seq(Int)
                PROVE t \in Seq(Int)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func sequenceTypeInvariantPreserves() throws {
    // The TypeOK shape: an invariant `queue \in Seq(Int)`
    // preserved by append and tail steps, through the
    // structured proof and cited closure lemmas alike.
    let results = try proveTheoremsTLA(source: """
        ---- MODULE SeqQueue ----
        EXTENDS Integers, Sequences
        VARIABLE queue
        Init == queue = <<>>
        Enqueue == queue' = Append(queue, 1)
        Dequeue == queue' = Tail(queue)
        Next == Enqueue \\/ Dequeue
        Spec == Init /\\ [][Next]_queue
        TypeOK == queue \\in Seq(Int)
        THEOREM Spec => []TypeOK
        PROOF
        <1>1. Init => TypeOK
          PROOF BY DEF Init, TypeOK
        <1>2. TypeOK /\\ [Next]_queue => TypeOK'
          PROOF BY DEF Next, Enqueue, Dequeue, TypeOK
        <1> QED
          PROOF BY <1>1, <1>2
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \\in Seq(Int), n \\in Int
                PROVE Append(s, n) \\in Seq(Int)
                      /\\ Tail(s) \\in Seq(Int)
        PROOF BY AppendSeq, TailSeq
        ====
        """)
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func sequenceClosureExampleProves() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-seq-closure.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
