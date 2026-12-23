import Foundation
import Testing
@testable import TLASwift

// Seventy-fourth slice: element-reading type
// propagation. `s \in Seq(Nat)` was an abstract
// proposition (slice 73) with no connection to the
// elements read out of `s`, and `Head(s)` was not a
// linear reading at all, so neither `Head(s) \in Nat`
// under `Len(s) >= 1` nor `s[i] \in Nat` under
// `i \in 1..Len(s)` could discharge. Now `Head(s)`
// reads as the first element (the same variable
// `s[1]` produces, decomposed through Tail/Append/
// conditional/update shapes), a variable-index read
// `s[i]` is a canonical abstract element variable,
// and a branch post-processing pass bounds an element
// reading from a holding `Seq(S)` membership of its
// sequence -- as a split, index out of range or the
// element in `S`, so the bound is only usable under
// a range premise the branch actually carries. The
// range premise itself now extracts with linear
// bounds (`i \in 1..Len(s)`), not just constants.
// Without the premise nothing is claimed: the head
// of an empty sequence is unspecified in TLA+.

private func module74(body: String) -> String {
    """
    ---- MODULE SeqElements ----
    EXTENDS Integers, Sequences
    VARIABLE queue
    Init == queue = <<>>
    Next == queue' = Append(queue, 1)
    Spec == Init /\\ [][Next]_queue
    \(body)
    ====
    """
}

@Test func headElementTypeProves() throws {
    let results = try proveTheoremsTLA(source: module74(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 1
                PROVE Head(s) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 1
                PROVE s[1] \in Nat /\ Head(s) >= 0
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(1..3), Len(s) >= 1
                PROVE Head(s) >= 1 /\ Head(s) <= 3
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 2
                PROVE Head(Tail(s)) \in Nat /\ s[2] \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func indexedElementTypeProves() throws {
    let results = try proveTheoremsTLA(source: module74(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(Nat), i \in 1..Len(s)
                PROVE s[i] \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(0..9),
                       i >= 1, i <= Len(s)
                PROVE s[i] >= 0 /\ s[i] <= 9
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(Nat), i \in 1..Len(Tail(s))
                PROVE Tail(s)[i] \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func elementTypeNeedsRangePremise() throws {
    // No range premise, no bound: the head of an empty
    // sequence and an out-of-range index are
    // unspecified, and a weaker element type does not
    // narrow.
    let results = try proveTheoremsTLA(source: module74(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Nat)
                PROVE Head(s) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(Nat)
                PROVE s[i] \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(Nat), i >= 1
                PROVE s[i] \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 1
                PROVE Head(Tail(s)) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Int), Len(s) >= 1
                PROVE Head(s) \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 5)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func derivedSequenceHeadProves() throws {
    // The head of an append is the old head or the
    // appended element; either way a Nat sequence's
    // head is Nat, with no length premise needed
    // because an append is never empty. A conditional
    // sequence's head splits over its sides.
    let results = try proveTheoremsTLA(source: module74(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Nat), n \in Nat
                PROVE Head(Append(s, n)) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT c,
                       s \in Seq(Nat), t \in Seq(Nat),
                       Len(s) >= 1, Len(t) >= 1
                PROVE Head(IF c THEN s ELSE t) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Nat), n \in Nat,
                       Len(s) >= 1
                PROVE Head([s EXCEPT ![1] = n]) \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func elementTypeInvariantPreserves() throws {
    // The consume shape: a Nat queue's head keeps a
    // running total nonnegative, through the structured
    // proof. The dequeue step is guarded by nonemptiness,
    // which is the range premise the head bound needs.
    let results = try proveTheoremsTLA(source: """
        ---- MODULE SeqConsume ----
        EXTENDS Integers, Sequences
        VARIABLES queue, received
        Init == queue = <<>> /\\ received = 0
        Enqueue == queue' = Append(queue, 1)
                   /\\ received' = received
        Dequeue == Len(queue) >= 1
                   /\\ queue' = Tail(queue)
                   /\\ received' = received + Head(queue)
        Next == Enqueue \\/ Dequeue
        Spec == Init /\\ [][Next]_<<queue, received>>
        TypeOK == queue \\in Seq(Nat)
        Nonnegative == received >= 0
        Inv == TypeOK /\\ Nonnegative
        THEOREM Spec => []Inv
        PROOF
        <1>1. Init => Inv
          PROOF BY DEF Init, Inv, TypeOK, Nonnegative
        <1>2. Inv /\\ [Next]_<<queue, received>> => Inv'
          PROOF BY DEF Next, Enqueue, Dequeue, Inv,
                       TypeOK, Nonnegative
        <1> QED
          PROOF BY <1>1, <1>2
        ====
        """)
    #expect(results.count == 1)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func elementTypeLibraryLemmasCite() throws {
    let results = try proveTheoremsTLA(source: module74(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 1
                PROVE Head(s) \in Nat
        PROOF BY HeadNat
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT i,
                       s \in Seq(Nat), i \in 1..Len(s)
                PROVE s[i] \in Nat
        PROOF BY SeqElementNat
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 2
                PROVE Head(Tail(s)) \in Nat
        PROOF BY Sequences!TailHeadNat
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func elementTypeExampleProves() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-seq-elements.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
