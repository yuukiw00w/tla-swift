import Foundation
import Testing
@testable import TLASwift

// Seventy-fifth slice: concat/SubSeq head
// decomposition. Slice 74 bounded an element reading
// from a holding `Seq(S)` membership, but a concat or
// SubSeq reading itself stayed a canonical abstract
// variable unrelated to the elements it is built
// from: `Head(s \o t) = Head(s)` under `Len(s) >= 1`,
// `Head(s \o t) = Head(t)` under `Len(s) = 0`, and
// `SubSeq(s, m, n)[i] = s[m + i - 1]` under its range
// premises could not discharge. Now the reading
// decomposes as a split on where the index lands --
// in the first sequence, in the second, or out of
// range (an unspecified canonical variable) for a
// concat, and in the SubSeq range or out of it for a
// SubSeq -- so each equality is only usable under
// the range premise the branch actually carries.
// Without the premise nothing is claimed: the head
// of an empty concat side and an out-of-range SubSeq
// element are unspecified in TLA+.

private func module75(body: String) -> String {
    """
    ---- MODULE SeqDecompose ----
    EXTENDS Integers, Sequences
    VARIABLE queue
    Init == queue = <<>>
    Next == queue' = Append(queue, 1)
    Spec == Init /\\ [][Next]_queue
    \(body)
    ====
    """
}

@Test func concatHeadDecomposes() throws {
    let results = try proveTheoremsTLA(source: module75(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) >= 1
                PROVE Head(s \o t) = Head(s)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) = 0, Len(t) >= 1
                PROVE Head(s \o t) = Head(t)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Nat), t \in Seq(Nat),
                       Len(s) + Len(t) >= 1
                PROVE Head(s \o t) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Nat), t \in Seq(Nat),
                       Len(s) = 0, Len(t) >= 1
                PROVE Head(s \o t) \in Nat
                      /\ Head(s \o t) = Head(t)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func concatElementDecomposes() throws {
    let results = try proveTheoremsTLA(source: module75(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT i,
                       s \in Seq(Int), t \in Seq(Int),
                       i \in 1..Len(s)
                PROVE (s \o t)[i] = s[i]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT i,
                       s \in Seq(Int), t \in Seq(Int),
                       i > Len(s),
                       i <= Len(s) + Len(t)
                PROVE (s \o t)[i] = t[i - Len(s)]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) = 1, Len(t) >= 1
                PROVE (s \o t)[2] = Head(t)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) >= 2
                PROVE (s \o t)[2] = s[2]
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func subSeqElementDecomposes() throws {
    let results = try proveTheoremsTLA(source: module75(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n, NEW CONSTANT i,
                       s \in Seq(Int), m \in Int,
                       n \in Int, i \in Int,
                       m >= 1, i >= 1, i <= n - m + 1
                PROVE SubSeq(s, m, n)[i] = s[m + i - 1]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n,
                       s \in Seq(Int), m \in Int,
                       n \in Int, m >= 1, m <= n
                PROVE Head(SubSeq(s, m, n)) = s[m]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s,
                       s \in Seq(Nat), Len(s) >= 3
                PROVE Head(SubSeq(s, 2, 3)) = s[2]
                      /\ Head(SubSeq(s, 2, 3)) \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n,
                       s \in Seq(Nat), m \in Int,
                       n \in Int, m >= 1, m <= n,
                       n <= Len(s)
                PROVE Head(SubSeq(s, m, n)) \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func decompositionNeedsRangePremise() throws {
    // No range premise, no decomposition claim: which
    // side of a concat the head comes from depends on
    // the first length, an empty side's head is
    // unspecified, and a SubSeq element outside its
    // range (or starting before the sequence) is not
    // the base element.
    let results = try proveTheoremsTLA(source: module75(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int)
                PROVE Head(s \o t) = Head(s)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) = 0
                PROVE Head(s \o t) = Head(t)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT i,
                       s \in Seq(Int), t \in Seq(Int),
                       i >= 1
                PROVE (s \o t)[i] = s[i]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n, NEW CONSTANT i,
                       s \in Seq(Int), m \in Int,
                       n \in Int, i \in Int, i >= 1
                PROVE SubSeq(s, m, n)[i] = s[m + i - 1]
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n,
                       s \in Seq(Nat), m \in Int,
                       n \in Int, m >= 1, m <= n
                PROVE Head(SubSeq(s, m, n)) \in Nat
        PROOF OBVIOUS
        """#))
    #expect(results.count == 5)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func decompositionLibraryLemmasCite() throws {
    let results = try proveTheoremsTLA(source: module75(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) >= 1
                PROVE Head(s \o t) = Head(s)
        PROOF BY ConcatHead
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int),
                       Len(s) = 0, Len(t) >= 1
                PROVE Head(s \o t) = Head(t)
        PROOF BY Sequences!ConcatHeadEmpty
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT m,
                       NEW CONSTANT n,
                       s \in Seq(Int), m \in Int,
                       n \in Int, m >= 1, m <= n
                PROVE Head(SubSeq(s, m, n)) = s[m]
        PROOF BY SubSeqHead
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func decompositionExampleProves() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-seq-decompose.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
