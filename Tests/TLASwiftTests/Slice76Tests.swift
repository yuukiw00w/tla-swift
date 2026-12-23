import Foundation
import Testing
@testable import TLASwift

// Seventy-sixth slice: instantiation pruning for
// universal facts. A cited universal lemma used to
// instantiate at every term the context offered --
// a bounded binder at every membership term, an
// unbounded binder at every name the goal and facts
// read -- and every instance landed among the
// assumptions, where each implication instance split
// the DNF branch product. In a concrete context the
// indexed decomposition lemmas (`ConcatElement`,
// `SubSeqElement`) were therefore unusable: the
// nested index binder instantiated at every name in
// scope and the obligation died on the branch cap,
// however relevant the one instance at the goal's
// index was. Now an instance is kept only when it
// can reach the goal: its antecedent already follows
// from the facts (so its consequent is a fact the
// proof may chain through, read or not), or a
// compound subterm of its consequent -- the body
// under any quantifiers still standing, whose
// binders match as wildcards -- is a subterm the
// goal or the facts already read. The rest are
// dropped before they can split branches. With
// that, the indexed lemmas join the registry under
// the usual contract.

private func module76(body: String) -> String {
    """
    ---- MODULE InstantiationPruning ----
    EXTENDS Integers, Sequences, FiniteSets
    VARIABLE queue, received, sent, acked, pending, done
    Init == queue = <<>> /\\ received = 0 /\\ sent = 0
            /\\ acked = 0 /\\ pending = 0 /\\ done = 0
    Next == queue' = Append(queue, 1)
            /\\ UNCHANGED <<received, sent, acked,
                           pending, done>>
    Spec == Init
            /\\ [][Next]_<<queue, received, sent, acked,
                           pending, done>>
    \(body)
    ====
    """
}

@Test func indexedConcatLemmaCitesInConcreteContext() throws {
    // Many names in scope, several of them sequences:
    // before pruning, the nested index binder
    // instantiated at every one and the assumptions
    // split past the branch cap.
    let results = try proveTheoremsTLA(source: module76(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT u, NEW CONSTANT v,
                       NEW CONSTANT i,
                       NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       s \in Seq(Int), t \in Seq(Int),
                       u \in Seq(Int), v \in Seq(Int),
                       a \in Int, b \in Int, c \in Int,
                       d \in Int, e \in Int, f \in Int,
                       s[i] >= 5,
                       i \in 1..Len(s)
                PROVE (s \o t)[i] >= 5
        PROOF BY ConcatElement
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT u, NEW CONSTANT v,
                       NEW CONSTANT i,
                       NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       s \in Seq(Int), t \in Seq(Int),
                       u \in Seq(Int), v \in Seq(Int),
                       a \in Int, b \in Int, c \in Int,
                       d \in Int, e \in Int, f \in Int,
                       t[i - Len(s)] >= 5,
                       i > Len(s),
                       i <= Len(s) + Len(t)
                PROVE (s \o t)[i] >= 5
        PROOF BY Sequences!ConcatElement
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func indexedSubSeqLemmaCitesInConcreteContext() throws {
    let results = try proveTheoremsTLA(source: module76(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT u,
                       NEW CONSTANT m, NEW CONSTANT n,
                       NEW CONSTANT i,
                       NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       s \in Seq(Int), u \in Seq(Int),
                       m \in Int, n \in Int, i \in Int,
                       a \in Int, b \in Int, c \in Int,
                       d \in Int, e \in Int, f \in Int,
                       s[m + i - 1] >= 5,
                       m >= 1, i >= 1, i <= n - m + 1
                PROVE SubSeq(s, m, n)[i] >= 5
        PROOF BY SubSeqElement
        """#))
    #expect(results.count == 1)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func pruningKeepsChainedInstances() throws {
    // An instance whose consequent the goal does not
    // read still chains when its antecedent already
    // follows from the facts (`SubsetFinite` feeding
    // `CardinalityInNat`), and a nested universal
    // peels toward the goal's term (`UnionFinite`
    // feeding the same).
    let results = try proveTheoremsTLA(source: module76(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       IsFiniteSet(b), a \subseteq b,
                       c \in Int, d \in Int,
                       e \in Int, f \in Int
                PROVE Cardinality(a) \in Nat
        PROOF BY SubsetFinite, CardinalityInNat
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       IsFiniteSet(a), IsFiniteSet(b),
                       c \in Int, d \in Int,
                       e \in Int, f \in Int
                PROVE Cardinality(a \cup b) \in Nat
        PROOF BY UnionFinite, CardinalityInNat
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func pruningKeepsCaseSplitInstance() throws {
    // An instance whose antecedent does not follow
    // from the facts is still kept when its
    // consequent is read by the goal: the proof
    // splits on the antecedent.
    let results = try proveTheoremsTLA(source: module76(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       NEW CONSTANT c, NEW CONSTANT d,
                       NEW CONSTANT e, NEW CONSTANT f,
                       a \in Int, b \in Int,
                       c \in Int, d \in Int,
                       e \in Int, f \in Int
                PROVE b = 0
                      \/ a = b * (a \div b) + (a % b)
        PROOF BY DivModIdentity
        """#))
    #expect(results.count == 1)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func indexedLemmaWithoutRangePremiseStaysUnproven() throws {
    // Pruning drops instances; it never invents the
    // range premise the indexed decomposition needs.
    let results = try proveTheoremsTLA(source: module76(
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       NEW CONSTANT i,
                       s \in Seq(Int), t \in Seq(Int),
                       s[i] >= 5
                PROVE (s \o t)[i] >= 5
        PROOF BY ConcatElement
        THEOREM ASSUME NEW CONSTANT s,
                       NEW CONSTANT m, NEW CONSTANT n,
                       NEW CONSTANT i,
                       s \in Seq(Int), m \in Int,
                       n \in Int, i \in Int,
                       s[m + i - 1] >= 5
                PROVE SubSeq(s, m, n)[i] >= 5
        PROOF BY SubSeqElement
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
}
