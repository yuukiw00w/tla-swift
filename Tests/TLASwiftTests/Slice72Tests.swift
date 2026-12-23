import Foundation
import Testing
@testable import TLASwift

// Seventy-second slice: subset cardinality and natural
// multiplication closure. Both were named in the library
// registry as deliberately absent: the fragment read a
// subset leaf as no constraint at all, and a product of
// two non-constant factors only when it was a square or
// a product of two length/cardinality variables. Now a
// subset leaf splits on the right side's finiteness
// (finite: the left side is finite and no larger; the
// cardinality of an infinite set is unspecified in
// FiniteSets, so without the finiteness premise nothing
// is claimed), and a general product splits on the
// factors' signs (positive / zero / negative), carrying
// the product's sign and, for nonzero factors, its
// magnitude bounds. The lemmas that discharge join the
// registry; shapes the fragment still cannot read stay
// undecided, never guessed.

private func module72(body: String) -> String {
    """
    ---- MODULE SubsetProduct ----
    EXTENDS Integers, FiniteSets
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    \(body)
    ====
    """
}

@Test func subsetOfFiniteSetIsFiniteAndNoLarger() throws {
    let results = try proveTheoremsTLA(source: module72(
        body: #"""
        THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
                       IsFiniteSet(T), S \subseteq T
                PROVE Cardinality(S) <= Cardinality(T)
                      /\ IsFiniteSet(S)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT S,
                       S \subseteq {1, 2, 3}
                PROVE Cardinality(S) <= 3 /\ IsFiniteSet(S)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
                       NEW CONSTANT U,
                       IsFiniteSet(U), S \subseteq T,
                       T \subseteq U
                PROVE Cardinality(S) <= Cardinality(U)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func subsetWithoutFinitenessStaysUnproven() throws {
    // Cardinality of an infinite set is unspecified, so
    // the monotonicity claim needs the finiteness premise;
    // without it the obligation is unproven, and the
    // subset alone does not make the left side finite.
    let results = try proveTheoremsTLA(source: module72(
        body: #"""
        THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
                       S \subseteq T
                PROVE Cardinality(S) <= Cardinality(T)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
                       S \subseteq T
                PROVE IsFiniteSet(S)
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT S, NEW CONSTANT T,
                       IsFiniteSet(T), S \subseteq T, S # T
                PROVE Cardinality(S) < Cardinality(T)
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func naturalMultiplicationCloses() throws {
    let results = try proveTheoremsTLA(source: module72(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Nat, b \in Nat
                PROVE a * b \in Nat
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a >= 1, b >= 1
                PROVE a * b >= a /\ a * b >= b /\ a * b >= 1
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Nat, b \in Nat
                PROVE a * b = b * a
        PROOF OBVIOUS
        """#))
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func productSignRulesProve() throws {
    let results = try proveTheoremsTLA(source: module72(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a <= 0 - 1, b <= 0 - 1
                PROVE a * b >= 1
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a >= 1, b <= 0 - 1
                PROVE a * b <= 0 - 1 /\ a * b <= b
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a = 0
                PROVE a * b = 0
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Int, b \in Int
                PROVE a * b \in Int
        PROOF OBVIOUS
        """#))
    #expect(results.count == 4)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func productUpperBoundsStayUnproven() throws {
    // Sign and magnitude lower bounds are all the split
    // claims; an upper bound on a product of unbounded
    // factors is not guessed.
    let results = try proveTheoremsTLA(source: module72(
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a \in Nat, b \in Nat
                PROVE a * b <= a + b
        PROOF OBVIOUS
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       a >= 0, b >= 0
                PROVE a * b >= a
        PROOF OBVIOUS
        """#))
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
}

@Test func subsetProductExampleProves() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-subset-product.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
