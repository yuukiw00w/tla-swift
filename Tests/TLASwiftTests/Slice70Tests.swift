import Foundation
import Testing
@testable import TLASwift

// Seventieth slice: library lemmas. The standard modules
// (Naturals, Integers, Sequences, FiniteSets) carry a
// small registry of named lemmas a proof may cite as a
// BY/USE/HIDE fact, as TLAPM library lemmas are cited.
// A lemma is in scope only when its module is EXTENDS-ed
// (Integers, Sequences, and FiniteSets bring Naturals
// with them); a proved theorem or a definition of the
// same name in the module wins over the library. A
// citation is not trusted: the lemma's statement is
// discharged by the same obligation engine, from no
// context, before it may be assumed -- so the registry
// only holds lemmas the fragment can actually prove,
// and every one is pinned below both ways (OBVIOUS, and
// by citation). A cited universal lemma is instantiated
// at the terms the context gives memberships for (and,
// for an unbounded binder, at the names the goal and
// facts read), which is also how a universal BY
// expression fact now reaches a concrete goal.

private func reasons70(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

private func module70(
    extends: String, body: String
) -> String {
    """
    ---- MODULE LibraryLemmas ----
    EXTENDS \(extends)
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    \(body)
    ====
    """
}

@Test func everyLibraryLemmaDischargesAndCites() throws {
    // The registry contract: no lemma the fragment cannot
    // prove, and every lemma citable by name in a module
    // extending its owner.
    #expect(!libraryLemmas.isEmpty)
    var names = Set<String>()
    for lemma in libraryLemmas {
        #expect(names.insert(lemma.name).inserted)
        let obvious = try proveTheoremsTLA(source: module70(
            extends: lemma.module,
            body: """
            THEOREM \(lemma.statement)
            PROOF OBVIOUS
            """))
        #expect(obvious.first?.isProved == true)
        let cited = try proveTheoremsTLA(source: module70(
            extends: lemma.module,
            body: """
            THEOREM \(lemma.statement)
            PROOF BY \(lemma.name)
            """))
        #expect(cited.first?.isProved == true)
        let qualified = try proveTheoremsTLA(source: module70(
            extends: lemma.module,
            body: """
            THEOREM \(lemma.statement)
            PROOF BY \(lemma.module)!\(lemma.name)
            """))
        #expect(qualified.first?.isProved == true)
    }
}

@Test func libraryLemmaInstantiatesAtContextTerms() throws {
    // A cited universal lemma reaches the concrete goal:
    // bounded binders instantiate at the terms the
    // context gives memberships for, an unbounded binder
    // at the names the goal and facts read.
    let source = module70(
        extends: "Sequences, FiniteSets, Integers",
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT n,
                       s \in Seq(Int), n \in Int
                PROVE Len(Append(s, n)) = Len(s) + 1
        PROOF BY AppendLen
        THEOREM ASSUME NEW CONSTANT a, NEW CONSTANT b,
                       IsFiniteSet(a), IsFiniteSet(b)
                PROVE Cardinality(a) \in Nat
                      /\ IsFiniteSet(a \cup b)
        PROOF BY CardinalityInNat, UnionFinite
        THEOREM ASSUME NEW CONSTANT m, m \in Nat
                PROVE m \in Int /\ m + m \in Nat
        PROOF BY NatSubsetInt, NatAddClosed
        """#)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func universalExpressionFactInstantiates() throws {
    // Instantiation is not lemma-only: a universal BY
    // expression fact, discharged first as always, also
    // reaches the concrete goal.
    let source = module70(
        extends: "FiniteSets",
        body: #"""
        THEOREM ASSUME NEW CONSTANT a, IsFiniteSet(a)
                PROVE Cardinality(a) >= 0
        PROOF BY (\A S : IsFiniteSet(S)
                          => Cardinality(S) >= 0)
        """#)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.first?.isProved == true)
}

@Test func libraryLemmaNeedsItsModuleExtended() throws {
    // Without EXTENDS Sequences the name is unknown, and
    // the reason says which module would bring it in.
    // Integers brings Naturals with it, so a Naturals
    // lemma cites under Integers alone.
    let missing = try proveTheoremsTLA(source: module70(
        extends: "Integers",
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Int)
                PROVE Len(s) \in Nat
        PROOF BY LenInNat
        """#))
    #expect(missing.first?.isProved == false)
    #expect(reasons70(missing[0]).contains {
        $0.contains("LenInNat") && $0.contains("Sequences")
    })
    let inherited = try proveTheoremsTLA(source: module70(
        extends: "Integers",
        body: #"""
        THEOREM ASSUME NEW CONSTANT n, n \in Nat
                PROVE n \in Int
        PROOF BY NatSubsetInt
        """#))
    #expect(inherited.first?.isProved == true)
}

@Test func moduleNamesWinOverLibraryLemmas() throws {
    // A proved theorem of the same name is the fact
    // cited; a definition of the same name asserts
    // nothing, as a bare definition name always does.
    let theorem = try proveTheoremsTLA(source: module70(
        extends: "Integers",
        body: #"""
        THEOREM LenInNat == x = x
        PROOF OBVIOUS
        THEOREM x = x
        PROOF BY LenInNat
        """#))
    #expect(theorem.count == 2)
    #expect(theorem.allSatisfy { $0.isProved })

    let definition = try proveTheoremsTLA(source: module70(
        extends: "Sequences",
        body: #"""
        LenInNat == x >= 0
        THEOREM x < 0
        PROOF BY LenInNat
        """#))
    #expect(definition.first?.isProved == false)
}

@Test func useAndHideLibraryLemma() throws {
    // USE adds the lemma (discharged first) for the rest
    // of the sequence; HIDE removes it again, and a BY
    // citation brings it back for that leaf. Hiding a
    // lemma that was never used is unproven, naming it.
    let source = module70(
        extends: "Sequences",
        body: #"""
        THEOREM ASSUME NEW CONSTANT s, NEW CONSTANT t,
                       s \in Seq(Int), t \in Seq(Int)
                PROVE Len(s \o t) = Len(s) + Len(t)
        PROOF
        <1> USE ConcatLen
        <1> QED
        THEOREM ASSUME NEW CONSTANT s, s \in Seq(Int)
                PROVE Len(s) \in Nat
        PROOF
        <1> USE LenInNat
        <1> HIDE LenInNat
        <1> QED PROOF BY LenInNat
        THEOREM x >= 0
        PROOF
        <1> HIDE LenInNat
        <1> QED
        """#)
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[0].isProved)
    #expect(results[1].isProved)
    #expect(!results[2].isProved)
    #expect(reasons70(results[2]).contains {
        $0.contains("LenInNat")
    })
}

@Test func libraryLemmasExample() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-library-lemmas.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
