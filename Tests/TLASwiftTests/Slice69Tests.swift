import Foundation
import Testing
@testable import TLASwift

// Sixty-ninth slice: tuple binders in TAKE, PICK, and
// WITNESS. A `<<a, b>> \in S` binder destructures its
// element, so the step-structure checks of the
// sixty-eighth slice apply componentwise: the binder
// shape (plain versus tuple, and the tuple arity) and
// the domain must match the goal or existential fact
// (renaming components is allowed), every introduced
// component name must be fresh, and the membership
// that enters the context is the tuple membership
// `<<a, b>> \in S`. WITNESS supplies a tuple literal
// (or any expression, read componentwise) for a tuple
// binder and discharges its membership. The prover
// fragment decomposes tuple membership in a product
// set and in a set of tuples, so the component facts
// are usable at QED. A structurally invalid step is
// unproven and introduces/supplies nothing.

private func reasons69(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

private let base69 = """
    ---- MODULE TupleBinders ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    Inv == x >= 0
    Pairs == Nat \\X Nat

    """

@Test func takeIntroducesTupleBinders() throws {
    // Renamed components, a domain written through a
    // definition, a partial TAKE over mixed binders,
    // and a finite set of tuples (the membership
    // decomposes into the two component alternatives).
    let source = base69 + """
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE <<m, n>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Pairs : a + b >= 0
        PROOF
        <1> TAKE <<a, b>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat, c \\in Nat :
          a + b + c >= 0
        PROOF
        <1> TAKE <<a, b>> \\in Nat \\X Nat
        <1> TAKE c \\in Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in {<<1, 2>>, <<3, 4>>} :
          a + b <= 7
        PROOF
        <1> TAKE <<a, b>> \\in {<<1, 2>>, <<3, 4>>}
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 5)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func invalidTupleTakeProvesNothing() throws {
    // Plain binder against a tuple goal, tuple binder
    // against a plain goal, arity mismatch, domain
    // mismatch, a component shadowing the variable,
    // and a duplicated component name.
    let source = base69 + """
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE p \\in Nat \\X Nat
        <1> QED
        THEOREM \\A n \\in Nat : n >= 0
        PROOF
        <1> TAKE <<a, b>> \\in Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE <<a, b, c>> \\in Nat \\X Nat \\X Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE <<a, b>> \\in Int \\X Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE <<x, b>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\A <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> TAKE <<m, m>> \\in Nat \\X Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 6)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(reasons69(results[0]).contains {
        $0.contains("TAKE") && $0.contains("tuple")
    })
    #expect(reasons69(results[2]).contains {
        $0.contains("TAKE") && $0.contains("tuple")
    })
    #expect(reasons69(results[3]).contains {
        $0.contains("TAKE") && $0.contains("domain")
    })
    #expect(reasons69(results[4]).contains {
        $0.contains("TAKE") && $0.contains("fresh")
    })
}

@Test func witnessSuppliesTupleBinders() throws {
    // Annotated and bare tuple literals, a partial
    // WITNESS over mixed binders, a non-literal witness
    // read componentwise, and a finite set of tuples.
    let source = base69 + """
        THEOREM \\E <<a, b>> \\in Nat \\X Nat : a + b >= 1
        PROOF
        <1> WITNESS <<1, 0>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\E <<a, b>> \\in Nat \\X Nat : a + b >= 1
        PROOF
        <1> WITNESS <<0, 1>>
        <1> QED
        THEOREM \\E <<a, b>> \\in Nat \\X Nat, c \\in Nat :
          a + b + c >= 1
        PROOF
        <1> WITNESS <<1, 0>>
        <1> WITNESS 0 \\in Nat
        <1> QED
        THEOREM ASSUME pair \\in Nat \\X Nat
          PROVE \\E <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> WITNESS pair \\in Nat \\X Nat
        <1> QED
        THEOREM \\E <<a, b>> \\in {<<1, 2>>, <<3, 4>>} :
          a + b >= 7
        PROOF
        <1> WITNESS <<3, 4>> \\in {<<1, 2>>, <<3, 4>>}
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 5)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func invalidTupleWitnessProvesNothing() throws {
    // A tuple literal of the wrong arity, a membership
    // that does not hold, and an annotated domain that
    // does not match the binder's.
    let source = base69 + """
        THEOREM \\E <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> WITNESS <<1, 2, 3>>
        <1> QED
        THEOREM \\E <<a, b>> \\in Nat \\X Nat : a + b >= 0 - 5
        PROOF
        <1> WITNESS <<0 - 1, 2>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\E <<a, b>> \\in Nat \\X Nat : a + b >= 0
        PROOF
        <1> WITNESS <<1, 2>> \\in Int \\X Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(reasons69(results[0]).contains {
        $0.contains("WITNESS") && $0.contains("tuple")
    })
    #expect(reasons69(results[2]).contains {
        $0.contains("WITNESS") && $0.contains("domain")
    })
}

@Test func pickIntroducesTupleBinders() throws {
    // PICK from an assumed existential with renamed
    // components, then WITNESS the picked tuple back;
    // PICK with its own proof of the existential.
    let source = base69 + """
        THEOREM ASSUME \\E <<a, b>> \\in Nat \\X Nat : a > 3
          PROVE \\E <<c, d>> \\in Nat \\X Nat : c > 3
        PROOF
        <1> PICK <<m, n>> \\in Nat \\X Nat : m > 3
        <1> WITNESS <<m, n>> \\in Nat \\X Nat
        <1> QED
        THEOREM \\E <<c, d>> \\in Nat \\X Nat : c > 3
        PROOF
        <1>1. \\E <<a, b>> \\in Nat \\X Nat : a > 3
          PROOF
          <2> WITNESS <<4, 0>> \\in Nat \\X Nat
          <2> QED
        <1> PICK <<m, n>> \\in Nat \\X Nat : m > 3
        <1> WITNESS <<m, n>> \\in Nat \\X Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func invalidTuplePickProvesNothing() throws {
    // No existential in context, a body that does not
    // match, an arity mismatch against the fact, and
    // a component shadowing the variable.
    let source = base69 + """
        THEOREM x > 3
        PROOF
        <1> PICK <<a, b>> \\in Nat \\X Nat : a > 3
        <1> QED
        THEOREM ASSUME \\E <<a, b>> \\in Nat \\X Nat : a > 3
          PROVE x > 100
        PROOF
        <1> PICK <<a, b>> \\in Nat \\X Nat : a > 100
        <1> QED
        THEOREM ASSUME \\E <<a, b>> \\in Nat \\X Nat : a > 3
          PROVE x > 3
        PROOF
        <1> PICK <<a, b, c>> \\in Nat \\X Nat \\X Nat : a > 3
        <1> QED
        THEOREM ASSUME \\E <<a, b>> \\in Nat \\X Nat : a > 3
          PROVE x > 3
        PROOF
        <1> PICK <<x, b>> \\in Nat \\X Nat : x > 3
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 4)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(results.flatMap(reasons69).contains {
        $0.contains("PICK") && $0.contains("existential")
    })
    #expect(reasons69(results[3]).contains {
        $0.contains("PICK") && $0.contains("fresh")
    })
}

@Test func finiteTupleQuantifierInFragment() throws {
    // A quantified leaf over a finite tuple domain
    // enumerates its instances in the fragment.
    let source = base69 + """
        THEOREM \\E <<a, b>> \\in {<<1, 2>>, <<3, 4>>} :
          a + b >= 7
        PROOF OBVIOUS
        THEOREM \\E <<a, b>> \\in (1..2) \\X (1..2) :
          a + b >= 4
        PROOF OBVIOUS
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func tupleBinderExample() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-tuple-binders.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
