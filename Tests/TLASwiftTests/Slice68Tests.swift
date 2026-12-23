import Foundation
import Testing
@testable import TLASwift

// Sixty-eighth slice: step-structure checking. TAKE,
// PICK, WITNESS, CASE, and DEFINE steps are checked
// against the goal and context they stand in, instead
// of being accepted on sight: TAKE only introduces
// binders of a universal goal (matching domains, fresh
// names), WITNESS only supplies witnesses for an
// existential goal (membership discharged), PICK only
// introduces names from a discharged or assumed
// existential, CASE steps close a goal at QED only
// when their assumptions are exhaustive, and DEFINE
// may not shadow a name already in scope. A
// structurally invalid step is an unproven obligation
// naming the problem and leaves the goal and context
// unchanged, so it proves nothing. QED/BY step
// references must name a discharged step that
// established a fact.

private func reasons68(
    _ result: TheoremProofResult
) -> [String] {
    result.obligations.compactMap {
        if case .unproven(let reason) = $0.status {
            return reason
        }
        return nil
    }
}

private let base68 = """
    ---- MODULE StepStructure ----
    EXTENDS Integers
    VARIABLE x
    Init == x = 0
    Next == x' = x + 1
    Spec == Init /\\ [][Next]_x
    Inv == x >= 0

    """

@Test func takeIntroducesUniversalBinders() throws {
    // TAKE against a universal goal: same name, renamed,
    // and one binder at a time for a two-binder goal.
    let source = base68 + """
        THEOREM \\A n \\in Nat : n + 1 >= 1
        PROOF
        <1> TAKE n \\in Nat
        <1> QED
        THEOREM \\A n \\in Nat : n + 1 >= 1
        PROOF
        <1> TAKE m \\in Nat
        <1> QED
        THEOREM \\A n, m \\in Nat : n + m >= 0
        PROOF
        <1> TAKE n \\in Nat
        <1> TAKE m \\in Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func takeAgainstNonUniversalGoalProvesNothing() throws {
    // The hole this slice closes: TAKE used to introduce
    // `x \\in {5}` against the plain goal `x = 5` and QED
    // closed it from the introduced membership.
    let source = base68 + """
        THEOREM x = 5
        PROOF
        <1> TAKE x \\in {5}
        <1> QED
        THEOREM \\A n \\in Nat : n >= 0
        PROOF
        <1> TAKE n \\in {5}
        <1> QED
        THEOREM \\A n \\in Nat : n >= 0
        PROOF
        <1> TAKE x \\in Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(reasons68(results[0]).contains {
        $0.contains("TAKE") && $0.contains("universal")
    })
    #expect(reasons68(results[1]).contains {
        $0.contains("TAKE") && $0.contains("domain")
    })
    #expect(reasons68(results[2]).contains {
        $0.contains("TAKE") && $0.contains("fresh")
    })
}

@Test func witnessSuppliesExistentialGoal() throws {
    let source = base68 + """
        THEOREM \\E n \\in Nat : n + 1 >= 1
        PROOF
        <1> WITNESS 0 \\in Nat
        <1> QED
        THEOREM ASSUME x >= 3 PROVE \\E n \\in Nat : n >= 3
        PROOF
        <1> WITNESS x
        <1> QED
        THEOREM \\E n, m \\in Nat : n + m >= 1
        PROOF
        <1> WITNESS 1
        <1> WITNESS 0 \\in Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func invalidWitnessProvesNothing() throws {
    // A witness for a non-existential goal, a witness
    // whose membership does not hold, and a witness
    // annotated with the wrong domain.
    let source = base68 + """
        THEOREM x = 5
        PROOF
        <1> WITNESS 5 \\in {5}
        <1> QED
        THEOREM \\E n \\in Nat : n >= 0 - 5
        PROOF
        <1> WITNESS 0 - 5 \\in Nat
        <1> QED
        THEOREM \\E n \\in Nat : n >= 0
        PROOF
        <1> WITNESS 0 \\in Int
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(reasons68(results[0]).contains {
        $0.contains("WITNESS") && $0.contains("existential")
    })
    #expect(reasons68(results[2]).contains {
        $0.contains("WITNESS") && $0.contains("domain")
    })
}

@Test func pickIntroducesFromExistential() throws {
    // PICK from an assumed existential, renamed, and
    // PICK with its own proof of the existential.
    let source = base68 + """
        THEOREM ASSUME \\E n \\in Nat : n > 3
          PROVE \\E m \\in Nat : m > 3
        PROOF
        <1> PICK n \\in Nat : n > 3
        <1> WITNESS n \\in Nat
        <1> QED
        THEOREM \\E m \\in Nat : m > 3
        PROOF
        <1>1. \\E n \\in Nat : n > 3
          PROOF
          <2> WITNESS 4 \\in Nat
          <2> QED
        <1> PICK k \\in Nat : k > 3
        <1> WITNESS k \\in Nat
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { $0.isProved })
}

@Test func pickWithoutExistentialProvesNothing() throws {
    // No existential in context, and an existential
    // whose body does not match the PICK statement.
    let source = base68 + """
        THEOREM x > 3
        PROOF
        <1> PICK n \\in Nat : n > 3
        <1> QED
        THEOREM ASSUME \\E n \\in Nat : n > 3
          PROVE x > 100
        PROOF
        <1> PICK n \\in Nat : n > 100
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 2)
    #expect(results.allSatisfy { !$0.isProved })
    #expect(results.flatMap(reasons68).contains {
        $0.contains("PICK") && $0.contains("existential")
    })
}

@Test func caseStepsCloseOnlyWhenExhaustive() throws {
    // Two complementary CASE steps close the goal at
    // QED; either one alone does not, however the QED
    // cites it.
    let source = base68 + """
        THEOREM \\E n \\in Nat : n = x \\/ n = 0 - x
        PROOF
        <1>1. CASE x >= 0
          PROOF
          <2> WITNESS x \\in Nat
          <2> QED
        <1>2. CASE x < 0
          PROOF
          <2> WITNESS 0 - x \\in Nat
          <2> QED
        <1> QED
          PROOF BY <1>1, <1>2
        THEOREM \\E n \\in Nat : n = x \\/ n = 0 - x
        PROOF
        <1>1. CASE x >= 0
          PROOF
          <2> WITNESS x \\in Nat
          <2> QED
        <1> QED
          PROOF BY <1>1
        THEOREM x + 1 >= 1 \\/ x < 0
        PROOF
        <1>1. CASE x >= 0
          PROOF OBVIOUS
        <1>2. CASE x < 0
          PROOF OBVIOUS
        <1> QED
          PROOF BY <1>1, <1>2
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 3)
    #expect(results[0].isProved)
    #expect(!results[1].isProved)
    #expect(results[2].isProved)
}

@Test func defineMayNotShadow() throws {
    // The other hole: DEFINE x == 5 used to rewrite the
    // goal `x = 5` to `5 = 5`. A fresh definition is
    // fine; shadowing a variable, an operator, or an
    // earlier definition, and a parameterised DEFINE,
    // are unproven.
    let source = base68 + """
        THEOREM 2 = 2
        PROOF
        <1> DEFINE Two == 2
        <1>1. Two = 2
          PROOF OBVIOUS
        <1> QED
          PROOF BY <1>1
        THEOREM x = 5
        PROOF
        <1> DEFINE x == 5
        <1> QED
        THEOREM Inv
        PROOF
        <1> DEFINE Inv == TRUE
        <1> QED
        THEOREM 2 = 2
        PROOF
        <1> DEFINE Two == 2
        <1> DEFINE Two == 3
        <1> QED
        THEOREM TRUE
        PROOF
        <1> DEFINE F(a) == a + 1
        <1> QED
        ====
        """
    let results = try proveTheoremsTLA(source: source)
    #expect(results.count == 5)
    #expect(results[0].isProved)
    #expect(results[1...].allSatisfy { !$0.isProved })
    #expect(reasons68(results[1]).contains {
        $0.contains("DEFINE") && $0.contains("shadow")
    })
}

@Test func qedReferencesMustNameDischargedFacts() throws {
    // BY citing a future step, the QED step itself, an
    // undischarged step, and a TAKE step (which
    // establishes no fact) are all unproven; citing a
    // discharged step still closes.
    let source = base68 + """
        THEOREM x >= 0
        PROOF
        <1> QED
          PROOF BY <1>1
        <1>1. x >= 0
          PROOF OBVIOUS
        THEOREM TRUE
        PROOF
        <1> QED
          PROOF BY <1>QED
        THEOREM \\A n \\in Nat : n >= 0
        PROOF
        <1>1. TAKE n \\in Nat
        <1> QED
          PROOF BY <1>1
        THEOREM ASSUME x >= 1 PROVE x >= 1
        PROOF
        <1>1. x >= 1
          PROOF OBVIOUS
        <1> QED
          PROOF BY <1>1
        ====
        """
    // The first proof has steps after QED, a parse
    // error; check it separately below.
    #expect(throws: TLAError.self) {
        try proveTheoremsTLA(source: source)
    }
    let rest = base68 + """
        THEOREM TRUE
        PROOF
        <1> QED
          PROOF BY <1>QED
        THEOREM \\A n \\in Nat : n >= 0
        PROOF
        <1>1. TAKE n \\in Nat
        <1> QED
          PROOF BY <1>1
        THEOREM ASSUME x >= 1 PROVE x >= 1
        PROOF
        <1>1. x >= 1
          PROOF OBVIOUS
        <1> QED
          PROOF BY <1>1
        THEOREM x >= 0
        PROOF
        <1> QED
          PROOF BY <1>9
        ====
        """
    let results = try proveTheoremsTLA(source: rest)
    #expect(results.count == 4)
    #expect(!results[0].isProved)
    #expect(!results[1].isProved)
    #expect(reasons68(results[1]).contains {
        $0.contains("BY <1>1") && $0.contains("fact")
    })
    #expect(results[2].isProved)
    #expect(!results[3].isProved)
}

@Test func stepFormsAreNotTheoremStatements() {
    for form in [
        "TAKE n \\in Nat", "WITNESS 0", "CASE TRUE",
        "SUFFICES TRUE", "DEFINE Two == 2",
        "PICK n \\in Nat : TRUE", "HAVE TRUE",
    ] {
        let source = base68 + """
            THEOREM \(form)
            PROOF OBVIOUS
            ====
            """
        #expect(throws: TLAError.self) {
            try proveTheoremsTLA(source: source)
        }
    }
}

@Test func stepStructureExample() throws {
    let url = URL(fileURLWithPath: #filePath)
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .deletingLastPathComponent()
        .appendingPathComponent("Examples")
        .appendingPathComponent("prove-step-structure.tla")
    let source = try String(contentsOf: url, encoding: .utf8)
    let results = try proveTheoremsTLA(source: source)
    #expect(!results.isEmpty)
    #expect(results.allSatisfy { $0.isProved })
}
