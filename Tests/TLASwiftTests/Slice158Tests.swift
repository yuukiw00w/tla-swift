import Testing
@testable import TLASwift

/// Slice 158: SANY's prefix-operator precedence
/// conflicts. Prefix operators carry precedence ranges
/// (`~` 4-4, `[]`/`<>`/`ENABLED`/`UNCHANGED` 4-15,
/// `SUBSET`/`UNION` 8-8, `DOMAIN` 9-9, `-` 12-12), the
/// operand is parsed above the range's high end, and an
/// operator following the operand whose range reaches
/// into the prefix range is a parse error: `ENABLED x'`,
/// `[]x = 1`, `UNCHANGED x = TRUE`, `SUBSET s \cup t`,
/// `DOMAIN f .. 3`, and `-x \X s` all need parentheses.
/// Verified against SANY (tla2tools jar rev 52a6ba2d).
struct Slice158Tests {
    private func module(_ definition: String) -> String {
        """
        ---- MODULE PrefixPrecedence ----
        EXTENDS Integers, FiniteSets, Sequences
        VARIABLES x, s, f
        Foo(a) == a
        F == \(definition)
        Init == x = 0 /\\ s = {1, 2} /\\ f = [a \\in {1, 2} |-> a]
        Next == UNCHANGED <<x, s, f>>
        Spec == Init /\\ [][Next]_<<x, s, f>>
        TypeOK == TRUE
        ====
        """
    }

    private func expectRejected(_ definition: String) {
        #expect(throws: TLAError.self, "\(definition)") {
            _ = try checkTLA(
                source: module(definition),
                config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        }
    }

    private func expectParses(_ definition: String) throws {
        _ = try checkTLA(
            source: module(definition),
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
    }

    @Test func primedOperandOfWidePrefixIsRejected() {
        expectRejected("ENABLED x'")
        expectRejected("UNCHANGED x'")
        expectRejected("[]x'")
        expectRejected("<>x'")
        expectRejected("ENABLED <<x>>'")
        expectRejected("ENABLED f[x]'")
        expectRejected("ENABLED Foo(x)'")
        expectRejected("[]x' /\\ x = 0")
    }

    @Test func infixAfterWidePrefixOperandIsRejected() {
        expectRejected("ENABLED x' = 1")
        expectRejected("ENABLED x = 1")
        expectRejected("[]x = 1")
        expectRejected("<>x = 1")
        expectRejected("UNCHANGED x = TRUE")
        expectRejected("ENABLED x \\in s")
        expectRejected("[]s \\cup s")
    }

    @Test func setPrefixConflictsAreRejected() {
        expectRejected("SUBSET s \\cup s")
        expectRejected("SUBSET s \\cap s")
        expectRejected("UNION s \\cup s")
        expectRejected("DOMAIN f .. 3")
        expectRejected("Cardinality(-x \\X s)")
    }

    @Test func parenthesisedAndNestedFormsStillParse() throws {
        try expectParses("ENABLED (x' = 1)")
        try expectParses("ENABLED <<x' = 1>>_x")
        try expectParses("ENABLED <<x'>>")
        try expectParses("ENABLED {x'}")
        try expectParses("ENABLED Foo(x')")
        try expectParses("[]~x = 1")
        try expectParses("ENABLED ~x'")
        try expectParses("[]DOMAIN f'")
        try expectParses("ENABLED \\E i \\in s : x' = i")
        try expectParses("~x' = 1")
        try expectParses("DOMAIN f' = DOMAIN f")
        try expectParses("[]x /\\ x = 0")
        try expectParses("ENABLED x /\\ x = 0")
        try expectParses("UNCHANGED <<x, s>> /\\ x = 0")
    }

    @Test func typedModelValueAndArithmeticSemantics() throws {
        // Semantics the slice's borrowing changes must
        // preserve: typed model values compare only
        // within their type, and integer arithmetic
        // keeps TLC's 32-bit overflow failure.
        let typed = """
        ---- MODULE Typed ----
        CONSTANTS t_a, t_b, u_a
        VARIABLES x
        Init == x = 0
        Next == x' = x
        Spec == Init /\\ [][Next]_x
        Inv == t_a = t_a /\\ t_a /= t_b
        ====
        """
        _ = try checkTLA(
            source: typed,
            config: "SPECIFICATION Spec\nINVARIANT Inv\n"
                + "CONSTANTS t_a = t_a, t_b = t_b, u_a = u_a\n")
        let crossType = try checkTLA(
            source: typed.replacingOccurrences(
                of: "t_a /= t_b", with: "t_a = u_a"),
            config: "SPECIFICATION Spec\nINVARIANT Inv\n"
                + "CONSTANTS t_a = t_a, t_b = t_b, u_a = u_a\n")
        guard case .crashed = crossType else {
            Issue.record("cross-type comparison gave \(crossType)")
            return
        }
        _ = try checkTLA(
            source: module("2 + 3 * 4 - 1 = 13"),
            config: "SPECIFICATION Spec\nINVARIANT F\n")
        let overflow = try checkTLA(
            source: module("2147483647 + 1 = 0"),
            config: "SPECIFICATION Spec\nINVARIANT F\n")
        guard case .crashed = overflow else {
            Issue.record("overflow gave \(overflow)")
            return
        }
    }

    @Test func proofStepLabelAfterWidePrefixParses() throws {
        // `<1>` after a theorem statement is a proof
        // step label, not an infix `<` conflicting
        // with `[]`.
        let source = """
            ---- MODULE ProofLabel ----
            EXTENDS Naturals
            VARIABLE x
            Init == x = 0
            Next == x' = x + 1
            Spec == Init /\\ [][Next]_x
            Inv == x >= 0
            THEOREM Spec => []Inv
            <1>1. Init => Inv
              OBVIOUS
            <1>2. Inv /\\ [Next]_x => Inv'
              OBVIOUS
            <1> QED
              BY <1>1, <1>2
            ====
            """
        let results = try proveTheoremsTLA(
            source: source, config: "")
        #expect(results.first?.isProved == true,
                "gave \\(results)")
    }

    @Test func setPrefixOperandsGroupAsSany() throws {
        // SUBSET's operand reaches over `..` (9-9 against
        // SUBSET 8-8): SUBSET (1..2), not (SUBSET 1)..2.
        _ = try checkTLA(
            source: module("Cardinality(SUBSET 1..2) = 4"),
            config: "SPECIFICATION Spec\nINVARIANT F\n")
        // DOMAIN's operand reaches over `+`: DOMAIN (f)
        // compared after, and `DOMAIN f \cup DOMAIN f`
        // groups each DOMAIN first.
        _ = try checkTLA(
            source: module(
                "Cardinality(DOMAIN f \\cup DOMAIN f) = 2"),
            config: "SPECIFICATION Spec\nINVARIANT F\n")
        _ = try checkTLA(
            source: module("SUBSET s = SUBSET s"),
            config: "SPECIFICATION Spec\nINVARIANT F\n")
    }
}
