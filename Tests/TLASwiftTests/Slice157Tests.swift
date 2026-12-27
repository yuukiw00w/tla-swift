import Testing
@testable import TLASwift

/// Slice 157: SANY's ambiguous-precedence rejection.
/// TLA+ operators carry precedence *ranges*, and two
/// adjacent infix operators whose ranges overlap are a
/// parse error unless they are the same associative
/// operator: `x % 2 + 1` (% is 10-11, + is 10-10),
/// `8 \div 2 * 2` (both 13-13), chained relations
/// (5-5), mixed `/\` and `\/` (3-3), and so on. This
/// parser used to group all of these by a single
/// precedence number. The range table and conflict
/// rule follow SANY (as tla-ts #3180 recorded them);
/// grouping of the forms SANY accepts is unchanged.
struct Slice157Tests {
    private func module(
        _ definition: String, typeOK: String = "TRUE"
    ) -> String {
        """
        ---- MODULE Precedence ----
        EXTENDS Integers, FiniteSets, Sequences
        VARIABLES x
        F == \(definition)
        Init == x = F
        Next == x' = x
        Spec == Init /\\ [][Next]_x
        TypeOK == \(typeOK)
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

    private func expectValue(
        _ definition: String, _ value: Int
    ) throws {
        let result = try checkTLA(
            source: module(
                definition, typeOK: "x = \(value)"),
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "\(definition) gave \(result)")
    }

    @Test func remainderMixedWithPlusIsRejected() {
        expectRejected("7 % 2 + 1")
        expectRejected("1 + 7 % 2")
        expectRejected("7 % 2 - 1")
        expectRejected("7 - 2 % 2")
        expectRejected("7 % 2 % 2")
    }

    @Test func divideMixedWithMultiplyIsRejected() {
        expectRejected("8 \\div 2 * 2")
        expectRejected("2 * 8 \\div 2")
        expectRejected("8 \\div 2 \\div 2")
        expectRejected("<<1>> \\o <<2>> * 2")
    }

    @Test func chainedRelationsAreRejected() {
        expectRejected("1 = 1 = TRUE")
        expectRejected("1 < 2 < 3")
        expectRejected("1 < 2 = TRUE")
        expectRejected("1 \\in {1} = TRUE")
    }

    @Test func mixedLogicAndSetOperatorsAreRejected() {
        expectRejected("TRUE /\\ FALSE \\/ TRUE")
        expectRejected("TRUE \\/ FALSE /\\ TRUE")
        expectRejected("Cardinality({1} \\cup {2} \\cap {2})")
        expectRejected("Cardinality({1, 2} \\ {2} \\cup {3})")
    }

    @Test func chainedNonAssociativeOperatorsAreRejected() {
        expectRejected("2 ^ 3 ^ 2")
        expectRejected("Cardinality(1..2..3)")
        expectRejected("TRUE => TRUE => TRUE")
        expectRejected("TRUE <=> TRUE <=> TRUE")
    }

    @Test func prefixMinusAfterTightOperatorIsRejected() {
        // Prefix minus is precedence 12; an infix operator
        // binding tighter than that cannot take a negated
        // right operand unparenthesised.
        expectRejected("2 * -3")
        expectRejected("8 \\div -2")
        expectRejected("2 ^ -1")
    }

    @Test func parenthesisedFormsStillWork() throws {
        try expectValue("(7 % 2) + 1", 2)
        try expectValue("(8 \\div 2) * 2", 8)
        try expectValue("2 * (-3)", -6)
        try expectValue("IF (1 = 1) = TRUE THEN 1 ELSE 0", 1)
    }

    @Test func associativeChainsStillWork() throws {
        try expectValue("1 + 2 + 3", 6)
        try expectValue("10 - 3 - 2", 5)
        try expectValue("2 * 3 * 4", 24)
        try expectValue("Cardinality({1} \\cup {2} \\cup {3})", 3)
        try expectValue(
            "IF TRUE /\\ TRUE /\\ TRUE THEN 1 ELSE 0", 1)
        try expectValue(
            "Cardinality((1..2) \\X (1..2) \\X (1..2))", 8)
    }

    @Test func disjointRangesStillGroup() throws {
        try expectValue("1 + 2 * 3", 7)
        try expectValue("2 * 3 + 1", 7)
        try expectValue("10 - 2 + 3", 11)
        try expectValue("10 + 2 - 3", 9)
        try expectValue("1 + -2", -1)
        try expectValue("1 - -2", 3)
        try expectValue("2 ^ 3 * 4", 32)
        try expectValue("2 * 3 ^ 2", 18)
        try expectValue("Cardinality(1..2 + 1)", 3)
        try expectValue("Cardinality(1 + 1..3)", 2)
    }
}

extension Slice157Tests {
    @Test func generatedNegatedProductIsParenthesised() throws {
        // Codegen must not emit `count * -1`, which SANY
        // (and now this parser) rejects.
        let tla = try compile(source: """
        var count = 1
        func negate() { count = count * -1 }
        """, moduleName: "Negate")
        #expect(tla.contains("count * (-1)"), "\(tla)")
        _ = try checkTLA(source: tla)
    }
}

extension Slice157Tests {
    // Semantics the slice's borrowing/allocation
    // changes must preserve: LET markers and boxes
    // restore on exit, binder tokens restore, and
    // captured LET values read the scope the LET
    // was written in.
    @Test func letBindingsRestore() throws {
        try expectValue(
            "LET a == 5 IN a + (LET b == 7 IN b) + a", 17)
        try expectValue(
            "LET Max(a, b) == IF a > b THEN a ELSE b "
                + "IN Max(3, 7) + Max(9, 2)", 16)
    }

    @Test func binderBindingsRestore() throws {
        try expectValue(
            "LET n == 100 IN "
                + "IF (\\E m \\in {1, 2} : m = 2) "
                + "THEN n ELSE 0", 100)
        try expectValue(
            "Cardinality({<<a, b>> : "
                + "<<a, b>> \\in {<<1, 2>>, <<3, 4>>}})", 2)
    }

    @Test func capturedLetValueReadsWrittenScope() throws {
        try expectValue(
            "LET p == <<3, 4>> "
                + "points == {<<p[1] + x, p[2] + y>> : "
                + "<<x, y>> \\in {<<1, 1>>, <<2, 2>>}} "
                + "IN Cardinality(points)", 2)
    }
}
