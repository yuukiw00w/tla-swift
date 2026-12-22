import Testing
@testable import TLASwift

// Fifty-eighth slice: counterexample-guided iteration in
// lemma synthesis. Singles and pairs are still tried first;
// when neither proves, the search iterates CEGIS-style:
// conjoin a candidate excluding the current counterexample,
// prove again, and let the new counterexample drive the next
// candidate, backtracking over candidate choices within a
// bounded budget. Conjunctions of three or more synthesised
// lemmas are reachable this way, and a conjunction is still
// suggested only when the conjoined proof actually succeeds.

private let threeSyncedPairs = """
    var a = 0
    var b = 0
    var c = 0
    var d = 0
    var e = 0
    var f = 0
    func stepAB() {
        guard b < 3 else { return }
        a += 1
        b += 1
    }
    func stepCD() {
        guard d < 3 else { return }
        c += 1
        d += 1
    }
    func stepEF() {
        guard f < 3 else { return }
        e += 1
        f += 1
    }
    func small() -> Bool { a <= 3 && c <= 3 && e <= 3 }
    """

@Test func synthesisesThreeLemmasByIteration() throws {
    // Each pair needs its own relation, so no single lemma
    // and no pair can prove: the third action's
    // counterexample survives any two. Iterating -- add a
    // lemma excluding the current counterexample, prove
    // again, repeat -- reaches a three-lemma conjunction.
    let attempt = try proveWithSuggestions(
        source: threeSyncedPairs, moduleName: "ThreePairs")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == ["a == b", "c == d", "e == f"])
    // The suggestion is verified: adding the conjunction as
    // an invariant proves.
    let conjunction = attempt.synthesizedLemmas
        .joined(separator: " && ")
    let strengthened = try prove(
        source: threeSyncedPairs + """

            func lemmas() -> Bool { \(conjunction) }
            """,
        moduleName: "ThreePairs")
    #expect(strengthened.isProved)
}

@Test func synthesisesFourLemmasByIteration() throws {
    // Four independent pairs: the iteration keeps going
    // past three lemmas, still within its budget.
    let source = threeSyncedPairs
        .replacingOccurrences(
            of: "var f = 0",
            with: "var f = 0\n    var g = 0\n    var h = 0")
        .replacingOccurrences(
            of: "func small()",
            with: """
                func stepGH() {
                    guard h < 3 else { return }
                    g += 1
                    h += 1
                }
                func small()
                """)
        .replacingOccurrences(
            of: "a <= 3 && c <= 3 && e <= 3",
            with: "a <= 3 && c <= 3 && e <= 3 && g <= 3")
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "FourPairs")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas.count == 4)
    let conjunction = attempt.synthesizedLemmas
        .joined(separator: " && ")
    let strengthened = try prove(
        source: source + """

            func lemmas() -> Bool { \(conjunction) }
            """,
        moduleName: "FourPairs")
    #expect(strengthened.isProved)
}

@Test func iterationStillSuggestsNothingForFalseInvariant() throws {
    // Two unbounded counters against a bound on both: every
    // candidate is either not preserved or too weak, so the
    // iteration must exhaust its budget and suggest nothing
    // rather than a conjunction that does not prove.
    let source = """
        var x = 0
        var y = 0
        func stepX() { x += 1 }
        func stepY() { y += 1 }
        func small() -> Bool { x <= 3 && y <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "FalsePair")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas.isEmpty)
}
