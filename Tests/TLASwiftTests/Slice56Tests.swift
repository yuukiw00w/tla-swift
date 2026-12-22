import Testing
@testable import TLASwift

// Fifty-sixth slice: synthesised strengthening lemmas. When
// the named-lemma search finds nothing, candidates are
// generated from the refuting step: linear predicates that
// hold in every initial state and fail in the counterexample
// before-state (pair equalities and inequalities with the
// initial offset, pair sums, single-variable bounds). A
// candidate is only suggested when conjoining it actually
// proves, so a suggestion is a verified lemma, never a
// guess; a genuinely false invariant gets no suggestion.

private let syncedCounters = """
    var x = 0
    var y = 0
    func step() {
        guard y < 3 else { return }
        x += 1
        y += 1
    }
    func small() -> Bool { x <= 3 }
    """

@Test func synthesisesEqualityLemmaAbsentFromModel() throws {
    // No Bool computed property exists to suggest; the
    // counterexample (x = 3, y = 0) is excluded by x == y,
    // which holds initially and is preserved.
    let attempt = try proveWithSuggestions(
        source: syncedCounters, moduleName: "Synced")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas == ["x == y"])
    // The suggestion is verified: adding it as an invariant
    // proves.
    let strengthened = try prove(
        source: syncedCounters + """

            func synced() -> Bool { x == y }
            """,
        moduleName: "Synced")
    #expect(strengthened.isProved)
}

@Test func synthesisesSumLemmaForTransfer() throws {
    let source = """
        var a = 3
        var b = 3
        func transfer() {
            guard b > 0 else { return }
            a += 1
            b -= 1
        }
        func bounded() -> Bool { a <= 6 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "Transfer")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == ["a + b == 6"])
}

@Test func synthesisesPairWhenNoSingleLemmaProves() throws {
    let source = """
        var a = 0
        var b = 0
        var c = 0
        var d = 0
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
        func small() -> Bool { a <= 3 && c <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "Pairs")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas.count == 2)
    let conjunction = attempt.synthesizedLemmas
        .joined(separator: " && ")
    let strengthened = try prove(
        source: source + """

            func lemmas() -> Bool { \(conjunction) }
            """,
        moduleName: "Pairs")
    #expect(strengthened.isProved)
}

@Test func falseInvariantGetsNoSynthesisedLemma() throws {
    // x grows without bound, so x <= 3 is genuinely false;
    // every candidate either fails initially, holds in the
    // counterexample, or is not preserved, and none may be
    // suggested.
    let source = """
        var x = 0
        func step() { x += 1 }
        func small() -> Bool { x <= 3 }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "False")
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.suggestedLemmas.isEmpty)
    #expect(attempt.synthesizedLemmas.isEmpty)
}

@Test func namedLemmaIsPreferredOverSynthesis() throws {
    // The existing computed property is suggested by name;
    // synthesis does not also run.
    let source = syncedCounters + """

        var inSync: Bool { x == y }
        """
    let attempt = try proveWithSuggestions(
        source: source, moduleName: "SyncedNamed")
    #expect(attempt.suggestedLemmas == ["inSync"])
    #expect(attempt.synthesizedLemmas.isEmpty)
}

@Test func synthesisesLemmaForTLAModule() throws {
    let source = """
        ---- MODULE Synced ----
        EXTENDS Integers
        VARIABLES x, y
        Init == x = 0 /\\ y = 0
        Step == y < 3 /\\ x' = x + 1 /\\ y' = y + 1
        Next == Step
        Small == x <= 3
        Spec == Init /\\ [][Next]_<<x, y>>
        ====
        """
    let attempt = try proveTLAWithSuggestions(source: source)
    guard case .refuted = attempt.result else {
        Issue.record("expected refuted, got \(attempt.result)")
        return
    }
    #expect(attempt.synthesizedLemmas == ["x = y"])
}
