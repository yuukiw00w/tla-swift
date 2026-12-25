import Testing
@testable import TLASwift

// Slice 112: benchmark performance. The three conformance
// benchmarks (commit / philosophers / queue) profiled at
// slice 111 were dominated by retain/release traffic around
// record comparisons: `checkComparable` sorted dictionary
// entries by building a sort-key string per key on every
// comparison, `setElementSortKey` built its key from mapped
// and joined intermediate strings, and set canonicalisation
// hashed every element into a `Set` and merged duplicates
// with a quadratic `valuesEqual` pass even when the input
// was already canonical. The slice removes that repeated
// work without changing any verdict, state count, trace, or
// canonical order; these tests pin the semantics the fast
// paths must preserve, including the sort-key order's
// prefix quirks.

private func record(_ entries: [(String, Value)]) -> Value {
    .dictionary(entries.map {
        DictionaryEntry(key: .string($0.0), value: $0.1)
    })
}

@Test func sortKeyOrderKeepsPrefixQuirks() {
    // The canonical order is the sort-key string order, not a
    // structural component order: a record whose string field
    // is a prefix of another's sorts after it when the next
    // character precedes the "," separator in the key.
    let plain = record([
        ("kind", .string("ab")), ("z", .int(0)),
    ])
    let punctuated = record([
        ("kind", .string("ab!")), ("z", .int(0)),
    ])
    #expect(
        canonicalSetElements([plain, punctuated])
            == [punctuated, plain])
    #expect(
        canonicalSetElements([punctuated, plain])
            == [punctuated, plain])
    // Exact key strings for the shapes the benchmarks build.
    #expect(
        setElementSortKey(record([
            ("kind", .string("prepared")),
            ("from", .modelValue("p1")),
        ])) == "70000000002" + "2from:45p1,2kind:2prepared")
    #expect(setElementSortKey(.int(-3)) == "10" + "99999999999999999996")
    #expect(setElementSortKey(.int(3)) == "11" + "00000000000000000003")
}

@Test func canonicalSetMergesCrossRepresentationDuplicates() {
    // A tuple and the equal function value are one set
    // element; the first spelling in the input is kept.
    let tuple = Value.array([.int(1), .int(2)])
    let function = Value.dictionary([
        DictionaryEntry(key: .int(1), value: .int(1)),
        DictionaryEntry(key: .int(2), value: .int(2)),
    ])
    #expect(canonicalSetElements([tuple, function]) == [tuple])
    #expect(canonicalSetElements([function, tuple]) == [function])
    // Entry order is not part of a record's identity; the
    // first spelling is kept.
    let first = record([
        ("kind", .string("prepared")),
        ("from", .modelValue("p1")),
    ])
    let reordered = record([
        ("from", .modelValue("p1")),
        ("kind", .string("prepared")),
    ])
    #expect(canonicalSetElements([first, reordered]) == [first])
    #expect(canonicalSetElements([reordered, first]) == [reordered])
    // Optional promotion is an equality reading, not a set
    // identity: 1 and .optional(1) stay two elements.
    #expect(
        canonicalSetElements([.int(1), .optional(.int(1))]).count == 2)
}

@Test func recordComparisonSemanticsUnchanged() throws {
    let prepared = record([
        ("kind", .string("prepared")),
        ("from", .modelValue("p1")),
    ])
    let reordered = record([
        ("from", .modelValue("p1")),
        ("kind", .string("prepared")),
    ])
    let other = record([
        ("kind", .string("prepared")),
        ("from", .modelValue("p2")),
    ])
    #expect(valuesEqual(prepared, reordered))
    #expect(!valuesEqual(prepared, other))
    try checkComparable(prepared, other)
    // Differing domains decide before values are compared: a
    // record with an incomparable value still compares
    // unequal, without failure, against a different domain.
    let odd = record([("kind", .bool(true))])
    try checkComparable(prepared, odd)
    // Same domain, incomparable values: failure.
    let boolKind = record([
        ("kind", .bool(true)),
        ("from", .modelValue("p1")),
    ])
    #expect(throws: TLAError.self) {
        try checkComparable(prepared, boolKind)
    }
    // Scalar equality fast paths keep the model-value rules:
    // typed model values of different types do not compare,
    // and neither do the underscore spellings TLC rejects.
    #expect(throws: TLAError.self) {
        try checkComparable(.modelValue("a_1"), .modelValue("b_2"))
    }
}

@Test func benchmarkShapesCheckUnchanged() throws {
    // Small variants of the three benchmarks keep their
    // verdicts and counts (full sizes are pinned by the
    // conformance harness and re-measured for this slice).
    let commit = try checkTLA(
        source: """
        ---- MODULE SmallCommit ----
        CONSTANT Participants
        VARIABLES messages
        Messages == [kind : {"prepared"}, from : Participants]
            \\cup [kind : {"commit", "abort"}]
        Init == messages = {}
        Prepare(p) == messages' = messages
            \\cup {[kind |-> "prepared", from |-> p]}
        Next == \\E p \\in Participants : Prepare(p)
        Spec == Init /\\ [][Next]_messages
        TypeOK == messages \\subseteq Messages
        ====
        """,
        config: """
        SPECIFICATION Spec
        CONSTANT Participants = {p1, p2}
        INVARIANT TypeOK
        CHECK_DEADLOCK FALSE
        """)
    #expect(commit == .noViolationExhausted(exploredStates: 4))
    // Nested EXCEPT paths still update the inner function.
    let except = try checkTLA(
        source: """
        ---- MODULE NestedExcept ----
        VARIABLES f
        Init == f = [a |-> [x |-> 0, y |-> 0]]
        Bump == /\\ f.a.x < 2
                /\\ f' = [f EXCEPT !.a.x = @ + 1]
        Next == Bump
        Spec == Init /\\ [][Next]_f
        Bounded == f.a.x <= 2
        ====
        """,
        config: """
        SPECIFICATION Spec
        INVARIANT Bounded
        CHECK_DEADLOCK FALSE
        """)
    #expect(except == .noViolationExhausted(exploredStates: 3))
}
