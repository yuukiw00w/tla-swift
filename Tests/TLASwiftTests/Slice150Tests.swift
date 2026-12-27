import Testing
@testable import TLASwift

/// Slice 150: remaining timeout performance
/// (MCCRDT, GameOfLife). Profiling (gprofng,
/// release): MCCRDT 6,000 states -- retain/release
/// about 20% combined plus the deinit slow path,
/// with `evaluateExceptAndControl` the caller of
/// about 43% of the retain time and 40% of the
/// release time: the nested index `counter[n][o]`
/// evaluated the inner index generically, copying
/// the inner function value out (retaining its
/// entry buffer) only to apply the outer key to
/// it and release it. GameOfLife N=3 repeated --
/// retain/release about 34% combined, spread over
/// the same evaluation paths. These tests pin the
/// semantics the borrowed nested-index path must
/// keep: plain nested reads over dictionaries and
/// sequences, a binder shadowing a lazy
/// constructor at a nested index, the lazy
/// constructor definition itself, the inner
/// lookup failing before the outer key evaluates,
/// the outer key evaluating before a non-function
/// inner value fails, and TLC's linear-search
/// failure order at the inner level.
struct Slice150Tests {
    private func expectExhausted(
        _ module: String, states: Int
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        #expect(
            result == .noViolationExhausted(
                exploredStates: states),
            "gave \(result)")
    }

    private func expectCrash(
        _ module: String, containing fragment: String
    ) throws {
        let result = try checkTLA(
            source: module,
            config: "SPECIFICATION Spec\nINVARIANT TypeOK\n")
        guard case .crashed(let crash) = result else {
            Issue.record("expected a crash, gave \(result)")
            return
        }
        #expect(
            crash.message.contains(fragment),
            "message was \(crash.message)")
    }

    @Test func nestedDictionaryReads() throws {
        try expectExhausted(
            """
            ---- MODULE NestedDict ----
            VARIABLE f
            Init == f = [n \\in {1, 2} |->
                            [o \\in {1, 2} |-> n * 10 + o]]
            Next == UNCHANGED f
            TypeOK == f[1][2] = 12 /\\ f[2][1] = 21
            Spec == Init /\\ [][Next]_f
            ====
            """, states: 1)
    }

    @Test func nestedSequenceOfRecordsReads() throws {
        try expectExhausted(
            """
            ---- MODULE NestedSeq ----
            VARIABLE f
            Init == f = <<[a |-> 1], [a |-> 2]>>
            Next == UNCHANGED f
            TypeOK == f[2]["a"] = 2 /\\ f[1]["a"] = 1
            Spec == Init /\\ [][Next]_f
            ====
            """, states: 1)
    }

    @Test func binderShadowsLazyConstructorNested() throws {
        // The binder's plain function wins over the
        // constructor operator of the same name at a
        // nested index (slice 149's rule, kept).
        try expectExhausted(
            """
            ---- MODULE ShadowNested ----
            EXTENDS Naturals
            VARIABLE g
            f == [x \\in Nat |-> [y \\in Nat |-> 99]]
            Init == g = 0
            Next == UNCHANGED g
            TypeOK ==
                \\A f \\in
                    {[x \\in {1} |-> [y \\in {1} |-> 7]]} :
                    f[1][1] = 7
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func lazyConstructorNestedIndex() throws {
        try expectExhausted(
            """
            ---- MODULE LazyNested ----
            EXTENDS Naturals
            VARIABLE g
            f == [x \\in Nat |-> [y \\in Nat |-> x + y]]
            Init == g = 0
            Next == UNCHANGED g
            TypeOK == f[2][3] = 5
            Spec == Init /\\ [][Next]_g
            ====
            """, states: 1)
    }

    @Test func innerLookupFailsBeforeOuterKey() throws {
        // The inner application is evaluated first:
        // its missing-key failure, not the outer
        // key's division by zero, is the crash.
        try expectCrash(
            """
            ---- MODULE InnerFirst ----
            EXTENDS Integers
            VARIABLE f
            Init == f = [x \\in {1} |-> [y \\in {1} |-> 1]]
            Next == UNCHANGED f
            TypeOK == f[9][1 \\div 0] = 0
            Spec == Init /\\ [][Next]_f
            ====
            """, containing: "outside its domain")
    }

    @Test func outerKeyEvaluatesBeforeNonFunction() throws {
        // The inner value is a plain integer: the
        // outer key still evaluates (and fails)
        // before the non-function application does.
        try expectCrash(
            """
            ---- MODULE OuterKeyFirst ----
            EXTENDS Integers
            VARIABLE f
            Init == f = [x \\in {1} |-> 5]
            Next == UNCHANGED f
            TypeOK == f[1][1 \\div 0] = 0
            Spec == Init /\\ [][Next]_f
            ====
            """, containing: "div")
    }

    @Test func innerLinearSearchFailureOrder() throws {
        // TLC searches a function's domain
        // linearly: the integer key reached before
        // the string match is incomparable with
        // it, while the integer probe matches
        // first and never reaches the string key.
        let mixed = Value.dictionary([
            DictionaryEntry(
                key: .int(1),
                value: .dictionary([
                    DictionaryEntry(key: .int(1), value: .int(1)),
                ])),
            DictionaryEntry(
                key: .string("a"),
                value: .dictionary([
                    DictionaryEntry(key: .int(1), value: .int(2)),
                ])),
        ])
        #expect(try tlaApplyIndex(mixed, key: .int(1)) == 0)
        #expect(throws: TLAError.self) {
            try tlaApplyIndex(mixed, key: .string("a"))
        }
    }

    @Test func applyIndexDecisions() throws {
        let function = Value.dictionary([
            DictionaryEntry(key: .int(2), value: .string("b")),
            DictionaryEntry(key: .int(1), value: .string("a")),
        ])
        #expect(try tlaApplyIndex(function, key: .int(1)) == 1)
        #expect(try tlaApplyIndex(function, key: .int(2)) == 0)
        #expect(throws: TLAError.self) {
            try tlaApplyIndex(function, key: .int(3))
        }
        let sequence = Value.array([.int(10), .int(20)])
        #expect(try tlaApplyIndex(sequence, key: .int(2)) == 1)
        #expect(throws: TLAError.self) {
            try tlaApplyIndex(sequence, key: .int(3))
        }
        #expect(throws: TLAError.self) {
            try tlaApplyIndex(.int(5), key: .int(1))
        }
        // An interval-shaped dictionary whose
        // candidate entry is not the probe still
        // searches (and misses) generically.
        let gapped = Value.dictionary([
            DictionaryEntry(key: .int(1), value: .int(1)),
            DictionaryEntry(key: .int(3), value: .int(3)),
        ])
        #expect(try tlaApplyIndex(gapped, key: .int(3)) == 1)
        #expect(throws: TLAError.self) {
            try tlaApplyIndex(gapped, key: .int(2))
        }
    }
}
