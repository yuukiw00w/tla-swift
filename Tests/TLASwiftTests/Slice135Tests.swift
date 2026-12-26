import Foundation
import Testing
@testable import TLASwift

/// Slice 135: remaining timeout performance. The
/// YoYoAllGraphs profile put the predicate solver's
/// mention walk at about a tenth of CPU, and inside it
/// every identifier/call node took the mentions cache's
/// lock twice (variable ids, target names) and copied
/// the `AnalyzedOperator` out of the operator table;
/// MCCRDT's EXCEPT/function lookups copied every entry
/// key they scanned past. The walk now hoists the cache
/// tables once and reads operators through their box,
/// and the scalar key search reads entry keys without
/// copying them. These tests pin the semantics that
/// must not move: definition mentions through the
/// solver (including a binder shadowing a variable),
/// and the linear-search failure order of function
/// application and EXCEPT over scalar keys.
struct Slice135Tests {
    @Test func definitionMentionsWithVariableShadowingBinder() throws {
        // A binder named like a variable inside the
        // action: the definition body still assigns the
        // primed variable, and the binder read is not a
        // target mention.
        let result = try checkTLA(source: """
            ---- MODULE ShadowVar ----
            EXTENDS Naturals
            VARIABLES x, y
            Init == x = 0 /\\ y = 0
            Bump == x' = 1 /\\ y' = y
            Step == Bump /\\ (\\E x \\in {2} : x = 2)
            Next == Step
            Spec == Init /\\ [][Next]_<<x, y>>
            Inv == x <= 1 /\\ y = 0
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 2),
            "gave \(result)")
    }

    @Test func scalarLookupFindsMatchAfterComparableKeys() throws {
        let function = Value.dictionary([
            DictionaryEntry(key: .string("a"), value: .int(1)),
            DictionaryEntry(key: .string("b"), value: .int(2)),
            DictionaryEntry(key: .modelValue("c"), value: .int(3)),
        ])
        #expect(try tlaApply(function, key: .string("b")) == .int(2))
        #expect(
            try tlaApply(function, key: .modelValue("c")) == .int(3))
        #expect(throws: TLAError.self) {
            try tlaApply(function, key: .string("z"))
        }
    }

    @Test func incomparableKeyBeforeMatchThrows() {
        // TLC searches linearly: an incomparable key
        // reached before the match is an evaluation
        // failure, even though the match exists later.
        let function = Value.dictionary([
            DictionaryEntry(key: .int(1), value: .int(10)),
            DictionaryEntry(key: .string("a"), value: .int(20)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(function, key: .string("a"))
        }
        // The match first: the incomparable key after it
        // is never reached.
        let reversed = Value.dictionary([
            DictionaryEntry(key: .string("a"), value: .int(20)),
            DictionaryEntry(key: .int(1), value: .int(10)),
        ])
        #expect(
            (try? tlaApply(reversed, key: .string("a"))) == .int(20))
    }

    @Test func typedModelValueComparabilityOrder() {
        // A typed model value (`a_x`) is incomparable
        // with a differently typed one reached first,
        // and with a plain scalar; an untyped model
        // value compares with anything.
        let function = Value.dictionary([
            DictionaryEntry(
                key: .modelValue("a_x"), value: .int(1)),
            DictionaryEntry(
                key: .modelValue("b_y"), value: .int(2)),
        ])
        #expect(throws: TLAError.self) {
            try tlaApply(function, key: .modelValue("b_y"))
        }
        #expect(
            (try? tlaApply(function, key: .modelValue("a_x")))
                == .int(1))
        let untyped = Value.dictionary([
            DictionaryEntry(key: .int(1), value: .int(10)),
            DictionaryEntry(
                key: .modelValue("plain"), value: .int(20)),
        ])
        #expect(
            (try? tlaApply(untyped, key: .modelValue("plain")))
                == .int(20))
    }

    @Test func exceptSearchIgnoresIncomparableKeys() throws {
        // EXCEPT searches by equality only: an
        // incomparable key before the match does not
        // fail, and a missing key leaves the value
        // unchanged.
        let result = try checkTLA(source: """
            ---- MODULE ExceptKeys ----
            EXTENDS Naturals
            VARIABLE f
            Init == f = [a \\in {1, 2} |-> 0]
            Step == f' = [f EXCEPT !["x"] = 5]
            Next == Step
            Spec == Init /\\ [][Next]_f
            Inv == f[1] = 0 /\\ f[2] = 0
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(
            result == .noViolationExhausted(exploredStates: 1),
            "gave \(result)")
    }
}
