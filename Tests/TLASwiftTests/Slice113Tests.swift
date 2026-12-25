import Foundation
import Testing
@testable import TLASwift

/// Slice 113: the Examples batch widened to a recorded TLC
/// runtime of at most 5 seconds (120 models), plus the two
/// performance leftovers from the 1-second batch:
/// PaxosHowToWinATuringAward/MCPaxosTiny timed out at 60 s
/// (3,921 manifest states; profiling showed set
/// canonicalisation building sort-key strings by repeated
/// `String` appends), and EWD998ChanTrace crashed in its
/// postcondition because the bundled `CausalOrder` chose a
/// permutation out of the whole function set
/// `[1..Len(log) -> Range(log)]`, which is too large to
/// enumerate for a real trace. These tests pin the sort-key
/// bytes the faster construction must preserve and a
/// causal order over a log too large for the function set.
struct Slice113Tests {
    @Test func sortKeyBytesUnchanged() {
        // Representative shapes from the Paxos profile: sets
        // of records with model-value and integer fields.
        let message = Value.dictionary([
            DictionaryEntry(key: .string("type"), value: .string("1b")),
            DictionaryEntry(key: .string("bal"), value: .int(2)),
            DictionaryEntry(
                key: .string("acc"), value: .modelValue("a1")),
            DictionaryEntry(
                key: .string("voted"),
                value: .set([.modelValue("a1"), .modelValue("a2")])),
        ])
        #expect(
            setElementSortKey(message)
                == "70000000004"
                + "2acc:45a1,2bal:11" + "00000000000000000002"
                + ",2type:21b,2voted:5" + "0000000002"
                + "45a1,45a2")
        #expect(
            setElementSortKey(.array([.int(-1), .string("x")]))
                == "6" + "0000000002" + "10"
                + "99999999999999999998" + ",2x")
        #expect(
            setElementSortKey(.set([.int(-3), .int(3)]))
                == "5" + "0000000002" + "10"
                + "99999999999999999996" + ",11"
                + "00000000000000000003")
        // Canonical order of a record set is unchanged.
        let other = Value.dictionary([
            DictionaryEntry(key: .string("type"), value: .string("1a")),
            DictionaryEntry(key: .string("bal"), value: .int(9)),
        ])
        #expect(
            canonicalSetElements([message, other, message])
                == [other, message])
    }

    @Test func causalOrderBeyondFunctionSetCap() throws {
        // Eight entries in reverse causal order: the old
        // formulation enumerated [1..8 -> Range(log)]
        // (8^8 functions) and hit the enumeration cap.
        let result = try checkTLA(source: """
            ---- MODULE Causal ----
            EXTENDS VectorClocks, Sequences
            VARIABLE x
            Entry(n) == [vc |-> [a |-> n], node |-> "a"]
            Log == <<Entry(8), Entry(7), Entry(6), Entry(5),
                     Entry(4), Entry(3), Entry(2), Entry(1)>>
            Clock(l) == l.vc
            Ordered == CausalOrder(
                Log, Clock, LAMBDA l : l.node, LAMBDA vc : DOMAIN vc)
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv == /\\ IsCausalOrder(Ordered, Clock)
                   /\\ Len(Ordered) = 8
                   /\\ Ordered[1].vc.a = 1
                   /\\ Ordered[8].vc.a = 8
                   /\\ Range(Ordered) = Range(Log)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }

    @Test func viewSeesSuccessorLevel() throws {
        // EWD998ChanTrace's TraceView is <<vars, level>>: a
        // successor whose variables repeat an earlier state
        // is still a new state at its own level. Evaluating
        // the VIEW at the source state's level merged it
        // with that state and stopped the trace search
        // after five states.
        let result = try checkTLA(source: """
            ---- MODULE LevelView ----
            EXTENDS TLC
            VARIABLE x
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv == x = 0
            LevelView == <<x, TLCGet("level")>>
            ====
            """, config: """
            SPECIFICATION Spec
            INVARIANT Inv
            VIEW LevelView
            CHECK_DEADLOCK FALSE
            """, maxStates: 5)
        guard case .noViolationWithinBound = result else {
            Issue.record("expected bound cut-off, gave \(result)")
            return
        }
    }

    @Test func causalOrderKeepsConcurrentEntries() throws {
        // Concurrent entries have no causal constraint; the
        // result is still a permutation in causal order.
        let result = try checkTLA(source: """
            ---- MODULE CausalConcurrent ----
            EXTENDS VectorClocks, Sequences
            VARIABLE x
            Log == <<[vc |-> [a |-> 1, b |-> 0]],
                     [vc |-> [a |-> 0, b |-> 1]],
                     [vc |-> [a |-> 2, b |-> 0]],
                     [vc |-> [a |-> 0, b |-> 2]],
                     [vc |-> [a |-> 3, b |-> 0]],
                     [vc |-> [a |-> 0, b |-> 3]],
                     [vc |-> [a |-> 4, b |-> 0]],
                     [vc |-> [a |-> 0, b |-> 4]]>>
            Clock(l) == l.vc
            Ordered == CausalOrder(
                Log, Clock, LAMBDA l : "n", LAMBDA vc : DOMAIN vc)
            Init == x = 0
            Next == x' = x
            Spec == Init /\\ [][Next]_x
            Inv == /\\ IsCausalOrder(Ordered, Clock)
                   /\\ Range(Ordered) = Range(Log)
            ====
            """, config: "SPECIFICATION Spec\nINVARIANT Inv\n")
        #expect(result == .noViolationExhausted(exploredStates: 1),
                "gave \(result)")
    }
}
