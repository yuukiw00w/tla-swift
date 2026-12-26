import Testing
@testable import TLASwift

/// Slice 138: remaining timeout performance.
/// Profiling the three remaining Examples timeouts
/// (gprofng, bounded runs) showed retain/release
/// throughout, the predicate solver's mention walk
/// re-asked for the same conjuncts at every
/// successor, and the operator table's fingerprint
/// rescanning every slot at every solve. These tests
/// pin the semantics the faster paths must keep: a
/// table fingerprint that depends only on the
/// bindings (not insertion order or growth), changes
/// when a binding changes, and returns to its value
/// on trail restore; and mention answers that stay
/// correct across repeated solves, LET shadowing of
/// a definition, and quantified conjuncts.
struct Slice138Tests {
    private func makeOperator(_ name: String, _ value: Int)
        -> AnalyzedOperator
    {
        AnalyzedOperator(
            name: name, kind: .helper, parameters: [],
            returnType: .int,
            expression: Expr(.literal(.int(value)), line: 1),
            line: 1)
    }

    @Test func fingerprintDependsOnlyOnBindings() {
        // The same boxes bound in a different order
        // (and through table growth) resolve every
        // name the same way, so the fingerprint --
        // the mention cache's table key -- must agree.
        var boxes: [(String, OperatorBox)] = []
        for index in 0..<60 {
            boxes.append((
                "Slice138Op\(index)",
                OperatorBox(makeOperator(
                    "Slice138Op\(index)", index))))
        }
        var forward = OperatorTable()
        for (name, box) in boxes {
            forward.setBox(
                box, forID: NameInterner.id(for: name))
        }
        var reverse = OperatorTable()
        for (name, box) in boxes.reversed() {
            reverse.setBox(
                box, forID: NameInterner.id(for: name))
        }
        #expect(forward.fingerprint() == reverse.fingerprint())
    }

    @Test func fingerprintChangesAndRestores() {
        var table = OperatorTable([makeOperator("Base138", 1)])
        let base = table.fingerprint()
        // Rebinding to a fresh box for the same
        // operator is a different resolution.
        table["Base138"] = makeOperator("Base138", 1)
        #expect(table.fingerprint() != base)
        table["Extra138"] = makeOperator("Extra138", 2)
        let withExtra = table.fingerprint()
        #expect(withExtra != base)
        table["Extra138"] = nil
        #expect(table.fingerprint() != withExtra)
        // Trail restore returns to the saved bindings
        // and to their fingerprint.
        let saved = table.savedOperators(forIDs: [
            NameInterner.id(for: "Base138"),
            NameInterner.id(for: "Extra138"),
        ])
        let beforeTrail = table.fingerprint()
        table["Base138"] = makeOperator("Temporary138", 3)
        table["Extra138"] = makeOperator("TemporaryExtra138", 4)
        #expect(table.fingerprint() != beforeTrail)
        table.restore(saved)
        #expect(table.fingerprint() == beforeTrail)
        #expect(table["Extra138"] == nil)
    }

    @Test func fingerprintCopyIsIndependent() {
        var table = OperatorTable([makeOperator("Copy138", 1)])
        var copy = table
        let original = table.fingerprint()
        copy["Copy138"] = makeOperator("Changed138", 2)
        #expect(table.fingerprint() == original)
        #expect(copy.fingerprint() != original)
        table["Added138"] = makeOperator("Added138", 3)
        #expect(copy["Added138"] == nil)
    }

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

    @Test func relationalNextThroughDefinitionRepeats() throws {
        // The solver asks which targets each conjunct
        // mentions at every successor; the answer must
        // stay the definition's across all of them.
        try expectExhausted(
            """
            ---- MODULE Slice138Relational ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x \\in 0..3
            Step == x' = x + 1 /\\ x < 3
            Init == x = 0
            Next == Step \\/ (x = 3 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 4)
    }

    @Test func letShadowingChangesMentionedTargets() throws {
        // A LET definition shadowing the module
        // definition mentions a different target set;
        // a cached mention answer for the unshadowed
        // name must not leak into the shadowed solve.
        try expectExhausted(
            """
            ---- MODULE Slice138LetShadow ----
            EXTENDS Naturals
            VARIABLES x, y
            TypeOK == x \\in 0..1 /\\ y \\in 0..1
            Step == x' = 1 /\\ UNCHANGED y
            Init == x = 0 /\\ y = 0
            Next ==
                \\/ Step
                \\/ LET Step == y' = 1 /\\ UNCHANGED x
                   IN Step
                \\/ (x = 1 /\\ y = 1 /\\ UNCHANGED <<x, y>>)
            Spec == Init /\\ [][Next]_<<x, y>>
            ====
            """,
            states: 4)
    }

    @Test func quantifiedMentionsRepeat() throws {
        // The quantified conjunct mentions x' through
        // its binder domain and body; every binder
        // value is a successor from every state.
        try expectExhausted(
            """
            ---- MODULE Slice138Quantified ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x \\in 0..2
            Init == x = 0
            Next == \\E n \\in 0..2 : x' = n
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 3)
    }

    @Test func enabledThroughDefinitionRepeats() throws {
        // ENABLED asks the solver for existence at
        // every state; the invariant must flip exactly
        // at the bound.
        try expectExhausted(
            """
            ---- MODULE Slice138Enabled ----
            EXTENDS Naturals
            VARIABLE x
            TypeOK == x \\in 0..2
                /\\ (ENABLED Step) = (x < 2)
            Step == x' = x + 1 /\\ x < 2
            Init == x = 0
            Next == Step \\/ (x = 2 /\\ UNCHANGED x)
            Spec == Init /\\ [][Next]_x
            ====
            """,
            states: 3)
    }
}
