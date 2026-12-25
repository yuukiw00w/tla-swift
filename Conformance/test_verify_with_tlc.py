#!/usr/bin/env python3
"""Unit tests for the TLC/SANY verification harness logic.

Run: python3 -m unittest Conformance.test_verify_with_tlc
(or python3 Conformance/test_verify_with_tlc.py)
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_with_tlc import (
    derive_cfg,
    java_command,
    library_lemma_names,
    run,
    sany_extension_errors,
    strip_proofs,
    swift_models,
    theorem_properties,
    tlc_verdict,
)


class TheoremPropertiesTests(unittest.TestCase):
    def test_extracts_spec_implication_theorems(self):
        tla = (
            "---- MODULE M ----\n"
            "VARIABLE status\n"
            "Spec == Init /\\ [][Next]_status\n"
            'Done == status = "done"\n'
            'Running == status = "running"\n'
            "THEOREM Finishes == Spec => <>Done\n"
            "THEOREM RunningLeadsToDone == Spec => (Running ~> Done)\n"
            "====\n"
        )
        self.assertEqual(
            theorem_properties(tla),
            [
                ("VerifyFinishes", "<>Done"),
                ("VerifyRunningLeadsToDone", "(Running ~> Done)"),
            ],
        )

    def test_wrapped_theorem_and_proof_block(self):
        tla = (
            "---- MODULE M ----\n"
            "Spec == Init /\\ [][Next]_x\n"
            "Inv == x >= 0\n"
            "THEOREM InvariantHolds == Spec => []Inv\n"
            "PROOF\n"
            "<1>1. Init => Inv\n"
            "====\n"
        )
        self.assertEqual(
            theorem_properties(tla),
            [("VerifyInvariantHolds", "[]Inv")],
        )

    def test_non_spec_theorems_are_not_properties(self):
        tla = "THEOREM Square == \\A i \\in Int : i * i >= 0\nPROOF BY SMTT\n"
        self.assertEqual(theorem_properties(tla), [])


class DeriveCfgTests(unittest.TestCase):
    def test_theorem_subjects_are_not_invariants(self):
        # Done is false initially; classifying it as an invariant
        # would report a spurious violation for prove-temporal.tla.
        tla = (
            "---- MODULE M ----\n"
            "Spec == Init /\\ [][Next]_status\n"
            'Done == status = "done"\n'
            "THEOREM Finishes == Spec => <>Done\n"
            "====\n"
        )
        cfg = derive_cfg(tla)
        self.assertNotIn("INVARIANT", cfg)

    def test_temporal_and_nonboolean_defs_are_not_invariants(self):
        # prove-by-fact.tla / prove-use-hide.tla define a fair
        # spec after Spec; prove-tuple-binders.tla defines a set
        # and prove-theorem-via.tla a plain value. None of those
        # is a state predicate, so none may land in the cfg as an
        # INVARIANT (TLC and our checker both reject that cfg).
        tla = (
            "---- MODULE M ----\n"
            "VARIABLE state, x\n"
            "vars == <<state, x>>\n"
            'Init == state = "running" /\\ x = 0\n'
            'Finish == state = "running" /\\ state\' = "done"\n'
            "Next == Finish\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "FairSpec == Spec /\\ WF_vars(Finish)\n"
            "AlsoFair == FairSpec\n"
            "Inv == x >= 0\n"
            "Pairs == Nat \\X Nat\n"
            "XValue == x + 1\n"
            "TypeOK == x \\in Nat\n"
            "Both == Inv /\\ TypeOK\n"
            # struct-counter.swift generates an invariant that is
            # a bare alias of a Bool computed property; dropping
            # it leaves TLC exploring an unbounded counter.
            "Small == x < 3\n"
            "StaysSmall == Small\n"
            "====\n"
        )
        cfg = derive_cfg(tla)
        for name in ("FairSpec", "AlsoFair", "Pairs", "XValue"):
            self.assertNotIn(f"INVARIANT\n{name}\n", cfg)
        for name in ("Inv", "TypeOK", "Both", "Small", "StaysSmall"):
            self.assertIn(f"INVARIANT\n{name}\n", cfg)


class SanyExtensionTests(unittest.TestCase):
    def test_library_lemma_names_come_from_the_registry(self):
        names = library_lemma_names()
        self.assertEqual(len(names), 52)
        self.assertIn("AppendLen", names)
        self.assertIn("ConcatElement", names)

    def test_unknown_library_lemmas_and_smtt_are_extensions(self):
        output = (
            "Semantic errors:\n"
            "Unknown operator: `AppendLen'.\n"
            "Unknown operator: `SMTT'.\n"
        )
        self.assertEqual(
            sany_extension_errors(output),
            ["AppendLen", "SMTT"],
        )

    def test_qualified_citation_and_hide_fact_are_extensions(self):
        # prove-library-lemmas.tla cites Sequences!LenInNat and
        # hides LenInNat; SANY reports the qualified name as an
        # unknown operator and the HIDE as a fact-form error.
        output = (
            "Semantic errors:\n"
            "*** Errors: 3\n"
            "Unknown operator: `LenInNat'.\n"
            "In module --TLA+ BUILTINS--\n"
            "The only expression allowed as a fact in a HIDE is \n"
            "the name of a theorem, assumption, or step.\n"
            "Unknown operator: `Sequences!LenInNat'.\n"
        )
        self.assertEqual(
            sany_extension_errors(output),
            ["LenInNat", "Sequences!LenInNat"],
        )

    def test_other_semantic_errors_are_not_extensions(self):
        output = (
            "Semantic errors:\n"
            "Unknown operator: `AppendLen'.\n"
            "Unknown operator: `NoSuchOperator'.\n"
        )
        self.assertIsNone(sany_extension_errors(output))
        self.assertIsNone(sany_extension_errors("Semantic errors:\n"))
        self.assertIsNone(sany_extension_errors("***Parse Error***\n"))


class StripProofsTests(unittest.TestCase):
    def test_proof_blocks_are_replaced_by_omitted(self):
        # TLC parses the whole module, so a proof citing a
        # library lemma (unknown to SANY/TLC) breaks the TLC run
        # even though proofs do not affect model checking. The
        # TLC copy drops proof bodies; theorem statements stay.
        tla = (
            "---- MODULE M ----\n"
            "VARIABLE x\n"
            "Init == x = 0\n"
            "Next == x' = x + 1\n"
            "Spec == Init /\\ [][Next]_x\n"
            "THEOREM Spec => [](x >= 0)\n"
            "PROOF BY AppendLen\n"
            "THEOREM ASSUME x >= 1 PROVE x + 1 >= 2\n"
            "PROOF\n"
            "<1>1. x + 1 >= 2\n"
            "  PROOF OBVIOUS\n"
            "<1> QED\n"
            "  PROOF BY <1>1\n"
            "LEMMA Helper == x >= 0 \\/ x < 0\n"
            "PROOF OBVIOUS\n"
            "====\n"
        )
        stripped = strip_proofs(tla)
        self.assertNotIn("AppendLen", stripped)
        self.assertNotIn("<1>", stripped)
        self.assertIn("THEOREM Spec => [](x >= 0)", stripped)
        self.assertIn("LEMMA Helper == x >= 0 \\/ x < 0", stripped)
        self.assertEqual(stripped.count("PROOF OMITTED"), 3)
        self.assertTrue(stripped.endswith("====\n"))


class TlcVerdictTests(unittest.TestCase):
    def test_dfid_distinct_is_the_final_total(self):
        output = (
            "Finished computing initial states: 1 states generated, "
            "with 1 of them distinct.\n"
            "Starting level 2: 5 states generated, "
            "5 distinct states found.\n"
            "43577 states generated, 26210 distinct states found.\n"
            "Finished in 01s\n"
        )
        self.assertEqual(tlc_verdict(output, bounded=True),
                         ("ok", 26210))

    def test_bounded_error_is_not_ok(self):
        output = "Error: Parsing failed.\n1 distinct states found.\n"
        self.assertEqual(tlc_verdict(output, bounded=True)[0], "error")

    def test_evaluation_crash_is_its_own_verdict(self):
        # prove-seq-closure.tla: Next offers Tail(queue) at the
        # empty queue. Both checkers crash evaluating it; that
        # is agreement, distinct from a parse/semantic error.
        output = (
            "Finished computing initial states: 1 distinct state "
            "generated.\n"
            "Error: Attempted to apply Tail to the empty "
            "sequence.\n"
        )
        self.assertEqual(tlc_verdict(output), ("crash", None))
        self.assertEqual(
            tlc_verdict("Error: Parsing failed.\n")[0], "error"
        )

    def test_violation_still_wins_when_bounded(self):
        output = (
            "Invariant receivedNonneg is violated.\n"
            "10 distinct states found.\n"
        )
        self.assertEqual(tlc_verdict(output, bounded=True),
                         ("invariant", 10))


class RunTests(unittest.TestCase):
    def test_timeout_is_a_failure_not_a_crash(self):
        # A model TLC cannot finish (e.g. an invariant dropped
        # from the cfg) must report FAIL for that model, not
        # abort the whole verification run.
        result = run(
            [sys.executable, "-c", "import time; time.sleep(5)"],
            timeout=1,
        )
        self.assertEqual(result.returncode, 124)
        self.assertIn("timed out", result.stderr)


class SwiftModelsTests(unittest.TestCase):
    def test_multi_file_example_is_one_model(self):
        # Examples/multi-file/ is one model split over two
        # files; neither file checks alone, so the harness
        # must pass both to the CLI as a single model instead
        # of skipping the subdirectory.
        models = swift_models()
        labels = [label for label, _paths in models]
        self.assertIn("multi-file/Model.swift+Types.swift", labels)
        paths = dict(models)["multi-file/Model.swift+Types.swift"]
        self.assertEqual(
            [path.name for path in paths], ["Model.swift", "Types.swift"]
        )
        # The DSL/macro library examples stay skipped, and no
        # model is listed twice.
        self.assertNotIn("dsl-bank.swift", labels)
        self.assertNotIn("macro-bank.swift", labels)
        self.assertEqual(len(labels), len(set(labels)))


class JavaCommandTests(unittest.TestCase):
    def test_heap_is_explicit(self):
        # The break-continue example's generated module is
        # 4.3 MB of unrolled paths; SANY's level check and
        # TLC's semantic processing run out of the default
        # heap on it. The harness names the heap instead of
        # depending on the machine's default.
        self.assertEqual(
            java_command("java", ["-jar", "tla2tools.jar"]),
            ["java", "-Xmx4g", "-jar", "tla2tools.jar"],
        )


if __name__ == "__main__":
    unittest.main()
