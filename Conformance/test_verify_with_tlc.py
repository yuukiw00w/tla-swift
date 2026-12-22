#!/usr/bin/env python3
"""Unit tests for the TLC/SANY verification harness logic.

Run: python3 -m unittest Conformance.test_verify_with_tlc
(or python3 Conformance/test_verify_with_tlc.py)
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_with_tlc import derive_cfg, theorem_properties, tlc_verdict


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

    def test_violation_still_wins_when_bounded(self):
        output = (
            "Invariant receivedNonneg is violated.\n"
            "10 distinct states found.\n"
        )
        self.assertEqual(tlc_verdict(output, bounded=True),
                         ("invariant", 10))


if __name__ == "__main__":
    unittest.main()
