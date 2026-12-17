"""Check linked claim boundaries independently of the Quint and Lean runs."""

import unittest

from linked_sweep import chains, check_results, expected, proposals, successors


class LinkedTests(unittest.TestCase):
    def test_three_outputs_become_three_obligations(self):
        first = ((2, 1),) * 3
        funded = ((1, 1),) * 3
        self.assertFalse(expected(first, funded, 2))
        self.assertTrue(expected(first, funded, 3))
        self.assertFalse(expected(first, ((2, 2), (1, 1)), 3))
        self.assertFalse(expected(first, ((0, 1), (1, 1), (2, 1)), 3))
        self.assertFalse(expected(first, (), 3))
        self.assertTrue(expected(first, (), 4))

    def test_no_top_up_uses_the_previous_outputs(self):
        first = ((2, 1), (2, 1))
        options = list(proposals(first, [(2, 1), (2, 2), (3, 1)], [2]))
        self.assertEqual(options, [first])

    def test_missing_first_batches_fail(self):
        with self.assertRaisesRegex(ValueError, "wrong first-batch domain"):
            chains({"chains": {"#set": []}})

    def test_missing_successors_fail(self):
        with self.assertRaisesRegex(ValueError, "wrong successor domain"):
            successors(((2, 1), (2, 1)), [])

    def test_wrong_control_outcome_fails(self):
        record = {"tick": {"#bigint": "2"}, "outputs": {"#map": []}, "allowed": True}
        with self.assertRaisesRegex(ValueError, "disagree"):
            successors(((2, 1), (2, 1)), [record])

    def test_skipped_rejected_purpose_fails(self):
        with self.assertRaisesRegex(ValueError, "incomplete linked replay"):
            check_results({"calls": 2, "accepted": 0}, 3, 0)


if __name__ == "__main__":
    unittest.main()
