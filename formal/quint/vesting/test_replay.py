"""Regression checks for the vesting ITF adapter."""

import unittest

from batch_sweep import candidates
from replay import batch_case, chain_cases, integer, ordered_values, sweep_cases


def number(n):
    return {"#bigint": str(n)}


def point(tick, balance):
    return {"time": number(tick), "locked": number(balance)}


class TraceTests(unittest.TestCase):
    def test_numbers_must_be_bounded_and_canonical(self):
        for raw in ("-1", "8", "0x1", "1.0", "01", "2 + 1"):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                integer(number(raw), 0, 7)

    def test_position_order_and_identical_outputs(self):
        row = {"#map": [[number(2), number(1)], [number(1), number(2)]]}
        state = {"inputs": number(2), "outputs": {"#map": [[number(2), row], [number(1), row]]}}
        self.assertEqual(batch_case(state), (2, [(2, 1), (2, 1)]))

    def test_missing_or_repeated_keys(self):
        for keys in ([2], [1, 1], [1, 3]):
            with self.subTest(keys=keys), self.assertRaises(ValueError):
                ordered_values({"#map": [[number(k), number(0)] for k in keys]}, 4)

    def test_claim_linkage_and_terminal_stutter(self):
        trace = [point(0, 7), point(3, 2), point(3, 2), point(4, 0), point(4, 0)]
        self.assertEqual(list(chain_cases(trace, False)), [
            (1, 3, 7, 2, True), (2, 3, 2, 2, True), (3, 4, 2, 0, True),
        ])

    def test_invalid_sequences(self):
        for points in ([(1, 7), (2, 6)], [(0, 7), (2, 5), (1, 5)],
                       [(0, 7), (2, 5), (3, 6)], [(0, 7), (3, 0)]):
            with self.subTest(points=points), self.assertRaises(ValueError):
                list(chain_cases([point(*p) for p in points], False))

    def test_control_must_end_in_violation(self):
        trace = [point(0, 7), point(3, 3)]
        with self.assertRaises(ValueError):
            list(chain_cases(trace, True))
        trace.append(point(3, 0))
        self.assertEqual(list(chain_cases(trace, True))[-1], (2, 3, 3, 0, False))


class SweepTests(unittest.TestCase):
    def setUp(self):
        # Independent table of minimum balances at ticks 0 through 4.
        self.rows = [
            dict(tick=number(tick), previous=number(previous),
                 remaining=number(remaining), allowed=remaining >= minimum)
            for tick, minimum in enumerate([7, 6, 4, 2, 0])
            for previous in range(max(1, minimum), 8)
            for remaining in range(previous + 1)
        ]
        self.state = {"cases": {"#set": self.rows}}

    def test_all_live_balances_and_both_sides_of_threshold(self):
        cases = dict(sweep_cases(self.state))
        self.assertEqual(len(cases), 117)
        self.assertEqual(sum(cases.values()), 70)
        self.assertTrue(cases[3, 3, 2])
        self.assertFalse(cases[3, 3, 1])
        self.assertTrue(cases[4, 1, 0])

    def test_missing_case_fails(self):
        self.rows.pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            sweep_cases(self.state)

    def test_duplicate_case_fails(self):
        self.rows.append(self.rows[0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            sweep_cases(self.state)

    def test_wrong_prediction_fails(self):
        self.rows[0]["allowed"] = True
        with self.assertRaisesRegex(ValueError, "disagree"):
            sweep_cases(self.state)


class BatchSweepTests(unittest.TestCase):
    def setUp(self):
        self.empty = {"inputs": number(1), "outputs": {"#map": []}, "allowed": False}

    def test_duplicate_batch_candidate(self):
        with self.assertRaisesRegex(ValueError, "duplicate candidate"):
            list(candidates({"cases": {"#set": [self.empty, self.empty]}}))

    def test_missing_batch_candidate(self):
        with self.assertRaisesRegex(ValueError, "missing candidate"):
            list(candidates({"cases": {"#set": [self.empty]}}))

    def test_empty_outputs_require_rejection(self):
        self.empty["allowed"] = True
        with self.assertRaisesRegex(ValueError, "Quint and C4 disagree"):
            list(candidates({"cases": {"#set": [self.empty]}}))


if __name__ == "__main__":
    unittest.main()
