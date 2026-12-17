"""Regression checks for the vesting ITF adapter."""

import unittest

from replay import batch_case, chain_cases, integer, ordered_values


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


if __name__ == "__main__":
    unittest.main()
