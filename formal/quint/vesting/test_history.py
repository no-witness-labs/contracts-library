"""Regression checks for finite-state exploration and replay coverage."""

from collections import Counter
from itertools import product
import unittest

from history_sweep import LOCK, decision_table, reachable_groups


class HistoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Explicit halfway and boundary minima, independent of Quint's division.
        minima = [(3, 2), (3, 2), (2, 1), (1, 1)]
        balances = list(product(range(4), range(3)))
        table = {}
        for n in range(4):
            for rows in product(balances, repeat=n):
                table[rows] = {
                    k: [n >= k and all(a >= x and b >= y for a, b in rows)
                        for x, y in minima]
                    for k in (2, 3)
                }
        cls.groups = {
            (g["firstTick"], g["first"]): g["proposals"] for g in reachable_groups(table)
        }

    def test_reachable_states_and_spending_counts(self):
        self.assertEqual(Counter(t for t, _ in self.groups), {0: 1, 1: 1, 2: 20, 3: 104})
        self.assertEqual(sum(map(len, self.groups.values())), 145871)
        calls = sum(len(rows) * len(cases) for (_, rows), cases in self.groups.items())
        self.assertEqual(calls, 377183)

    def test_closure_and_time_order(self):
        for (tick, _), proposals in self.groups.items():
            self.assertEqual([p for p in proposals if p["tick"] == 4],
                             [dict(tick=4, rows=(), allowed=True)])
            for p in proposals:
                self.assertGreaterEqual(p["tick"], tick)
                if p["allowed"] and p["tick"] < 4:
                    self.assertIn((p["tick"], p["rows"]), self.groups)

    def test_repeat_split_and_attempted_merge(self):
        split = ((2, 1),) * 3
        self.assertIn(dict(tick=2, rows=split, allowed=True), self.groups[0, LOCK])
        after = self.groups[2, split]
        self.assertIn(dict(tick=2, rows=split, allowed=True), after)
        self.assertIn(dict(tick=3, rows=((2, 2), (1, 1)), allowed=False), after)
        self.assertNotIn((2, ((2, 1),)), self.groups)

    def test_incomplete_or_changed_decisions_fail(self):
        entry = {"outputs": {"#map": []}, "two": [False] * 4, "three": [False] * 4}
        state = {"closes": True, "table": {"#set": [entry]}}
        with self.assertRaisesRegex(ValueError, "incomplete"):
            decision_table(state)
        entry["three"][3] = True
        with self.assertRaisesRegex(ValueError, "disagree"):
            decision_table(state)


if __name__ == "__main__":
    unittest.main()
