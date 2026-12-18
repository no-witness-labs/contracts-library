"""Exercise the adapter against fresh Quint exports, without a Lean build."""

import copy
from pathlib import Path
import tempfile
import unittest

from ledger_replay import REJECTED, SWEEP, distributions, history, rejection, scenarios


class LedgerReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as directory:
            cls.traces = scenarios(Path(directory))

    def test_mixed_history(self):
        txs = history(self.traces["assetsMixedTest"], "mixed")
        self.assertEqual([t["txId"] for t in txs], [5, 6, 7, 8, 9])
        self.assertEqual([t["lower"] for t in txs], [3, 4, 5, 5, 10])
        for i in txs[1]["inputs"]:
            self.assertEqual(i["producer"], 5)
            self.assertEqual(i["resolved"], txs[0]["outputs"][i["index"]])
        self.assertEqual(txs[-1]["action"], "Cancel")
        self.assertEqual(txs[-1]["signer"], "Alice")
        self.assertEqual(txs[-1]["outputs"],
                         [dict(owner="Alice", stake="", ada=19, a=3, b=2, terms=None)])

    def test_groups_and_positions(self):
        tx, = history(self.traces["assetsBatchTest"], "batch")
        self.assertEqual(len(tx["inputs"]), 5)
        rows = tx["outputs"]
        self.assertEqual(rows[1], rows[3])
        self.assertEqual([o["stake"] for o in rows], ["PoolA", "PoolA", "PoolB", "PoolA", ""])
        self.assertEqual([o["terms"]["finish"] for o in rows[:-1]], [7, 5, 5, 5])

    def test_unspent_sibling(self):
        first, second = history(self.traces["separateClaimsTest"], "split")
        self.assertEqual([i["producer"] for i in first["inputs"]], [0, 1])
        self.assertEqual([i["producer"] for i in second["inputs"]], [5, 5])

    def test_sweep(self):
        txs = distributions(self.traces[SWEEP])
        self.assertEqual(len(txs), 420)
        self.assertEqual(sum(t["expected"] for t in txs), 36)

    def test_rejected_proposals(self):
        txs = {n: rejection(n, self.traces[n]) for n in REJECTED}
        self.assertEqual(txs["repeatedBTest"]["inputs"][0]["resolved"]["b"], 1)
        self.assertEqual(txs["repeatedBTest"]["outputs"][0]["b"], 0)
        self.assertEqual(txs["delayedTest"]["lower"], 3)
        self.assertEqual(txs["changedTermsTest"]["outputs"][0]["terms"]["totalB"], 1)
        self.assertTrue(all(not tx["expected"] for tx in txs.values()))

    def test_wrong_or_duplicate_proposal(self):
        for change in ("missing", "duplicate", "flipped"):
            states = copy.deepcopy(self.traces[SWEEP])
            cases = states[-1]["cases"]["#set"]
            if change == "missing":
                cases.pop()
            elif change == "duplicate":
                cases[-1] = cases[0]
            else:
                cases[0]["allowed"] = not cases[0]["allowed"]
            with self.subTest(change=change), self.assertRaises(ValueError):
                distributions(states)

    def test_bad_history(self):
        for change in ("amount", "retained", "reference", "clock", "i2", "missing"):
            states = copy.deepcopy(self.traces["separateClaimsTest"])
            end = states[-1]
            outputs = end["book"]["utxos"]["#map"]
            rows = {tuple(int(x["#bigint"]) for x in key["#tup"]): o for key, o in outputs}
            if change == "amount":
                rows[6, 1]["ada"] = {"#bigint": "13"}
            elif change == "retained":
                rows[2, 0]["address"]["stake"] = "PoolB"
            elif change == "reference":
                outputs.append(outputs[0])
            elif change == "clock":
                end["lastLower"] = {"#bigint": "4"}
            elif change == "i2":
                end["i2"] = False
            else:
                states.pop(-2)
            with self.subTest(change=change), self.assertRaises(ValueError):
                history(states, "bad")


if __name__ == "__main__":
    unittest.main()
