"""Check recovery boundaries and replay failure reporting against M1.2."""

import subprocess
import tempfile
import unittest
from pathlib import Path

from replay import replay


class LeanControls(unittest.TestCase):
    def test_closing_the_same_continuation(self):
        with tempfile.TemporaryDirectory() as tmp:
            replay(Path(tmp), [
                "#eval BatchReplay.checkClosure .claim 4999 true false",
                "#eval BatchReplay.checkClosure .claim 5000 true true",
                "#eval BatchReplay.checkClosure .claim 7000 true true",
                "#eval BatchReplay.checkClosure .cancel 7000 true false",
                "#eval BatchReplay.checkClosure .cancel 7000 false true",
                "#eval BatchReplay.checkClosure .claim 8000 true true",
                "#eval BatchReplay.checkClosure .cancel 8000 true true",
            ])

    def test_failures_are_distinct(self):
        cases = [
            ('#eval BatchReplay.claimStep "mismatch" 3 7 2 false', "unexpected result for mismatch"),
            ("#eval BatchReplay.evaluate Formal.LinearVesting.Tests.claimHalfway 1", "step limit reached"),
        ]
        for call, message in cases:
            with self.subTest(call=call), tempfile.TemporaryDirectory() as tmp:
                with self.assertRaises(subprocess.CalledProcessError) as error:
                    replay(Path(tmp), [call], capture_output=True)
                self.assertIn(message, error.exception.stdout + error.exception.stderr)


if __name__ == "__main__":
    unittest.main()
