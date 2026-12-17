"""Exercise the replay's failure paths in the M1.2 Lean environment."""

import subprocess
import tempfile
import unittest
from pathlib import Path

from replay import replay


class LeanControls(unittest.TestCase):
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
