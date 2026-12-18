"""Run a named Quint vesting scenario and display its confirmed UTxO changes."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SCENARIOS = {
    "claim": "fullTest",
    "recover": "recoveryTest",
    "late-claim": "lateClaimTest",
    "delayed": "delayedInclusionTest",
}
MULTIPLE = {
    "subset": "subsetTest",
    "batch": "batchTest",
    "mixed": "mixedTest",
    "recover-batch": "recoveryBatchTest",
}


def simulate(name, module="lifecycle_test.qnt"):
    with tempfile.TemporaryDirectory() as directory:
        target = Path(directory) / "trace_{test}_{seq}.json"
        subprocess.run([
            "quint", "test", module, "--backend=typescript",
            "--seed=178", "--max-samples=1", "--verbosity=0",
            f"--match=^{name}$", f"--out-itf={target}",
        ], cwd=HERE, check=True)
        path, = Path(directory).glob(f"trace_{name}_*.json")
        trace = json.loads(path.read_text())
    if trace["#meta"]["status"] != "passed":
        raise ValueError(f"scenario failed: {name}")
    return trace["states"]


def refs(keys):
    return ", ".join(f"{tx}#{index}" for tx, index in sorted(keys)) or "."


def display(states, *, show_locks=False):
    previous = {}
    rows = [("Tick", "From", "Event", "Spent", "Created", "Alice", "Locked", "Bob", "Fees")]
    if show_locks:
        rows[0] += ("Live locks (ref=amount)",)
    for state in states:
        book = state["book"]
        current = {}
        balances = {"Alice": 0, "Bob": 0, "vesting": 0}
        for key, output in book["utxos"]["#map"]:
            ref = tuple(int(x["#bigint"]) for x in key["#tup"])
            current[ref] = output
            balances[output["address"]["payment"]] += int(output["token"]["#bigint"])
        for ref in current.keys() & previous.keys():
            if current[ref] != previous[ref]:
                raise ValueError(f"output changed in place: {ref}")
        spent = refs(previous.keys() - current.keys())
        created = refs(current.keys() - previous.keys())
        event = state["event"]
        lower = "." if event in ("Fund", "Wait") else state["lastLower"]["#bigint"]
        row = (book["clock"]["#bigint"], lower, event, spent, created,
               str(balances["Alice"]), str(balances["vesting"]), str(balances["Bob"]),
               book["fees"]["#bigint"])
        if show_locks:
            amounts = [
                f"{tx}#{idx}={out['token']['#bigint']}"
                for (tx, idx), out in sorted(current.items())
                if out["address"]["payment"] == "vesting"
            ]
            row += (", ".join(amounts) or ".",)
        rows.append(row)
        previous = current

    numeric = {"Tick", "From", "Alice", "Locked", "Bob", "Fees"}
    widths = [max(map(len, column)) for column in zip(*rows)]
    for row in rows:
        cells = [
            value.rjust(width) if heading in numeric else value.ljust(width)
            for heading, width, value in zip(rows[0], widths, row)
        ]
        print("  ".join(cells).rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", choices=SCENARIOS | MULTIPLE)
    scenario = parser.parse_args().scenario
    if scenario in MULTIPLE:
        display(simulate(MULTIPLE[scenario], "multiple_test.qnt"), show_locks=True)
    else:
        display(simulate(SCENARIOS[scenario]))
