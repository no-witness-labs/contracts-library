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


def simulate(name):
    with tempfile.TemporaryDirectory() as directory:
        target = Path(directory) / "trace_{test}_{seq}.json"
        subprocess.run([
            "quint", "test", "lifecycle_test.qnt", "--backend=typescript",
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


def display(states):
    previous = {}
    print("Tick  From  Event    Spent     Created   Alice  Locked  Bob  Fees")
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
        print(f"{book['clock']['#bigint']:>4}  {lower:>4}  {event:<7}  {spent:<8}  {created:<8}"
              f"  {balances['Alice']:>5}  {balances['vesting']:>6}  {balances['Bob']:>3}"
              f"  {book['fees']['#bigint']:>4}")
        previous = current


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", choices=SCENARIOS)
    display(simulate(SCENARIOS[parser.parse_args().scenario]))
