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
ASSETS = {
    "assets": "assetsMixedTest",
    "assets-batch": "assetsBatchTest",
    "assets-split": "separateClaimsTest",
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


def tokens(output):
    pairs = output["tokens"]["#map"]
    amounts = {asset: int(quantity["#bigint"]) for asset, quantity in pairs}
    if len(pairs) != 2 or amounts.keys() != {"A", "B"}:
        raise ValueError("expected one balance each for A and B")
    return amounts


def display(states, *, show_locks=False, two_assets=False):
    def amount(values):
        if two_assets:
            return f"{values['A']}/{values['B']}"
        if values["B"]:
            raise ValueError("unexpected B balance in single-asset scenario")
        return str(values["A"])

    previous = {}
    headings = tuple(name + (" A/B" if two_assets else "") for name in ("Alice", "Locked", "Bob"))
    rows = [("Tick", "From", "Event", "Spent", "Created", *headings, "Fees")]
    if show_locks:
        rows[0] += ("Live locks (ref=A/B)" if two_assets else "Live locks (ref=amount)",)
    for state in states:
        book = state["book"]
        current = {}
        balances = {owner: {"A": 0, "B": 0} for owner in ("Alice", "Bob", "vesting")}
        for key, output in book["utxos"]["#map"]:
            ref = tuple(int(x["#bigint"]) for x in key["#tup"])
            current[ref] = output
            account = balances[output["address"]["payment"]]
            for asset, quantity in tokens(output).items():
                account[asset] += quantity
        for ref in current.keys() & previous.keys():
            if current[ref] != previous[ref]:
                raise ValueError(f"output changed in place: {ref}")
        spent = refs(previous.keys() - current.keys())
        created = refs(current.keys() - previous.keys())
        event = state["event"]
        lower = "." if event in ("Fund", "Wait") else state["lastLower"]["#bigint"]
        row = (book["clock"]["#bigint"], lower, event, spent, created,
               amount(balances["Alice"]), amount(balances["vesting"]), amount(balances["Bob"]),
               book["fees"]["#bigint"])
        if show_locks:
            amounts = [
                f"{tx}#{idx}={amount(tokens(out))}"
                for (tx, idx), out in sorted(current.items())
                if out["address"]["payment"] == "vesting"
            ]
            row += (", ".join(amounts) or ".",)
        rows.append(row)
        previous = current

    numeric = {"Tick", "From", *headings, "Fees"}
    widths = [max(map(len, column)) for column in zip(*rows)]
    for row in rows:
        cells = [
            value.rjust(width) if heading in numeric else value.ljust(width)
            for heading, width, value in zip(rows[0], widths, row)
        ]
        print("  ".join(cells).rstrip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", choices=SCENARIOS | MULTIPLE | ASSETS)
    scenario = parser.parse_args().scenario
    if scenario in ASSETS:
        display(simulate(ASSETS[scenario], "assets_test.qnt"), show_locks=True, two_assets=True)
    elif scenario in MULTIPLE:
        display(simulate(MULTIPLE[scenario], "multiple_test.qnt"), show_locks=True)
    else:
        display(simulate(SCENARIOS[scenario]))
