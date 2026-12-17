"""Export the vesting experiment's Quint ITF traces and replay them in Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BATCH = {
    "threeOutputs": ("inputs == 3 and positions.size() == 3 and funded", True),
    "fourOutputs": ("inputs == 3 and positions.size() == 4 and funded", True),
    "countAlone": ("not(countAlone)", False),
    "fundingAlone": ("not(fundingAlone)", False),
    "aggregateAlone": ("not(aggregateAlone)", False),
}


def export(directory, name, model, *options):
    path = directory / f"{name}.itf.json"
    subprocess.run([
        "quint", "run", f"{model}.qnt", "--backend=typescript",
        "--verbosity=0", f"--out-itf={path}", *options,
    ], cwd=HERE, check=True)
    trace = json.loads(path.read_text())
    status = "observed" if any(opt.startswith("--observation=") for opt in options) else "ok"
    if trace["#meta"]["format"] != "ITF" or trace["#meta"]["status"] != status:
        raise ValueError(f"{name}: unexpected Quint result")
    states = trace["states"]
    if not states or any(s["#meta"]["index"] != i for i, s in enumerate(states)):
        raise ValueError(f"{name}: missing or out-of-order states")
    return states


def integer(value, low, high):
    match value:
        case {"#bigint": str(raw)} if len(value) == 1 and re.fullmatch(r"0|[1-9][0-9]*", raw):
            if low <= int(raw) <= high:
                return int(raw)
    raise ValueError(f"expected an ITF integer in [{low}, {high}]")


def ordered_values(mapping, limit):
    entries = mapping["#map"]
    items = {integer(key, 1, limit): value for key, value in entries}
    if len(items) != len(entries) or set(items) != set(range(1, len(items) + 1)):
        raise ValueError("duplicate or missing ITF map key")
    return [items[i] for i in range(1, len(items) + 1)]


def batch_case(state):
    k = integer(state["inputs"], 1, 3)
    rows = []
    for output in ordered_values(state["outputs"], 4):
        a, b = ordered_values(output, 2)
        rows.append((integer(a, 0, 2), integer(b, 0, 2)))
    return k, rows


def chain_cases(states, control):
    points = [(integer(s["time"], 0, 4), integer(s["locked"], 0, 7)) for s in states]
    if len(points) < 2 or points[0] != (0, 7):
        raise ValueError("expected a funded lock followed by claims")
    if control and (7 - points[-1][1]) * 4 <= 7 * points[-1][0]:
        raise ValueError("control trace never violates the invariant")
    for i, ((previous, balance), (tick, remaining)) in enumerate(zip(points, points[1:]), 1):
        if tick < previous or remaining > balance or (balance == 0 and tick != previous):
            raise ValueError(f"invalid transition at step {i}")
        # Zero balance is terminal. Repeated nonzero states are zero withdrawals.
        if balance == 0:
            continue
        expected = not (control and i == len(points) - 1)
        if expected != ((7 - remaining) * 4 <= 7 * tick):
            raise ValueError(f"unexpected invariant outcome at step {i}")
        yield i, tick, balance, remaining, expected


def sweep_cases(state):
    """Cross-check both the candidate set and its labels using the I2 inequality."""
    cases = {}
    for row in state["cases"]["#set"]:
        tick = integer(row["tick"], 0, 4)
        previous = integer(row["previous"], 1, 7)
        remaining = integer(row["remaining"], 0, previous)
        key = (tick, previous, remaining)
        if key in cases:
            raise ValueError(f"duplicate case {key}")
        within_schedule = (7 - remaining) * 4 <= 7 * tick
        if row["allowed"] is not within_schedule:
            raise ValueError(f"Quint and I2 disagree at {key}")
        cases[key] = row["allowed"]

    # Earlier ticks do not appear in a script call. Collapse histories that
    # reach the same balance before the same proposed claim.
    domain = {
        (tick, previous, remaining)
        for tick in range(5)
        for previous in range(1, 8)
        if (7 - previous) * 4 <= 7 * tick
        for remaining in range(previous + 1)
    }
    if cases.keys() != domain:
        differences = sorted(cases.keys() ^ domain)
        raise ValueError(f"incomplete or unexpected sweep: {differences}")
    return sorted(cases.items())


def generate_sweep(directory):
    state, = export(directory, "sweep", "sweep", "--max-steps=0", "--max-samples=1")
    for (tick, previous, remaining), allowed in sweep_cases(state):
        name = f"i2-{tick}-{previous}-{remaining}"
        yield (f'#eval BatchReplay.claimStep "{name}" {tick} {previous} '
               f'{remaining} {str(allowed).lower()}')


def generate(directory):
    for name, (observation, expected) in BATCH.items():
        state, = export(directory, name, "batch", "--max-steps=1", "--max-samples=50000",
                        "--seed=178", f"--observation={observation}")
        k, rows = batch_case(state)
        funded = all(a >= 2 and b >= 1 for a, b in rows)
        if expected != (len(rows) >= k and funded):
            raise ValueError(f"{name}: trace contradicts the requested observation")
        yield f'#eval BatchReplay.replay "{name}" {k} {rows} {str(expected).lower()}'

    for name in ("chain", "control"):
        options = ["--invariant=preservesRemainder"]
        if name == "control":
            options = ["--step=withoutHistory", "--observation=not(preservesRemainder)"]
        states = export(directory, name, "vesting", "--max-steps=6", "--max-samples=1",
                        "--seed=0x154", *options)
        if name == "chain" and len(states) != 7:
            raise ValueError("expected six steps in the normal trace")
        for i, tick, balance, remaining, expected in chain_cases(states, name == "control"):
            yield (f'#eval BatchReplay.claimStep "{name}-{i}" {tick} {balance} '
                   f'{remaining} {str(expected).lower()}')


def pinned_source(directory):
    blueprint = json.loads((HERE.parents[2] / "onchain/plutus.json").read_text())
    validator, = [
        v for v in blueprint["validators"]
        if v["title"] == "linear_vesting.linear_vesting.spend"
    ]
    code = bytes.fromhex(validator["compiledCode"])
    digest = hashlib.blake2b(b"\x03" + code, digest_size=28).hexdigest()
    if digest != validator["hash"] or digest != "22de5b9b3db7c2e9f7cef943d5c8a6e667193114328c9676276a8bb1":
        raise ValueError("unexpected vesting script hash")
    (directory / "vesting.flat").write_text(code[3:].hex())
    source = (HERE / "BatchReplay.lean").read_text()
    # Check that the compiled Lean module actually embeds the pinned program.
    pin = """
#import_uplc replayPin PlutusV3 flat_hex "./vesting.flat"
example : spendValidator = replayPin.script := by rfl
"""
    return source + pin


def replay(directory, calls, *, capture_output=False):
    source = pinned_source(directory)
    subprocess.run(
        ["lean", "--stdin"], cwd=directory, check=True, text=True, capture_output=capture_output,
        input=source + "\n".join(calls) + "\n",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-only", action="store_true", help="print Lean calls without running them")
    parser.add_argument("--sweep", action="store_true", help="check all finite I2 claim cases")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        calls = list(generate_sweep(directory) if args.sweep else generate(directory))
        if args.export_only:
            print(*calls, sep="\n")
        else:
            replay(directory, calls)
            print(f"Matched {len(calls)} generated calls against the spec and validator.")


if __name__ == "__main__":
    main()
