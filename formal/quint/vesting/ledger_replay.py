"""Replay two-asset Quint transactions against the M1.2 spec and compiled script."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import tempfile

from batch_sweep import build
from replay import HERE, integer
from simulate import ASSETS

SWEEP = "distributionsTest"
REJECTED = {
    "repeatedBTest": (3, [(5, 0), (5, 2)]),
    "delayedTest": (5, [(0, 1), (1, 0), (2, 0)]),
    "changedTermsTest": (3, [(0, 1), (1, 0)]),
}
STEPS = 24


def balances(raw):
    pairs = raw["#map"]
    amounts = {a: integer(n, 0, 14) for a, n in pairs}
    if len(pairs) != 2 or amounts.keys() != {"A", "B"}:
        raise ValueError("expected exactly one balance per asset")
    return amounts["A"], amounts["B"]


def output(row):
    address, datum = row["address"], row["datum"]
    owner, stake = address["payment"], address["stake"]
    a, b = balances(row["tokens"])
    terms = None
    if owner == "vesting":
        if stake not in ("PoolA", "PoolB") or datum["tag"] != "Inline":
            raise ValueError("invalid vesting output")
        d = datum["value"]
        if (d["locker"], d["beneficiary"]) != ("Alice", "Bob"):
            raise ValueError("unexpected vesting credentials")
        ta, tb = balances(d["totals"])
        terms = dict(totalA=ta, totalB=tb, start=integer(d["start"], 0, 10),
                     finish=integer(d["end"], 0, 10), recovery=integer(d["recovery"], 0, 10))
    elif owner not in ("Alice", "Bob") or stake or datum["tag"] != "NoDatum":
        raise ValueError("invalid wallet output")
    return dict(owner=owner, stake=stake, ada=integer(row["ada"], 2, 46), a=a, b=b, terms=terms)


def reference(raw):
    producer, index = raw["#tup"]
    return integer(producer, 0, 14), integer(index, 0, 4)


def utxos(book):
    pairs = book["utxos"]["#map"]
    live = {reference(ref): output(row) for ref, row in pairs}
    if len(live) != len(pairs):
        raise ValueError("duplicate output reference")
    return live


def check_balance(inputs, outputs, fee):
    for field, cost in (("ada", fee), ("a", 0), ("b", 0)):
        if sum(i[field] for i in inputs) != sum(o[field] for o in outputs) + cost:
            raise ValueError(f"unbalanced {field}")


def spend(name, tx_id, before, refs, rows, lower, fee, action, signer, expected):
    inputs = [dict(producer=p, index=i, resolved=before[p, i]) for p, i in sorted(refs)]
    wallets = [before[r]["owner"] for r in refs if before[r]["owner"] != "vesting"]
    if wallets != [signer] or len(refs) < 2:
        raise ValueError(f"{name}: expected a fee input from the signer and at least one lock")
    if not rows or rows[-1]["owner"] != signer or any(o["owner"] != "vesting" for o in rows[:-1]):
        raise ValueError(f"{name}: unexpected payout")
    check_balance([i["resolved"] for i in inputs], rows, fee)
    return dict(name=name, txId=tx_id, inputs=inputs, outputs=rows, lower=lower, fee=fee,
                action=action, signer=signer, expected=expected)


def history(states, name):
    """Resolve each confirmed spend from its predecessor, preserving output positions."""
    first = states[0]
    locks = list(map(output, first["locks"]))
    initial = utxos(first["book"])
    if (first["event"] != "Fund" or initial.keys() != {(0, 0), (0, 1)}
            or [initial[0, i]["owner"] for i in (0, 1)] != ["Alice", "Bob"]):
        raise ValueError("unexpected genesis")
    if [(initial[0, i]["ada"], initial[0, i]["a"], initial[0, i]["b"]) for i in (0, 1)] != [
            (30, 14, 9), (16, 0, 0)]:
        raise ValueError("unexpected initial balances")
    early = dict(totalA=3, totalB=2, start=1, finish=5, recovery=7)
    late = dict(totalA=5, totalB=3, start=3, finish=7, recovery=9)
    groups = [("PoolA", early), ("PoolA", early), ("PoolB", early), ("PoolA", late)]
    if locks != [dict(owner="vesting", stake=pool, ada=2, a=d["totalA"], b=d["totalB"], terms=d)
                 for pool, d in groups]:
        raise ValueError("unexpected vesting fixtures")

    previous, tick, tx_id, last_lower = initial, 0, 1, 0
    spends = []
    for index, state in enumerate(states):
        book, event = state["book"], state["event"]
        now = integer(book["clock"], 0, 10)
        next_id = integer(book["nextId"], 1, 15)
        lower = integer(state["lastLower"], 0, now)
        if (state["#meta"]["index"] != index or state["i2"] is not True
                or state["locks"] != first["locks"] or integer(book["fees"], 0, 14) != next_id - 1):
            raise ValueError(f"{name}: inconsistent state {index}")
        current = utxos(book)
        if index == 0:
            if (now, next_id, lower) != (0, 1, 0):
                raise ValueError("unexpected initial clock or transaction number")
        elif next_id == tx_id:
            # Quint repeats the terminal state through the simulation bound.
            terminal = tx_id == 15 or all(o["owner"] != "vesting" for o in previous.values())
            waiting = event == "Wait" and now > tick
            repeated = terminal and now == tick and event == states[index - 1]["event"]
            if current != previous or lower != last_lower or not (waiting or repeated):
                raise ValueError(f"{name}: invalid clock or terminal step")
        else:
            if next_id != tx_id + 1 or now != tick:
                raise ValueError(f"{name}: skipped transaction or clock change during spend")
            if any(previous[r] != current[r] for r in previous.keys() & current.keys()):
                raise ValueError(f"{name}: output changed in place")
            spent = previous.keys() - current.keys()
            created = sorted(current.keys() - previous.keys())
            if created != [(tx_id, i) for i in range(len(created))]:
                raise ValueError(f"{name}: invalid output references")
            rows = [current[r] for r in created]
            if tx_id <= 4:
                payer = (0, 0) if tx_id == 1 else (tx_id - 1, 1)
                if (event != "Lock" or spent != {payer} or len(rows) != 2 or lower != 0
                        or rows[0] != locks[tx_id - 1] or rows[1]["owner"] != "Alice"):
                    raise ValueError(f"{name}: invalid funding step")
                check_balance([previous[payer]], rows, 1)
            else:
                if event not in ("Claim", "Cancel"):
                    raise ValueError(f"{name}: unknown action")
                # The builder has one signer and charges one ADA per transaction.
                signer = "Alice" if event == "Cancel" else "Bob"
                spends.append(spend(f"{name}/{tx_id}", tx_id, previous, spent, rows,
                                    lower, 1, event, signer, True))
        previous, tick, tx_id, last_lower = current, now, next_id, lower
    if tx_id < 5:
        raise ValueError("incomplete funding")
    return spends


def distributions(states):
    """Read all alternatives from the same unspent pair at tick three."""
    if len(states) != 7 or history(states[:-1], SWEEP):
        raise ValueError("unexpected sweep prefix")
    final = states[-1]
    integer(final["book"]["clock"], 3, 3)
    if (final["book"] != states[-2]["book"] or final["#meta"]["index"] != 6
            or final["i2"] is not True or final["locks"] != states[0]["locks"]):
        raise ValueError("sweep must preserve the halfway book")
    before = utxos(final["book"])
    result = {}
    for candidate in final["cases"]["#set"]:
        tx = candidate["tx"]
        refs = sorted(reference(r) for r in tx["inputs"]["#set"])
        if refs != [(0, 1), (1, 0), (2, 0)] or tx["signers"]["#set"] != ["Bob"]:
            raise ValueError("unexpected distribution inputs or signers")
        rows = list(map(output, tx["outputs"]))
        if len(rows) != 3 or any(o != dict(before[1, 0], a=o["a"], b=o["b"]) for o in rows[:2]):
            raise ValueError("unexpected continuation shape")
        key = tuple((o["a"], o["b"]) for o in rows[:2])
        expected = all(a >= 2 and b >= 1 for a, b in key)
        if key in result or candidate["allowed"] is not expected:
            raise ValueError("duplicate distribution or wrong prediction")
        result[key] = spend(f"halfway/{key}", 5, before, refs, rows,
                            integer(tx["validFrom"], 3, 3), integer(tx["fee"], 1, 1),
                            "Claim", "Bob", expected)
    # Conservation bounds every row. 28 A splits times 15 B splits exhaust the domain.
    if len(result) != 420 or sum(tx["expected"] for tx in result.values()) != 36:
        raise ValueError("incomplete distribution sweep")
    return [result[k] for k in sorted(result)]


def rejection(name, states):
    # A failed Quint action exports just the proposal. Resolve it in the last live book.
    history(states[:-1], name)
    book = states[-2]["book"]
    tick, expected_refs = REJECTED[name]
    integer(book["clock"], tick, tick)
    final = states[-1]
    candidate, = final["cases"]["#set"]
    tx = candidate["tx"]
    refs = sorted(reference(r) for r in tx["inputs"]["#set"])
    if (final["#meta"]["index"] != len(states) - 1 or candidate["allowed"] is not False
            or refs != expected_refs or tx["signers"]["#set"] != ["Bob"]):
        raise ValueError(f"{name}: unexpected rejected proposal")
    return spend(name, integer(book["nextId"], 5, 6), utxos(book), refs,
                 list(map(output, tx["outputs"])), integer(tx["validFrom"], 3, 3),
                 integer(tx["fee"], 1, 1), "Claim", "Bob", False)


def read_trace(path, status):
    data = json.loads(path.read_text())
    meta = data["#meta"]
    if meta["format"] != "ITF" or meta["status"] != status or not data["states"]:
        raise ValueError(f"{path}: failed or empty trace")
    return data["states"]


def scenarios(directory):
    names = [*ASSETS.values(), SWEEP, *REJECTED]
    target = directory / "case_{test}_{seq}.json"
    subprocess.run([
        "quint", "test", "assets_test.qnt", "--backend=typescript", "--seed=178",
        "--max-samples=1", "--verbosity=0", f"--match=^({'|'.join(names)})$",
        f"--out-itf={target}",
    ], cwd=HERE, check=True)
    result = {}
    for name in names:
        path, = directory.glob(f"case_{name}_*.json")
        result[name] = read_trace(path, "passed")
    return result


def sample(directory, count):
    subprocess.run([
        "quint", "run", "multiple.qnt", "--init=initAssets", "--backend=typescript",
        "--seed=178", f"--max-steps={STEPS}", f"--max-samples={count}", f"--n-traces={count}",
        "--invariant=invariant", "--verbosity=0", f"--out-itf={directory}/trace_{{seq}}.json",
    ], cwd=HERE, check=True)
    for i in range(count):
        states = read_trace(directory / f"trace_{i}.json", "ok")
        if len(states) != STEPS + 1:
            raise ValueError(f"truncated sample {i}")
        yield from history(states, f"sample-{i}")


def check_group(runner, name, txs):
    if not txs:
        raise ValueError(f"{name}: empty replay")
    expected = Counter()
    for tx in txs:
        calls = sum(i["resolved"]["owner"] == "vesting" for i in tx["inputs"])
        expected["transactions"] += 1
        expected["calls"] += calls
        expected["accepted"] += calls * tx["expected"]
        expected["cancels"] += calls * (tx["action"] == "Cancel")
    result = subprocess.run([runner], input=json.dumps(txs), text=True,
                            stdout=subprocess.PIPE, check=True)
    actual = json.loads(result.stdout)
    if any(actual[k] != v for k, v in expected.items()) or not 0 < actual["maxSteps"] < 5000000:
        raise ValueError(f"{name}: incomplete or unexpected replay: {actual}")
    print(name, actual, flush=True)


def controls(runner, case):
    # These are runner failures, distinct from a confirmed validator rejection.
    for tx, args, message in [
        (dict(case, expected=not case["expected"]), [], "expected="),
        (dict(case, fee=case["fee"] + 1), [], "invalid V3 context"),
        (case, ["1"], "step limit reached"),
    ]:
        proc = subprocess.run([runner, *args], input=json.dumps([tx]), text=True, capture_output=True)
        if not proc.returncode or message not in proc.stderr + proc.stdout:
            raise ValueError(f"missing failure for {message}: {proc.stderr}")
    print("Mismatch, invalid context and cutoff controls passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=1000,
                        help="seeded histories in addition to the named traces and 420 cases")
    args = parser.parse_args()
    if args.samples < 0:
        parser.error("negative sample count")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        traces = scenarios(directory)
        sweep = distributions(traces[SWEEP])
        runner = build(directory, "LedgerReplay")
        controls(runner, sweep[0])
        check_group(runner, "halfway", sweep)
        for name, test in ASSETS.items():
            check_group(runner, name, history(traces[test], name))
        check_group(runner, "rejected", [rejection(n, traces[n]) for n in REJECTED])
        if args.samples:
            check_group(runner, f"sampled ({args.samples})", list(sample(directory, args.samples)))


if __name__ == "__main__":
    main()
