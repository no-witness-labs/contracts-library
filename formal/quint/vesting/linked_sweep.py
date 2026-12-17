"""Replay two successive claims for each funded first batch in linked.qnt."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile
from time import monotonic

from batch_sweep import build
from replay import export, integer, ordered_values


def decode_rows(mapping):
    rows = []
    for entry in ordered_values(mapping, 3):
        a, b = ordered_values(entry, 2)
        rows.append((integer(a, 0, 3), integer(b, 0, 2)))
    return tuple(rows)


def totals(rows):
    return sum(a for a, _ in rows), sum(b for _, b in rows)


def proposals(source, balances, counts):
    available_a, available_b = totals(source)
    balances = tuple(balances)
    for count in counts:
        for rows in product(balances, repeat=count):
            a, b = totals(rows)
            if a <= available_a and b <= available_b:
                yield rows


def expected(source, rows, tick):
    # Cross multiply instead of rounding the vested amount down.
    if tick == 4:
        return True
    return len(rows) >= len(source) and all(
        a * 4 >= 3 * (4 - tick) and b * 4 >= 2 * (4 - tick) for a, b in rows
    )


def successors(first, records):
    seen = set()
    cases = []
    for record in records:
        tick = integer(record["tick"], 2, 4)
        rows = decode_rows(record["outputs"])
        if (tick, rows) in seen:
            raise ValueError(f"duplicate successor at tick {tick}: {rows}")
        seen.add((tick, rows))
        allowed = record["allowed"]
        if allowed is not expected(first, rows, tick):
            raise ValueError(f"Quint and C4 disagree at tick {tick}: {first} -> {rows}")
        if allowed and tick < 4:
            for balance, original in zip(totals(rows), (6, 4)):
                if 4 * (original - balance) > original * tick:
                    raise ValueError(f"cumulative over-release at tick {tick}: {first} -> {rows}")
        cases.append(dict(tick=tick, rows=rows, allowed=allowed))

    domain = {
        (tick, rows)
        for rows in proposals(first, product(range(3), repeat=2), range(4))
        for tick in (2, 3)
    }
    domain.add((4, ()))
    if seen != domain:
        raise ValueError(f"wrong successor domain for {first}: {next(iter(seen ^ domain))}")
    return cases


def chains(state):
    groups = {}
    for group in state["chains"]["#set"]:
        first = decode_rows(group["first"])
        if first in groups:
            raise ValueError(f"duplicate first batch: {first}")
        groups[first] = successors(first, group["next"]["#set"])

    initial = ((3, 2), (3, 2))
    domain = {
        rows for rows in proposals(initial, product(range(4), range(3)), (2, 3))
        if expected(initial, rows, 2)
    }
    if groups.keys() != domain:
        raise ValueError("wrong first-batch domain")
    return [dict(firstTick=2, first=rows, proposals=groups[rows]) for rows in sorted(groups)]


def check_results(stats, calls, accepted):
    if stats["calls"] != calls or stats["accepted"] != accepted:
        raise ValueError(f"incomplete linked replay: {stats}")


def run_native(runner, groups):
    return json.loads(subprocess.run(
        [runner], input=json.dumps(groups), text=True, check=True, stdout=subprocess.PIPE,
    ).stdout)


def replay_groups(runner, groups):
    report = run_native(runner, groups)
    initial = report["initial"]
    follow = report["follow"]
    check_results(initial, 2 * len(groups), 2 * len(groups))
    counts = Counter()
    calls = accepted = 0
    for group in groups:
        k = len(group["first"])
        for proposal in group["proposals"]:
            counts[proposal["tick"], proposal["allowed"]] += 1
            calls += k
            if proposal["allowed"]:
                accepted += k
    check_results(follow, calls, accepted)
    for tick in (2, 3, 4):
        print(f"tick {tick}: {counts[tick, True]} accepted, {counts[tick, False]} rejected")
    print(f"First claims: {len(groups)} batches, {initial}")
    print(f"Follow-ups: {sum(counts.values())} batches, {follow}")
    print(f"Evaluation: {report['elapsedMs']} ms")


def main():
    if not Path("Formal/LinearVesting/Tests.lean").is_file():
        raise SystemExit("Run from the prepared M1.2 checkout's formal/ directory.")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        start = monotonic()
        state, = export(directory, "linked", "linked", "--max-steps=0", "--max-samples=1",
                        "--invariant=cumulativeI2")
        groups = chains(state)
        print(f"Export and validation: {monotonic() - start:.2f}s", flush=True)
        start = monotonic()
        runner = build(directory, "LinkedSweep")
        print(f"Native build including cache copy: {monotonic() - start:.2f}s", flush=True)
        replay_groups(runner, groups)


if __name__ == "__main__":
    main()
