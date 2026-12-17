"""Check every outgoing claim from each reachable state in history.qnt."""

from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import tempfile
from time import monotonic

from batch_sweep import build
from linked_sweep import check_results, decode_rows, expected, run_native, totals
from replay import export

LOCK = ((3, 2), (3, 2))


def decision_table(state):
    """Check the Quint export against integer arithmetic for each C4 decision."""
    if state["closes"] is not True:
        raise ValueError("full vesting must permit closure")
    table = {}
    for item in state["table"]["#set"]:
        rows = decode_rows(item["outputs"])
        if rows in table:
            raise ValueError(f"duplicate output sequence: {rows}")
        for k, labels in ((2, item["two"]), (3, item["three"])):
            if len(labels) != 4 or any(
                label is not expected(range(k), rows, t) for t, label in enumerate(labels)
            ):
                raise ValueError(f"Quint and C4 disagree for {k} inputs, outputs {rows}")
        table[rows] = {2: item["two"], 3: item["three"]}

    balances = list(product(range(4), range(3)))
    domain = {rows for n in range(4) for rows in product(balances, repeat=n)}
    if table.keys() != domain:
        raise ValueError("incomplete output table")
    return table


def reachable_groups(table):
    """Visit each live state once. Failed proposals never produce a new state."""
    pending = deque([(0, LOCK)])
    visited = {(0, LOCK)}
    costs = {rows: totals(rows) for rows in table}
    while pending:
        tick, live = pending.popleft()
        a, b = totals(live)
        cases = []
        for rows, (out_a, out_b) in costs.items():
            if out_a > a or out_b > b:
                continue
            for t in range(tick, 4):
                allowed = table[rows][len(live)][t]
                cases.append(dict(tick=t, rows=rows, allowed=allowed))
                if not allowed:
                    continue
                if 4 * (6 - out_a) > 6 * t or 4 * (4 - out_b) > 4 * t:
                    raise ValueError(f"cumulative I2 violation at {t}: {rows}")
                if (t, rows) not in visited:
                    # Each reachable live state has a one-claim witness from the lock.
                    if not table[rows][2][t]:
                        raise ValueError(f"no direct witness for {t}, {rows}")
                    visited.add((t, rows))
                    pending.append((t, rows))

        # The closed state has no further spending inputs.
        cases.append(dict(tick=4, rows=(), allowed=True))
        yield dict(firstTick=tick, first=live, proposals=cases)


def check_partition(runner, groups):
    counts = Counter()
    calls = accepted = witnesses = 0
    for group in groups:
        k = len(group["first"])
        if group["firstTick"] != 0:
            witnesses += 2
        for p in group["proposals"]:
            counts[p["tick"], p["allowed"]] += 1
            calls += k
            if p["allowed"]:
                accepted += k
    report = run_native(runner, groups)
    check_results(report["initial"], witnesses, witnesses)
    check_results(report["follow"], calls, accepted)
    return counts, report


def check_graph(runner, groups):
    # Each witness starts at the original lock. Disjoint groups can run independently.
    start = monotonic()
    with ThreadPoolExecutor(max_workers=4) as pool:
        tasks = [pool.submit(check_partition, runner, groups[i::4]) for i in range(4)]
        results = [task.result() for task in tasks]
    counts = sum((row for row, _ in results), Counter())
    for t in range(5):
        print(f"tick {t}: {counts[t, True]} accepted, {counts[t, False]} rejected")
    print(f"{len(groups)} live states plus closure, {sum(counts.values())} proposals")
    for key in ("initial", "follow"):
        stats = [report[key] for _, report in results]
        calls = sum(s["calls"] for s in stats)
        accepted = sum(s["accepted"] for s in stats)
        peak = max(s["maxSteps"] for s in stats)
        print(f"{key}: {calls} calls, {accepted} accepted, peak {peak} CEK steps")
    print(f"Replay including JSON and process startup: {monotonic() - start:.2f}s")


def main():
    if not Path("Formal/LinearVesting/Tests.lean").is_file():
        raise SystemExit("Run from the prepared M1.2 checkout's formal/ directory.")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        start = monotonic()
        state, = export(directory, "history_sweep", "history_sweep", "--max-steps=0", "--max-samples=1")
        groups = list(reachable_groups(decision_table(state)))
        print(f"Export and enumeration: {monotonic() - start:.2f}s", flush=True)
        start = monotonic()
        runner = build(directory, "LinkedSweep")
        print(f"Native build including cache copy: {monotonic() - start:.2f}s", flush=True)
        check_graph(runner, groups)


if __name__ == "__main__":
    main()
