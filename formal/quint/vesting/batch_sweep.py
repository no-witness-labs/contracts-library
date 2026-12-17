"""Check every spending purpose in the finite, two-asset C4 model."""

from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from time import monotonic

from replay import HERE, batch_case, export, pinned_source


def candidates(state):
    seen = {}
    for row in state["cases"]["#set"]:
        k, outputs = batch_case(row)
        key = (k, tuple(outputs))
        if key in seen:
            raise ValueError(f"duplicate candidate {key}")
        # Halfway through totals (3, 1), each position must retain (2, 1).
        allowed = len(outputs) >= k and all(a >= 2 and b >= 1 for a, b in outputs)
        if row["allowed"] is not allowed:
            raise ValueError(f"Quint and C4 disagree at {key}")
        seen[key] = allowed

    # Verify the export independently, including empty and repeated outputs.
    balances = list(product(range(3), repeat=2))
    for k in range(1, 4):
        for count in range(5):
            for rows in product(balances, repeat=count):
                if (k, rows) not in seen:
                    raise ValueError(f"missing candidate {(k, rows)}")
                yield dict(inputs=k, rows=rows, allowed=seen[k, rows])


def build(directory, module="BatchSweep"):
    # Reuse the prepared M1.2 environment without editing its Lake project.
    for name in ("lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(name, directory / name)
    for name in ("Formal", ".lake/packages", ".lake/build/lib", ".lake/build/ir"):
        shutil.copytree(name, directory / name)
    (directory / "Scripts").mkdir()
    fixture = Path("Scripts/linear_vesting_spend.flat")
    shutil.copyfile(fixture, directory / fixture)
    config = Path("lakefile.toml").read_text()
    (directory / "lakefile.toml").write_text(config + f"""
[[lean_lib]]
name = "BatchReplay"

[[lean_exe]]
name = "batch-sweep"
root = "{module}"
""")
    (directory / "BatchReplay.lean").write_text(pinned_source(directory))
    shutil.copyfile(HERE / f"{module}.lean", directory / f"{module}.lean")
    subprocess.run(["lake", "build", "-q", "batch-sweep"], cwd=directory, check=True)
    return directory / ".lake/build/bin/batch-sweep"


def check_group(runner, k, group):
    predicted = sum(c["allowed"] for c in group)
    result = subprocess.run(
        [runner], input=json.dumps(group), text=True, stdout=subprocess.PIPE, check=True,
    )
    stats = json.loads(result.stdout)
    observed = (stats["candidates"], stats["calls"], stats["accepted"])
    if observed != (len(group), k * len(group), k * predicted):
        raise ValueError(f"incomplete replay for {k} inputs: {observed}")
    print(f"k={k} allowed={predicted} {stats}", flush=True)
    return stats


def main():
    if not Path("Formal/LinearVesting/Tests.lean").is_file():
        raise SystemExit("Run from the prepared M1.2 checkout's formal/ directory.")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        start = monotonic()
        state, = export(directory, "batch_sweep", "batch_sweep", "--max-steps=0", "--max-samples=1")
        cases = list(candidates(state))
        print(f"Export and validation: {monotonic() - start:.2f}s", flush=True)
        start = monotonic()
        runner = build(directory)
        print(f"Native build including cache copy: {monotonic() - start:.2f}s", flush=True)
        groups = [
            check_group(runner, k, [c for c in cases if c["inputs"] == k])
            for k in range(1, 4)
        ]
        calls = sum(group["calls"] for group in groups)
        elapsed = sum(group["elapsedMs"] for group in groups)
        allowed = sum(c["allowed"] for c in cases)
        print(f"Matched {calls} calls across {len(cases)} candidates "
              f"({allowed} accepted, {len(cases) - allowed} rejected) in {elapsed} ms of evaluation.")


if __name__ == "__main__":
    main()
