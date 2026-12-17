# A second batch spends the first batch’s outputs

Two vesting inputs can produce three continuations. If the next claim spends all three, it must preserve at least three continuations before vesting ends. [Vesting spec §5.1](../../../docs/vesting/spec.md#51-multiple-contract-inputs-and-double-satisfaction)

Across **21,594 second claims**, Quint, the Lean spec and the pinned validator agreed on 519 accepts and 21,075 rejections. All 20 first batches passed. Each accepted first batch supplies the inputs for a separate set of alternatives.

| Second claim | Accept | Reject |
| --- | ---: | ---: |
| Tick 2, same time | 63 | 10,724 |
| Tick 3, later | 436 | 10,351 |
| Tick 4, full withdrawal | 20 | 0 |

The [run at `6e3df4c1`](https://github.com/no-witness-labs/contracts-library/commit/6e3df4c10058c4c88db4ac5ea00c98a882cb2d1e) checked 40 first-claim and 48,546 second-claim spending purposes. Export and validation took 18.18 s, native compilation and cache copying took 127.18 s, and evaluation took 31.17 s. No call exhausted the step limit.

[Continue to the finite model of repeated claims](history.md) to explore histories of arbitrary length.

## Same balance, different outcomes

Each initial lock holds three units of A and two of B. At tick 2 of 4, the first claim leaves three outputs holding (2, 1) each. Each row below is an alternative second claim from that state.

| Tick | Proposed outputs (A, B) | Result | Reason |
| ---: | --- | --- | --- |
| 2 | (1, 1) × 3 | Reject | Each output still needs two A. |
| 3 | (1, 1) × 3 | Accept | Each output now needs one A and one B. |
| 3 | (2, 2), (1, 1) | Reject | Only two outputs remain. |
| 3 | (0, 1), (1, 1), (2, 1) | Reject | The first output lacks A. |

All four proposals retain three units of each asset in total.

## What we checked

- [Quint](linked.qnt) enumerates two claims in a single export. It checks cumulative withdrawal against the original locks for each asset independently.
- [Python](linked_sweep.py) checks the candidate set and the minimum per output by cross multiplication.
- [Lean](LinkedSweep.lean) runs every spending purpose against the spec and the pinned compiled validator. It derives the second inputs from the first transaction’s ID, output indices and complete outputs. The linkage checks reject stale IDs, duplicate references and changed balances.

<details>
<summary>Bounds and reproduction</summary>

The first claim occurs halfway through the schedule and creates two or three outputs. Each holds two or three A and one or two B. Follow-ups at ticks 2 and 3 propose zero to three outputs, with each asset quantity ranging from zero to two. At tick 4 we test only closure. Neither claim adds A or B. Outputs may redistribute the available balances.

The model fixes authorization, address, datum and schedule. Each branch uses synthetic transaction IDs. Fees, ADA funding, ledger balancing and longer histories are outside this check.

Follow the [batch setup](README.md#do-all-inputs-in-a-batch-agree). From the prepared M1.2 checkout’s `formal/` directory, run the following commands.

```sh
python3 -B -m unittest discover -s "$EXPERIMENT" -p 'test_*.py'
LEAN_NUM_THREADS=4 python3 -B "$EXPERIMENT/linked_sweep.py"
```

For a negative control, change the count guard in a temporary copy of `linked.qnt` to `after.keys().size() >= 1`. Run the command below in that copy's directory. Quint should report an invariant violation.

```sh
quint run linked.qnt --backend=typescript --max-samples=1 --max-steps=0 --invariant=cumulativeI2 --verbosity=0
```

At tick 2, the weakened model allows the three (2, 1) outputs to collapse into one (2, 1) output. The collapse would leave only two A and one B when the original locks require at least four A and two B in total.

</details>
