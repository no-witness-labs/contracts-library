# Repeated claims over a finite set of balances

A claim can leave the same balance at the same tick. Repeating it gives arbitrarily long histories. The TLA+ model checker (TLC) visited **127 distinct states** and exhausted its queue. Every state satisfied [I2](../../../docs/vesting/spec.md#6-invariants) for both assets.

A [Quint state](history.qnt) records the latest tick and the ordered output balances. Histories that reach the same state have identical choices in this model. The first and second claims in the [two-step experiment](linked.md) used different output ranges. Here we use the same range at every partial claim.

[The induction experiment](induction.md) removes the numeric and batch-size bounds for the model.

## What can change?

- Start at tick 0 with two locks, each holding three A and two B.
- Spend all live outputs together at the same or a later tick through tick 4.
- Before tick 4, propose zero to three matching outputs with 0 to 3 A and 0 to 2 B each, without increasing either asset’s total.
- At tick 4, close the locks and allow the closed state to repeat without further spending.

The [claim rule](linked.qnt) checks each output and preserves the minimum count. The invariant independently checks that, for each asset, `4 × (original − still locked) ≤ original × tick`.

## What reached the validator?

The [Quint export](history_sweep.qnt) records each output pattern’s verdict by tick and input count. [Python](history_sweep.py) checks the table against integer arithmetic and explores the graph from the original lock. It follows accepted proposals and keeps rejected ones for replay.

| Claim tick | Accepted proposals | Rejected proposals |
| ---: | ---: | ---: |
| 0 | 1 | 1,398 |
| 1 | 2 | 2,796 |
| 2 | 180 | 21,569 |
| 3 | 4,368 | 115,431 |
| 4 | 126 | 0 |
| **Total** | **4,677** | **141,194** |

All **377,183 spending calls** matched the Quint predictions and the Lean spec. Of these, 12,156 accepted and 365,027 rejected. An additional 250 calls reproduced the live starting states. The longest call used 11,805 of 5,000,000 CEK steps.

The [run at `bb9279a8`](https://github.com/no-witness-labs/contracts-library/commit/bb9279a808f1e433b4b0c4efb079f7d89d169fb9) took 3.74 s to export and enumerate, 77.97 s to copy the cache and build, and 83.30 s for replay across four workers.

<details>
<summary>How the replay represents a history</summary>

Every live state in this model is reachable directly from the initial lock. The locks have the largest combined balance and the minimum input count. Each reachable batch already meets the remainder rule for its tick. A direct claim can therefore produce it.

For each of the 125 live states beyond the initial lock, [Lean](LinkedSweep.lean) checks that direct claim on both original inputs. It then spends the actual outputs by transaction ID and index. The initial state uses the lock directly. Repeating a balance at different ticks can produce identical script calls, so the counts include repeats.

The replay checks one synthetic representative for each proposal. It fixes authorization, address, datum and transaction IDs. It does not establish ledger validity or agreement for arbitrary transaction histories outside this model.

</details>

<details>
<summary>Reproduce the checks</summary>

Use Quint 0.35.0, Apalache 0.62.4 and Java 21. Run the model checker from this directory.

```sh
quint verify history.qnt --backend=tlc --invariant=cumulativeI2
```

TLC reports 4,679 generated states, counting the initial state, 4,677 accepted transitions and one closed-state loop. As a control, change the count comparison in a temporary copy of `linked.qnt` to `after.keys().size() >= 1`. With this weaker rule TLC found a violation at tick zero. Two locks became a single output holding only three A and two B.

For compiled replay, use the [prepared M1.2 checkout](README.md#do-all-inputs-in-a-batch-agree) and set `EXPERIMENT` to the absolute path of this directory. From the checkout’s `formal/` directory, run the following commands.

```sh
python3 -B -m unittest discover -s "$EXPERIMENT" -p 'test_*.py'
LEAN_NUM_THREADS=4 python3 -B "$EXPERIMENT/history_sweep.py"
```

</details>
