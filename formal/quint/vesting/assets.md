# Checking each asset in a vesting claim

[Rule I2](../../../docs/vesting/spec.md#6-invariants) applies to **each asset in each continuing output**. At tick 3, two identical locks are halfway through vesting. Each started with 3 A and 2 B, so each must retain at least 2 A and 1 B.

| Claim | First output | Second output | Bob receives | I2 |
| --- | --- | --- | --- | --- |
| Even split | 2 A, 1 B | 2 A, 1 B | 2 A, 2 B | Pass |
| Uneven split | 1 A, 2 B | 3 A, 0 B | 2 A, 2 B | Fail |

Both claims leave 4 A and 2 B locked in total. The uneven split leaves the first output short of A and the second short of B.

## Follow both balances

The [four-lock model](multiple.md) uses the same quantities as the [linked claim example](linked.qnt) for the identical pair. Each of the first three locks starts with 3 A and 2 B. The later lock starts with 5 A and 3 B. The viewer prints quantities as `A/B`.

```text
Identical pair       Tick 3       Tick 4       Tick 5
First lock   3/2 ───► 2/1 ───────► 1/1 ───────► closed
Second lock  3/2 ───► 2/1 ───────► 1/1 ───────► closed
Bob          0/0 ───► 2/2 ───────► 4/2 ───────► 6/4
```

At tick 4 Bob can take two more A. Rounding down leaves the vested quantity of B unchanged.

From this directory, use [Python and Quint](ledger.md#run-a-scenario) to follow the transactions.

```sh
python3 simulate.py assets
python3 simulate.py assets-batch
python3 simulate.py assets-split
```

| Scenario | Action | Alice | Locked | Bob |
| --- | --- | ---: | ---: | ---: |
| `assets` | After the pair closes, Bob claims from the other locks and Alice recovers the remainder at tick 10. | 3/2 | 0/0 | 11/7 |
| `assets-batch` | Bob claims from all four locks at tick 3. | 0/0 | 11/6 | 3/3 |
| `assets-split` | Bob takes A, then B from the same lock at tick 3. | 0/0 | 13/8 | 1/1 |

## Check the results

```sh
quint test assets_test.qnt --backend=typescript --seed=178 --max-samples=1
quint run multiple.qnt --init=initAssets --backend=typescript --seed=178 --max-samples=1000 --max-steps=24 --invariant=invariant --verbosity=1
```

On 2026-12-18, all 15 [tests](assets_test.qnt) passed.

### Exhaustive check at tick 3

We distributed the pair’s 6 A and 4 B across two ordered continuations and Bob’s payout. The 28 ways to split A and 15 ways to split B give 420 balanced transactions. The claim rule and the independent I2 check agreed on **36 accepts and 384 rejections**.
### Sampled histories

All 1,000 traces passed. Each spend selects one or two locks and uses one redeemer. The [sampler](multiple.qnt) can withdraw all or half of each available asset independently. The ledger stops changing after closure or ten spends. Time advances up to tick 10.

These checks cover the Quint model. A and B stand for two distinct native assets. ADA covers fees and minimum output balances. We have not replayed these ledger traces against the compiled validator.
