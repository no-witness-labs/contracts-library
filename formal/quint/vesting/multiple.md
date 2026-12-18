# Claiming from several vesting locks

Two identical locks can coexist. The continuation count depends on how many of them Bob spends. When Bob spends one, the other keeps its reference and balance. When he spends both before vesting ends, each needs a separate continuation. [Specification §5.1 and I2](../../../docs/vesting/spec.md#51-multiple-contract-inputs-and-double-satisfaction)

For a claim with two native assets, [check the balance of each asset](assets.md).

## Follow a claim

Alice locks 26 tokens for Bob in four transactions. All four locks share the same payment credential.

| Initial output | Stake | Tokens | Vesting ticks | Recovery tick |
| --- | --- | ---: | --- | ---: |
| `1#0` and `2#0` | PoolA | 7 each | 1–5 | 7 |
| `3#0` | PoolB | 7 | 1–5 | 7 |
| `4#0` | PoolA | 5 | 3–7 | 9 |

At tick 3, three tokens have vested in each seven-token lock. The first two claims in `mixed` spend the identical locks in stages.

```text
                   First claim             Second claim
1#0 (7)  ─────────► 5#0 (4) ─────┐       ┌─► 6#0 (4)
                                 ├───────┤
2#0 (7)  ────────── 2#0 (7) ─────┘       └─► 6#1 (4)
                    Bob gets 3              Bob gets 3 more
```

The second claim must leave at least four tokens in each matching output. I2 rejects both a single output holding eight tokens and a split of three and five. The stake credential and inline datum keep the other two locks in separate groups.

## Run a scenario

From this directory, use the [same setup as the single-lock viewer](ledger.md#run-a-scenario). The last column shows each live reference and its token balance.

```sh
python3 simulate.py subset
python3 simulate.py batch
python3 simulate.py mixed
python3 simulate.py recover-batch
```

| Scenario | Final step | Alice | Locked | Bob |
| --- | --- | ---: | ---: | ---: |
| `subset` | Bob spends only `1#0` at tick 3. | 0 | 23 | 3 |
| `batch` | Bob spends all four at tick 3. The later lock retains all five tokens. | 0 | 17 | 9 |
| `mixed` | At tick 5 one lock closes and another continues. At tick 8 Alice recovers the pair and Bob closes the last lock. | 8 | 0 | 18 |
| `recover-batch` | At tick 10 Alice recovers `1#0` and `4#0` together. Bob claims the other two. | 12 | 0 | 14 |

## What the model checks

The [model](multiple.qnt) checks each confirmed claim at its validity lower bound. It counts matching output positions and checks the release by cross multiplication, independently of the vesting calculation. It also checks all live groups at inclusion time and accounts for ADA, fees and tokens.

```sh
quint test multiple_test.qnt --backend=typescript --seed=178 --max-samples=1
quint run multiple.qnt --backend=typescript --seed=178 --max-samples=1000 --max-steps=24 --invariant=invariant --verbosity=1
```

On 2026-12-18, all 23 [tests](multiple_test.qnt) passed. All 1,000 sampled traces satisfied the checks. The sampler selects one or two script inputs per spend, up to ten spends after funding and through tick 10. The tests also cover a four-input batch, extra continuations and delayed inclusion.

The default scenario uses one native token, fixed terms, typed inline datums, one redeemer per transaction and key signatures. The signer receives the released tokens. The [single-lock ledger](ledger.md) describes the fee and minimum ADA assumptions. We have not replayed these traces against the compiled validator.
