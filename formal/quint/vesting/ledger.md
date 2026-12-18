# Simulating a vesting lock on a ledger

Alice locks seven tokens for Bob. Vesting starts at tick 1 and ends at tick 5. Alice can recover any remaining tokens strictly after tick 7. [Linear vesting specification](../../../docs/vesting/spec.md)

## Run a scenario

From this directory with Python 3.10+ and Quint 0.35.0 on the path, run one of the following commands. The [viewer](simulate.py) prints the confirmed steps from the Quint test trace.

```sh
python3 simulate.py claim
python3 simulate.py recover
python3 simulate.py late-claim
python3 simulate.py delayed
```

| Scenario | What happens | Alice | Locked | Bob |
| --- | --- | ---: | ---: | ---: |
| `claim` | Bob takes two tokens, then one at tick 3. He takes the remaining four at tick 5. | 0 | 0 | 7 |
| `recover` | Bob takes two at tick 3. Alice recovers five at tick 8. | 5 | 0 | 2 |
| `late-claim` | From the same partial claim, Bob takes five at tick 8. | 0 | 0 | 7 |
| `delayed` | The ledger includes a claim at tick 5 with validity starting at tick 3. | 0 | 4 | 3 |

The table shows token balances. In the trace, `2#0` means output zero of transaction two. `Tick` is inclusion time and `From` is the inclusive lower validity bound used for vesting. Fees accumulate in ADA.

## Which rules belong where?

- The [ledger](ledger.qnt) resolves live references, checks wallet signatures, conserves ADA and tokens, and assigns fresh references to ordered outputs.
- The [vesting model](lifecycle.qnt) checks the signer, schedule, full continuation address, inline terms and required token balance.
- The simulator chooses one matching continuation and pays the signer, one of the destinations allowed by §4.2.

## Wording to clarify in the specification

| Clauses | Trace | Suggested clarification |
| --- | --- | --- |
| §2 and §4.3 | `recover` | The locker can recover vested but unclaimed funds after the recovery deadline. |
| I2 and I4 | `claim` | The minimum continuation count applies before vesting ends. A full claim can close the lock. |
| §4.2 and §4.3 | `late-claim` and `recover` | Both parties can act after recovery. The first confirmed spend consumes the live reference. |

These observations follow the [spec on the experiment branch](https://github.com/no-witness-labs/contracts-library/blob/97284637a1dde710704b211da69a3a7d28ed360e/docs/vesting/spec.md) and the model choices below.

<details>
<summary>Scope, tests and simulation bounds</summary>

One vesting instance uses a single native token, two key credentials, a fixed stake credential and an inline datum. The wallet starts with 12 ADA for Alice and 10 ADA for Bob. A transaction costs 1 ADA and each output needs at least 2 ADA. These are fixture values. The fixed datum and typed output stand in for byte encoding and the token bundle.

Time can pass without spending. The model uses finite inclusive lower bounds and no upper bound. It explores up to eight transactions including the lock, through tick 8. The simulator repeats its last state after closure or eight transactions.

```sh
quint test ledger_test.qnt --backend=typescript --seed=178 --max-samples=1
quint test lifecycle_test.qnt --backend=typescript --seed=178 --max-samples=1
quint run lifecycle.qnt --backend=typescript --seed=178 --max-samples=1000 --max-steps=16 --invariant=invariant
```

On 2026-12-18, eight [ledger tests](ledger_test.qnt) and 19 [lifecycle tests](lifecycle_test.qnt) passed. All 1,000 sampled traces satisfied the balance, identity and timing checks. The tests exercise the Quint model. Script credentials, batches, protocol fee calculations and compiled validator replay remain outside this first ledger experiment.

</details>
