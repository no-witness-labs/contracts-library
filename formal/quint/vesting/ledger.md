# Simulating a vesting lock on a ledger

Alice locks seven tokens for Bob. Vesting starts at tick 1 and ends at tick 5. Alice can recover any remaining tokens strictly after tick 7. [Linear vesting specification](../../../docs/vesting/spec.md)

For batches and partial spends, follow four locks with [one asset](multiple.md) or [two assets](assets.md).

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

## Working assumptions for issue 178

These are our interpretations of the [original draft](https://github.com/no-witness-labs/contracts-library/blob/97284637a1dde710704b211da69a3a7d28ed360e/docs/vesting/spec.md). We used the [usage guide](../../../docs/vesting/usage.md), the [pinned Aiken library](https://github.com/input-output-hk/contracts-library-aiken/blob/f0c7a3bba85ef7f03bac46b0ed697465236604e7/lib/contracts_library/vesting/linear.ak#L32-L81) and the [M1.2 acceptance rules](https://github.com/no-witness-labs/contracts-library/blob/359d2fdb664712e92c02320ec7971aff7fcfb6c1/formal/Formal/LinearVesting/Spec.lean#L117-L153).

| Question | Interpretation | Evidence |
| --- | --- | --- |
| What can Alice recover? | Only the vested balance still in the lock after the grace period. | §4.3 and I5. In `recover`, Bob keeps two tokens and Alice recovers five. |
| When does the output count apply? | Before vesting ends, count matching inputs by full address and inline datum. At full vesting the claim may close the lock. | I2, I4 and [the validator’s end-time branch](https://github.com/input-output-hk/contracts-library-aiken/blob/f0c7a3bba85ef7f03bac46b0ed697465236604e7/lib/contracts_library/vesting/linear.ak#L202-L213). |
| Does Bob lose his claim at recovery? | Bob can still claim. Alice can also cancel once the interval lies entirely after recovery. The first confirmed spend consumes the reference. | §8.2 sets no claim deadline. `late-claim` and `recover` spend the same live output in alternative traces. |

<details>
<summary>Check the interpretation against the pinned validator</summary>

The [boundary tests](check_lean_controls.py) try to close the same five-token output without a continuation. The original schedule vests seven tokens from 1000 to 5000 ms, with recovery at 7000 ms. The Lean spec and compiled script agreed on all seven synthetic calls.

| Validity lower bound | Claim | Cancel |
| --- | --- | --- |
| 4999 ms inclusive | Reject | Untested |
| 5000 ms inclusive | Accept | Untested |
| 7000 ms inclusive | Accept | Reject |
| 7000 ms exclusive | Untested | Accept |
| 8000 ms inclusive | Accept | Accept |

The simulator uses inclusive bounds. The exclusive case checks the interval semantics separately. The two accepts at 8000 ms represent alternative spends. The ledger model checks consumption of the reference.

Use the [M1.2 replay setup](README.md#do-all-inputs-in-a-batch-agree), then run from its `formal/` directory.

```sh
lake env python3 -B "$EXPERIMENT/check_lean_controls.py"
```

</details>

<details>
<summary>Scope, tests and simulation bounds</summary>

One vesting instance uses a single native token, two key credentials, a fixed stake credential and an inline datum. The wallet starts with 12 ADA for Alice and 10 ADA for Bob. A transaction costs 1 ADA and each output needs at least 2 ADA. These are fixture values. The fixed datum and typed output stand in for byte encoding and the token bundle.

Time can pass without spending. The model uses finite inclusive lower bounds and no upper bound. It explores up to eight transactions including the lock, through tick 8. The simulator repeats its last state after closure or eight transactions.

```sh
quint test ledger_test.qnt --backend=typescript --seed=178 --max-samples=1
quint test lifecycle_test.qnt --backend=typescript --seed=178 --max-samples=1
quint run lifecycle.qnt --backend=typescript --seed=178 --max-samples=1000 --max-steps=16 --invariant=invariant
```

On 2026-12-18, 12 [ledger tests](ledger_test.qnt) and 22 [lifecycle tests](lifecycle_test.qnt) passed. All 1,000 sampled traces satisfied the balance, identity and timing checks. The tests exercise the Quint model. This single-lock scenario omits script credentials, batches and protocol fee calculations. The compiled checks above cover individual calls.

</details>
