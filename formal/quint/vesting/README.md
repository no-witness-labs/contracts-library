# Checking successive vesting claims

[Issue #178](https://github.com/no-witness-labs/contracts-library/issues/178) asks how much of a vesting schedule we can check with Quint.

![TLC checks all reachable states of the finite Quint models. The simulator sends selected traces to the Lean spec and compiled validator for replay.](figures/scope.png)

Replay checks individual script calls with synthetic inputs. A full ledger transaction includes additional constraints, such as value conservation.

[Simulate a lock, a claim or a recovery on the ledger](ledger.md) to follow the funds between wallets and the script.

## How much can a second claim take?

At tick three, five of seven units have vested. After withdrawing four, the beneficiary can take one more. [Vesting rule I2](../../../docs/vesting/spec.md#6-invariants)

![Two claims at tick three. Taking one more leaves two locked and passes. Taking all three would leave zero and fails.](figures/claims.png)

## Which balances can the model reach?

TLC explored all 21 reachable pairs of time and balance for this schedule. Each dot can represent several claim histories.

![For ticks zero through four the minimum locked balances are seven, six, four, two and zero. Higher balances up to seven are reachable.](figures/states.png)

## Does every claim leave enough locked?

For this seven-unit schedule, the minimum balance at tick `t` is `7 − floor(7 × t / 4)`. All 117 distinct claim cases matched the Lean spec and compiled validator. They accepted 70 and rejected 47.

<details>
<summary>Reproduce the I2 check and inspect its limits</summary>

[Quint](sweep.qnt) enumerates withdrawals from zero through the entire live balance at ticks zero through four. It uses the same [withdrawal limit](vesting.qnt) as the simulator. [The adapter](replay.py) independently checks that the case set is complete and that each prediction agrees with `4 × (7 − remaining) ≤ 7 × t`.

The 21 reachable states include one closed state. From the 20 live states, choosing any later or equal tick and any withdrawal gives 279 proposals. The [replay](BatchReplay.lean) uses only the new tick, previous balance and proposed remainder. Removing duplicate triples leaves 117 calls.

| Tick | Minimum locked | Accept | Reject |
| ---: | ---: | ---: | ---: |
| 0 | 7 | 1 | 7 |
| 1 | 6 | 3 | 12 |
| 2 | 4 | 10 | 16 |
| 3 | 2 | 21 | 12 |
| 4 | 0 | 35 | 0 |

Use the M1.2 checkout and toolchain described in the replay sections below. From the M1.2 checkout’s `formal/` directory, run the following command.

```sh
lake env python3 -B "$EXPERIMENT/replay.py" --sweep
```

Quint exports all 117 candidates in one initial state. The five fixed examples run separately. Each `i2-` label gives the tick, previous balance and proposed remainder. At tick three, `i2-3-3-2` passes and `i2-3-3-1` fails the vesting rule. The command succeeds when all 117 outcomes match.

This check fixes the beneficiary, authorization, address, asset, schedule and output shape. It covers every withdrawal within those bounds. The next experiment varies batch size and output balances.

</details>

## Do all inputs in a batch agree?

At the halfway point, each matching output must retain at least two units of asset A and one of B. The number of matching outputs must cover the input count. The Lean spec and compiled validator matched Quint on all **44,286 spending calls** across **22,143 candidate batches**.

[Check two successive batch claims](linked.md)

<details>
<summary>Reproduce the two-asset check and inspect its cost</summary>

### Finite domain

[Quint](batch_sweep.qnt) enumerates one to three inputs and zero to four outputs in one initial state. The output positions are distinct, even when their balances match. Each output has nine possible balances, with zero to two units of each asset. The inputs share a full address, an inline datum and a schedule with original totals of three and one.

[Python](batch_sweep.py) checks the full cross product and each predicted outcome against [rule C4](https://github.com/no-witness-labs/contracts-library/blob/97284637a1dde710704b211da69a3a7d28ed360e/docs/vesting/spec.md#L186). [Native Lean](BatchSweep.lean) keeps the transaction fixed and evaluates each spending reference, including every input of a rejected batch. A disagreement or execution cutoff fails the run.

### Run the comparison

Use Quint 0.35.0 on the path, Python 3.10 or later and the [M1.2 checkout](https://github.com/no-witness-labs/contracts-library/tree/359d2fdb664712e92c02320ec7971aff7fcfb6c1/formal) with Lean 4.24.0 and Z3 4.15.2. Set `EXPERIMENT` to the absolute path of this guide’s directory. Run from the M1.2 checkout’s `formal/` directory.

```sh
python3 scripts/prepare-vesting-snapshot.py
lake build +Formal.LinearVesting.Tests
LEAN_NUM_THREADS=4 python3 -B "$EXPERIMENT/batch_sweep.py"
```

The runner builds in a temporary copy of the prepared Lean project. It checks the script hash and verifies that the program loaded by Lean equals the script in this checkout’s blueprint.

| Inputs | Candidates | Accept | Reject | Spending calls | Evaluation time |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 7,381 | 30 | 7,351 | 7,381 | 4.631 s |
| 2 | 7,381 | 28 | 7,353 | 14,762 | 9.120 s |
| 3 | 7,381 | 24 | 7,357 | 22,143 | 14.237 s |
| Total | 22,143 | 82 | 22,061 | 44,286 | 27.988 s |

The 82 accepted batches account for 158 accepted calls. The run at [`2e75f9e`](https://github.com/no-witness-labs/contracts-library/commit/2e75f9e17e64a085419b20d7154a6f699b2fe541) took 13.88 s for Quint export and validation and 80.84 s for the native build including the cache copy. Evaluation times include context construction, the spec and the CEK interpreter. They exclude process startup and JSON parsing. The longest call used 14,915 of 5,000,000 steps.

### Where the search grows

Each extra output position multiplies the number of combinations at that size by nine. With five outputs allowed, the domain grows to 199,290 candidates. The larger run below checks the model only.

These calls assume authorization, a fixed time, and matching inputs and outputs. They omit wallet funding, ledger balancing and other addresses. This experiment checks one batch at a time.

</details>

<details>
<summary>Reproduce the single-asset model and its control</summary>

## Experiment decisions

- **Start with one schedule and one asset.**

  The [model](vesting.qnt) starts with a fully funded lock of seven units. Vesting starts at tick zero and ends at tick four. Seven divided by four gives fractional entitlements and exercises rounding.

- **Allow repeated claims.**

  Each step chooses a nondecreasing claim time and a withdrawal up to the available amount. Allow zero withdrawals and multiple claims at the same tick. This tests whether a second claim can count an earlier entitlement twice.

- **Check the cumulative amount independently.**

  Compute each withdrawal limit with integer division. Check the cumulative amount against elapsed time by cross multiplication. The check avoids repeating the guard’s division and subtraction.

- **Keep the model small.**

  Assume valid authorization, one matching continuation before expiry, and no surplus or deposits. A zero balance represents a fully claimed schedule. After full withdrawal, steps leave the state unchanged. The experiment omits cancellation, batching, ledger encoding and execution costs.

## The model passed the six-step check

On 2026-12-17, Quint 0.35.0 simulated 1,000 six-step traces with the TypeScript backend. Apalache 0.62.4 on Java 21 found no violation through six transitions from the funded lock. The bound counts actions, so several claims can occur at one tick.

Run these commands from this directory with Node 24 and Java 21 on the path. The first verification may download Apalache.

```sh
npx --yes @informalsystems/quint@0.35.0 typecheck vesting.qnt
npx --yes @informalsystems/quint@0.35.0 run vesting.qnt --backend=typescript --seed=178 --max-samples=1000 --max-steps=6 --invariant=preservesRemainder
npx --yes @informalsystems/quint@0.35.0 verify vesting.qnt --backend=apalache --apalache-version=0.62.4 --max-steps=6 --invariant=preservesRemainder
```

Both runs should report `No violation found`. For the example below, rerun the simulation with `--seed=0x154 --max-samples=1`.

| Step | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Tick | 0 | 0 | 3 | 3 | 3 | 4 | 4 |
| Units locked | 7 | 7 | 3 | 2 | 2 | 1 | 0 |

At tick three, five units have vested. After the first withdrawal of four units, the next claim can take only one more.

## The control detects double counting

The `withoutHistory` action lets each claim draw the entire vested amount up to the remaining balance. Run this control to reproduce the invariant violation with seed `0x154`.

```sh
quint run vesting.qnt --step=withoutHistory --backend=typescript --max-steps=6 --max-samples=1 --seed=0x154 --invariant=preservesRemainder
```

The control follows the same first two steps. At step three it takes the remaining three units at tick three, leaving zero when two must stay locked. This counterexample concerns the modified model.

## TLC covers every reachable state of the small schedule

On 2026-12-17, we used the same Quint and Java versions with the TLA+ model checker (TLC). Run the commands below from this directory with Quint 0.35.0 on the path. Quint uses Apalache 0.62.4 to translate the model.

```sh
quint verify vesting.qnt --backend=tlc --invariant=preservesRemainder
quint typecheck batch.qnt
quint verify batch.qnt --backend=tlc --invariant=preservation
```

TLC exhausted the queue after 21 distinct states for the seven-unit schedule. This covers arbitrarily many repeated steps in the finite model. Its state records only time and balance. Different histories that reach the same pair have the same possible next steps.

</details>

<details>
<summary>Compare batch sizes, controls and five fixed validator examples</summary>

## More assets and outputs increase the search cost

The [batch model](batch.qnt) isolates C4 for a single partial claim. It starts after grouping by full address and inline datum. Each candidate has one to three matching inputs and zero to four matching outputs. Each input schedules three units of one asset and one of another. Halfway through vesting, the required remainders are two and one.

Each output can hold zero, one or two units of each asset. Its position distinguishes it from other outputs with equal quantities. The model checks that the count and per-output conditions imply the aggregate lower bound for each asset. It omits address matching, transaction balancing and all other validator rules.

TLC checked every candidate in three finite domains. Each run ended with zero states on the queue and no violation. The times below are single-run checker timings, excluding translation and startup. To reproduce the variants, change only the indicated constant in a copy of `batch.qnt` and repeat the last command.

| Variant | Distinct candidates | Meet both conditions | Checker time |
| --- | ---: | ---: | ---: |
| One asset, `totals = Map(1 -> 3)` | 363 | 9 | 1.18 s |
| Two assets, as committed | 22,143 | 82 | 1.76 s |
| Two assets, `maxOutputs = 5` | 199,290 | 178 | 3.27 s |

We cross-checked the counts by enumeration. With two assets, each output has nine possible balances and two that meet the remainder rule. For each input count `k`, sum `9^n` over all output counts `n` for the first count and `2^n` over `n ≥ k` for the second. The additional output position grew the search space roughly ninefold.

## Three controls show why the rules work together

Run each of these deliberately false properties on the default batch model. Each command should report an invariant violation. The simulator checks the initial candidate before the stuttering step.

```sh
for rule in countAlone fundingAlone aggregateAlone; do
  quint run batch.qnt --backend=typescript --max-steps=1 --max-samples=1000 --seed=178 --invariant="$rule"
done
```

- **Count only.** Four outputs for three inputs retain five units of the first asset when six must remain.
- **Funding only.** One funded output cannot preserve the remainders of two inputs.
- **Aggregate and count only.** The group retains enough in total while individual outputs fall short.

## Five examples agree with the compiled validator

[BatchReplay.lean](BatchReplay.lean) manually translates the three simulator examples and two positive controls into spending contexts. The replay uses the M1.2 builders, two native tokens under one policy, extra ADA and an authorized beneficiary. It evaluates the first input at time 1500 on a 1000–2000 schedule. Each replay runs one script invocation. The extra-output example would need additional funding in a balanced transaction.

| Case | Inputs | Matching output balances | Lean spec and compiled result | CEK steps |
| --- | ---: | --- | --- | ---: |
| Exact funding | 3 | (2,1) × 3 | Accept | 11,659 |
| Extra continuation | 3 | (2,1) × 4 | Accept | 14,769 |
| Count only | 3 | (2,1), (1,1), (2,2), (0,0) | Reject | 8,192 |
| Funding only | 2 | (2,1) | Reject | 2,342 |
| Aggregate and count only | 1 | (1,0), (0,1), (2,0), (0,1) | Reject | 4,518 |

The script hash was `22de5b9b3db7c2e9f7cef943d5c8a6e667193114328c9676276a8bb1`. The loop reports a cutoff separately from a CEK error. A mismatch, unexpected return value or cutoff fails the replay.

The replay imports the [M1.2 modules at 359d2fd](https://github.com/no-witness-labs/contracts-library/tree/359d2fdb664712e92c02320ec7971aff7fcfb6c1/formal). Use a separate checkout at that revision with Lean 4.24.0 and Z3 4.15.2. From its `formal/` directory, set `REPLAY` to the absolute path of this experiment's `BatchReplay.lean` and run the following commands. Our run reused compiled modules with matching sources, dependency pins and fixture bytes.

```sh
python3 scripts/prepare-vesting-snapshot.py
lake build +Formal.LinearVesting.Tests
lake env lean "$REPLAY"
```

</details>

<details>
<summary>Replay seven generated traces against the compiled program</summary>

## Run the trace adapter

[replay.py](replay.py) runs Quint and reads the ITF JSON traces. It validates the numeric fields and map positions, then emits Lean calls using only fixed labels and decoded numbers. In a temporary directory it loads the vesting program from this checkout's blueprint. Lean checks by definitional equality that the replay uses the same program as the M1.2 module.

Use Python 3.10 or newer and Quint 0.35.0. Set `EXPERIMENT` to the absolute path of this directory. In the separate M1.2 checkout, prepare the fixture and build the Tests module as above. Run these commands from that checkout's `formal/` directory.

```sh
python3 -B -m unittest discover -s "$EXPERIMENT" -p test_replay.py
lake env python3 -B "$EXPERIMENT/replay.py"
lake env python3 -B "$EXPERIMENT/check_lean_controls.py"
```

The replay runs the five fixed examples first. After the fixture decoding message, look for 14 generated results. Each line reports the expected outcome, the Lean specification result, the compiled validator result and the CEK step count. Use `python3 "$EXPERIMENT/replay.py" --export-only` to inspect the generated calls.

### The replay matched all 14 generated checks

On 2026-12-17, the following checks passed with the toolchain above.

| Source | Accepted | Rejected | What the replay checks |
| --- | ---: | ---: | --- |
| Five batch observations | 2 | 3 | Three and four funded outputs for three inputs, plus the three controls above |
| Normal claim sequence | 6 | 0 | Each claim spends the previous balance, including repeated times and full vesting |
| Repeated withdrawal control | 2 | 1 | The third claim tries to empty the balance at tick three |

For batches, Quint searches up to 50,000 samples per observation with seed 178. The positive observations require enough funding in every output. The negative observations select counterexamples to the three deliberately false properties. The adapter checks each expectation against the decoded counts and balances. The selected positive balances may differ from the hand-written examples.

For successive claims, seed `0x154` selects the traces above. Tick `t` maps to the inclusive validity lower bound `1000 + 250 × t`. The previous balance becomes the input quantity. A positive next balance produces one matching output. Zero produces no continuation. Repeated states after closure produce no further script calls. The control ends at the first invariant violation.

Thirteen Python tests cover decoding, transitions and both case sets. Two Lean controls deliberately invert an expectation and exhaust a one-step budget. The harness checks for the specific failure in each case.

### What the checks establish

The replay compares individual script invocations. It carries balances between calls and reuses a synthetic input reference. The seven-trace replay checks the first spending purpose in each batch. The full batch run checks every spending purpose. It assumes matching addresses and datums, valid authorization and a fixed schedule. It does not construct a ledger-valid transaction chain or prove agreement for untested contexts.

</details>

## Decision for future experiments

Use Quint to explore sequences, Lean to prove general model properties and Blaster to prove agreement on specific transaction shapes. For small domains, replay every candidate against the compiled validator.
