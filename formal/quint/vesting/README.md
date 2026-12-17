# Checking successive vesting claims

[Issue #178](https://github.com/no-witness-labs/contracts-library/issues/178) explores whether Quint helps us reason about a sequence of transactions. We use the [linear vesting specification](../../../docs/vesting/spec.md) at `9728463`, especially §§3.3 and 5.2, invariant I2 and rule C4.

## Experiment decisions

- **Start with one schedule and one asset.**

  The initial state represents a fully funded lock of seven units. Vesting starts at tick zero and ends at tick four. Seven divided by four gives fractional entitlements and exercises rounding.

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

In a temporary copy, replace `vested(t) - (total - locked)` with `if (vested(t) < locked) vested(t) else locked`. The modified guard lets each claim draw the entire vested amount up to the remaining balance. Repeat the simulation with seed 178. Quint reports a violation on the trace with seed `0x154`.

The control follows the same first two steps. At step three it takes the remaining three units at tick three, leaving zero when two must stay locked. This counterexample concerns the modified model.

## A second trial should test batching

Quint gave us a short, reproducible sequence that explains why earlier withdrawals matter. The [Lean chain theorem](https://github.com/no-witness-labs/contracts-library/blob/68a8d15c938d044c2777552ea75c5ae3cf160636/formal/Formal/LinearVesting/MultiTx.lean#L176-L201) already covers arbitrary lengths of linked claims accepted by its model. The [compiled validator proofs](https://github.com/no-witness-labs/contracts-library/blob/68a8d15c938d044c2777552ea75c5ae3cf160636/formal/Formal/LinearVesting/README.md#transaction-shapes) have explicit transaction bounds.

A small follow-up is worthwhile. Model two instances sharing a datum and check both the continuation count and the remainder in each output under C4. Replay representative traces against Aiken to check the correspondence. This trial checks only the Quint balance model and establishes no new guarantee about compiled validator behavior.
