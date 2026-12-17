# Checking successive vesting claims

[Issue #178](https://github.com/no-witness-labs/contracts-library/issues/178) explores whether Quint helps us reason about a sequence of transactions. We use the [linear vesting specification](../../../docs/vesting/spec.md) at `9728463`, especially §§3.3 and 5.2, invariant I2 and rule C4.

## Experiment decisions


- **Start with one schedule and one asset.**

  The initial state represents a fully funded lock of seven units. Vesting starts at tick zero and ends at tick four. Seven divided by four gives fractional entitlements and exercises rounding.

- **Allow repeated claims.**

  Each step chooses a nondecreasing claim time and a withdrawal up to the available amount. Allow zero withdrawals and multiple claims at the same tick. This tests whether a second claim can count an earlier entitlement twice.

- **Check the cumulative amount independently.**

  Compute each withdrawal limit with integer division. Check the cumulative amount against elapsed time by cross multiplication. This gives the invariant a different expression from the transition guard.

- **Keep the model small.**

  Assume valid authorization, one matching continuation before expiry, and no surplus or deposits. A zero balance represents a fully claimed schedule. The experiment omits cancellation, batching, ledger encoding and execution costs.
