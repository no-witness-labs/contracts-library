# How much can a batch release?

For each scheduled asset, the net amount released after any finite sequence of whole-group claims satisfies

```text
0 ≤ released ≤ initial locks × floor(units per lock × elapsed / duration)
```

Two locks of three units each can release **two units** halfway through. Each lock rounds down separately. Rounding after combining the locks would allow three.

## Why the bound survives another claim

1. Initially, every lock holds its full scheduled amount.
2. Before expiry, a claim must produce at least as many matching outputs as it spends. Each must hold its own unvested remainder.
3. The group therefore retains at least the original lock count times that remainder, even after a split. At expiry, the required remainder reaches zero.

The [Quint model](induction.qnt) tracks one asset’s aggregate balance and the number of live outputs. Apalache checked initialization, preservation by one arbitrary step and implication of the release bound. The model uses symbolic natural numbers for the amount, duration and batch size.

The [Lean theorem](Induction.lean) derives the aggregate bound directly from the M1.2 spec’s count and per-output rules. It applies to any listed asset with a nonnegative total, with no fixed limit on quantities, duration, batch size or number of claims.

## Assumptions and limits

All locks share one schedule. Each subsequent claim consumes exactly the previous matching outputs, in any order and counting equal-valued copies. The schedule has positive duration, claim times never decrease, and the group receives no additional scheduled assets. At the end time, the model closes the group.

The theorem concerns spec acceptance. The [compiled-validator replay](history.md) covers concrete contexts in the finite experiment. The proof does not establish general agreement with the compiled script or validate ledger provenance.

<details>
<summary>Reproduce the induction and controls</summary>

Run from this directory with Quint 0.35.0, Apalache 0.62.4 and Java 21.

```sh
quint typecheck induction.qnt
quint verify induction.qnt --backend=apalache --inductive-invariant=inductive --invariant=cumulativeI2
quint verify induction.qnt --backend=apalache --step=allowMerge --max-steps=1 --invariant=cumulativeI2
```

The first verification passed all three phases. The last command should fail. Allowing two one-unit locks to collapse into one at tick zero released a unit immediately. This control changes the model’s count rule.

Set `EXPERIMENT` to the absolute path of this directory. From the [M1.2 checkout](https://github.com/no-witness-labs/contracts-library/tree/359d2fdb664712e92c02320ec7971aff7fcfb6c1/formal) in `formal/`, use Lean 4.24.0 and Z3 4.15.2.

```sh
python3 scripts/prepare-vesting-snapshot.py
lake build +Formal.LinearVesting.Robustness +Formal.LinearVesting.Tests
lake env lean "$EXPERIMENT/Induction.lean"
```

The theorem’s axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. Six executable checks cover funding, a split, a later claim, closure, a merge attempt and early withdrawal.

</details>
