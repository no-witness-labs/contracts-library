# Vault

The spending validator requires the owner named in the datum to sign the
transaction. With Plutus UPV installed, run it from this directory against
the included [blueprint](plutus.json).

```sh
plutus-upv run
```

UP-001 reports one TxM-017 result for the five undeclared purposes. Spending is
listed as skipped because the validator declares its spending handler.
UP-004 checks for an explicitly rejected, model-valid spend using TxM-016. UP-015 checks whether reversing the outputs preserves
acceptance for a fixed owner-signed spend. The terminal's `Review` path
links to the results, generated Lean and solver logs for each model.
[Property bank](../../../../Properties/README.md)

The [buggy variant](controls/vault_buggy.ak) sits outside `validators/` so the
example builds only `vault.vault`. Both sources come from the Apache-2.0
[UP-001 fixture](../../UP001/Inputs), originally from
[PR #47](https://github.com/no-witness-labs/contracts-library/tree/0dde8ae76e3f8a239bf06685f72327aed4a7c3ef/formal/Universal/Demo/aiken).
To see the five purpose failures in one UP-001 model result, select the buggy validator in the
fixture's blueprint from this directory.

```sh
plutus-upv run ../../UP001/Inputs/plutus.json --validator vault_buggy.vault_buggy --check UP-001
```

To rebuild the included blueprint, run `aiken build` here with Aiken
`v1.1.21+42babe5` and the locked stdlib `v3.0.0`.
