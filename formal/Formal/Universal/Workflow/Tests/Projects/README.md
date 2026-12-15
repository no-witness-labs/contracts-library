# Runnable validator examples

Each directory contains one Aiken spending validator and its compiled Plutus V3
blueprint. With Plutus UPV installed, enter an example and run `plutus-upv run`.

| Example | What it checks |
| --- | --- |
| [vault](vault/README.md) | The datum's owner must sign the spend. |
| [linear-vesting](linear-vesting/README.md) | Claim and Cancel apply the vesting schedule and authorization rules. |
| [distribution-receipt](distribution-receipt/README.md) | Indexed and Unordered distribute two payments under different ordering rules. |
| [quorum-certificate](quorum-certificate/README.md) | Update, Ratify and Rotate require different committee approvals. |

For example, from this directory:

```sh
cd quorum-certificate
plutus-upv run
```

The vault's [buggy variant](vault/controls/vault_buggy.ak) and the
[preparation fixtures](../UP012/preparation-demo/README.md) provide separate controls.
