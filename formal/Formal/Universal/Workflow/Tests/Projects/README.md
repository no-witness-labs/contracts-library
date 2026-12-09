# Aiken test projects

These two Aiken projects contain four primary spending validators.

| Project | Primary validators |
| --- | --- |
| [vault-demo](vault-demo/README.md) | `vault` and `linear_vesting` |
| [property-compatibility](property-compatibility/README.md) | `distribution_receipt` and `quorum_certificate` |

Run `aiken build` in either project directory to generate its local `plutus.json`.

The vault demo also includes [`vault_buggy`](vault-demo/validators/vault_buggy.ak),
a deliberately permissive variant of `vault` used as a negative control.
[UP-001](../UP001/README.md) keeps a pinned copy. The
[UP-012 preparation fixtures](../UP012/preparation-demo/README.md) live with their regression tests.
