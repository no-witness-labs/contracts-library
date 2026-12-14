# Linear vesting

Claim releases vested assets with beneficiary authorization. Cancel allows
the locker to recover the remainder after the recovery deadline. With Plutus
UPV installed, run it from this directory against the included
[blueprint](plutus.json).

```sh
plutus-upv run
```

UP-012 removes the sole signer on Claim and Cancel and checks the same rule
with a variable signer list on the shared profile of TxM-020. UP-015 checks Claim with the continuation and payout reversed, and
Cancel with an arbitrary output list and fixed recovery inputs. Inspect the terminal's `Review` path for the
model bounds, applicability and individual results.
[UP-012](../../../../Properties/UP012/README.md) · [UP-015](../../../../Properties/UP015/README.md)

To rebuild the blueprint, run `aiken build` here with Aiken `v1.1.21+42babe5`
and the locked stdlib `v3.0.0`. The validator and its three library modules
come from the [on-chain source at `f5cbda7`](https://github.com/no-witness-labs/contracts-library/tree/f5cbda7df624f2496dd2e6fe354a0cd15365b923/onchain).
Only `lib/vesting/linear.ak` differs in formatting from that revision.
The compiled program matches the [independent Aiken 1.1.21 fixture](../../Profiles/Inputs/linear-vesting-aiken-1.1.21.json).
