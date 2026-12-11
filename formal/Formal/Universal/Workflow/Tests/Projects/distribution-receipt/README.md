# Distribution receipt

From this directory, run Plutus UPV on the included `plutus.json`.

```sh
plutus-upv run
```

The spending validator requires two distinct payment keys in the datum and
exactly two outputs. One must pay 3 ADA to the primary key and the other must
pay 2 ADA to the secondary key. `Indexed` requires the primary payment first.
`Unordered` accepts either order. [Validator source](validators/distribution_receipt.ak)

### Expected UP-015 v2 results

| Action and model | Baseline | Permitted reversal | Forbidden reversal |
| --- | --- | --- | --- |
| Indexed (TxM-012) | PASS | NOT APPLICABLE | PASS |
| Unordered (TxM-013) | PASS | PASS | NOT APPLICABLE |

Reversing the two payments moves the primary payment out of the first slot.
The models check both actions on a single spending input at a bound of
1,000,000 CEK steps. [UP-015 v2](../../../../Properties/UP015/README.md)

To rebuild the blueprint, use Aiken v1.1.21 and the locked stdlib v3.0.0.

```sh
aiken build -D
```
