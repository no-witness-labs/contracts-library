# Quorum certificate

From this directory, run Plutus UPV on the included `plutus.json`.

```sh
plutus-upv run
```

The spending validator reads three distinct committee keys from the datum.
`Update` requires two or more members to sign. `Ratify` requires all three.
`Rotate` requires all three members and the incoming key to sign. The incoming
key must be outside the committee. On `Rotate`, exactly one output must have the spent
input's full address. Its inline datum must replace the outgoing member in the
same slot and preserve the other two slots. [Validator source](validators/quorum_certificate.ak)

### Expected UP-015 v2 results

| TxM-019 action | Baseline | Permitted reversal | Forbidden reversal |
| --- | --- | --- | --- |
| Update | PASS | PASS | NOT APPLICABLE |
| Ratify | PASS | PASS | NOT APPLICABLE |
| Rotate | PASS | PASS | NOT APPLICABLE |

Update and Ratify vary all outputs with their approvals fixed. For Rotate,
TxM-019 fixes the committee, rotation and four signers. It varies the
proposed successor members, payout key, ADA split and output order. A
valid successor can appear before or after the key payout because the validator
finds it by address. The check uses a bound of 1,000,000 CEK steps.
[UP-015 v2](../../../../Properties/UP015/README.md)

To run the rotation tests and rebuild the blueprint, use Aiken v1.1.21 and
the locked stdlib v3.0.0.

```sh
aiken check -D
aiken build -D
```
