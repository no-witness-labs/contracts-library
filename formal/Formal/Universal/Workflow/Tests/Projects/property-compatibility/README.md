# Distribution receipt and quorum certificate

This Aiken project contains two Plutus V3 spending validators.

- `distribution_receipt` requires exactly two outputs. The primary payment key
  receives 3 ADA and the secondary payment key receives 2 ADA. The keys must
  differ. `Indexed` requires the primary payment first. `Unordered` accepts
  either order. [Source](validators/distribution_receipt.ak)
- `quorum_certificate` reads a committee of three distinct keys from the datum.
  `Update` requires signatures from at least two current members. `Ratify`
  requires all three. To replace a member, `Rotate` requires signatures from all
  three current members and the incoming key, which must be outside the
  committee. Exactly one output must use the
  spent input's full address. Its inline datum must put the incoming key in the
  outgoing member's slot and preserve the other two slots.
  [Source](validators/quorum_certificate.ak)

## Test and build the validators

Run the following commands from this directory with Aiken v1.1.21 and the
locked stdlib v3.0.0. The build writes `plutus.json` here.

```sh
aiken fmt --check
aiken check -D
aiken build -D
```

## Check receipt output reversal

With Plutus UPV installed from a checkout that includes the receipt models, run
the workflow from this project directory.

```sh
aiken build -D
plutus-upv run
```

Under `distribution_receipt`, UP-015 v2 reports three components at 1,000,000 CEK steps.

| Receipt action | Baseline | Permitted reversal | Forbidden reversal |
| --- | --- | --- | --- |
| Indexed (TxM-012) | PASS | NOT APPLICABLE | PASS |
| Unordered (TxM-013) | PASS | PASS | NOT APPLICABLE |

Indexed explicitly rejects a forbidden reversal that moves the primary payment
out of the first slot. Unordered accepts a permitted reversal. Each applicable
reorder has a witness whose two valid transactions differ in output order.
[UP-015 v2](../../../../Properties/UP015/README.md)
