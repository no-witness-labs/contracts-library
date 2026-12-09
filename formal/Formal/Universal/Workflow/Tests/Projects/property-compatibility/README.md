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
