# Distribution receipts and committee certificates

These two synthetic spending validators extend the vault and linear-vesting test
projects. Each experiment starts with an accepted spend, changes one relevant
part of the transaction and evaluates the compiled program again.

## A distribution receipt binds two payments to their recipients

The datum names two distinct payment keys. The validator requires exactly two
outputs, paying 3 ADA to the primary recipient and 2 ADA to the secondary.
Both actions accept the baseline with the primary output first. UP-015 reverses
the same two outputs:

| Action | Reversed outputs | Reason |
| --- | --- | --- |
| Indexed | Error | The primary payment must occupy the first position. |
| Unordered | Unit | Both recipients still receive the specified amounts. |

Both actions reject a wrong amount or recipient even when the total stays at
5 ADA. The Indexed sample is a counterexample to output-reversal preservation
for a family containing this spend. [Validator source](validators/distribution_receipt.ak)

## A quorum certificate authorizes a committee change

The inline datum names three distinct members, A, B and C. Update requires any
two current members to sign. Ratify requires all three. Applying UP-012's
first-signer removal to accepted baselines gives different outcomes:

| Action and original signers | Changed execution |
| --- | --- |
| Update with AB, AC or BC | Error after removing a necessary member |
| Update with ABC | Unit with BC |
| Update with an outsider followed by AB | Unit with AB |
| Ratify with ABC | Error with BC |
| Ratify with an outsider followed by ABC | Unit with ABC |

Rotate adds two key hashes to its redeemer: the outgoing member and the incoming
key. It requires unanimous approval from the current committee, a current outgoing
member, and a fresh incoming key. The validator resolves its own input and requires
exactly one output at that full address. The output's inline datum must replace
the outgoing member in the same slot and preserve the other two slots.

For `Rotate(B, D)` on `[A, B, C]`, the authorized successor is `[A, D, C]`.
The signer-removal experiment checks the approval of the old committee. The
datum-replacement experiment keeps the action and signatures fixed and tests
a different, well-typed successor. Rotations in all three slots returned unit.
A successor committee signing in place of the old one, a change in a second
slot and a missing or duplicate continuation each produced an explicit error. [Validator source](validators/quorum_certificate.ak)

## Reproduce the checks

From `formal/`, build the imports and run the [Lean harness](../../TxModels/PropertyChallenges/Check.lean):

```sh
lake build +Formal.Universal.Properties.UP012.SignerPosition +Formal.Universal.Properties.UP014.Definition \
  +Formal.Universal.Properties.UP015.Definition +Formal.Universal.Workflow.Tests.TxModels.ActionSelection \
  +Formal.Universal.Workflow.Tests.TxModels.CompiledFixture
lake env lean Formal/Universal/Workflow/Tests/TxModels/PropertyChallenges/Check.lean
```

Each observed context must pass the ledger model's validity predicate with the
expected compiled script hash, own input, inline datum and redeemer in both
positions. The harness checks unit halt or explicit error within 1,000,000
CEK steps. Across the two validators, 16 samples returned unit and 21 reached
an explicit error. Fuel exhaustion fails the check. These are concrete executions.

Rebuild with Aiken v1.1.21+42babe5 and the locked stdlib v3.0.0. Both commands
below run from `formal/`. The comparison checks the complete frozen blueprint.

```sh
aiken build -D Formal/Universal/Workflow/Tests/Projects/property-compatibility
cmp Formal/Universal/Workflow/Tests/Projects/property-compatibility/plutus.json Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json
```
