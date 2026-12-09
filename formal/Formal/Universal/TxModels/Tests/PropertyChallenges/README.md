# Two spending validators exercise output reversal and signer removal

These synthetic V3 validators use two transaction families outside the original
one-key datum model. Each test begins with an accepted action, applies the
property's mutation and executes the same compiled validator again. A separate
set of controls checks the payout and membership rules.

## The distribution receipt fixes who gets paid

The datum names two distinct payment keys. The action requires exactly two
outputs, with 3 ADA for the primary recipient and 2 ADA for the secondary.
Both action samples start with the primary output first.

| Action | Result after reversing the outputs |
| --- | --- |
| Indexed | Explicit error. The primary recipient must occupy the first position. |
| Unordered | Unit. Each recipient still receives the specified amount. |

On both actions, swapping the amounts or paying the secondary amount to an
unrelated key produced an explicit error. All four controls kept the total at
5 ADA. The Indexed pair supplies a concrete counterexample to UP-015 reversal
preservation in a family containing that spend. Both actions check recipients
and amounts even though they disagree on ordering. [Validator source](../../../Workflow/Tests/Projects/property-compatibility/validators/distribution_receipt.ak)

## The quorum certificate counts distinct committee members

The datum identifies three distinct members, A, B and C. Update requires any
two members. Ratify requires all three. Each row starts from a model-valid,
accepted spend and removes the first signer (position zero in UP-012).

| Action | Original signer list | Result after removal |
| --- | --- | --- |
| Update | AB, AC or BC | Explicit error for each pair |
| Update | ABC | Unit with BC |
| Update | Outsider, A, B | Unit with AB |
| Ratify | ABC | Explicit error with BC |
| Ratify | Outsider, A, B, C | Unit with ABC |

As negative controls, Update rejected an outsider plus A, and Ratify rejected
an outsider plus AB. Holding the membership rule fixed distinguishes a necessary
signature from a surplus one. The three accepted mutations are concrete
counterexamples to required rejection after every first-signer removal in
families containing those spends. [Validator source](../../../Workflow/Tests/Projects/property-compatibility/validators/quorum_certificate.ak)

## Reproduce the concrete executions

From `formal/`, build the experiment imports and run the checks.

```sh
lake build +Formal.Universal.Properties.UP012.SignerPosition +Formal.Universal.Properties.UP015.Definition \
  +Formal.Universal.TxModels.Tests.FieldlessActions.Select +Formal.Universal.TxModels.Tests.CompiledFixture
lake env lean Formal/Universal/TxModels/Tests/PropertyChallenges/Check.lean
```

The [harness](Check.lean) verifies each fixture hash, selected action tag, own
input, inline datum, both redeemer positions and model validity. Each execution
uses a 1,000,000-step CEK ceiling. The nine mutation pairs and six additional
controls produced 13 unit halts and 11 explicit errors. An unexpected result or
fuel exhaustion fails the check. These outcomes apply to the concrete samples.

From `formal/`, rebuild the [Aiken project](../../../Workflow/Tests/Projects/property-compatibility)
with Aiken v1.1.21+42babe5 and the locked stdlib v3.0.0. The comparison exits
successfully when the compiled bytes match the [frozen blueprint](../../../Workflow/Tests/Projects/property-compatibility/blueprint.json).

```sh
aiken build -D Formal/Universal/Workflow/Tests/Projects/property-compatibility
cmp Formal/Universal/Workflow/Tests/Projects/property-compatibility/plutus.json Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json
```
