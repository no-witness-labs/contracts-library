# M1.1 phase 3 starts with transaction-model compatibility

Phase 3 broadens the range of validators and actions that can use the M1.1 transaction models. The starting point is the [Phase 2 merge](https://github.com/no-witness-labs/contracts-library/pull/159) at `5fa4a85`. The [Phase 2 coverage table](../Properties/PHASE2.md) identifies the existing models, test domains and execution bounds.

## Production admission covers five of the 19 fixture entries

TxM-009, TxM-010 and TxM-011 use the same spending-schema requirements. The [probe](Tests/ProbeCompatibility.lean) passes each logical validator in the selected blueprints through the existing input parser and compatibility checker. The panel counts a validator once per blueprint, including the two vesting entries.

| Blueprint or fixture | Entries | Admitted | First blocker or retained restriction |
| --- | ---: | ---: | --- |
| Preparation fixtures with one constructor | 3 | 3 | Fixed key datum and fieldless redeemer tag 0 |
| Normal and control vault | 2 | 2 | Raw redeemer data admits the model's fixed tag 0 |
| Two-action fixture | 1 | 0 | The checker requires a single alternative |
| Original vesting, in the workflow fixture and on-chain blueprint | 2 | 0 | Datum constructor field count differs |
| Missing-datum control | 1 | 0 | The spending datum schema is absent |
| DAO and Settings entries in the on-chain blueprint | 6 | 0 | The programs have unapplied parameters |
| Output-count and fee-limit controls | 2 | 0 | Multi-branch redeemers |
| Distribution receipt and quorum certificate | 2 | 0 | Datums contain two or three keys |

Using Lean 4.24.0 and the pinned packages, the existing [two-action precheck](../Properties/Tests/TwoActions/Prepare.lean) separately selected tags 0 and 1 on the frozen compiled fixture. It built a model-valid context at the computed validator hash for each tag and refused an undeclared action. That result identifies a useful path around the single-alternative restriction. It measures context construction and model validity. Validator acceptance and rejection require separately scoped execution evidence.

## Fieldless action selection admitted three of four new actions

Two additional test validators share the one-key datum and the original TxM-010
one-input, one-key-output ADA shape. The production admission check refused both
multi-branch schemas. Across the expanded baseline it still admitted five of 17
fixture entries. The [experimental selector](Tests/FieldlessActions/Select.lean)
resolves local references, requires unique constructor names and tags, then
checks the selected fieldless branch and the original datum against the model.
Field-bearing actions have a distinct unsupported result.

| Fixture and action | Declared tag | One concrete sample |
| --- | ---: | --- |
| [output_count](../Workflow/Tests/Projects/action-compatibility/validators/output_count.ak), Single | 0 | Returned unit with one output |
| output_count, Split | 1 | Reached an explicit CEK error with one output |
| [fee_limit](../Workflow/Tests/Projects/action-compatibility/validators/fee_limit.ak), AtMost(Int) | 0 | Skipped because the encoder supplies no integer argument |
| fee_limit, Pay | 1 | Returned unit with a positive fee |

The [fixture check](Tests/FieldlessActions/Check.lean) uses 3,000,000 lovelace
in, a 200,000-lovelace fee and a single 2,800,000-lovelace output. It verifies
the computed script hash against each pinned fixture, model validity, the own
input's payment credential and both redeemer positions. Pay retains tag 1 even
though its preceding action requires a field. The same selector also exercised
Withdraw on the original controller and Allow/Deny on the original action gate.
The six executed samples yielded four unit halts and two explicit errors within
1,000,000 CEK steps. Fuel exhaustion fails the experiment. These observations
apply to the six concrete contexts. Wider transaction families and actions with
payloads remain open.

From `formal/`, reproduce the experiment with the pinned Lean toolchain:

```sh
lake build +Formal.Universal.TxModels.Tests.FieldlessActions.Select +Formal.Universal.Properties.Tests.TwoActions.Prepare \
  +Formal.Universal.TxModels.Tests.CompiledFixture
lake env lean Formal/Universal/TxModels/Tests/FieldlessActions/Check.lean
```

A successful run prints the six outcomes, the field-bearing skip and
`Fieldless-action controls passed.` The controls cover missing actions and
datums, unapplied parameters, duplicate constructor tags and unsupported
schema constraints.

The [Aiken project](../Workflow/Tests/Projects/action-compatibility/aiken.toml) pins compiler
v1.1.21 and stdlib v3.0.0. From `formal/`, rebuild and compare the frozen input:

```sh
aiken build -D Formal/Universal/Workflow/Tests/Projects/action-compatibility
cmp Formal/Universal/Workflow/Tests/Projects/action-compatibility/plutus.json Formal/Universal/Workflow/Tests/Projects/action-compatibility/blueprint.json
```

## Two validators exercise the property mutations

The [distribution receipt and quorum certificate experiment](Tests/PropertyChallenges/README.md)
tests UP-015 output reversal and UP-012 signer removal on four actions. The receipt
has two distinct recipients. The certificate has three distinct committee keys.
The original one-key datum requirement refuses both validators. The experimental
selector admits their fieldless actions with a two-key or three-key datum requirement.
The tests require two distinct payout outputs or multiple distinct committee signers.

## Compare action-specific encoding and composable transaction shapes

1. Extend the fieldless encoder to one declared integer field. Use the currently skipped AtMost(Int) action with the existing one-input, one-output transaction, and retain Pay as a fieldless control.
2. Hold the action encoding fixed and vary the transaction structure. Try a continuation with an inline datum and a separate payout. Record the required inputs, assets and output relationships.
3. Compare the approaches on the same panel using schema admission, model-valid witnesses and concrete execution outcomes. Record the failed premise for each unsupported pairing before proposing a new model ID.

A compatibility claim should name the validator artifact, action encoding and transaction family. The original vesting snapshot remains a regression reference. An admitted raw redeemer schema still needs an explicit choice of which values the family represents.

## Reproduce the preparation checks

From `formal/`, build the probe's imports and the existing action precheck:

```sh
lake build +Formal.Universal.TxModels.Definitions.TxM009 +Formal.Universal.Workflow.Input \
  +Formal.Universal.Workflow.Preparation.Compatibility +Formal.Universal.Properties.Tests.TwoActions.Prepare
```

Run the admission probe on the full 19-entry panel. It prints one result per logical validator in each file. The first six paths reproduce the 15-entry baseline.

```sh
lake env lean --run Formal/Universal/TxModels/Tests/ProbeCompatibility.lean \
  Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json \
  Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json \
  Formal/Universal/Properties/Tests/TwoActions/blueprint.json \
  Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json \
  Formal/Universal/Workflow/Tests/UP012/Inputs/unsupported.json ../onchain/plutus.json \
  Formal/Universal/Workflow/Tests/Projects/action-compatibility/blueprint.json \
  Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json
```

Run the precheck. It prints `Allow=0, Deny=1` and retains the generated action contexts in the temporary directory.

```sh
phase3_action_dir=$(mktemp -d)
lake env lean --run Formal/Universal/Properties/Tests/TwoActions/Prepare.lean \
  Formal/Universal/Properties/Tests/TwoActions/blueprint.json "$phase3_action_dir"
```
