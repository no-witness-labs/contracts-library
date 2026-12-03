# M1.1 phase 3 starts with transaction-model compatibility

Phase 3 broadens the range of validators and actions that can use the M1.1 transaction models. The starting point is the [Phase 2 merge](https://github.com/no-witness-labs/contracts-library/pull/159) at `5fa4a85`. The [Phase 2 coverage table](../Properties/PHASE2.md) identifies the existing models, test domains and execution bounds.

## Existing admission covered five of the 15 fixture entries

TxM-009, TxM-010 and TxM-011 use the same spending-schema requirements. The [probe](Tests/ProbeCompatibility.lean) passes each logical validator in the selected blueprints through the existing input parser and compatibility checker. The panel counts a validator once per blueprint, including the two vesting entries.

| Blueprint or fixture | Entries | Admitted | First blocker or retained restriction |
| --- | ---: | ---: | --- |
| Preparation fixtures with one constructor | 3 | 3 | Fixed key datum and fieldless redeemer tag 0 |
| Normal and control vault | 2 | 2 | Raw redeemer data admits the model's fixed tag 0 |
| Two-action fixture | 1 | 0 | The checker requires a single alternative |
| Original vesting, in the workflow fixture and on-chain blueprint | 2 | 0 | Datum constructor field count differs |
| Missing-datum control | 1 | 0 | The spending datum schema is absent |
| DAO and Settings entries in the on-chain blueprint | 6 | 0 | The programs have unapplied parameters |

Using Lean 4.24.0 and the pinned packages, the existing [two-action precheck](../Properties/Tests/TwoActions/Prepare.lean) separately selected tags 0 and 1 on the frozen compiled fixture. It built a model-valid context at the computed validator hash for each tag and refused an undeclared action. That result identifies a useful path around the single-alternative restriction. It measures context construction and model validity. Validator acceptance and rejection require separately scoped execution evidence.

## Compare action-specific encoding and composable transaction shapes

1. Specialize the redeemer encoder to one declared constructor at a time. Start with fieldless actions and retain the one-input, one-output ADA transaction. Check both redeemer positions and the spent input's script hash. Use the single-action fixtures and both tags of the two-action fixture as controls. Include an undeclared tag and a missing datum as admission controls.
2. Compare that schema-driven approach with transaction profiles assembled from the existing builders. Use a continuation with an inline datum and a separate payout as the first structural extension. Hold the action encoding fixed. The blueprint describes data encodings, and the profile supplies transaction shape. Add fields, assets and parameter application one at a time to measure their effect on coverage.
3. For each validator and action, record the first failed premise or a concrete witness for the proposed family. Count schema admission, existence of a model-valid context and validator outcomes separately. Compare both approaches on the same fixture panel before proposing a new model ID or applying a property to it.

A compatibility claim should name the validator artifact, action encoding and transaction family. The original vesting snapshot remains a regression reference. An admitted raw redeemer schema still needs an explicit choice of which values the family represents.

## Reproduce the preparation checks

From `formal/`, build the probe's imports and the existing action precheck:

```sh
lake build +Formal.Universal.TxModels.Definitions.TxM009 +Formal.Universal.Workflow.Input \
  +Formal.Universal.Workflow.Preparation.Compatibility +Formal.Universal.Properties.Tests.TwoActions.Prepare
```

Run the admission probe. It prints one result per logical validator discovered in each file.

```sh
lake env lean --run Formal/Universal/TxModels/Tests/ProbeCompatibility.lean \
  Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json \
  Formal/Universal/Workflow/Tests/UP001/Inputs/plutus.json \
  Formal/Universal/Properties/Tests/TwoActions/blueprint.json \
  Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json \
  Formal/Universal/Workflow/Tests/UP012/Inputs/unsupported.json ../onchain/plutus.json
```

Run the precheck. It prints `Allow=0, Deny=1` and retains the generated action contexts in the temporary directory.

```sh
phase3_action_dir=$(mktemp -d)
lake env lean --run Formal/Universal/Properties/Tests/TwoActions/Prepare.lean \
  Formal/Universal/Properties/Tests/TwoActions/blueprint.json "$phase3_action_dir"
```
