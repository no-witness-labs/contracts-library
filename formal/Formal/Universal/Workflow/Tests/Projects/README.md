# Aiken test projects

Runnable Aiken projects for manual workflow and generated-output inspection.
These projects can support several property scenarios. The two compatibility projects
keep a frozen `blueprint.json` alongside their Aiken sources for the Lean harnesses
to read. Rebuilding a project produces a local `plutus.json`.

| Aiken project | What it tests |
| --- | --- |
| [vault-demo](vault-demo/README.md) | Normal and deliberately faulty vaults and linear vesting for UP-001, UP-012 and UP-015. |
| [preparation-demo](preparation-demo/README.md) | Three validators with a shared input schema and different authorization rules for TxM-009. |
| [action-compatibility](action-compatibility) | `output_count` and `fee_limit` exercise fieldless action selection and payload refusal. [Fieldless checks](#compatibility-checks) |
| [property-compatibility](property-compatibility) | `distribution_receipt` and `quorum_certificate` exercise output reversal and signer removal. [Experiment](property-compatibility/README.md) |

Build a project's blueprint before invoking `plutus-upv run`. Generated
blueprints/build caches are local; workflow run files stay under `formal/output/`.
The app and aggregate tests do not build these Aiken sources automatically.
The vesting adapter accepts two exact test artifacts and rejects unknown compiled
code. This manual source project does not establish general property/model readiness.

## Compatibility checks

From `formal/`, build and run the fieldless-action harness:

```sh
lake build +Formal.Universal.Workflow.Tests.TxModels.FieldlessActions.Select \
  +Formal.Universal.Properties.Tests.TwoActions.Prepare +Formal.Universal.Workflow.Tests.TxModels.CompiledFixture
lake env lean Formal/Universal/Workflow/Tests/TxModels/FieldlessActions/Check.lean
```

The harness checks six concrete executions and reports the skipped integer-payload action.
For the full admission panel, append both paths below to the
[probe command](../README.md#transaction-model-admission-probe). Five of 19 entries pass.

```text
Formal/Universal/Workflow/Tests/Projects/action-compatibility/blueprint.json
Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json
```

To reproduce the action fixture, run `aiken build -D` in `action-compatibility/`
with the pinned Aiken compiler and compare `plutus.json` against `blueprint.json`
in that directory. The [property-compatibility guide](property-compatibility/README.md)
covers the separate signer-removal and output-reversal checks.
