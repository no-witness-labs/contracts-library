# Aiken test projects

Runnable Aiken projects for manual workflow and generated-output inspection.
These two projects contain four spending validators. The property-compatibility
harness reads its frozen `blueprint.json`. Rebuilding either project produces a
local `plutus.json`.

| Aiken project | What it tests |
| --- | --- |
| [vault-demo](vault-demo/README.md) | Owner-signed vault and linear vesting for UP-001, UP-012 and UP-015. |
| [property-compatibility](property-compatibility) | `distribution_receipt` and `quorum_certificate` exercise output reversal, signer thresholds and committee rotation. [Experiment](property-compatibility/README.md) |

Build a project's blueprint before invoking `plutus-upv run`. Generated
blueprints/build caches are local; workflow run files stay under `formal/output/`.
The app and aggregate tests do not build these Aiken sources automatically.
The vesting adapter accepts two exact test artifacts and rejects unknown compiled
code. This manual source project does not establish general property/model readiness.

The [UP-012 preparation fixtures](../UP012/preparation-demo/README.md) and the
[UP-001 vault control](../UP001/README.md) retain their own regression inputs.

For the 17-entry admission panel, append
`Formal/Universal/Workflow/Tests/Projects/property-compatibility/blueprint.json`
to the [probe command](../README.md#transaction-model-admission-probe).
