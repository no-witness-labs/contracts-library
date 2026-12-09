# Aiken test projects

Runnable Aiken projects for manual workflow and generated-output inspection.
These projects can support several property scenarios. The two compatibility projects
keep a frozen `blueprint.json` alongside their Aiken sources for the Lean harnesses
to read. Rebuilding a project produces a local `plutus.json`.

| Aiken project | What it tests |
| --- | --- |
| [vault-demo](vault-demo/README.md) | Normal and deliberately faulty vaults and linear vesting for UP-001, UP-012 and UP-015. |
| [preparation-demo](preparation-demo/README.md) | Three validators with a shared input schema and different authorization rules for TxM-009. |
| [action-compatibility](action-compatibility) | `output_count` and `fee_limit` exercise fieldless action selection and payload refusal. [Experiment](../../../TxModels/PHASE3.md) |
| [property-compatibility](property-compatibility) | `distribution_receipt` and `quorum_certificate` exercise output reversal and signer removal. [Experiment](../../../TxModels/Tests/PropertyChallenges/README.md) |

Build a project's blueprint before invoking `plutus-upv run`. Generated
blueprints/build caches are local; workflow run files stay under `formal/output/`.
The app and aggregate tests do not build these Aiken sources automatically.
The vesting adapter accepts two exact test artifacts and rejects unknown compiled
code. This manual source project does not establish general property/model readiness.
