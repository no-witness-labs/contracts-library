# M1.1 documentation map

M1.1 owns the universal-property verifier, reusable banks, and standalone
checkpoints. Start with the guide for the component you are working on:

| Area | Guide |
| --- | --- |
| Run Plutus UPV | [User guide](../Workflow/Docs/USER-GUIDE.md) |
| Maintain properties and models | [Developer guide](../Workflow/Docs/DEVELOPER-GUIDE.md), [property bank](../Properties/README.md), [model bank](../TxModels/README.md) |
| Workflow implementation and tests | [Workflow](../Workflow/README.md), [workflow tests](../Workflow/Tests/README.md) |
| Evaluator and ledger model theorems | [Theory](../Theory/README.md) |
| M1.1 execution/context helpers | [Support](../Support/README.md), [utility tests](../tests/README.md) |
| Linear-vesting specification proofs | [Validator guide](../../LinearVesting/README.md), [M1.2 suite](../../LinearVesting/Tests/README.md) |
| Retained blueprint translator | [Blueprint foundation](BLUEPRINT.md) |

The [UP-007 stake check](../Properties/UP007/README.md),
[UP-008 asset check](../Properties/UP008/README.md),
[UP-011 payment check](../Properties/UP011/README.md) and
[UP-014 datum check](../Properties/UP014/README.md) use TxM-022.
They keep the pinned action profiles and check other unparameterized
V3 spending programs through the shared profile. Each eligible profile
has its own applicability check. The standalone
[UP-002](UP002.md), [UP-007](UP007.md) and [UP-008](UP008.md) guides
retain the original statements, compiled programs, controls and results.

The linear-vesting specification proofs belong to M1.2. Vesting artifacts used
by M1.1 properties and workflow tests remain M1.1 fixtures.

Documentation remains near its owner where practical. `VALIDATION.md` records
the source/dependency revision and checks run; an older successful
result is not fresh validation of a later refactor or dependency change.
