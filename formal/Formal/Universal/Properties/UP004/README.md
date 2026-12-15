# UP-004 bounded explicit rejection existence

UP-004 asks whether the compiled program explicitly rejects at least one
model-valid spend in TxM-016 within 1,000,000 CEK steps. An evaluator error or
a non-unit halt qualifies. Running out of CEK steps leaves the witness unproved.
[Property](Definition.lean) · [Evaluation](../../Support/Execution.lean) ·
[Registration](Run.lean)

From a [validator example](../../Workflow/Tests/Projects/README.md), run
`plutus-upv run --check UP-004`. The program must be an unparameterized
Plutus V3 validator with a declared spending handler. The spending input and
continuations use the supplied program's script hash. The family has an inline
datum, an optional key fee input and one or two balanced outputs, with ADA and at
most one additional asset. Datum, redeemer and signers vary independently.
[Model](../../TxModels/Definitions/TxM016.lean)

## Reading the result

A single valid, explicitly rejected transaction proves the existential. For a
paired native witness the tactic also checks an accepted original and the same
spending purpose, own input and redeemer on the changed transaction. Eight
paired cases exercise the four frozen example validators and their named actions.
A separate pair varies the optional fee input. A program that rejects every
transaction can supply a rejection witness without an accepted control. The
job's retained diagnostics distinguish the paired and unpaired routes.
[Proof tactic](WitnessSearch.lean) · [Compiled action replays](Tests/ActionWitnesses.lean)

UP-004 does not require the validator to reject for a particular reason. The
full model includes arbitrary Plutus Data, so an error while decoding can also
satisfy the property. The action replays check typed accepted controls and
explicitly rejected variations separately. A PASS alone cannot establish a
specific authorization or payment rule. A full-model FAIL establishes the
absence of qualifying rejections in this family at this bound. Timeouts and
missing evidence leave the property unresolved.

## Earlier bindings and replay

Earlier runs recorded Claim and Cancel on the reference vesting program and
the one-input and optional-fee-input families on matching targets. Retain the
model ID when reading those results. The [family-inclusion checks](../UP000/Tests/SharedFamily.lean)
compare the entire contexts for TxM-010/011 and for TxM-007/008 at the supplied
script hash. [Historical validation](VALIDATION.md) · [Original standalone record](../../Standalone/LinearVesting/UP004.md)

From `formal/` run `lake exe workflow_declarative_up004_tests` and
`lake exe workflow_up004_tests`. The [workflow scenario](../../Workflow/Tests/UP004/README.md)
includes the permissive control whose rejection-existence check must fail.
