# UP-004 bounded explicit rejection existence

UP-004 asks whether the compiled program explicitly rejects at least one
model-valid spend in TxM-023 within 1,000,000 CEK steps. An evaluator error or
a non-unit halt qualifies. Running out of CEK steps leaves the witness unproved.
[Property](Definition.lean) · [Evaluation](../../Support/Execution.lean) ·
[Registration](Run.lean)

From a [validator example](../../Workflow/Tests/Projects/README.md), run
`plutus-upv run --check UP-004`. The program must be an unparameterized
Plutus V3 validator with a declared spending handler. The spending input and
continuations use the supplied program's script hash. The family has an inline
datum, an optional key fee input and one or two balanced outputs, with ADA and at
most one additional asset. Datum, redeemer and signers vary independently.
The validity interval has an inclusive start and an optional exclusive end.
For a valid finite interval, the end must be at least 2 ms after the start.
[Model](../../TxModels/Definitions/TxM023.lean)

## Reading the result

One valid, explicitly rejected transaction proves the existential. The
search first tries an accepted spend and a rejection with the same input
and redeemer. Eight pairs cover the frozen examples. Other pairs vary
the optional fee input or replace a script return with a key payout.

For a [supported datum layout](../SpendingSearch.lean), the search can
restore the previous inline datum on the first return. With an integer
redeemer it also tries extending the exclusive end by one millisecond.
Both members of a pair must be valid. The original must reach unit and
the changed transaction must explicitly reject.

If the spending redeemer has several alternatives and all are distinct
fieldless constructors, the search tries the first tag against each other tag in both
directions. These checks change the redeemer in both the context and the
spending map. A **cross-action** result identifies both tags. It establishes
no rejection on the accepted action itself. Missing or ambiguous schema
information disables these suggestions and leaves admission unchanged.

The search can still use a rejected spend without an accepted baseline.
When suggestions miss, a proof that every spend reaches unit for both
interval shapes rules out rejection on the whole family. Otherwise the
solver checks the original existential over all TxM-023 inputs. The
saved diagnostics identify the route.
[Proof tactic](WitnessSearch.lean) · [Compiled action replays](Tests/ActionWitnesses.lean)

UP-004 does not require the validator to reject for a particular reason. The
full model includes arbitrary Plutus Data, so an error while decoding can also
satisfy the property. The action replays check typed accepted controls and
explicitly rejected variations separately. A PASS alone cannot establish a
specific authorization or payment rule. A full-model FAIL establishes the
absence of qualifying rejections in this family at this bound. Timeouts and
missing evidence leave the property unresolved.

## Earlier bindings and replay

[TxM-023 preserves every TxM-016 context](../Tests/SpendingTime.lean) with
no validity end. An explicit rejection witness on the same program at the
same bound still applies. A previous FAIL leaves finite intervals open.

Earlier runs recorded Claim and Cancel on the reference vesting program and
the one-input and optional-fee-input families on matching targets. Retain the
model ID when reading those results. The [family-inclusion checks](../UP000/Tests/SharedFamily.lean)
compare the entire contexts for TxM-010/011 and for TxM-007/008 at the supplied
script hash. [Historical validation](VALIDATION.md) · [Original standalone record](../../Standalone/LinearVesting/UP004.md)

From `formal/` run `lake exe workflow_declarative_up004_tests` and
`lake exe workflow_up004_tests`. The [workflow scenario](../../Workflow/Tests/UP004/README.md)
includes the permissive control whose rejection-existence check must fail.
