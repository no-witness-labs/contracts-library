# UP-000 bounded acceptance existence

UP-000 asks whether the supplied validator accepts at least one model-valid
spending context within 1,000,000 CEK steps. The workflow runs one check per
validator with TxM-016. The input's payment credential is the hash of the
actual compiled program. [Statement](Definition.lean) · [Registration](Run.lean)
· [Model](../../TxModels/Definitions/TxM016.lean)

From any of the four [validator example directories](../../Workflow/Tests/Projects/README.md),
run the installed command. To select only this property:

```sh
plutus-upv run --check UP-000
```

## What the model covers

An unparameterized Plutus V3 program with a declared spending handler can use
the model. One script input carries an inline datum. An optional key input can
supply ADA. One or two outputs share the input value after the fee. The model
allows ADA and at most one additional asset. Datum, redeemer, signer list, amounts,
destinations, transaction IDs and validity start vary. The interval has no upper
bound. There are no reference inputs, minting, certificates or withdrawals.
[Transaction construction](../../TxModels/SpendingShape.lean)

Every target receives the same candidate transactions. Lean can close the original
existential by checking `validScriptContext` and the compiled unit halt on one of
them using native reduction. Its diagnostic records the zero-based index in the
model’s candidate list. If all eight miss, Blaster searches an ADA-only, two-key
payment layout. The input amount, fee, validity start and first payment vary
independently. The second payment receives the balance. The keys, signers, datum,
redeemer and other fields stay fixed in this search. A proof of existence for
this layout supplies a proof of the original existential on TxM-016. The solver
reports existence and does not print a concrete transaction.

If the symbolic layout misses, Lean tries a stronger nonacceptance proof.
It checks whether the program can return unit on any serialized datum within
1,000,000 CEK steps. Every modeled context has such an encoding. A proof
that none can return unit rules out the entire family. If this attempt
also misses, Blaster receives the original existential over all TxM-016
inputs. All attempts share the pairing deadline. A completed FAIL requires
ruling out every valid accepted spend in this model at the registered bound.
A timeout or unsupported solver operation leaves the question open. The property
job’s diagnostics in `execution.json` record which search path ran.

A validator-level PASS requires one accepted spend. The [action replay](Tests/ActionWitnesses.lean)
checks each named action independently on the four frozen compiled programs:
vault Spend, vesting Claim and Cancel, receipt Indexed and Unordered, and quorum
Update, Ratify and Rotate. It checks validity, the actual script hash, the action
tag and field count, and unit at the first terminal step and the registered bound.
These results establish model reachability. Ledger inclusion and authorization
safety require separate evidence.

## Earlier models and replay

Previous UP-000 runs selected TxM-007/008 for reference vesting and TxM-010/011
for single-key spending. Their model IDs remain in their saved results.
[Inclusion proofs](Tests/SharedFamily.lean) show that every old TxM-010/011
context embeds, including both choices of fee input. For Claim and Cancel the
same equality holds when the old symbolic script credential equals the selected
validator's hash. [Historical results](VALIDATION.md) · [Standalone proof record](../../Standalone/LinearVesting/UP000.md)

From `formal/`, run `lake exe workflow_declarative_up000_tests` for the registration,
inclusion and action regressions. Run `lake exe workflow_up000_tests` for the
[end-to-end scenario](../../Workflow/Tests/UP000/README.md).
