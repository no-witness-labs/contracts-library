# UP-000 bounded acceptance existence

UP-000 asks whether the supplied validator accepts at least one model-valid
spending context within 1,000,000 CEK steps. The workflow runs one check per
validator with TxM-023. The input's payment credential is the hash of the
actual compiled program. [Statement](Definition.lean) · [Registration](Run.lean)
· [Model](../../TxModels/Definitions/TxM023.lean)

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
destinations, transaction IDs and the inclusive validity start vary. The end can
remain unbounded or be a later, exclusive time. The validity check requires
a finite interval to span at least 2 ms. The model has no reference inputs,
minting, certificates or withdrawals.
[Transaction construction](../../TxModels/SpendingShape.lean)

## Finding a witness

The [search](WitnessSearch.lean) starts with eight [common examples](../SpendingSearch.lean).
The blueprint can supply a datum constructor with one to four fields.
Each field can be an integer, a byte string or a list of byte strings.

For one to three datum fields, the search handles two basic redeemer shapes.

- For fieldless redeemer constructors, the search tries the declared tags
  with key payouts or script returns and a second input to fund the fee.
- For an integer redeemer, the search tries zero with a 2 ms validity
  interval and varies the datum fields.

For four datum fields, UP-000 tries one datum and a single key payout. For
fieldless actions it tries the first eight declared tags in order at the
original start. If the datum contains an integer and fewer than eight
examples were used, it retries those tags with the other start times from
the common examples. Only the lower bound changes. The total stays within
eight additional examples. An integer redeemer still gets one finite interval.

For a constructor or union with payloads, each alternative must declare
zero to two supported fields. UP-000 keeps the tag and argument order.
It tries distinct byte values, one or two signers, and at most eight
additional transactions across all actions. A witness proves existence
for one spend. It gives no verdict on the other actions.

Missing shape information leaves admission and the full goal unchanged.
Lean checks `validScriptContext` and a unit halt on the supplied program
before accepting a concrete witness. The diagnostic gives the zero-based
index in that program's candidate list.

After a miss, Blaster can search for one key payment with a separate input
covering the fee. This search uses records with one integer and two or three
byte strings. It preserves field order and uses distinct sample keys. The
first key signs and the second receives the full script input amount.
The amount, integer field and action tag vary. The tag must be one of
the first eight declared fieldless actions. Z3 gets up to five seconds for
this optional query. Lean preparation and the remaining searches still
share the 300-second pairing limit. An inconclusive query leaves the
original existential available.

Blaster can also search an ADA-only layout with two key payments.
The input amount, fee, validity start and first payment vary independently.
The second payment receives the balance.
The keys, signers, datum, redeemer and other fields stay fixed in this search.
A witness in either layout proves existence on TxM-023. The symbolic
search does not print a concrete transaction.

If the symbolic searches miss, Lean tries a stronger nonacceptance proof.
It checks whether the program can return unit on any serialized datum within
1,000,000 CEK steps. Every modeled context has such an encoding. A proof
that none can return unit rules out the entire family. If this attempt
also misses, Blaster receives the original existential over all TxM-023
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

[TxM-023 preserves every TxM-016 context](../Tests/SpendingTime.lean) with
no validity end. A previous acceptance witness still works on the same
program at the same bound. A previous FAIL leaves finite intervals open.

Earlier UP-000 runs selected TxM-007/008 for reference vesting and TxM-010/011
for single-key spending. Their model IDs remain in their saved results.
[Inclusion proofs](Tests/SharedFamily.lean) show that every old TxM-010/011
context embeds, including both choices of fee input. For Claim and Cancel the
same equality holds when the old symbolic script credential equals the selected
validator's hash. [Historical results](VALIDATION.md) · [Standalone proof record](../../Standalone/LinearVesting/UP000.md)

From `formal/`, run `lake exe workflow_declarative_up000_tests` for the registration,
inclusion and action regressions. Run `lake exe workflow_up000_tests` for the
[end-to-end scenario](../../Workflow/Tests/UP000/README.md).
