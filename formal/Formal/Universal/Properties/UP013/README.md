# UP-013 · replacing the validity range

UP-013 replaces the range of an accepted, model-valid spend with the ledger
encoding of the fully unbounded interval. If the changed transaction is also
model-valid, the rule requires explicit rejection within 1,000,000 CEK steps.
A separate applicability check requires a witness to those premises. An error
or non-unit halt within the bound is explicit rejection. Fuel exhaustion leaves
rejection unproved. [Statement and mutation](Definition.lean) · [Registration](Run.lean)

From a [validator example](../../Workflow/Tests/Projects/README.md), run:

```sh
plutus-upv run --check UP-013
```

## Interpreting a failure

The [eight action replays](Tests/SharedActions.lean) use the original
open-ended TxM-016 inputs. Their accepted changes also refute the rule
on any wider profile containing those same inputs.

| Frozen example | Intended time policy | Meaning of the observed result |
| --- | --- | --- |
| [Vault Spend](../../Workflow/Tests/Projects/vault/validators/vault.ak) | The owner must sign. The action imposes no time condition. | Acceptance after removing the bounds is expected. |
| [Receipt Indexed and Unordered](../../Workflow/Tests/Projects/distribution-receipt/validators/distribution_receipt.ak) | Check the payees, amounts and action-specific output order. | Both actions admit a valid payment with the fully unbounded range. |
| [Quorum Update, Ratify and Rotate](../../Workflow/Tests/Projects/quorum-certificate/validators/quorum_certificate.ak) | Check approvals and, on Rotate, the successor. | Each action admits a correctly authorised transaction with the fully unbounded range. |
| [Vesting Claim and Cancel](../../Workflow/Tests/Projects/linear-vesting/lib/vesting/linear.ak) | Claim reads a finite start. Cancel requires the interval to be after recovery. | Explicit rejection is intended for both actions. The shared proof covers arbitrary signer lists on both pinned programs. |

In these six failing actions the changed transaction reaches unit within the bound.
More generally, a violation of bounded explicit rejection can also involve an
exhausted CEK evaluation. Inspect the terminal state for the witness before
drawing a conclusion about the contract. Whether the observed behavior violates
a requirement depends on the action specification. The catalogue
proposal explicitly anticipates correct acceptance by time-independent
contracts. It discusses a missing start in general. The registered mutation
replaces **both** bounds. [Catalogue issue #34](https://github.com/no-witness-labs/contracts-library/issues/34)
· [Vesting specification](../../../../../docs/vesting/spec.md)

## TxM-024 spending profiles

| Component | Spending family |
| --- | --- |
| Claim | Pinned vesting Claim with two inputs, two outputs, one signer and one vested asset. |
| Cancel | Pinned vesting Cancel with two inputs, one output, one signer and one vested asset. |
| `shared` | Both pinned vesting programs. The validity range has an inclusive start and no end. |
| `timed` | Other admitted programs. The same family also permits a finite exclusive end. |

Claim and Cancel retain symbolic script credentials on the historical
reference and the frozen Aiken 1.1.21 example. Their ranges stay open-ended.
The workflow selects exactly one of `shared` and `timed`.
Both bind the target script hash and allow independent signers, datum and
redeemer, an optional ADA input and one or two balanced outputs. A valid
finite interval spans at least 2 ms. The mutation preserves every field
outside the validity range.
[Vesting program pins](../../TxModels/Artifacts/LinearVesting.lean) ·
[Model](../../TxModels/Definitions/TxM024.lean) ·
[Profile selection and inclusion](../Tests/TimedProfiles.lean)

If a program accepts both a valid original transaction and its valid unbounded
variant, those two executions falsify the universal on any family containing
the original. A time-insensitive action can legitimately do this. If one changed
transaction rejects, the observation covers that transaction. A PASS for a model
also requires the guarded rule over its full domain and a separate applicability
witness. The validity and CEK predicates describe the model; ledger inclusion
and the protocol’s intended timing requirements require separate evidence.

The workflow checks Claim, Cancel and `shared` on each pinned program.
A timeout on `shared` leaves completed Claim and Cancel verdicts visible.
Other admitted programs use `timed` and skip Claim and Cancel. Each
component has an independent applicability check and a universal claim.
All components share one 300-second pairing deadline.

[Earlier profile proofs](Tests/Merged.lean) preserve TxM-007, TxM-008 and
TxM-016 inside TxM-018. The new `timed` profile keeps every TxM-016 input
and its exact mutation. A PASS over those earlier inputs alone leaves
the finite intervals unverified.

## Proof search

The [proof tactic](WitnessSearch.lean) checks candidate transactions on
the supplied program. For `timed`, the blueprint can supply additional
[examples](../SpendingSearch.lean). This profile also tries the bounded
record suggestions used by UP-000, including four-field datums and
constructors with up to two supported arguments. Both jobs check their
own premises on the compiled program. A valid accepted original with a valid
changed context witnesses applicability. If the program also accepts the
change, the same example refutes the claim. A rejected sample cannot
establish a universal PASS.

The tactic can prove a uniform error on all changed contexts within
512 steps. For `timed`, a [second proof](TimedRange.lean) checks for
explicit error within 1,024 steps on serialized inputs with both endpoints
replaced by `rangeAlways`. A program may accept an open-ended interval with
a finite start and still reject this replacement. Both proofs lift the
error to the original 1,000,000-step bound. Applicability remains separate.

After a concrete miss, `timed` can try a [single payment](../SpendingSearch.lean)
with a separate fee input. For one integer and two or three byte fields,
the amount, integer field and declared fieldless action vary. Each job
checks its own premises on one transaction. A refutation also requires
acceptance after replacing both endpoints on that transaction. Z3 gets up
to five seconds for this optional query. Lean preparation and all proof
attempts still share the pairing deadline.

A separate symbolic two-key payment search can supply a witness or a refutation.
A proof that no serialized input reaches unit rules out applicability.
If these attempts miss, the full goal remains available under the same
deadline. Concrete reductions trust Lean's compiler. Symbolic proofs use
Blaster and Z3.

The [lower-bound variant](LowerBound.lean) removes the finite start and
keeps the end. It agrees with the registered replacement on the original
open-ended ranges. With a finite end the two mutations differ. UP-013 v1
still replaces **both** endpoints. [Domain checks](Tests/Domains.lean)

## Shared vesting proof coverage

On both pinned programs, the shared claim reduces to Claim and Cancel. Every
other redeemer reaches explicit CEK error within 320 steps. An original with
no signers reaches error within 1,200 steps for every datum and redeemer, so
such a transaction cannot witness applicability. [Action reduction](VestingRange/SharedVesting.lean)
· [Unsigned originals](Tests/VestingUnsigned.lean)

The active credential is the beneficiary on Claim and the locker on Cancel. If
its field has no decodable key, the original reaches error within 1,100 steps,
even with arbitrary signers. If the decoded key is the first signer, the
unbounded mutation reaches error within 1,100 steps on Claim and 933 on Cancel.
This covers arbitrary raw datum tails, including missing or malformed schedule
fields. [Credential proof](VestingRange/Credentials.lean) · [First-signer proof](Tests/VestingFirstSigner.lean)

For both compiled vesting programs, Lean proves the full shared UP-013 claim at
1,000,000 CEK steps for arbitrary signer lists. The original and mutated
transactions spend the same number of steps searching for the action key.
If the search fails, the original cannot reach unit. If it succeeds, whatever
fuel suffices for original acceptance also suffices for explicit rejection of
the mutation. This includes arbitrarily many preceding signers and all raw
datum fields. Each artifact has independent, model-valid applicability evidence
at its actual script hash. [Shared theorem](VestingRange/Universal.lean)
· [Later-signer controls](Tests/VestingResidual.lean)

For the two admitted vesting programs the workflow selects the shared theorem
by compiled bytes. Lean checks the decoded program and applies the theorem
to the actual generated goal at the supplied script hash. The applicability
module still establishes its own witness. Other programs use the general
search. [Proof selection](Run.lean) · [Verified application](VestingRange/Verify.lean)

## Validation

Run `lake exe workflow_declarative_up013_tests` and `lake exe workflow_up013_tests`
from `formal/`. The [workflow scenario](../../Workflow/Tests/UP013/README.md) checks
the retained evidence. Earlier recorded results keep their original models,
programs and bounds. [Historical validation](VALIDATION.md) · [Standalone vesting
record](../../Standalone/LinearVesting/UP013.md)
