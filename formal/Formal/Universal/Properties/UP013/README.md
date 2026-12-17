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

## TxM-018 spending profiles

| Component | Spending family |
| --- | --- |
| Claim | Pinned vesting Claim with two inputs, two outputs, one signer and one vested asset. |
| Cancel | Pinned vesting Cancel with two inputs, one output, one signer and one vested asset. |
| Shared | Target-hash-bound input with independently varying signers, datum and redeemer, an optional ADA input, and one or two balanced outputs. |

The two vesting families admit the historical reference program and the frozen
Aiken 1.1.21 example. Their script credential is a symbolic field. The shared profile uses
the supplied program’s hash for the script input and continuations. All three
families start with a finite lower bound and no upper bound. The mutation changes
only the validity range. [Vesting program pins](../../TxModels/Artifacts/LinearVesting.lean)
· [Merged spending model](../../TxModels/Definitions/TxM018.lean)

If a program accepts both a valid original transaction and its valid unbounded
variant, those two executions falsify the universal on any family containing
the original. A time-insensitive action can legitimately do this. If one changed
transaction rejects, the observation covers that transaction. A PASS for a model
also requires the guarded rule over its full domain and a separate applicability
witness. The validity and CEK predicates describe the model; ledger inclusion
and the protocol’s intended timing requirements require separate evidence.

The workflow checks the admitted components in Claim, Cancel, Shared order under
one pairing deadline. Each has a separate applicability witness and universal
claim. A witness from any profile establishes that the union has an applicable
input. Each component needs its own witness for a qualified PASS. A shared
timeout leaves a completed Claim or Cancel verdict visible. On
other spending programs the shared verdict decides the check, and the two
vesting components appear as skipped. Historical records use TxM-007, TxM-008
and TxM-016. [Registration](Run.lean) · [Family equivalences](Tests/Merged.lean)

The proof tactic tries existing model inputs and checks the original program on
both transactions. It can certify uniform explicit error after the change by
proving that **every** changed execution reaches error within a short prefix and
lifting that fact to the registered fuel. A symbolic two-key payment search can
supply applicability or an accepted range change that refutes the universal. A
proof that no serialized input reaches unit makes the conditional vacuous and
rules out applicability. An accepted original already rules out that explanation,
so the claim search skips the nonacceptance proof when it has checked such a
candidate. If the other attempts miss, the solver checks the original full
goal within the remaining wall time. A rejected sample cannot
establish a universal PASS. Concrete reductions use Lean compiler trust.
Symbolic proofs use Blaster/Z3 trust. [Proof tactic](WitnessSearch.lean) ·
[Compiled action replays](Tests/SharedActions.lean)

The [finite-lower-bound variant](LowerBound.lean) preserves upper bounds when it
removes a finite start. Its relation to this particular fully unbounded
replacement is checked for the historical action families. [Domain checks](Tests/Domains.lean)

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
