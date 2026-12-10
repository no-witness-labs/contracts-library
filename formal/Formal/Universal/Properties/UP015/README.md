# UP-015: experimental output-reversal acceptance

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

[Definition.lean](Definition.lean) defines the primary `statement`, the
`reverseOutputs` context transformation, and the supporting `applicability`
predicate. The transformation reverses `txInfoOutputs` and preserves every other
context field. The statement takes a context family and validity/acceptance
predicates. A valid accepted original must remain accepted when its reversal is
also valid.

The workflow checks the same statement and linked applicability obligation at
1,000,000 CEK steps for three action models.

| Model | Target and action | Outputs reversed |
| --- | --- | --- |
| TxM-007 | Linear vesting, `Claim` | The continuation and the payout |
| TxM-012 | Distribution receipt, `Indexed` (tag 0) | Key payments of 3 ADA and 2 ADA |
| TxM-013 | Distribution receipt, `Unordered` (tag 1) | The same two key payments |

TxM-007 admits the original PR #55 vesting fixture and the reviewed Aiken 1.1.21
vault-demo build. Both are unparameterized Plutus V3 artifacts. Its model uses
one signer and one vested asset. [Original blueprint](../../Workflow/Tests/UP012/Inputs/plutus.json) · [Vault-demo snapshot](../../Workflow/Tests/Profiles/Inputs/linear-vesting-aiken-1.1.21.json) · [Vesting artifact allowlist](../../TxModels/Artifacts/LinearVesting.lean)

The receipt models admit the pinned Aiken 1.1.21 receipt program. Its script
hash binds the own input. Keys named in the datum, paid keys, output order and
signers vary independently. The reversal preserves the action and amounts.
`Indexed` yields FAIL when reversing an accepted pair moves the primary payment
out of the first slot. `Unordered` yields PASS within this two-payment family.
[Receipt model](../../TxModels/Receipt.lean) · [Run the receipt project](../../Workflow/Tests/Projects/property-compatibility/README.md#check-receipt-output-reversal)

The applicability obligation requires a valid accepted original, a valid reversed
context, and an output list that differs after reversal. This last
condition deliberately strengthens the original PR #62 applicability formula.
The primary acceptance proposition and evaluation bound remain unchanged. An
identity transformation cannot supply this applicability witness.

[metadata.json](metadata.json) records the property's identity and scope.
[Run.lean](Run.lean) generates a reversal obligation and a linked applicability
obligation for each selected model. The generator unfolds the native definition
before invoking Blaster.
[Formal.Universal.Workflow.Tests.Legacy.Candidates.UP015](../../Workflow/Tests/Legacy/Candidates/UP015.lean) remains a legacy comparison
adapter. The source candidate is PR #62 at
`7c5dce717ca1d2b1d975c1c1b044bc48c07e0687`.

These results describe reversal of the two modeled outputs at the declared
CEK bound. Arbitrary output permutations and deployed-ledger reachability
require separate evidence.
General definition, model-authoring, and integration work remains open in issues
#23, #33, #36, #89, and #96.

The [output-order rule](OutputOrder.lean) takes a reordering with a proof that it preserves the list elements and their multiplicities. Reversal recovers the registered claim and applicability predicate. Any reordering fixes a single output, so Cancel and both target-bound payout models cannot witness an order change. The action must permit the selected reordering with its original redeemer. [Domain checks](Tests/Domains.lean)

## Property-owned execution

[Run.lean](Run.lean) selects TxM-007, TxM-012 and TxM-013 for the shared Lean generator. Each `ModelUse` entry owns the model `id` and reviewed pairing
`limitations`. [Tests.lean](Tests.lean) checks goal parity with the legacy adapter
and exact retention of the reviewed combination record. It also provides a
labeled counterfactual rejection control.

From `formal/`:

```sh
lake exe workflow_declarative_up015_tests
./plutus-upv run Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json --check UP-015 --timeout-ms 300000
```

The public CLI evaluates these run instructions and compiles the selected model
through shared Lean discovery. Model coverage, applicability, and proof bounds
remain as described above. The [validation record](VALIDATION.md) preserves
historical goal-parity and proof/control evidence at its recorded revisions;
it does not establish fresh validation of the current Lean-only implementation.

## Pilot: the transaction model declares the ordering rule

[OrderPolicy.lean](OrderPolicy.lean) checks a candidate extension of UP-015.
For every model-valid accepted baseline, its output order must satisfy the
model's policy. If a permutation yields another model-valid context, the
compiled validator must accept an allowed order and explicitly reject a
forbidden one. Each branch has its own applicability witness with a genuine
order change. An accepted baseline that violates the policy falsifies the claim.

The model supplies the rule from the [action specification](../../Workflow/Tests/Projects/property-compatibility/README.md), independently of
evaluator outcomes. In the [receipt models](../../TxModels/ReceiptOrderPolicy.lean),
Indexed requires the first output to pay the named primary key. Unordered
permits either order. The named keys and actual payees vary independently.
With all orders permitted, the new statement and its permitted-branch
applicability specialise to the corresponding UP-015 order-preservation claims.

From `formal/`, check the [frozen receipt proofs and crossed-policy controls](Tests/ReceiptOrderPolicy.lean):

```sh
lake build +Formal.Universal.Properties.UP015.Tests.ReceiptOrderPolicy
```

The pilot holds the action, redeemer and output contents fixed during reversal.
It covers output ordering in this two-payment family. General payment correctness
and permutations requiring a redeemer update need separate specifications.
The registered version 1 workflow continues to report raw reversal preservation.
