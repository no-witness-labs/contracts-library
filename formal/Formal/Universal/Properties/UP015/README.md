# UP-015 v2 checks the action’s output-order policy

UP-015 v2 asks whether a compiled validator enforces the output order its action
model declares. The registered check reverses the output list and keeps their contents,
the redeemer and every other context field fixed. It uses model-valid spending
contexts and a bound of 1,000,000 CEK steps. [Statement](OrderPolicy.lean) ·
[Registration](Run.lean) · [Scope](metadata.json)

TxM-019 selects the actions belonging to the pinned compiled program. Each
action gets its own baseline and two reversal branches under the same
300-second pairing deadline. A reachable branch for one action cannot qualify
another. [Model](../../TxModels/Definitions/TxM019.lean) ·
[Family and policy equivalences](Tests/OrderFamilies.lean)

For a program outside this set, the workflow records **SKIPPED** before
generating obligations. The blueprint describes the inputs. It does not
say which output orders an action should permit. An accepted reversal
can agree with one policy and violate another. Extending the check needs
an independently justified policy for the action.

| Action | Output family | Order policy |
| --- | --- | --- |
| Vault Spend | Arbitrary list with fixed owner-signed input | Any order |
| Vesting Claim | Continuation and payout with symbolic script hash | Either order |
| Vesting Cancel | Arbitrary list after locker-authorised recovery | Any order |
| Receipt Indexed | Two payments | Primary recipient first |
| Receipt Unordered | Two payments | Either order |
| Quorum Update and Ratify | Arbitrary list with two or three approvals respectively | Any order |
| Quorum Rotate | Successor and key payout | Either order |

The four arbitrary-list actions fix all fields outside the outputs. Cancel
uses a fixed vesting position, the locker’s signature and a time after recovery.
Update and Ratify use the same three-member committee with the respective
approvals fixed. Their applicability searches try two different outputs before
searching the full list family. Lean checks both directions of the witness
formulation, and the original existential remains available when a proposed
candidate fails. [Spending inputs](../../TxModels/OrderActions.lean) ·
[Uniform acceptance and witnesses](Tests/OrderActions.lean)

The receipt actions use two key payments of 3 ADA and 2 ADA. The named recipients,
actual payees, output order and signers vary independently. The compiled receipt
hash binds the spending input. The model supplies its order policy from the
[action specification](../../Workflow/Tests/Projects/distribution-receipt/README.md).
[Receipt context](../../TxModels/Receipt.lean) · [Receipt order policies](../../TxModels/ReceiptOrderPolicy.lean)

The Rotate action fixes committee `[A, B, C]`, rotation `B → D` and signatures
from all four keys. One script input funds a successor at the spent full
address, one payout to a key and a fee. The three proposed committee members
in the successor datum vary independently of the input committee and redeemer.
The payout key, ADA split and output order also vary. The validator identifies
its successor by full address, so the model permits both positions.
[Rotate context](../../TxModels/Definitions/TxM014.lean) · [Validator](../../Workflow/Tests/Projects/quorum-certificate/validators/quorum_certificate.ak)

## Each component has its own applicability evidence

| Component | What the check requires | Applicability witness |
| --- | --- | --- |
| Baseline | Every valid accepted original obeys the model’s order policy. | One valid accepted original. |
| Permitted | A valid permitted reversal of a policy-compliant, valid accepted original still accepts. | One such original whose outputs change order and whose reversal is valid and permitted. |
| Forbidden | A valid forbidden reversal of a policy-compliant, valid accepted original explicitly rejects. | One such original whose outputs change order and whose reversal is valid and forbidden. |

An accepted baseline that violates its policy falsifies the baseline component,
even if neither reorder branch has a witness. A proved-unreachable reorder branch
is **NOT APPLICABLE**. Missing evidence or a timeout leaves that branch unresolved.
The pairing requires a passing baseline and at least one reachable reorder branch
for every action. Every reachable branch must pass. The accepted baseline alone cannot
establish a positive reorder verdict. [Equivalent decomposition](OrderPolicy.lean)

The two pinned vesting programs exercise both Claim and Cancel. Claim covers one
signer and one vested asset. Receipt, quorum and vault each admit their pinned
Aiken 1.1.21 program. These checks cover the selected action, output
family and bound. General payment correctness, wider transaction shapes and
permutations that require redeemer updates need separate evidence.
[Vesting artifacts](../../TxModels/Artifacts/LinearVesting.lean) ·
[Frozen receipt proofs and crossed-policy controls](Tests/ReceiptOrderPolicy.lean)

## Run the checks

Run `plutus-upv run` from any of the four [validator example directories](../../Workflow/Tests/Projects/README.md).
Inspect UP-015 v2 under **Verdicts by component** and in the
printed review. The applicability witnesses for Indexed and Unordered reach opposite
reorder branches.

For an unrestricted order policy, reflexivity proves baseline compliance
and a forbidden reversal contradicts the policy. Lean checks these reductions
before reporting the result via Blaster. The former TxM-007 and TxM-012
through TxM-015 registrations are retained as [historical test fixtures](Tests/Historical.lean).

### Replay the counterexamples

The test-only vault policy requires the 2 ADA payment to its named recipient first.
The test-only Rotate policy requires the script successor first. The frozen programs
accept the distinct, model-valid reversals of these spends. Each reversal therefore
falsifies the forbidden-reversal requirement under the imposed policy.
The additional controls impose a first-key requirement on Cancel, Update and
Ratify, and each admits a distinct valid reversal. The receipt controls exercise an Indexed spend that rejects a reversal and an
Unordered spend whose accepted baseline violates an imposed primary-first rule.

Run the workflow controls from `formal/`.

```sh
lake build +Formal.Universal.Properties.UP015.Tests
lake env lean --run Formal/Universal/Properties/UP015/Tests.lean --reorder-policy-controls
lake env lean --run Formal/Universal/Properties/UP015/Tests.lean --baseline-policy-control
```

### Replay the receipt proofs

Build the [standalone receipt module](Tests/ReceiptOrderPolicy.lean) separately.
It checks both policies, including what happens when each action uses the
other action's policy. It also proves that the original and reversed inputs
reach a terminal state within 2,000 CEK steps across these receipt families.
The registered check keeps its 1,000,000-step bound.

```sh
lake build +Formal.Universal.Properties.UP015.Tests.ReceiptOrderPolicy
```

Look for `Build completed successfully`. To check the file
again when Lake has cached the build, run the following command from `formal/`.

```sh
lake env lean Formal/Universal/Properties/UP015/Tests/ReceiptOrderPolicy.lean
```

## Version 1 checked unconditional reversal preservation

Version 1 required every model-valid reversal of an accepted valid transaction to
preserve acceptance. On the pinned two-payment families, Indexed falsified that
claim and Unordered satisfied it. V2 recovers the v1 statement and nonidentity
applicability for a model that permits every order. The active catalogue runs v2.
[Version 1 statement](Definition.lean) · [Version 1 metadata](Tests/Expected/v1-metadata.json) ·
[Version 1 integration revision](https://github.com/no-witness-labs/contracts-library/tree/15a66a5f1eb000178b569f63ec999aea07e68f19/formal/Formal/Universal/Properties/UP015)

The [validation record](VALIDATION.md) preserves historical results at their
recorded revisions. The [legacy Claim generator](../../Workflow/Tests/Legacy/Candidates/UP015.lean)
and [order-domain checks](Tests/Domains.lean) retain the earlier comparison paths.
