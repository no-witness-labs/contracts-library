# UP-015 v2 checks the action’s output-order policy

UP-015 v2 asks whether a compiled validator enforces the output order its action
model declares. The registered check reverses the output list and keeps their contents,
the redeemer and every other context field fixed. It uses model-valid spending
contexts and a bound of 1,000,000 CEK steps. [Statement](OrderPolicy.lean) ·
[Registration](Run.lean) · [Scope](metadata.json)

| Model | Action | Order policy |
| --- | --- | --- |
| TxM-007 | Vesting Claim | Allows either order of the continuation and payout. |
| TxM-012 | Distribution receipt, Indexed (tag 0) | The first output must pay the primary key named in the datum. |
| TxM-013 | Distribution receipt, Unordered (tag 1) | Allows either order of the two payments. |
| TxM-014 | Quorum certificate, Rotate (tag 2) | Allows either order of the successor output at the spent address and the key payout. |
| TxM-015 | Vault Spend | Allows any output order on a fixed owner-signed spend. |

The receipt models use two key payments of 3 ADA and 2 ADA. The named recipients,
actual payees, output order and signers vary independently. The compiled receipt
hash binds the spending input. The model supplies its order policy from the
[action specification](../../Workflow/Tests/Projects/property-compatibility/README.md).
[Receipt context](../../TxModels/Receipt.lean) · [Receipt order policies](../../TxModels/ReceiptOrderPolicy.lean)

The Rotate model fixes committee `[A, B, C]`, rotation `B → D` and signatures
from all four keys. One script input funds a successor at the spent full
address, one payout to a key and a fee. The three proposed committee members
in the successor datum vary independently of the input committee and redeemer.
The payout key, ADA split and output order also vary. The validator identifies
its successor by full address, so the model permits both positions.
[Rotate context](../../TxModels/Definitions/TxM014.lean) · [Validator](../../Workflow/Tests/Projects/property-compatibility/validators/quorum_certificate.ak)

The vault model fixes the owner datum and signature, one 5.2 ADA script input,
a 0.2 ADA fee and the redeemer. The entire output list varies. The vault checks
the owner signature. For reachability the model supplies a candidate paying distinct
keys 2 ADA and 3 ADA. The solver checks the candidate and retains the full
existential over output lists. An unsuitable candidate cannot disprove reachability.
[Vault context](../../TxModels/Definitions/TxM015.lean) · [Validator](../../Workflow/Tests/Projects/vault-demo/validators/vault.ak)

## Each component has its own applicability evidence

| Component | What the check requires | Applicability witness |
| --- | --- | --- |
| Baseline | Every valid accepted original obeys the model’s order policy. | One valid accepted original. |
| Permitted | A valid permitted reversal of a policy-compliant, valid accepted original still accepts. | One such original whose outputs change order and whose reversal is valid and permitted. |
| Forbidden | A valid forbidden reversal of a policy-compliant, valid accepted original explicitly rejects. | One such original whose outputs change order and whose reversal is valid and forbidden. |

An accepted baseline that violates its policy falsifies the baseline component,
even if neither reorder branch has a witness. A proved-unreachable reorder branch
is **NOT APPLICABLE**. Missing evidence or a timeout leaves that branch unresolved.
The overall check can pass when the baseline and a reachable reorder branch pass
and evidence proves the other branch unreachable. The accepted baseline alone cannot
establish a positive reorder verdict. [Equivalent decomposition](OrderPolicy.lean)

The vesting Claim model admits two pinned, unparameterized Plutus V3 programs
and covers one signer and one vested asset. The receipt, quorum and vault models each admit their pinned Aiken 1.1.21 program. These checks cover the selected action, output
family and bound. General payment correctness, wider transaction shapes and
permutations that require redeemer updates need separate evidence.
[Vesting artifacts](../../TxModels/Artifacts/LinearVesting.lean) ·
[Frozen receipt proofs and crossed-policy controls](Tests/ReceiptOrderPolicy.lean)

## Run the checks

Run `plutus-upv run` from the built [receipt and quorum project](../../Workflow/Tests/Projects/property-compatibility/README.md#check-output-order) or [vault and vesting project](../../Workflow/Tests/Projects/vault-demo/README.md#build-and-run). Inspect UP-015 v2 under **Verdicts by component** and in the
printed review. The applicability witnesses for Indexed and Unordered reach opposite
reorder branches.

### Replay the counterexamples

The test-only vault policy requires the 2 ADA payment to its named recipient first.
The test-only Rotate policy requires the script successor first. The frozen programs
accept the distinct, model-valid reversals of these spends. Each reversal therefore
falsifies the forbidden-reversal requirement under the imposed policy.
The receipt controls also exercise an Indexed spend that rejects a reversal and an
Unordered spend whose accepted baseline violates an imposed primary-first rule.

From `formal/`, run:

```sh
lake build +Formal.Universal.Properties.UP015.Tests
lake env lean --run Formal/Universal/Properties/UP015/Tests.lean --reorder-policy-controls
lake env lean --run Formal/Universal/Properties/UP015/Tests.lean --baseline-policy-control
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
