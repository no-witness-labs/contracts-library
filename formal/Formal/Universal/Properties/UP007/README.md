# UP-007: guarded continuation staking-credential rejection

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

UP-007 checks whether changing only the first continuation's staking
credential requires explicit rejection. Run `plutus-upv run --check UP-007`
from a [validator example](../../Workflow/Tests/Projects/README.md).

[Definition.lean](Definition.lean) owns one primary statement and its supporting
applicability predicate; [metadata.json](metadata.json) records their scope.
The statement keeps all five premises from the standalone Claim formula:

1. **Baseline validity:** the original context satisfies `validScriptContext`.
2. **Baseline acceptance:** the validator accepts the original context within
   1,000,000 CEK steps.
3. **Redirect rejection:** the validator explicitly rejects `redirectContinuations`
   within the same bound. That helper changes every matching continuation's
   address to an attacker key address and removes its datum.
4. **Different staking credential:** the supplied optional staking credential
   differs from the first continuation's staking credential.
5. **Changed-context validity:** changing only that staking credential leaves
   the context model-valid.

Under those premises, the validator must explicitly reject the staking-credential
change within 1,000,000 CEK steps. An error or non-unit halt counts as rejection;
fuel exhaustion does not. Applicability requires a witness satisfying all five
premises. Continuations match the spent input's payment credential alone.
The redirect guard changes both address and datum, so its rejection does not
independently establish reliance on staking credentials.

## Action families and interpretation

[Run.lean](Run.lean) selects one [TxM-021](../../TxModels/Definitions/TxM021.lean)
pairing per admitted program. Every profile has its own applicability check
and implication under one 300-second deadline for the pairing.

| Profiles | Scope |
| --- | --- |
| `claim` | Historical TxM-007 with a symbolic script credential, one vested asset and one signer. The unstaked script return precedes the key payout. Both vesting programs are admitted. |
| `claimWide` | Claim inputs with the selected script hash and one or two balanced outputs. Script outputs may have distinct stakes and datums. |
| `rotate` | Three committee slots, proposed replacement, variable signers and the same one- or two-output geometry. A first payment match can differ from the unique full-address match. |
| `spend`, `cancel`, `update`, `ratify` | Fixed inputs with arbitrary output lists. The pinned programs accept every such list, including the redirect. |
| `indexed`, `unordered` | Two key payments in either order. Redirection leaves the entire context unchanged. |

**NOT APPLICABLE** means the implication holds and the linked existential is
false. The last two rows have [proofs of unreachable guards](../../TxModels/ContinuationGuards.lean).
If every profile is inapplicable, the CLI counts the pairing as SKIPPED and the
saved obligations explain why. Unsupported compiled programs have no generated
obligations. A timeout or missing observation leaves the affected claim open.

A supported FAIL on any profile refutes the rule on the union. The
[example replays](Tests/Examples.lean) compare the same staking change on a
single Rotate output and on two continuations. The former explicitly rejects
the change. The latter accepts it. A single rejection leaves the corresponding
narrower universal open. The [stake-preservation rule](StakePreservation.lean)
in [issue #28](https://github.com/no-witness-labs/contracts-library/issues/28)
separately compares each selected return with the spent input.

The [profile proofs](Tests/ContinuationFamilies.lean) preserve earlier
transactions, the redirect and every staking change. The [proof method](Verify.lean)
checks concrete evidence on the actual program and falls back to the full
formula if it cannot establish the required result. Native checks trust Lean's
compiler. Blaster results retain the `blasterProven` SMT assumption.
The CEK bound is separate from ledger execution budgets. Model validity
alone cannot establish ledger reachability.

## Tests and provenance

Focused commands from `formal/`:

```sh
lake exe workflow_declarative_up007_tests
lake exe workflow_up007_tests
lake exe workflow_up007_tests --unit
lake exe workflow_up007_tests --control
```

[Tests.lean](Tests.lean) exercises the current action selection and retains the
[historical reference-only declaration](Tests/Historical.lean). The reference
Claim had a falsified implication and valid applicability, producing FAIL.
The [workflow scenario](../../Workflow/Tests/UP007/README.md) retains the original
selection and generated source checks. See the [standalone guide](../../docs/UP007.md)
and [earlier validation](VALIDATION.md) for the original observations.

The compiled [stake-enforcing control](Tests/Standalone/Control.lean) finds its own
input and requires the first output to preserve both its payment and staking
credentials. It retains the model, all five premises, and the CEK bound. Its
expected primary and applicability observations are both Valid, producing a
test-only PASS. The control retains its actual compiled input and script hash
under a distinct test identity, with official property/binding metadata cleared.
It does not add another official UP-007 combination.
Use `--control` to run this compiled control separately.

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run. Model authoring and further integration remain tracked in
issues #89 and #96.
