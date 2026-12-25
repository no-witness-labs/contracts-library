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

[Run.lean](Run.lean) selects one [TxM-022](../../TxModels/Definitions/TxM022.lean)
pairing per unparameterized Plutus V3 program with a spending handler.
Every profile checks its own applicability and implication. All profiles
in a pairing share a 300-second executor deadline.

For the five pinned spending programs, TxM-022 keeps every
[TxM-021](../../TxModels/Definitions/TxM021.lean) profile below.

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

### Other spending programs

The `shared` profile uses [TxM-016](../../TxModels/Definitions/TxM016.lean).
It binds the script input and matching outputs to the supplied program hash.
It varies raw datum and redeemer data, signers, the validity start, values
and destinations. It permits one optional fee input, one or two balanced
outputs and at most one asset in addition to ADA. The result covers the
program on this family. It gives no separate verdict for each redeemer tag.

The [shared verifier](SharedVerify.lean) first tries a single script return.
It can also try [records derived from the declared types](../SpendingSearch.lean)
when the datum has one to three supported fields and the redeemer has
fieldless constructors. A record must pass the same validity, acceptance,
redirect and mutation checks. An example can establish applicability or
refute the implication.

For a datum with a byte string, a list of byte strings and an integer,
and fieldless actions 0 and 1, the shared claim can try a
[signer loop comparison](SignedTransition.lean). Two sample executions
suggest where to find the loop. Lean must then check all proposed transitions
against the supplied program, including malformed inputs and arbitrary signer
lists. The comparison charges the same number of CEK steps on both paths.
It handles a first script output whose stake changes and a first key payment
whose acceptance survives redirecting later outputs.

The generated claim for this shape allows 8,000,000 Lean heartbeats.
This setting covers proof elaboration only. The CEK bound stays at 1,000,000
steps and the pairing deadline stays at 300 seconds. A missed or unproved
comparison leaves the original goal available to the other proof attempts.

For a byte string followed by three integers and a single fieldless action
at tag zero, the [scheduled signer proof](../ScheduledSigner.lean) can
exclude redirect rejection. Both the claim and its guard receive the same
8,000,000-heartbeat allowance. The schema and a sample execution guide
selection only. The proof must cover malformed inputs, the three schedule
comparisons, all signer lists and arbitrary output replacements at equal
fuel. The datum tag and trailing fields remain unrestricted. A successful
exclusion makes the shared check inapplicable. The same redirect premise
is checked separately for UP-008, UP-011 and UP-014.

Another [sufficient condition](FirstStake.lean) proves
explicit rejection for two kinds of first output. The first pays a key.
The second returns to the script with a staking credential. An error
within 1,024 steps persists to the original 1,000,000-step bound.
The positive verdict still requires an independent applicability witness.

Alternatively, [output independence](../../TxModels/SharedOutputs.lean) proves
that replacing the output list preserves acceptance. This rules out the
redirect guard. The proof covers both possible input counts.

A [signer search proof](../SignerLoop.lean) can establish this independence
even when the signers form an arbitrary list. It finds a possible loop,
checks the entry, every iteration and both exits on the supplied program,
and proves that the two executions reach the same state at the same cost.
It also proves explicit errors for inputs outside the recognized shapes.
The CEK allowance stays fixed. When an attempt misses, the full goal
remains available under the same deadline. A timeout leaves it unresolved.

### Reading the result

A supported FAIL on any profile refutes the rule on the union. The
[example replays](Tests/Examples.lean) compare the same staking change on a
single Rotate output and on two continuations. The former explicitly rejects
the change. The latter accepts it. A single rejection leaves the corresponding
narrower universal open. The [stake-preservation rule](StakePreservation.lean)
in [issue #28](https://github.com/no-witness-labs/contracts-library/issues/28)
separately compares each selected return with the spent input.

The [routing proofs](Tests/SharedProfiles.lean) preserve the chosen context
and applicability per profile. The [pinned proofs](Tests/ContinuationFamilies.lean) preserve earlier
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
Use `--control` to run the historical Claim test. To exercise TxM-022 on
the same compiled fixture from `formal/`, run the shared check.

```sh
./plutus-upv run Formal/Universal/Properties/UP007/Tests/Standalone/Inputs/control.json --check UP-007
```

The signer search regression should report `shared  NOT APPLICABLE`.
The saved obligations must show Valid for the implication and Falsified
for its applicability.

```sh
./plutus-upv run Formal/Universal/Workflow/Tests/UP012/Inputs/reusable.json --validator controller_gate.controller_gate --check UP-007
```

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run. Model authoring and further integration remain tracked in
issues #89 and #96.
