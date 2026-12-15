# UP-008: guarded rejection of one fixed junk asset

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

UP-008 checks rejection after adding one unit of one fixed asset to the
first continuation. Run `plutus-upv run --check UP-008` from a
[validator example](../../Workflow/Tests/Projects/README.md).

[Definition.lean](Definition.lean) owns one primary statement and its supporting
applicability predicate; [metadata.json](metadata.json) records their scope.
The statement keeps all four premises from the standalone Claim formula:

1. **Baseline validity:** the original context satisfies `validScriptContext`.
2. **Baseline acceptance:** the validator accepts that context within 1,000,000
   CEK steps.
3. **Redirect rejection:** the validator explicitly rejects `redirectContinuations`
   within the same bound. This helper changes every matching continuation's
   address to an attacker key address and removes its datum.
4. **Changed-context validity:** the junk-asset mutation leaves the context
   model-valid.

Under those premises, the validator must explicitly reject the mutation within
1,000,000 CEK steps. An error or non-unit halt counts as rejection; fuel exhaustion
does not. Applicability requires a witness satisfying all four premises.
Both PASS and FAIL require trustworthy linked applicability. A proved empty
guard makes the profile inapplicable. Missing evidence leaves it unresolved.

## Phase 2 scope

The registered check changes one fixed asset in the first continuation. The
[configurable cap](AssetCap.lean) separately limits the number of distinct positive
non-ADA (policy, name) pairs **per output** returning to the own payment script.
The caller supplies the limit. Quantities and staking credentials do not change
the count. Applicability requires an accepted return and a valid modeled case
that exceeds the limit. [Model controls](Tests/AssetCap.lean)

[Family proofs](Tests/Domains.lean) transfer the universal statement to any
restricted model, including Claim at a fixed hash. A positive applicability
witness transfers in the reverse direction. TxM-008, TxM-010 and TxM-011 pay only
to keys; redirecting their continuations leaves the context unchanged, ruling out
the applicability guard at every CEK bound. [Shared domain lemmas](../Tests/ContinuationFamilies.lean)

## Exact mutation

[Definition.lean](Definition.lean) preserves the original
[addJunkFrom mutation](../../Support/CandidateHelpers.lean). It appends an
input at the fixed unrelated key. That input holds `a` lovelace and one unit of
the asset whose policy and name are both `zzzzjunk`. The helper adds the junk
asset to the first continuation's value and appends a separate output returning
the `a` lovelace to the unrelated key. The continuation keeps its address, datum,
reference-script field, and existing value entries; the original payout and
other context fields remain unchanged.

The quantified integer `a` is added lovelace, not token quantity or token count.
The quantified `r` identifies the appended input; changed-context validity
constrains admissible references and transaction bookkeeping. The junk quantity
is always one, and its policy and name are fixed. This check implements no
configurable limit on distinct tokens.

Continuations match the spent input's payment credential alone. The separate
redirect guard changes both address and datum, so its rejection does not
independently establish reliance on either field or on asset composition.

## Action families

[Run.lean](Run.lean) selects [TxM-022](../../TxModels/Definitions/TxM022.lean)
for each unparameterized Plutus V3 program with a spending handler.
The five pinned programs keep their [TxM-021 profiles](../UP007/README.md#action-families-and-interpretation).
Other programs use one `shared` profile.
Each profile checks its own four premises within a shared 300-second
deadline per pairing. A supported failure on one profile refutes the rule on
the union. When all profiles have unreachable guards the terminal counts the
pairing as SKIPPED. The recorded obligations distinguish proved inapplicability
from exclusion before execution.

The [coverage proofs](Tests/ContinuationFamilies.lean) preserve the full Claim
and all earlier action contexts with every choice of input reference and
lovelace amount. The [witness search](Verify.lean) tries one fresh reference and
2 ADA, then falls back to the full goal if necessary. [Matched examples](Tests/Examples.lean)
check both vesting programs and quorum Rotate against valid changes and repeated
input references. Native computation trusts the Lean compiler. Blaster results
retain the `blasterProven` SMT assumption. The result concerns the fixed asset
and bounded family. Model validity alone cannot establish ledger reachability.

## Shared spending

The [shared profile](Tests/SharedProfiles.lean) uses [TxM-016](../../TxModels/Definitions/TxM016.lean).
It binds the target script hash and varies the raw datum, redeemer, signers,
values and destinations. The baseline permits an optional fee input and
one or two balanced outputs with at most one non-ADA asset. A verdict covers
this family without identifying individual actions.

The [shared verifier](SharedVerify.lean) tries a single script return and
can also use [declared records](../UP007/README.md#other-spending-programs).
Both routes check the funding edit. A concrete example can establish
applicability or refute the rule.
A PASS needs an independent witness and a proof for all eligible inputs,
funding references and lovelace amounts.

The [value comparison](HeadValue.lean) can use the same
[signed transition proof](../UP007/SignedTransition.lean) as UP-007.
It permits different input and output tails to account for the funding
input and change payment. A key payment first would preserve acceptance
under redirect, contradicting the guard. At a script payment, the two
executions spend equal fuel on the signer list. The extra asset changes
the first value, so the changed execution errors before the accepted
original could finish. The proof checks the supplied program and the
whole shared family. Eligible claims use the same declaration-local Lean
heartbeat setting as UP-007. CEK fuel and the pairing deadline stay fixed.

The alternative [first-output proof](FirstJunk.lean)
requires an explicit error if the first output pays a key. This forces
accepted baselines to return to the script first. The proof then checks
that adding the asset to that output causes an explicit error. For a valid
change, any existing policy must sort before `zzzzjunk`. An error within
2,048 steps persists to the original 1,000,000-step bound.

A proof that replacing outputs preserves acceptance rules out the redirect
guard. The [shared verifier helpers](../SharedContinuation.lean) can prove
this directly or by checking the cost and result of a signer search.
If these attempts miss, the full goal remains available within the same
deadline. A timeout leaves the result unresolved.

## Tests and provenance

Focused commands from `formal/`:

```sh
lake exe workflow_declarative_up008_tests
lake exe workflow_up008_tests
lake exe workflow_up008_tests --unit
lake exe workflow_up008_tests --control
```

[Tests.lean](Tests.lean) checks current selection, the historical reference-only
binding, formula correspondence and mutation field preservation.
The [workflow scenario](../../Workflow/Tests/UP008/README.md) exercises the
native app API, retained output, skip paths, and linked applicability assessment.
The public CLI command above is a separate end-to-end check. Both suites are
registered in the aggregate; registration does not claim a complete aggregate pass.

The compiled [enforcing control](Tests/Standalone/EnforcingControl.lean) finds its
own input and requires the first output to keep its script payment credential
and contain zero of exactly `zzzzjunk` / `zzzzjunk`. It checks that asset's
quantity, not the number of token entries. The original vested policy `policyA`
differs from the junk policy, even if the symbolic vested name equals `zzzzjunk`.
The historical Claim control retains the model, mutation, four premises and
CEK bound. It expects Valid for both the primary and applicability checks,
producing a test-only PASS.

The control retains its actual compiled input and script hash under a distinct
test identity. Official property/binding metadata is null, and the original
vesting input is retained separately as reference-only evidence. The control
adds no official UP-008 combination. Use `--control` to run it separately.

The [shared examples](Tests/SharedExamples.lean) replay the enforcing program
and `output_dependent` on three layouts. With one return, both accept the
baseline and reject the redirect. Only `enforcing` rejects the funded change.
To run the registered TxM-022 check on each program, use these commands
from `formal/`.

```sh
./plutus-upv run Formal/Universal/Properties/UP008/Tests/Standalone/Inputs/control.json --check UP-008
./plutus-upv run Formal/Universal/Properties/UP010/Tests/Standalone/Inputs/control.json --check UP-008
```

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run or complete the wider property and model work.
