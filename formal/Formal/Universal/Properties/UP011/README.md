# UP-011: guarded continuation payment-credential rejection

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

UP-011 checks rejection after changing the first continuation output's payment
credential on the selected action. The change preserves that
output's staking credential, value, and datum. Continuations match the spent
input's payment credential alone. This guarded claim does not
establish the full address rule or protection for arbitrary output positions.
[Definition.lean](Definition.lean) owns one primary statement and its supporting
applicability predicate; [metadata.json](metadata.json) records their scope.

The statement keeps all five premises from the standalone Claim formula:

1. **Baseline validity:** the original context satisfies `validScriptContext`.
2. **Baseline acceptance:** the validator accepts the original context within
   1,000,000 CEK steps.
3. **Redirect rejection:** the validator explicitly rejects `redirectContinuations`
   within the same bound. That helper changes every matching continuation's
   address to an attacker key address and removes its datum.
4. **Different credential:** the supplied payment credential differs from the
   first continuation's payment credential.
5. **Changed-context validity:** changing only that payment credential leaves
   the context model-valid.

Under those premises, the validator must explicitly reject the credential change
within 1,000,000 CEK steps. An error or non-unit halt counts as rejection; fuel
exhaustion does not. Applicability requires a witness satisfying all five
premises. The redirect guard tests a combined address-and-datum change, so its
rejection alone does not establish independent reliance on the address.

## Phase 2 scope

Use the registered first-payment-credential mutation on actions that need a
continuing output. Review falsifications against the action's permitted destinations.
The redirect guard also changes the datum. Establishing payment-credential
dependence requires independent evidence about the action and its matching output.

[Family proofs](Tests/Domains.lean) transfer the universal statement to any
restricted model, including Claim at a fixed hash. A positive applicability
witness transfers in the reverse direction. TxM-008, TxM-010 and TxM-011 pay only
to keys; redirecting their continuations leaves the context unchanged, ruling out
the applicability guard at every CEK bound. [Shared domain lemmas](../Tests/ContinuationFamilies.lean)

## Action profiles

From a [validator example](../../Workflow/Tests/Projects/README.md), run
`plutus-upv run --check UP-011`. [Run.lean](Run.lean) uses the shared
[TxM-021 profiles](../UP007/README.md#action-families-and-interpretation).
The historical Claim keeps its symbolic script credential on both vesting
programs. Wider Claim and Rotate use the target hash and allow two independent
continuations. Each eligible profile has separate applicability and property
observations under one 300-second pairing deadline.

The payment credential changes only on the first matching output. Redirecting
all matches can cause rejection while a second matching output still satisfies
the program after the first changes. A supported failure on this wider model
can coexist with a supported PASS on the one-continuation Claim family.

The [profile proofs](Tests/ContinuationFamilies.lean) retain complete contexts,
redirects and changes for every earlier input. [Matched examples](Tests/Examples.lean)
check one and two continuations on the same program. The [verifier](Verify.lean)
uses concrete inputs only to establish applicability or refute a universal.
It keeps the original full goal when a suggested proof fails. The native checks
trust Lean's compiler and Blaster retains the `blasterProven` SMT assumption.
Bounded execution on model-valid transactions leaves ledger reachability open.

A proved unreachable joint guard makes the profile **NOT APPLICABLE**. If
all profiles are inapplicable, the CLI counts the pairing under SKIPPED and
retains the obligations. Unsupported programs have no generated obligations.
Missing proof evidence or a timeout leaves a check unresolved.

## Tests and provenance

Focused commands from `formal/`:

```sh
lake exe workflow_declarative_up011_tests
lake exe workflow_up011_tests
lake exe workflow_up011_tests --unit
lake exe workflow_up011_tests --negative-control
```

[Tests.lean](Tests.lean) checks the shared pairing and the historical
reference-only Claim binding against the preserved standalone formulas. The
[workflow scenario](../../Workflow/Tests/UP011/README.md) exercises the
native app API, retained output, skip paths, and linked applicability assessment.
The public CLI command above is a separate end-to-end check. Both suites are
registered in the aggregate; registration does not claim a complete aggregate pass.

The negative control executes the existing compiled
[address-ignoring validator](Tests/Standalone/Project/validators/ignore_address.ak).
It requires the first output's inline datum but ignores the address, so it accepts
both the baseline and the credential-only change. Redirection removes the datum
and still rejects, preserving the guard. The expected observations are Falsified
for the primary obligation and Valid for applicability. A constant always-accepting
program would fail that redirect guard and would not provide this control.

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run. Model authoring and further integration remain tracked in
issues #89 and #96.
