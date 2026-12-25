# UP-011: guarded continuation payment-credential rejection

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

UP-011 checks rejection after changing the first continuation output's payment
credential on each selected profile. The change preserves that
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
`plutus-upv run --check UP-011`. [Run.lean](Run.lean) selects
[TxM-022](../../TxModels/Definitions/TxM022.lean) for each unparameterized
Plutus V3 program with a spending handler. The five pinned programs keep
their [TxM-021 profiles](../UP007/README.md#action-families-and-interpretation).
The historical Claim keeps its symbolic script credential on both vesting
programs. Wider Claim and Rotate use the target hash and allow two independent
continuations. Each eligible profile has separate applicability and property
observations under one 300-second pairing deadline.

The payment credential changes only on the first matching output. Redirecting
all matches can cause rejection while a second matching output still satisfies
the program after the first changes. Keep the single-continuation Claim
PASS separate from the wider Claim FAIL. The wider failure refutes the rule
on the union.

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

## Shared spending

Other admitted programs use one `shared` profile. [TxM-016](../../TxModels/Definitions/TxM016.lean)
binds the actual script hash and varies the raw datum, redeemer, signers,
values and destinations. The baseline permits an optional fee input and one
or two balanced outputs with at most one non-ADA asset. The verdict covers
this family without identifying individual actions.

The [shared verifier](SharedVerify.lean) tries a single return and can
also use [declared records](../UP007/README.md#other-spending-programs).
Its applicability probe uses a key. To refute the rule it tries a key or a
different script. Both changes keep the staking credential and datum.
For example, `output_dependent` accepts the other script even when it
rejects the key. A single accepted change under all five guards suffices
to refute the rule.

A PASS requires an independent witness and a proof for all eligible inputs
and credentials. The [payment comparison](HeadPayment.lean) can reuse the
[signed transition proof](../UP007/SignedTransition.lean) for a matching
compiled program. The redirect guard excludes a key payment first when
acceptance survives any output tail. On a first script payment, the change
must replace the original credential. Both the key and different-script
cases then fail the address comparison at the same remaining CEK fuel.
The method uses the same scoped Lean heartbeat setting as UP-007. It keeps
the original fuel and wall-clock bounds and allows fallback on a miss.

The alternative [first-output proof](FirstPayment.lean) checks a
stronger condition. It requires an explicit error whenever the first output
pays a key or a different script from the spent input. An error within
1,024 steps persists to the original 1,000,000-step bound.

If replacing outputs preserves acceptance, the redirect guard cannot hold.
The [shared verifier](../SharedContinuation.lean) can prove this directly or
through equal-cost signer searches. A missed proof leaves the full goal
available under the same deadline.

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

To run the registered TxM-022 check on the two shared examples, use these
commands from `formal/`.

```sh
./plutus-upv run Formal/Universal/Properties/UP011/Tests/Standalone/Inputs/control.json --check UP-011
./plutus-upv run Formal/Universal/Properties/UP010/Tests/Standalone/Inputs/control.json --check UP-011
```

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run. Model authoring and further integration remain tracked in
issues #89 and #96.
