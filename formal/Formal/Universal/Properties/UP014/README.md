# UP-014: guarded empty-list continuation-datum rejection

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

UP-014 checks rejection after replacing the first continuation's inline datum
on the selected action. The replacement has exactly this shape:

```text
Constr 0 [credential1, credential2, List [], Int start, Int end, Int recovery]
```

The two credentials and three integers are symbolic. The vesting-asset list is
always empty. Only the narrow Claim requires the baseline continuation's datum
to carry the input's one vested asset. The mutation
preserves the output's address and value. It adds no semantic validity constraint
on the replacement credentials or schedule. It does not cover every typed
`VestingDatum`, nonempty replacement lists, or broader datum integrity.
[Definition.lean](Definition.lean) owns one primary statement and its supporting
applicability predicate; [metadata.json](metadata.json) records their scope.

The statement keeps all five premises from the standalone Claim formula:

1. **Baseline validity:** the original context satisfies `validScriptContext`.
2. **Baseline acceptance:** the validator accepts the original context within
   1,000,000 CEK steps.
3. **Redirect rejection:** the validator explicitly rejects `redirectContinuations`
   within the same bound. That helper changes every matching continuation's
   address to an attacker key address and removes its datum.
4. **Different datum:** the first continuation's inline datum differs from the
   supplied replacement.
5. **Changed-context validity:** replacing only that datum leaves the context
   model-valid.

Under those premises, the validator must explicitly reject the datum replacement
within 1,000,000 CEK steps. An error or non-unit halt counts as rejection; fuel
exhaustion does not. Applicability requires a witness satisfying all five
premises. Continuations match the spent input's payment credential alone.
The redirect guard changes both address and datum, so its rejection does not
independently establish reliance on the datum.

## Choose a replacement family

`statementFor` and `applicabilityFor` take a Lean encoder
`B → Data` for the replacement values. For example, `fun (_ : Unit) => datum`
tests a single specified datum. Choose the family from changes the action
is intended to reject. Every registered profile uses the six-field vesting
encoding above. [Encoder equivalences](Tests/Parity.lean)

A rejection rule over a family transfers to any subset of its replacements.
The subset needs its own applicability witness. A witness in the subset also
establishes applicability of the parent family.

## Action profiles

From a [validator example](../../Workflow/Tests/Projects/README.md), run
`plutus-upv run --check UP-014`. [Run.lean](Run.lean) uses the shared
[TxM-021 profiles](../UP007/README.md#action-families-and-interpretation).
The historical Claim keeps its symbolic script credential on both vesting
programs. Wider Claim and Rotate use the target hash and allow two independent
continuations. Each eligible profile has separate applicability and property
observations under one 300-second pairing deadline.

The replacement stays fixed to the empty-list vesting encoding on every action,
including Rotate. This tests whether the first continuation accepts that specific
family of changes. It leaves arbitrary successor committee datums outside the
claim. A second qualifying output can remain unchanged. A supported failure on
the wider model can coexist with a PASS on the one-continuation Claim family.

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
lake exe workflow_declarative_up014_tests
lake exe workflow_up014_tests
lake exe workflow_up014_tests --unit
lake exe workflow_up014_tests --negative-control
```

[Tests.lean](Tests.lean) checks the shared pairing and the historical
reference-only Claim binding against the preserved standalone formulas. The
[workflow scenario](../../Workflow/Tests/UP014/README.md) exercises the
native app API, retained output, skip paths, and linked applicability assessment.
The public CLI command above is a separate end-to-end check. Both suites are
registered in the aggregate; registration does not claim a complete aggregate pass.

The negative control executes the existing compiled
[continuation gate](Tests/Standalone/Project/validators/continuation_gate.ak).
It finds its own input and requires the first output to keep that input's script
payment credential, while ignoring the datum. It accepts the baseline and datum
replacement but rejects redirection, retaining all five premises. The required
observations are Falsified for the primary obligation and Valid for applicability.
A constant always-accepting program would fail the redirect guard and could not
provide this control. The control retains its actual compiled input and script
hash under a distinct test identity, with official property/binding metadata cleared.

The standalone guide preserves the original formulas, attribution, dependency
pins, and measured results. Those historical observations do not establish a
fresh workflow run. Model authoring and further integration remain tracked in
issues #89 and #96.
