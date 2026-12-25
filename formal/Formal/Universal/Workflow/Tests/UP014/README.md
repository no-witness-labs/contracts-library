# UP-014 workflow scenarios

The [historical Claim scenarios](../../../Properties/UP014/Tests/Historical.lean)
check guarded rejection of an empty-list continuation datum
through the native catalogue, app API, and engine. They use
[UP014/Definition.lean](../../../Properties/UP014/Definition.lean),
the original compiled fixture at [UP012/Inputs/plutus.json](../UP012/Inputs/plutus.json),
and TxM-007 Claim. One registered combination produces a main obligation and
linked applicability, both using the 1,000,000 CEK-step bound.

Run the automated suites from `formal/`:

```sh
lake exe workflow_up014_tests
lake exe workflow_up014_tests --unit
lake exe workflow_up014_tests --negative-control
lake exe workflow_declarative_up014_tests
```

The app API scenarios use the historical Claim fixture. The declarative suite
checks TxM-022 on the four examples, the reference vesting program and a
spending program outside those pins. Each profile gets a separate
applicability check before its main obligation.

The public CLI uses TxM-022. To check the reference vesting program, run

```sh
./plutus-upv run Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json --check UP-014 --timeout-ms 300000
```

The historical test expects Valid for `continuationOtherDatum_claim` and
`continuationOtherDatum_claim_applies`, qualifying one PASS combination. These
expectations do not replace fresh execution evidence. The
[validation record](../../../Properties/UP014/VALIDATION.md)
records the checked commands and their limits.

The CLI review links to `UP-014-v1-TxM-022`. On either vesting program it
records `claim`, `claimWide` and `cancel` separately. The original Claim retains
its symbolic script credential. The wider profile binds the program hash and
allows two continuation outputs. The regression expects PASS for the
single-continuation Claim and FAIL for wider Claim. Both versions save
`check-result.json`, execution records and generated Lean sources under the
ignored `formal/output/` directory.

## Guards and applicability

The mutation replaces the first continuation's inline datum with exactly
`Constr 0 [credential1, credential2, List [], Int start, Int end, Int recovery]`.
The two credentials and three integers are symbolic, but the vesting-asset list
is always empty. The narrow Claim baseline contains one vested asset. The same
replacement encoding applies to wider Claim, shared spending and quorum
Rotate, even though Rotate uses a committee datum. The address and value
stay unchanged. Nonempty replacement lists and general datum integrity
remain outside this check.

The main goal retains five premises: baseline validity, bounded baseline
acceptance, bounded explicit rejection after redirection, a different replacement
datum, and validity after the datum replacement. Applicability requires a witness
satisfying all five. A main observation cannot establish PASS without trustworthy
linked applicability.

Continuations match the spent input's payment credential alone. The separate
`redirectContinuations` guard changes matching outputs' addresses and removes
their datums. Rejection of that combined change does not independently prove
datum reliance. Rejection means an error or non-unit halt within 1,000,000 CEK
steps; fuel exhaustion does not count.

The historical standalone Cancel family has no continuation, so redirection
leaves the context unchanged. TxM-022 keeps the TxM-021 Cancel check with
arbitrary output lists on fixed inputs. The program accepts every list, including
the redirected one. Both families exclude the joint guards in their respective
domains. An unreachable guard provides no mutation coverage.

## Admission and controls

The historical TxM-007 binding admits only the original reference fixture. It
skips the second vesting artifact recognized by native model admission. Native
admission rejects the incompatible vault. Both paths generate no proof
obligations and establish no passing property. TxM-022 keeps the pinned profiles
for all four examples and the original vesting reference. Other unparameterized
V3 spending programs get one `shared` profile.
Each profile requires its own evidence. A proved unreachable profile appears
as not applicable. When every profile is unreachable the summary counts the
pairing under SKIPPED, with the observations retained in its review.

The historical negative control executes the frozen compiled
[continuation gate](../../../Properties/UP014/Tests/Standalone/Inputs/control.json).
Its [Aiken source](../../../Properties/UP014/Tests/Standalone/Project/validators/continuation_gate.ak)
finds its own input, requires a script payment credential, and requires the first
output to keep that credential. It ignores the datum, accepting both the Claim
baseline and the empty-list replacement while rejecting redirection. All five
premises therefore remain satisfiable. The required observations are Falsified
for the main goal and Valid for applicability; a timeout or compiler/solver error
does not satisfy those expectations.

The control uses a distinct test identity and clears official property/binding
metadata. Its retained `input.json` contains the executed control blueprint and
its actual script hash; `reference-input.json` contains the original vesting
fixture and is marked as reference-only. A constant always-accepting program
would fail the redirect guard and could not establish applicability.

The [shared spending check](../../../Properties/UP014/README.md#shared-spending)
runs the same program with its actual script hash. The single-return example
satisfies all five premises. Acceptance of the empty-list replacement
refutes the rule on the shared family.

Separate synthetic observations check that missing, inconclusive, or falsified
applicability cannot qualify a main PASS. Those controls test assessment policy
without proving a validator property. `--unit` checks preparation and structure
without invoking the solver; the default suite includes app/engine execution and
retained results. `--negative-control` runs the compiled control separately.
The suites add no automatic Aiken build or duplicate validator fixture.

## Scope and earlier evidence

The [property guide](../../../Properties/UP014/README.md) records
all guards, the current model, historical Claim restriction, and Blaster
trust boundary. These checks establish neither broader datum integrity nor
arbitrary transaction coverage, ledger reachability, source correspondence, or
funds safety. A workflow timeout leaves the affected claim unresolved.

The [standalone guide](../../../Standalone/LinearVesting/UP014.md) preserves
earlier results, direct commands, and the expected false Cancel applicability
diagnostic. Those observations remain historical. The
[workflow test index](../README.md) lists aggregate registration; neither suite
registration nor this guide claims a complete aggregate pass.
