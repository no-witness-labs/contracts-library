# UP-013 · replacing the validity range

UP-013 replaces the range of an accepted, model-valid spend with the ledger
encoding of the fully unbounded interval. If the changed transaction is also
model-valid, the rule requires explicit rejection within 1,000,000 CEK steps.
A separate applicability check requires a witness to those premises. An error
or non-unit halt within the bound is explicit rejection. Fuel exhaustion leaves
rejection unproved. [Statement and mutation](Definition.lean) · [Registration](Run.lean)

From a [validator example](../../Workflow/Tests/Projects/README.md), run:

```sh
plutus-upv run --check UP-013
```

## What each model checks

| Model | Spending family |
| --- | --- |
| TxM-007 | Pinned vesting Claim with two inputs, two outputs, one signer and one vested asset. |
| TxM-008 | Pinned vesting Cancel with two inputs, one output, one signer and one vested asset. |
| TxM-016 | Target-hash-bound input with independently varying signers, datum and redeemer, an optional ADA input, and one or two balanced outputs. |

The two vesting families admit the historical reference program and the frozen
Aiken 1.1.21 example. Their script credential is a symbolic field. TxM-016 uses
the supplied program’s hash for the script input and continuations. All three
families start with a finite lower bound and no upper bound. The mutation changes
only the validity range. [Vesting program pins](../../TxModels/Artifacts/LinearVesting.lean)
· [Shared spending model](../../TxModels/Definitions/TxM016.lean)

If a program accepts both a valid original transaction and its valid unbounded
variant, those two executions falsify the universal on any family containing
the original. A time-insensitive action can legitimately do this. If one changed
transaction rejects, the observation covers that transaction. A PASS for a model
also requires the guarded rule over its full domain and a separate applicability
witness. The validity and CEK predicates describe the model; ledger inclusion
and the protocol’s intended timing requirements require separate evidence.

TxM-016 checks applicability in its own module before attempting the universal,
under the same per-pair wall deadline. The runner retains a completed applicability
result if the universal later times out.

The proof tactic tries existing model inputs and checks the original program on
both transactions. It can certify uniform explicit error after the change by
proving that **every** changed execution reaches error within a short prefix and
lifting that fact to the registered fuel. A symbolic two-key payment search can
supply applicability or an accepted range change that refutes the universal. A
proof that no serialized input reaches unit makes the conditional vacuous and
rules out applicability. An unsuccessful attempt leaves the original full goal
for the solver, subject to the remaining wall time. A rejected sample cannot
establish a universal PASS. Concrete reductions use Lean compiler trust.
Symbolic proofs use Blaster/Z3 trust. [Proof tactic](WitnessSearch.lean) ·
[Compiled action replays](Tests/SharedActions.lean)

The [finite-lower-bound variant](LowerBound.lean) preserves upper bounds when it
removes a finite start. Its relation to this particular fully unbounded
replacement is checked for the historical action families. [Domain checks](Tests/Domains.lean)

## Validation

Run `lake exe workflow_declarative_up013_tests` and `lake exe workflow_up013_tests`
from `formal/`. The [workflow scenario](../../Workflow/Tests/UP013/README.md) checks
the retained evidence. Earlier recorded results keep their original models,
programs and bounds. [Historical validation](VALIDATION.md) · [Standalone vesting
record](../../Standalone/LinearVesting/UP013.md)
