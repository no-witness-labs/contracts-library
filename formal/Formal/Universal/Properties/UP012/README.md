# UP-012: experimental signer-removal rejection

**Command paths (2026-11-16).** Examples use the relocated M1.1 paths. See the
[migration validation](../../../../MIGRATION.md) for the checks performed. Historical outcomes
retain their original revisions, models, and bounds. Run commands from `formal/`
unless a section says otherwise.

[Definition.lean](Definition.lean) contains one primary `statement` and its
supporting `applicability` predicate. They take a transaction-context family and
the validity/acceptance/rejection predicates used by a configured check.
[metadata.json](metadata.json) holds the property's maintained identity, scope,
and references. Every binding uses that property record.

The statement quantifies over the model's inputs. If the original context passes
the supplied validity predicate, is accepted, has a nonempty signer list, and the
context with its first signer removed also passes that predicate, the changed
context must be rejected. Applicability requires a witness to those premises.

## TxM-024 spending profiles

The workflow executes one TxM-024 pairing for each unparameterized Plutus V3
program with a spending handler. Each eligible profile checks its own applicability
with the original and changed transaction. The pairing uses one 300-second executor deadline, with
1,000,000 CEK steps for each original and changed execution. A supported FAIL
on one profile falsifies the universal, even when another profile passes.

| Profile | Eligible inputs | Earlier model |
| --- | --- | --- |
| `claim` | One-signer, one-asset vesting Claim for two pinned programs | TxM-007 |
| `cancel` | One-signer, one-asset vesting Cancel for the same pins | TxM-008 |
| `keyDatum` | One signer, one script input, one ADA payout, a one-field key datum and a fieldless redeemer | TxM-009 |
| `shared` | The two pinned vesting programs, with an inclusive start and no end | TxM-016 |
| `timed` | Other admitted programs, with the same inputs and an optional exclusive end | TxM-023 |

The first three profiles retain their symbolic script credentials. The
`keyDatum` profile requires one declared spending handler and compatible
schemas. Its owner, signer and recipient vary independently. Unsupported
schemas exclude that profile alone.

Each program gets exactly one of `shared` and `timed`. Both bind the
program hash and allow a variable signer list, raw datum and redeemer,
an optional ADA input and one or two balanced outputs. A model-valid
finite interval spans at least 2 ms. Without an end, the context and
signer removal match TxM-016 exactly. An earlier refutation still applies
on the same program and bound. A PASS over open-ended inputs alone leaves
finite intervals unverified.
[Model and admission](../../TxModels/Definitions/TxM024.lean) ·
[Earlier profile equalities](Tests/Merged.lean) ·
[Selection and inclusion](../Tests/TimedProfiles.lean)

In a one-signer family the mutation removes the sole signer. Such a check is
useful when the scenario expects that key to be required. The formal rule
itself is positional and adds no owner-equals-signer assumption.

A one-signer PASS establishes dependence on that signer within its family. It
does not identify the correct owner or prove that the signer represents the
protocol's intended authorization rule. A validator that requires any signature,
including the wrong key, can satisfy signer-removal rejection while violating
its intended owner requirement. Multiple signers, unrelated extras, alternative
authorization, and threshold policies remain outside this example's coverage.

Keep this as an experimental workflow test. Its suitability as a universal
property and the meaning of a required signer remain open in
[issue #33](https://github.com/no-witness-labs/contracts-library/issues/33).
The adapter unfolds the shared definition. The one-signer checks use Blaster. Workflow tests
keep the previous expanded formulas as independent equivalence/negative-control
fixtures. Model applications stay in the binding/test layer rather than separate
Claim and Cancel property definitions.

The [signer-position rule](SignerPosition.lean) removes one signer at a chosen list index and requires that index to exist. Index zero recovers the registered statement and applicability predicate. In each one-signer profile, that mutation clears the signer list. An always-unsigned family cannot witness any signer removal. [Domain checks](Tests/Domains.lean)

## Comparing one signer with variable signer lists

With one signer the check removes the only key. With multiple signers it
removes the first key in the model's signer list. A redundant first key
can leave all required approvals intact. The compiled program may
then accept both transactions. That pair falsifies the first-signer rule on
this family. It also provides an applicability witness when both transactions
are model-valid. Evidence about a protocol's *required* signer needs a separate
role-based specification.

The [witness search](WitnessSearch.lean) keeps the eight original examples.
The `timed` profile can also prepend an extra key to
[examples from the blueprint](../SpendingSearch.lean). These suggestions
leave the rule at position zero and impose no signer policy. The solver
can also vary the input value, fee, first payout and validity start on
an open-ended transaction with two key payments. Each search can supply
an applicability witness or a refutation.

If the program never reaches unit on any serialized input at the bound,
the conditional holds vacuously and applicability fails. The workflow
records both observations independently. If these proof attempts miss,
the original full goal remains available under the same deadline.

From a [validator example](../../Workflow/Tests/Projects/README.md), run
`plutus-upv run --check UP-012` and inspect each profile under **Verdicts by component**.

## Property-owned execution

[Run.lean](Run.lean) owns the run instructions and enabled model entries. Each
`ModelUse` entry names a model through `id` and retains the reviewed `limitations`
of that pairing. Shared Lean discovery supplies imports and execution bindings
from this one list. [Tests.lean](Tests.lean) checks goal parity with the legacy
adapter and exact retention of the reviewed combination records.

From `formal/`:

```sh
lake exe workflow_declarative_tests
./plutus-upv run Formal/Universal/Workflow/Tests/UP012/Inputs/plutus.json --check UP-012 --timeout-ms 300000
```

The [execution guide](../../Workflow/Declarative/README.md) describes
discovery, the public command, and retained compatibility paths.
