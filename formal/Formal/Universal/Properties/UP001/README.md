# UP-001 bounded nonacceptance on undeclared purposes

UP-001 uses one registered model, TxM-017. For each script purpose absent from
the supplied blueprint’s declared handlers, it checks that the compiled program
cannot return unit within 5,000,000 CEK steps. The same bound applies to each
execution. Fuel exhaustion satisfies this bounded claim. Explicit rejection,
termination and ledger reachability require their own evidence.
[Statement](Definition.lean) · [Run declaration](Run.lean) · [Scope](metadata.json)

From a [validator example](../../Workflow/Tests/Projects/README.md), run:

```sh
plutus-upv run --check UP-001
```

## Model and verdicts

TxM-017 combines unrestricted transaction information and a raw redeemer with
the fields of one ledger-defined V3 script purpose. Minting carries a policy,
withdrawal a credential, certification an index and certificate, voting a
voter, proposing an index and proposal, and spending an output reference and
optional datum. There is no ledger-validity premise.
[Shared context builder](../../TxModels/Definitions/TxM017.lean) ·
[Family and aggregate equivalences](Tests/SharedPurposes.lean)

One model pairing reports the six purposes individually. A declared purpose is
SKIPPED. A fallback handler does not declare a purpose. For a spending-only
validator there are five obligations and a declared-spending exclusion. A target
declaring all six purposes yields one SKIPPED pairing with no proof jobs.

A PASS requires every eligible purpose to pass. One completed counterexample
makes the pairing FAIL, even if a later purpose cannot finish. In the absence
of a counterexample, incomplete eligible evidence leaves the result unresolved.
The default 300-second execution limit covers all generated modules in the
pairing. The check result retains excluded purpose names and separate
declarations and observations for the eligible purposes.

## How an obligation is checked

The proof tactic first tries to certify that **every** input for the purpose
reaches CEK error within 512 transitions. Lean proves that a reached terminal
state persists through the registered 5,000,000-step bound. The tactic can also
refute nonacceptance using a concrete input that reaches unit. Its spending
probes cover absent and present datums. Neither a missed probe nor exhaustion
of the short prefix proves anything. If both attempts miss, Blaster checks the
full original obligation. The compiler log identifies successful certificates.
[Proof tactic](PurposeSearch.lean) · [Mixed verdict controls](../../Workflow/Tests/UP001/Controls/README.md)

## Earlier registrations

Historical results use TxM-001 through TxM-006. Each registered one fixed
purpose with the same open payload and bound. The previous model IDs retain
their meanings. The active property selector resolves to TxM-017.
[Earlier validation](VALIDATION.md)

Run `lake exe workflow_declarative_up001_tests` from `formal/` to check the
model selection, purpose exclusions and generated obligations.
