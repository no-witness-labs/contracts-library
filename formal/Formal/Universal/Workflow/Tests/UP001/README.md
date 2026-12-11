# UP-001 workflow scenario

This scenario uses [Legacy UP-001 provider](../Legacy/Candidates/UP001.lean) and
its existing 5,000,000-step non-acceptance claim. It keeps raw redeemer data and
the full per-purpose contexts. Fuel exhaustion satisfies this bounded claim.

From `formal/`:

```sh
lake exe workflow_up001_tests
```

This default suite invokes the retained legacy fixture for a passing vault, a
deliberately failing vault, invalid compiled code, and a tiny execution deadline. Expected outcomes
are PASS/0, FAIL/1, and INCONCLUSIVE/2, with reports under `formal/output/`.

## Check the merged-purpose controls

From `formal/`, run the installed app on the [Aiken controls](Controls/README.md),
then pass the directory printed after `Output` to the test executable.

```sh
./plutus-upv run Formal/Universal/Workflow/Tests/UP001/Controls/plutus.json --check UP-001
lake exe workflow_up001_tests --check-purpose-controls <run-directory>
```

The compiled control with mint and withdrawal handlers accepts an undeclared
spending invocation with a present datum. The fallback-only control accepts
proposing. Both must produce FAIL with separate PASS records for the other
eligible purposes. The validator declaring all six purposes must produce one
SKIPPED row and no proof execution.

## Inputs and source attribution

`Inputs/plutus.json`, `Inputs/aiken.toml`, `Inputs/aiken.lock`, and the two Aiken
source files preserve the exact contents of [PR #47's demo project](https://github.com/no-witness-labs/contracts-library/tree/0dde8ae76e3f8a239bf06685f72327aed4a7c3ef/formal/Universal/Demo/aiken).
The snapshot records Aiken `v1.1.19+e525483` and Apache-2.0 licensing. It does not
require an Aiken rebuild to run the CLI checks.

Blueprint SHA-256:
`afd375487a56be74f83f60e7c94fc2008f6e79b418a7bde3f1575bb4c6c9b426`.

`Inputs/invalid-code.json` deliberately supplies non-hexadecimal code for an
input-error test. `Expected/declarations.lean.txt` preserves the reviewed five
propositions from candidate PR #49 at `b44b6b0757a75d79b79a4de4712523ee3978760e`,
with only the separately approved bound change to literal `5000000`.

The legacy declaration checks compare against this fixed oracle. The merged
registry and proof-equivalence tests run with `lake exe workflow_declarative_up001_tests`. The complete
workflow suite provides separate solver evidence with Blaster's SMT trust.
