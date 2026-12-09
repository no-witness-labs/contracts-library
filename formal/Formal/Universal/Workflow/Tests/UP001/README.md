# UP-001 workflow scenario

This scenario uses [Legacy UP-001 provider](../Legacy/Candidates/UP001.lean) and
its existing 5,000,000-step non-acceptance claim. It keeps raw redeemer data and
the full per-purpose contexts. Fuel exhaustion satisfies this bounded claim.

From `formal/`:

```sh
lake exe workflow_up001_tests
```

The suite runs `workflow_legacy_fixture` and checks the driver’s verdict and exit
code. The passing vault yields PASS/0, the deliberately failing vault yields
FAIL/1, and invalid code or an expired deadline yields INCONCLUSIVE/2. Reports
are saved under `formal/output/`. See the [public CLI exit codes](../../Docs/USER-GUIDE.md#time-limits-and-exit-codes)
for the `plutus-upv run` contract.

## Inputs and source attribution

`Inputs/plutus.json`, `Inputs/aiken.toml`, `Inputs/aiken.lock`, and the two Aiken
source files preserve the exact contents of [PR #47's demo project](https://github.com/no-witness-labs/contracts-library/tree/0dde8ae76e3f8a239bf06685f72327aed4a7c3ef/formal/Universal/Demo/aiken).
The snapshot records Aiken `v1.1.19+e525483` and Apache-2.0 licensing. It does not
require an Aiken rebuild to run the scenario checks.

Blueprint SHA-256:
`afd375487a56be74f83f60e7c94fc2008f6e79b418a7bde3f1575bb4c6c9b426`.

`Inputs/invalid-code.json` deliberately supplies non-hexadecimal code for an
input-error test. `Expected/declarations.lean.txt` fixes the five generated declarations for the
shared UP-001 statement at `5000000` CEK steps. [DefinitionEquivalence.lean](DefinitionEquivalence.lean)
checks the shared statement against its expanded form for all six purposes.

The native declaration checks compare against this fixed oracle. They do not
regenerate expected output from the candidate implementation. The complete
workflow suite provides separate solver evidence with Blaster's SMT trust.
