# UP-013 workflow scenario

The canonical range-rejection claim and its linked applicability goal use the
same 1,000,000-step allowance. Qualifying the claim requires a model-valid,
accepted original and a model-valid transaction after replacing only its
validity range with the fully unbounded range. TxM-018 runs one pairing per admitted target.

From `formal/` run:

```sh
lake exe workflow_declarative_up013_tests
lake exe workflow_up013_tests --unit
lake exe workflow_up013_tests
```

From the directory of a built example run `plutus-upv run --check UP-013`.
The reference vesting fixture and the rebuilt example exercise Claim, Cancel and
shared spending as separate components of TxM-018. Each has a linked
applicability witness. They share one 300-second pairing deadline. Both programs
require a supported PASS for all three components, including the shared
claim proved by the matching compiled vesting theorem. Other admitted
spending targets exercise the shared component. A mint-only target skips the
pairing at admission. The synthetic always-accepting control exercises a
supported falsification of each component. `execution.json` and
`check-result.json` retain module observations, source attribution and verdicts.

[Property and model scope](../../../Properties/UP013/README.md) ·
[Earlier validation](../../../Properties/UP013/VALIDATION.md) ·
[Compiled examples](../Projects/README.md)

To re-assess a retained full-panel run on the frozen always-rejecting control,
run `lake exe workflow_up013_tests --check-shared-vacuity /path/to/run` from `formal/`.
The command selects the recorded TxM-016 or TxM-018 pairing from the run index
and regenerates its exact proof modules. The expected conditional is Valid with
Falsified applicability, yielding an INCONCLUSIVE check.
