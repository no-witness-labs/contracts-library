# UP-013 workflow scenario

The canonical range-rejection claim and its linked applicability goal use the
same 1,000,000-step allowance. Qualifying the claim requires a model-valid,
accepted original and a model-valid transaction after replacing only its
validity range with the fully unbounded range. The public runner can exercise
both pinned vesting actions and the shared spending family.

From `formal/` run:

```sh
lake exe workflow_declarative_up013_tests
lake exe workflow_up013_tests --unit
lake exe workflow_up013_tests
```

From the directory of a built example run `plutus-upv run --check UP-013`.
The reference vesting fixture and the rebuilt example are the two pins admitted
by TxM-007/008. TxM-016 supplies a distinct, hash-bound spending family. Read
the property observation and the linked applicability observation for each
admitted model. Check `run.json`, the per-pair `check-result.json` and its
`execution.json` for recorded status, bounds and source attribution.

[Property and model scope](../../../Properties/UP013/README.md) ·
[Earlier validation](../../../Properties/UP013/VALIDATION.md) ·
[Compiled examples](../Projects/README.md)

To re-assess a retained full-panel run on the frozen always-rejecting control,
run `lake exe workflow_up013_tests --check-shared-vacuity /path/to/run` from `formal/`.
The expected conditional is Valid with Falsified applicability, yielding an
INCONCLUSIVE check.
