# UP-004 workflow scenario

The workflow generates one bounded rejection-existence job on TxM-016 for
each admitted spending program. It uses the original reference vesting artifact
for an accepted/rejected pair and the permissive compiled vault as a negative
control. It also checks unsupported admission and timeout handling.
The public run retains its generated code, target, model, diagnostic route
and assessed obligation under `UP-004-v1-TxM-016`.

From `formal/` run:

```sh
lake exe workflow_declarative_up004_tests
lake exe workflow_up004_tests
```

To repeat the public check, enter a [built validator example](../Projects/README.md)
and run `plutus-upv run --check UP-004`.
[Property and limits](../../../Properties/UP004/README.md)
