# UP-001 purpose controls

Run `plutus-upv run --check UP-001` in this directory. The included Plutus V3
blueprint contains three unparameterized Aiken validators. Each validator’s
declared handlers and fallback come from its compiled source.

| Validator | Declared purposes | Expected UP-001 result |
| --- | --- | --- |
| `purpose_mix` | Mint, withdraw | FAIL. An undeclared spend with a present datum accepts. An absent datum rejects. Certifying, voting and proposing also reject. |
| `fallback_only` | None | FAIL. The fallback accepts proposing and rejects the other five purposes. |
| `all_declared` | All six | SKIPPED. Every script purpose has a declared handler. |

Rebuild the blueprint with Aiken `v1.1.21+42babe5` and the locked stdlib
`v3.0.0` from this directory.

```sh
aiken fmt --check
aiken build -D
```
