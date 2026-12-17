# UP-000 workflow scenario

The native catalogue generates one acceptance-existence check on TxM-016 for
each admitted program. The automated scenario checks the original reference
vesting program, the compiled `never_accept` negative control and a mint-only
target. The first must PASS, the second must FAIL and the mint-only entry must
skip at model admission. A timeout or an engine error fails the test suite.

From `formal/`, run:

```sh
lake exe workflow_up000_tests
lake exe workflow_declarative_up000_tests
```

The declarative unit suite checks all eight example actions separately. The
workflow scenario retains the submitted program and binding, generated sources,
individual solver observations and assessed result. In a public run use the
printed `Review` or `Index` path and look for `UP-000-v1-TxM-016`.
[Scope and model](../../../Properties/UP000/README.md) · [Four runnable examples](../Projects/README.md)
