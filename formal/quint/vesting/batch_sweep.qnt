module batch_sweep {
  import batch as model from "./batch"

  // Positions distinguish equal-valued outputs. Enumerate all orders.
  pure def atSize(n) =
    1.to(n).setOfMaps(model::balances).map(rows =>
      1.to(model::maxInputs).map(k => {
        inputs: k,
        outputs: rows,
        allowed: model::enough(k, rows) and model::coversRemainders(rows),
      })
    ).flatten()

  var cases: Set[{ inputs: int, outputs: int -> (int -> int), allowed: bool }]
  action init = cases' = 0.to(model::maxOutputs).map(n => atSize(n)).flatten()
  action step = cases' = cases
}
