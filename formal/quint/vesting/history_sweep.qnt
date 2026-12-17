module history_sweep {
  import history as model from "./history"
  import linked as batch from "./linked"

  // C4 depends on the number of live inputs. Their balances separately
  // constrain which proposals are possible without adding either asset.
  pure def outcomes(rows, k) = {
    val before = 1.to(k).mapBy(i => batch::totals)
    range(0, 4).foldl(List(), (labels, t) => labels.append(batch::accepts(before, rows, t)))
  }

  var table: Set[{outputs: int -> (int -> int), two: List[bool], three: List[bool]}]
  var closes: bool

  action init = all {
    table' = model::alternatives.map(rows => {
      outputs: rows,
      two: outcomes(rows, 2),
      three: outcomes(rows, 3),
    }),
    closes' = 2.to(3).forall(k => batch::accepts(1.to(k).mapBy(i => batch::totals), Map(), 4)),
  }
  action step = all { table' = table, closes' = closes }
}
