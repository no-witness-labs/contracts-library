module history {
  import linked as batch from "./linked"

  // Each position holds a distinct output, even when balances coincide.
  pure val balances = 0.to(3).map(a => 0.to(2).map(b => Map(1 -> a, 2 -> b))).flatten()
  pure val alternatives = 0.to(3).map(n => 1.to(n).setOfMaps(balances)).flatten()

  var tick: int
  var live: int -> (int -> int)

  action init = all {
    tick' = 0,
    live' = batch::initial,
  }

  action claim = {
    nondet t = tick.to(4).oneOf()
    nondet rows = alternatives.oneOf()
    all {
      t < 4 or rows.keys().size() == 0,
      batch::noTopUp(live, rows),
      batch::accepts(live, rows, t),
      tick' = t,
      live' = rows,
    }
  }

  action step = if (tick == 4) all { tick' = tick, live' = live } else claim

  val cumulativeI2 = batch::assets.forall(asset => {
    val original = batch::quantity(batch::initial, asset)
    val paid = original - batch::quantity(live, asset)
    4 * paid <= original * tick
  })
}
