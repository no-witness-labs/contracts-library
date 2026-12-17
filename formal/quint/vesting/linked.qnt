module linked {
  // Two matching inputs, each originally locked with three A and two B.
  type Rows = int -> (int -> int)
  pure val totals = Map(1 -> 3, 2 -> 2)
  pure val assets = totals.keys()
  pure val initial = 1.to(2).mapBy(i => totals)

  pure def quantity(rows: Rows, asset: int): int =
    rows.keys().fold(0, (sum, i) => sum + rows.get(i).get(asset))

  // Only the two scheduled assets are conserved here. ADA and fees are abstract.
  pure def noTopUp(before: Rows, after: Rows): bool =
    assets.forall(a => quantity(after, a) <= quantity(before, a))

  pure def accepts(before: Rows, after: Rows, tick: int): bool =
    tick == 4 or all {
      after.keys().size() >= before.keys().size(),
      after.keys().forall(i => assets.forall(a =>
        after.get(i).get(a) >= totals.get(a) - totals.get(a) * tick / 4
      )),
    }

  pure val firstBalances = 2.to(3).map(a => 1.to(2).map(b => Map(1 -> a, 2 -> b))).flatten()
  pure val prefixes = 2.to(3).map(n => 1.to(n).setOfMaps(firstBalances)).flatten()
    .filter(rows => noTopUp(initial, rows) and accepts(initial, rows, 2))

  pure val balances = assets.setOfMaps(0.to(2))
  pure val proposals = 0.to(3).map(n => 1.to(n).setOfMaps(balances)).flatten()

  // At full vesting, try only the closing claim with no continuation.
  pure def successors(before: Rows): Set[{tick: int, outputs: Rows, allowed: bool}] =
    proposals.filter(rows => noTopUp(before, rows)).map(rows =>
      (if (rows.keys().size() == 0) Set(2, 3, 4) else Set(2, 3)).map(t => {
        tick: t, outputs: rows, allowed: accepts(before, rows, t),
      })
    ).flatten()

  var chains: Set[{first: Rows, next: Set[{tick: int, outputs: Rows, allowed: bool}]}]
  action init = chains' = prefixes.map(rows => {first: rows, next: successors(rows)})
  action step = chains' = chains

  // Count withdrawals from the original two locks across both claims.
  val cumulativeI2 = chains.forall(chain =>
    chain.next.forall(proposal => proposal.allowed implies
      assets.forall(asset => {
        val original = quantity(initial, asset)
        val paid = original - quantity(proposal.outputs, asset)
        4 * paid <= original * proposal.tick
      })
    )
  )
}
