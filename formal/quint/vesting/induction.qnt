module induction {
  // One arbitrary asset in a batch of identical schedules.
  var total: int
  var duration: int
  var initialCount: int
  var tick: int
  var count: int
  var locked: int

  action init = {
    nondet units = Nat.oneOf()
    nondet span = Nat.oneOf()
    nondet n = Nat.oneOf()
    all {
      span > 0, n > 0,
      total' = units, duration' = span, initialCount' = n,
      tick' = 0, count' = n, locked' = n * units,
    }
  }

  pure def remainder(units: int, span: int, t: int): int =
    units - (units * t) / span

  action advance(keepCount: bool): bool = {
    nondet t = Nat.oneOf()
    nondet n = Nat.oneOf()
    nondet balance = Nat.oneOf()
    all {
      tick <= t, t <= duration,
      balance <= locked,
      if (t == duration) n == 0 and balance == 0
      else all {
        if (keepCount) n >= count else n > 0,
        balance >= n * remainder(total, duration, t),
      },
      total' = total, duration' = duration, initialCount' = initialCount,
      tick' = t, count' = n, locked' = balance,
    }
  }

  action step = advance(true)
  // Control: allow a batch to shrink to one output before full vesting.
  action allowMerge = advance(false)

  // Carry the original multiplicity forward even after a split.
  val inductive = all {
    total.in(Nat), duration.in(Nat), duration > 0,
    initialCount.in(Nat), initialCount > 0,
    tick.in(Nat), tick <= duration,
    count.in(Nat), locked.in(Nat),
    locked <= initialCount * total,
    tick < duration implies count >= initialCount,
    locked >= count * remainder(total, duration, tick),
  }

  val paid = initialCount * total - locked
  val cumulativeI2 = all {
    paid >= 0,
    paid <= initialCount * ((total * tick) / duration),
    paid * duration <= initialCount * total * tick,
  }
}
