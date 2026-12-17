module vesting {
  pure val total = 7
  pure val duration = 4

  var time: int
  var locked: int

  action init = all {
    time' = 0,
    locked' = total,
  }

  pure def vested(t: int): int = total * t / duration

  pure def allowance(t: int, balance: int): int =
    vested(t) - (total - balance)

  // Each tick denotes the finite lower bound of a claim's validity range.
  action claim(accountForHistory: bool): bool = {
    nondet t = time.to(duration).oneOf()
    val available = if (accountForHistory) allowance(t, locked)
                    else if (vested(t) < locked) vested(t) else locked
    nondet amount = 0.to(available).oneOf()
    all {
      time' = t,
      locked' = locked - amount,
    }
  }

  action step = if (locked == 0) all { time' = time, locked' = locked } else claim(true)

  // Negative control: allow earlier withdrawals to count again.
  action withoutHistory = if (locked == 0) all { time' = time, locked' = locked } else claim(false)

  val preservesRemainder = all {
    locked >= 0,
    locked <= total,
    (total - locked) * duration <= total * time,
  }
}
