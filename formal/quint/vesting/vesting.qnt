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

  // Each tick denotes the finite lower bound of a claim's validity range.
  action claim = {
    nondet t = time.to(duration).oneOf()
    nondet amount = 0.to(vested(t) - (total - locked)).oneOf()
    all {
      time' = t,
      locked' = locked - amount,
    }
  }

  action step = if (locked == 0) all { time' = time, locked' = locked } else claim

  val preservesRemainder = all {
    locked >= 0,
    locked <= total,
    (total - locked) * duration <= total * time,
  }
}
