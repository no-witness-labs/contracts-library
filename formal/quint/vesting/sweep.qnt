module sweep {
  import vesting as schedule from "./vesting"

  // Every live balance at t can be reached by a single claim at t.
  // Try every withdrawal, including amounts the schedule forbids.
  pure def candidatesAt(t) =
    1.to(schedule::total)
      .filter(balance => schedule::allowance(t, balance) >= 0)
      .map(balance => 0.to(balance).map(amount => {
        tick: t,
        previous: balance,
        remaining: balance - amount,
        allowed: amount <= schedule::allowance(t, balance),
      }))
      .flatten()

  var cases: Set[{tick: int, previous: int, remaining: int, allowed: bool}]

  action init = cases' = 0.to(schedule::duration).map(t => candidatesAt(t)).flatten()
  action step = cases' = cases
}
