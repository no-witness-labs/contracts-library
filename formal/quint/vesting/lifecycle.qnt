module lifecycle {
  import ledger.* from "./ledger"

  pure val terms: Terms = {
    locker: "Alice", beneficiary: "Bob", total: 7,
    start: 1, end: 5, recovery: 7
  }
  pure val address: Address = { payment: script, stake: "PoolA" }
  pure val genesis: Ledger = {
    utxos: Map((0, 0) -> wallet(terms.locker, 12, 7),
               (0, 1) -> wallet(terms.beneficiary, 10, 0)),
    clock: 0, nextId: 1, fees: 0
  }

  var book: Ledger
  var event: str
  // Keep the lower bound of the last confirmed transaction across clock advances.
  var lastLower: int

  pure def validSchedule(d: Terms): bool =
    d.start < d.end and d.end < d.recovery

  pure def vested(d: Terms, t: int): int =
    if (t <= d.start) 0
    else if (t >= d.end) d.total
    else d.total * (t - d.start) / (d.end - d.start)

  pure def held(units: int): Output =
    { address: address, ada: minAda, token: units, datum: Inline(terms) }

  pure def references(u: Utxos, payment: str): Set[Ref] =
    u.keys().filter(ref => u.get(ref).address.payment == payment)

  val live = references(book.utxos, script)

  // Off-chain lock construction. The creation transaction spends only a wallet input.
  pure val deposit: Tx = {
    inputs: Set((0, 0)), signers: Set(terms.locker), validFrom: 0, fee: 1,
    outputs: [held(terms.total), wallet(terms.locker, 12 - minAda - 1, 0)]
  }

  pure def sameGroup(x: Output, y: Output): bool =
    x.address == y.address and x.datum == y.datum

  // The caller resolves every input before checking each spending purpose.
  pure def claimAllowed(u: Utxos, input: Output, tx: Tx): bool =
    match input.datum {
      | NoDatum => false
      | Inline(d) => {
        val spent = tx.inputs.filter(ref => sameGroup(u.get(ref), input))
        val matches = tx.outputs.indices().filter(i => sameGroup(tx.outputs.nth(i), input))
        all {
          d.start < d.end,
          d.total >= 0,
          d.beneficiary.in(tx.signers),
          tx.validFrom >= d.end or all {
            matches.size() >= spent.size(),
            matches.forall(i => tx.outputs.nth(i).token >= d.total - vested(d, tx.validFrom)),
          },
        }
      }
    }

  pure def cancelAllowed(input: Output, tx: Tx): bool =
    match input.datum {
      | NoDatum => false
      | Inline(d) => all {
        validSchedule(d), d.locker.in(tx.signers), tx.validFrom > d.recovery,
      }
    }

  // This simulator sends change and released tokens to the signing wallet.
  pure def spend(u: Utxos, ref: Ref, payer: Ref, lower: int, amount: int): Tx = {
    val input = u.get(ref)
    val funds = u.get(payer)
    val remaining = input.token - amount
    val change = funds.ada - 1 + (if (remaining == 0) input.ada else 0)
    val payout = wallet(funds.address.payment, change, funds.token + amount)
    val outputs = if (remaining == 0) [payout]
                  else [input.with("token", remaining), payout]
    { inputs: Set(ref, payer), outputs: outputs,
      signers: Set(funds.address.payment), validFrom: lower, fee: 1 }
  }

  action init = all { book' = genesis, event' = "Fund", lastLower' = 0 }

  action lock = all {
    book.nextId == 1,
    validSchedule(terms),
    admissible(book, deposit),
    book' = applyTx(book, deposit),
    event' = "Lock", lastLower' = deposit.validFrom,
  }

  action waitUntil(t: int): bool = all {
    book.clock < t, t <= 8,
    book' = book.with("clock", t), event' = "Wait", lastLower' = lastLower,
  }

  action withdraw(ref: Ref, payer: Ref, lower: int, amount: int, recover: bool): bool =
    if (not(ref.in(live)) or not(payer.in(book.utxos.keys())))
      all { false, book' = book, event' = event, lastLower' = lastLower }
    else {
      val input = book.utxos.get(ref)
      val tx = spend(book.utxos, ref, payer, lower, amount)
      all {
        book.utxos.get(payer).address.payment != script,
        lower >= 0,
        amount >= 0, amount <= input.token,
        admissible(book, tx),
        if (recover) amount == input.token and cancelAllowed(input, tx)
        else claimAllowed(book.utxos, input, tx),
        book' = applyTx(book, tx),
        lastLower' = tx.validFrom,
        event' = if (recover) "Cancel" else "Claim",
      }
    }

  action claim(lower: int, amount: int): bool = {
    nondet ref = live.oneOf()
    nondet payer = references(book.utxos, terms.beneficiary).oneOf()
    withdraw(ref, payer, lower, amount, false)
  }

  action cancel(lower: int): bool = {
    nondet ref = live.oneOf()
    nondet payer = references(book.utxos, terms.locker).oneOf()
    withdraw(ref, payer, lower, book.utxos.get(ref).token, true)
  }

  val locked = tokenIn(book.utxos, live)
  val paid = tokenIn(book.utxos, references(book.utxos, terms.beneficiary))
  val returned = tokenIn(book.utxos, references(book.utxos, terms.locker))

  val conserved = all {
    adaIn(book.utxos, book.utxos.keys()) + book.fees == 22,
    tokenIn(book.utxos, book.utxos.keys()) == 7,
  }

  val wellFormed = all {
    live.size() <= 1,
    live.forall(ref => book.utxos.get(ref) == held(locked)),
    book.utxos.keys().forall(ref => ref._1 < book.nextId),
    book.fees == book.nextId - 1,
  }

  val onSchedule = all {
    lastLower <= book.clock,
    event == "Claim" implies
      paid * (terms.end - terms.start) <=
        terms.total * (if (lastLower < terms.start) 0 else lastLower - terms.start),
    event == "Cancel" implies lastLower > terms.recovery,
    paid <= vested(terms, book.clock),
    book.nextId > 1 and book.clock <= terms.recovery implies returned == 0,
  }

  val invariant = all { conserved, wellFormed, onSchedule }

  // Stop after closure or eight transactions, including the lock.
  action step =
    if (book.nextId == 1) lock
    else if (live.size() == 0 or book.nextId >= 9)
      all { book' = book, event' = event, lastLower' = lastLower }
    else any {
      waitUntil(book.clock + 1),
      {
        nondet lower = 0.to(book.clock).oneOf()
        nondet amount = 0.to(locked).oneOf()
        claim(lower, amount)
      },
      cancel(book.clock),
    }
}
