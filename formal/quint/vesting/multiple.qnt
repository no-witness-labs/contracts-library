module multiple {
  import ledger.* from "./ledger"
  import lifecycle as rules from "./lifecycle"

  // Three groups: a pair, a different stake credential, and a later schedule.
  pure val early = rules::terms
  pure val late: Terms = {
    ...early, total: 5, start: 3, end: 7, recovery: 9
  }
  pure def at(d: Terms, pool: str, amount: int): Output = {
    address: { payment: script, stake: pool },
    ada: minAda, token: amount, datum: Inline(d)
  }
  pure val pair = at(early, "PoolA", early.total)
  pure val otherStake = at(early, "PoolB", early.total)
  pure val otherDatum = at(late, "PoolA", late.total)
  pure val locks = [pair, pair, otherStake, otherDatum]

  pure val genesis: Ledger = {
    utxos: Map((0, 0) -> wallet(early.locker, 30, 26),
               (0, 1) -> wallet(early.beneficiary, 16, 0)),
    clock: 0, nextId: 1, fees: 0
  }

  var book: Ledger
  var event: str
  var lastLower: int
  var i2: bool

  val live = rules::references(book.utxos, script)
  val ready = book.nextId > locks.length()

  action init = all { book' = genesis, event' = "Fund", lastLower' = 0, i2' = true }

  action unchanged = all {
    book' = book, event' = event, lastLower' = lastLower, i2' = i2,
  }

  pure def wellFunded(out: Output): bool =
    match out.datum {
      | NoDatum => false
      | Inline(d) => rules::validSchedule(d) and d.total >= 0 and out.token >= d.total
    }

  // Fund each lock from the change of the previous transaction.
  action lockNext =
    if (ready) all { false, unchanged }
    else {
      val i = book.nextId - 1
      val ref = if (i == 0) (0, 0) else (i, 1)
      val funds = book.utxos.get(ref)
      val out = locks.nth(i)
      val change = wallet(early.locker, funds.ada - out.ada - 1, funds.token - out.token)
      val tx = {
        inputs: Set(ref), outputs: [out, change], signers: Set(early.locker),
        validFrom: 0, fee: 1
      }
      all {
        wellFunded(out), admissible(book, tx),
        book' = applyTx(book, tx), event' = "Lock", lastLower' = 0, i2' = i2,
      }
    }

  action waitUntil(t: int): bool = all {
    ready, book.clock < t, t <= 10,
    book' = book.with("clock", t), event' = "Wait", lastLower' = lastLower, i2' = i2,
  }

  // Pay the signer the net release and return unused ADA after the fee.
  pure def build(u: Utxos, chosen: Set[Ref], payer: Ref, lower: int, rows: List[Output]): Tx = {
    val inputs = chosen.union(Set(payer))
    val ada = adaIn(u, inputs) - 1 - rows.foldl(0, (s, row) => s + row.ada)
    val tokens = tokenIn(u, inputs) - rows.foldl(0, (s, row) => s + row.token)
    val who = u.get(payer).address.payment
    { inputs: inputs, outputs: rows.append(wallet(who, ada, tokens)),
      signers: Set(who), validFrom: lower, fee: 1 }
  }

  // Check I2 on the actual transaction, independently of claimAllowed and vested.
  // Count output positions, and bound release by cross multiplication.
  pure def preservesI2(u: Utxos, tx: Tx): bool = {
    val spent = tx.inputs.filter(ref => u.get(ref).address.payment == script)
    spent.forall(ref => {
      val input = u.get(ref)
      match input.datum {
        | NoDatum => false
        | Inline(d) => {
          val group = spent.filter(r =>
            u.get(r).address == input.address and u.get(r).datum == Inline(d))
          val elapsed = if (tx.validFrom <= d.start) 0 else tx.validFrom - d.start
          val rows = tx.outputs.select(row =>
            row.address == input.address and row.datum == Inline(d))
          tx.validFrom >= d.end or all {
            rows.length() >= group.size(),
            rows.indices().forall(i =>
              (d.total - rows.nth(i).token) * (d.end - d.start) <= d.total * elapsed),
          }
        }
      }
    })
  }

  action submit(chosen: Set[Ref], lower: int, rows: List[Output], recover: bool): bool =
    if (not(ready) or chosen.size() == 0 or not(chosen.subseteq(live)))
      all { false, unchanged }
    else {
      val who = if (recover) early.locker else early.beneficiary
      nondet payer = rules::references(book.utxos, who).oneOf()
      val tx = build(book.utxos, chosen, payer, lower, rows)
      all {
        // The simulator only builds withdrawals with script rows and wallet change.
        lower >= 0,
        rows.indices().forall(i => rows.nth(i).address.payment == script),
        rows.foldl(0, (s, row) => s + row.token) <= tokenIn(book.utxos, chosen),
        admissible(book, tx),
        chosen.forall(ref => {
          val input = book.utxos.get(ref)
          if (recover) rows.length() == 0 and rules::cancelAllowed(input, tx)
          else rules::claimAllowed(book.utxos, input, tx)
        }),
        book' = applyTx(book, tx),
        event' = if (recover) "Cancel" else "Claim",
        lastLower' = lower,
        i2' = (i2 and (recover or preservesI2(book.utxos, tx))),
      }
    }

  action claim(chosen: Set[Ref], lower: int, rows: List[Output]): bool =
    submit(chosen, lower, rows, false)

  action cancel(chosen: Set[Ref], lower: int): bool =
    submit(chosen, lower, [], true)

  // Check the whole group at inclusion, including untouched siblings.
  def protectedGroup(group: Output): bool =
    match group.datum {
      | NoDatum => false
      | Inline(d) => {
        val members = live.filter(ref => rules::sameGroup(group, book.utxos.get(ref)))
        val original = locks.indices().filter(i => rules::sameGroup(group, locks.nth(i)))
        val elapsed = if (book.clock <= d.start) 0 else book.clock - d.start
        val span = d.end - d.start
        book.clock >= d.end or all {
          members.size() >= original.size(),
          members.forall(ref =>
            (d.total - book.utxos.get(ref).token) * span <= d.total * elapsed),
          (original.size() * d.total - tokenIn(book.utxos, members)) * span
            <= original.size() * d.total * elapsed,
        }
      }
    }

  val invariant = all {
    adaIn(book.utxos, book.utxos.keys()) + book.fees == 46,
    tokenIn(book.utxos, book.utxos.keys()) == 26,
    book.fees == book.nextId - 1,
    i2, lastLower <= book.clock,
    live.forall(ref => locks.indices().exists(i =>
      rules::sameGroup(locks.nth(i), book.utxos.get(ref)))),
    ready implies Set(pair, otherStake, otherDatum).forall(g => protectedGroup(g)),
  }

  // Sample a full withdrawal of the vested portion or leave some for later.
  pure def continueAt(input: Output, t: int, takeAll: bool): List[Output] =
    match input.datum {
      | NoDatum => []
      | Inline(d) => {
        val minimum = d.total - rules::vested(d, t)
        val keep = if (takeAll) minimum else input.token - (input.token - minimum) / 2
        if (keep == 0) [] else [input.with("token", keep)]
      }
    }

  action sample = {
    nondet first = live.oneOf()
    nondet second = live.oneOf()
    nondet takeAll = Set(true, false).oneOf()
    val chosen = Set(first, second)
    val rows = continueAt(book.utxos.get(first), book.clock, takeAll)
      .concat(if (first == second) [] else continueAt(book.utxos.get(second), book.clock, takeAll))
    any { claim(chosen, book.clock, rows), cancel(chosen, book.clock) }
  }

  action step =
    if (not(ready)) lockNext
    else if (live.size() == 0 or book.nextId >= 15)
      unchanged
    else any { waitUntil(book.clock + 1), sample }
}
