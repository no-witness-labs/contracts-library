module multiple {
  import ledger.* from "./ledger"
  import lifecycle as rules from "./lifecycle"

  // Three groups: a pair, a different stake credential, and a later schedule.
  pure val early = rules::terms
  pure val late: Terms = {
    ...early, totals: Map("A" -> 5), start: 3, end: 7, recovery: 9
  }
  pure def at(d: Terms, pool: str): Output = {
    address: { payment: script, stake: pool },
    ada: minAda, datum: Inline(d),
    tokens: assets.mapBy(a => if (a.in(d.totals.keys())) d.totals.get(a) else 0)
  }
  pure val pair = at(early, "PoolA")
  pure val otherStake = at(early, "PoolB")
  pure val otherDatum = at(late, "PoolA")

  // The first two locks use the same quantities as the linked claim experiment.
  pure val twoEarly = early.with("totals", bundle(3, 2))
  pure val twoLate = late.with("totals", bundle(5, 3))
  pure val twoPair = at(twoEarly, "PoolA")
  pure val twoStake = at(twoEarly, "PoolB")
  pure val twoDatum = at(twoLate, "PoolA")

  pure def genesis(supply: Bundle): Ledger = {
    utxos: Map((0, 0) -> walletWith(early.locker, 30, supply),
               (0, 1) -> wallet(early.beneficiary, 16, 0)),
    clock: 0, nextId: 1, fees: 0
  }

  var locks: List[Output]
  var book: Ledger
  var event: str
  var lastLower: int
  var i2: bool

  val live = rules::references(book.utxos, script)
  val ready = book.nextId > locks.length()

  action fund(deposits: List[Output]): bool = all {
    locks' = deposits, book' = genesis(tokensOut(deposits)),
    event' = "Fund", lastLower' = 0, i2' = true,
  }
  action init = fund([pair, pair, otherStake, otherDatum])
  action initAssets = fund([twoPair, twoPair, twoStake, twoDatum])

  action unchanged = all {
    locks' = locks, book' = book, event' = event, lastLower' = lastLower, i2' = i2,
  }

  pure def wellFunded(out: Output): bool =
    match out.datum {
      | NoDatum => false
      | Inline(d) => all {
        rules::validSchedule(d), rules::validTotals(d),
        d.totals.keys().forall(a => out.tokens.get(a) >= d.totals.get(a)),
      }
    }

  // Fund each lock from the change of the previous transaction.
  action lockNext =
    if (ready) all { false, unchanged }
    else {
      val i = book.nextId - 1
      val ref = if (i == 0) (0, 0) else (i, 1)
      val funds = book.utxos.get(ref)
      val out = locks.nth(i)
      val change = walletWith(early.locker, funds.ada - out.ada - 1,
        subtractBundles(funds.tokens, out.tokens))
      val tx = {
        inputs: Set(ref), outputs: [out, change], signers: Set(early.locker),
        validFrom: 0, fee: 1
      }
      all {
        wellFunded(out), admissible(book, tx),
        locks' = locks, book' = applyTx(book, tx), event' = "Lock", lastLower' = 0, i2' = i2,
      }
    }

  action waitUntil(t: int): bool = all {
    ready, book.clock < t, t <= 10,
    locks' = locks, book' = book.with("clock", t), event' = "Wait", lastLower' = lastLower, i2' = i2,
  }

  // Pay the signer the net release and return unused ADA after the fee.
  pure def build(u: Utxos, chosen: Set[Ref], payer: Ref, lower: int, rows: List[Output]): Tx = {
    val inputs = chosen.union(Set(payer))
    val ada = adaIn(u, inputs) - 1 - rows.foldl(0, (s, row) => s + row.ada)
    val tokens = subtractBundles(tokensIn(u, inputs), tokensOut(rows))
    val who = u.get(payer).address.payment
    { inputs: inputs, outputs: rows.append(walletWith(who, ada, tokens)),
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
            d.totals.keys().forall(a => {
              val total = d.totals.get(a)
              rows.indices().forall(i =>
                (total - rows.nth(i).tokens.get(a)) * (d.end - d.start) <= total * elapsed)
            }),
          }
        }
      }
    })
  }

  action submit(chosen: Set[Ref], lower: int, rows: List[Output], recover: bool): bool =
    if (not(ready) or chosen.size() == 0 or not(chosen.subseteq(live))
        or not(completeBalances(rows)))
      all { false, unchanged }
    else {
      val who = if (recover) early.locker else early.beneficiary
      nondet payer = rules::references(book.utxos, who).oneOf()
      val tx = build(book.utxos, chosen, payer, lower, rows)
      val available = tokensIn(book.utxos, chosen)
      val retained = tokensOut(rows)
      all {
        // The simulator only builds withdrawals with script rows and wallet change.
        lower >= 0,
        rows.indices().forall(i => rows.nth(i).address.payment == script),
        assets.forall(a => retained.get(a) <= available.get(a)),
        admissible(book, tx),
        chosen.forall(ref => {
          val input = book.utxos.get(ref)
          if (recover) rows.length() == 0 and rules::cancelAllowed(input, tx)
          else rules::claimAllowed(book.utxos, input, tx)
        }),
        locks' = locks, book' = applyTx(book, tx),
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
        val held = tokensIn(book.utxos, members)
        book.clock >= d.end or all {
          members.size() >= original.size(),
          d.totals.keys().forall(a => {
            val total = d.totals.get(a)
            val initial = original.size() * total
            all {
              members.forall(ref =>
                (total - book.utxos.get(ref).tokens.get(a)) * span <= total * elapsed),
              (initial - held.get(a)) * span <= initial * elapsed,
            }
          }),
        }
      }
    }

  val invariant = all {
    adaIn(book.utxos, book.utxos.keys()) + book.fees == 46,
    tokensIn(book.utxos, book.utxos.keys()) == tokensOut(locks),
    book.fees == book.nextId - 1,
    i2, lastLower <= book.clock,
    live.forall(ref => locks.indices().exists(i =>
      rules::sameGroup(locks.nth(i), book.utxos.get(ref)))),
    ready implies locks.indices().map(i => locks.nth(i)).forall(g => protectedGroup(g)),
  }

  // For each asset, withdraw all or half of what is currently available.
  pure def continueAt(input: Output, t: int, takeAll: Set[str]): List[Output] =
    match input.datum {
      | NoDatum => []
      | Inline(d) => {
        val keep = assets.mapBy(a => {
          val held = input.tokens.get(a)
          val minimum = if (a.in(d.totals.keys())) rules::remainder(d, a, t) else 0
          if (a.in(takeAll)) minimum else held - (held - minimum) / 2
        })
        if (keep == bundle(0, 0)) [] else [input.with("tokens", keep)]
      }
    }

  action sample = {
    nondet first = live.oneOf()
    nondet second = live.oneOf()
    nondet takeAll = assets.powerset().oneOf()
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
