module multiple_test {
  import multiple.* from "./multiple"
  import ledger as l from "./ledger"

  pure val twins = Set((1, 0), (2, 0))
  pure val firstAndLast = Set((1, 0), (4, 0))
  pure def row(a: int): l::Output = pair.with("tokens", l::bundle(a, 0))
  pure val four = row(4)
  pure val fourB = otherStake.with("tokens", l::bundle(4, 0))
  pure val threeLate = otherDatum.with("tokens", l::bundle(3, 0))

  run funded = init.then(lockNext).then(lockNext).then(lockNext).then(lockNext)
    .expect(all {
      invariant, live.size() == 4, l::tokensIn(book.utxos, live) == l::bundle(26, 0),
      book.utxos.get((4, 1)) == l::wallet("Alice", 18, 0),
      book.utxos.get((0, 1)) == l::wallet("Bob", 16, 0),
    })
  run atThree = funded.then(waitUntil(3))
  run subsetTest = atThree.then(claim(Set((1, 0)), 3, [four]))
    .expect(all {
      invariant, not((1, 0).in(live)), book.utxos.get((5, 0)) == four,
      book.utxos.get((2, 0)) == pair, book.utxos.get((3, 0)) == otherStake,
      book.utxos.get((4, 0)) == otherDatum, book.utxos.get((5, 1)) == l::wallet("Bob", 15, 3),
    })
  run rejoinTest = subsetTest.then(claim(Set((2, 0), (5, 0)), 3, [four, four]))
    .expect(all {
      invariant, book.utxos.get((6, 0)) == four, book.utxos.get((6, 1)) == four,
      l::tokensIn(book.utxos, live) == l::bundle(20, 0),
      book.utxos.get((6, 2)) == l::wallet("Bob", 14, 6),
    })
  run staleBatchTest = subsetTest.then(claim(twins, 3, [four, four]).fail())
  run emptyBatchTest = atThree.then(claim(Set(), 3, []).fail())
  run walletInputTest = atThree.then(claim(Set((4, 1)), 3, []).fail())
  run fifthLockTest = funded.then(lockNext.fail())

  // Each output position counts once, even for byte-for-byte equal rows.
  run batchTest = atThree.then(claim(Set((1, 0), (2, 0), (3, 0), (4, 0)), 3,
      [otherDatum, fourB, four, four]))
    .expect(all {
      invariant, live == Set((5, 0), (5, 1), (5, 2), (5, 3)),
      l::tokensIn(book.utxos, live) == l::bundle(17, 0),
      book.utxos.get((5, 4)) == l::wallet("Bob", 15, 9),
    })
  run distinctStakeTest = atThree.then(claim(Set((1, 0), (3, 0)), 3, [fourB, four]))
    .expect(all {
      invariant, book.utxos.get((2, 0)) == pair,
      l::tokensIn(book.utxos, live) == l::bundle(20, 0),
    })
  run distinctDatumTest = atThree.then(claim(firstAndLast, 3, [four, otherDatum]))
    .expect(invariant and l::tokensIn(book.utxos, live) == l::bundle(23, 0))
  // At least k, not exactly k. Extra matches carry their own obligation next time.
  run extraRowTest = funded.then(waitUntil(4))
    .then(claim(Set((1, 0)), 4, [row(2), row(2)]))
    .expect(invariant and live.size() == 5 and book.utxos.get((2, 0)) == pair)
  run extraRowSpentTest = extraRowTest
    .then(claim(Set((5, 0), (5, 1)), 4, [four]).fail())
  run shortExtraRowTest = funded.then(waitUntil(4))
    .then(claim(Set((1, 0)), 4, [four, row(1)]).fail())
  run oneRowTest = atThree.then(claim(twins, 3, [row(8)]).fail())
  run unevenRowsTest = atThree.then(claim(twins, 3,
    [row(3), row(5)]).fail())
  run wrongStakeTest = atThree.then(claim(Set((1, 0), (3, 0)), 3, [four, four]).fail())
  run wrongDatumTest = atThree.then(claim(firstAndLast, 3, [four, row(5)]).fail())
  run delayedTest = funded.then(waitUntil(5)).then(claim(twins, 3, [four, four]))
    .expect(invariant and lastLower == 3 and book.clock == 5)
  run prematureCloseTest = funded.then(waitUntil(5)).then(claim(twins, 3, []).fail())

  // I2 must detect each violation independently, even if the ledger balances.
  run i2Test = funded.then(waitUntil(5)).expect({
    val u = book.utxos
    val merged = build(u, twins, (0, 1), 3, [row(8)])
    val uneven = build(u, twins, (0, 1), 3, [row(3), row(5)])
    val delayed = build(u, twins, (0, 1), 3, [])
    val balanced = build(u, twins, (0, 1), 3, [four, four])
    all {
      l::admissible(book, merged), not(preservesI2(u, merged)),
      l::admissible(book, uneven), not(preservesI2(u, uneven)),
      l::admissible(book, delayed), not(preservesI2(u, delayed)),
      l::admissible(book, balanced), preservesI2(u, balanced),
    }
  })

  // One input closes at tick 5, another continues until tick 7.
  run mixedTest = rejoinTest.then(waitUntil(5))
    .then(claim(Set((3, 0), (4, 0)), 5, [threeLate]))
    .expect(all {
      invariant, live == Set((6, 0), (6, 1), (7, 0)), book.utxos.get((7, 0)) == threeLate,
      book.utxos.get((7, 1)) == l::wallet("Bob", 15, 15),
    })
    .then(waitUntil(8)).then(cancel(Set((6, 0), (6, 1)), 8))
    .expect(all {
      invariant, live == Set((7, 0)), book.utxos.get((7, 0)) == threeLate,
      book.utxos.get((8, 0)) == l::wallet("Alice", 21, 8),
    })
    .then(claim(Set((7, 0)), 8, []))
    .expect(invariant and live.size() == 0 and book.utxos.get((9, 0)) == l::wallet("Bob", 16, 18))

  run oneRecoveryEarlyTest = funded.then(waitUntil(8)).then(cancel(firstAndLast, 8).fail())
  run laterBoundaryTest = funded.then(waitUntil(10)).then(cancel(firstAndLast, 9).fail())
  run recoveryBatchTest = funded.then(waitUntil(10)).then(cancel(firstAndLast, 10))
    .expect(all {
      invariant, live == Set((2, 0), (3, 0)), book.utxos.get((5, 0)) == l::wallet("Alice", 21, 12),
    })
    .then(claim(Set((2, 0), (3, 0)), 10, []))
    .expect(invariant and live.size() == 0 and book.utxos.get((6, 0)) == l::wallet("Bob", 19, 14))
}
