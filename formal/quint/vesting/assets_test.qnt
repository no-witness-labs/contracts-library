module assets_test {
  import multiple.* from "./multiple"
  import ledger as l from "./ledger"
  import lifecycle as r from "./lifecycle"

  pure val twins = Set((1, 0), (2, 0))
  pure def row(a: int, b: int): l::Output =
    twoPair.with("tokens", l::bundle(a, b))

  run funded = initAssets.then(lockNext).then(lockNext).then(lockNext).then(lockNext)
    .expect(all {
      invariant, l::tokensIn(book.utxos, live) == l::bundle(14, 9),
      book.utxos.get((4, 1)) == l::wallet("Alice", 18, 0),
    })
  run halfway = funded.then(waitUntil(3))

  // Each lock vests 3 A and 2 B over four ticks. At tick 3 each needs 2 A and 1 B.
  run pairTest = halfway.then(claim(twins, 3, [row(2, 1), row(2, 1)]))
    .expect(all {
      invariant, l::tokensIn(book.utxos, live) == l::bundle(12, 7),
      book.utxos.get((5, 2)) == l::walletWith("Bob", 15, l::bundle(2, 2)),
      book.utxos.get((3, 0)) == twoStake, book.utxos.get((4, 0)) == twoDatum,
    })
  run nextTickTest = pairTest.then(waitUntil(4))
    .then(claim(Set((5, 0), (5, 1)), 4, [row(1, 1), row(1, 1)]))
    .expect(all {
      invariant, l::tokensIn(book.utxos, live) == l::bundle(10, 7),
      book.utxos.get((6, 2)) == l::walletWith("Bob", 14, l::bundle(4, 2)),
    })
  run closePairTest = nextTickTest.then(waitUntil(5))
    .then(claim(Set((6, 0), (6, 1)), 5, []))
    .expect(all {
      invariant, live == Set((3, 0), (4, 0)),
      book.utxos.get((7, 0)) == l::walletWith("Bob", 17, l::bundle(6, 4)),
    })

  run assetsMixedTest = closePairTest
    .then(claim(Set((3, 0), (4, 0)), 5, [twoDatum.with("tokens", l::bundle(3, 2))]))
    .expect(all {
      invariant, live == Set((8, 0)), l::tokensIn(book.utxos, live) == l::bundle(3, 2),
      book.utxos.get((8, 1)) == l::walletWith("Bob", 18, l::bundle(11, 7)),
    })
    .then(waitUntil(10)).then(cancel(Set((8, 0)), 10))
    .expect(all {
      invariant, live.size() == 0,
      book.utxos.get((9, 0)) == l::walletWith("Alice", 19, l::bundle(3, 2)),
    })

  run assetsBatchTest = halfway.then(claim(Set((1, 0), (2, 0), (3, 0), (4, 0)), 3,
      [twoDatum, row(2, 1), twoStake.with("tokens", l::bundle(2, 1)), row(2, 1)]))
    .expect(all {
      invariant, l::tokensIn(book.utxos, live) == l::bundle(11, 6),
      book.utxos.get((5, 4)) == l::walletWith("Bob", 15, l::bundle(3, 3)),
    })

  run separateClaimsTest = halfway.then(claim(Set((1, 0)), 3, [row(2, 2)]))
    .expect(invariant and book.utxos.get((5, 1)) == l::walletWith("Bob", 15, l::bundle(1, 0)))
    .then(claim(Set((5, 0)), 3, [row(2, 1)]))
    .expect(all {
      invariant, book.utxos.get((2, 0)) == twoPair,
      book.utxos.get((6, 1)) == l::walletWith("Bob", 14, l::bundle(1, 1)),
    })

  var cases: Set[{ tx: l::Tx, allowed: bool }]

  // A failed action leaves no transaction in the ledger. Keep its proposal for replay.
  action rejected(refs: Set[l::Ref], payer: l::Ref, rows: List[l::Output]): bool = {
    val tx = build(book.utxos, refs, payer, 3, rows)
    all {
      l::admissible(book, tx), not(preservesI2(book.utxos, tx)),
      refs.forall(ref => not(r::claimAllowed(book.utxos, book.utxos.get(ref), tx))),
      claim(refs, 3, rows).fail(), cases' = Set({ tx: tx, allowed: false }),
    }
  }

  run shortATest = halfway.then(claim(twins, 3, [row(1, 1), row(3, 1)]).fail())
  run shortBTest = halfway.then(claim(twins, 3, [row(2, 0), row(2, 2)]).fail())
  run swappedTest = halfway.then(claim(twins, 3, [row(1, 2), row(3, 0)]).fail())
  run repeatedBTest = all { pairTest, cases' = Set() }
    .then(rejected(Set((5, 0)), (5, 2), [row(2, 0)]))
  run delayedTest = all { funded.then(waitUntil(5)), cases' = Set() }
    .then(rejected(twins, (0, 1), [row(2, 0), row(2, 2)]))
  run incompleteRowTest = halfway.then(claim(Set((1, 0)), 3,
    [twoPair.with("tokens", Map("A" -> 3))]).fail())
  run underfundedTest = assert(not(wellFunded(row(3, 1))))
  run changedTermsTest = all { halfway, cases' = Set() }
    .then(rejected(Set((1, 0)), (0, 1),
      [row(2, 1).with("datum", l::Inline(twoEarly.with("totals", l::bundle(3, 1))))]))

  // Enumerate ordered output positions. The wallet gets exactly the balance left over.
  pure def splits(n: int): Set[(int, int)] =
    0.to(n).map(x => 0.to(n - x).map(y => (x, y))).flatten()

  def distributions = {
    val rows = splits(6).map(a => splits(4).map(b =>
      [row(a._1, b._1), row(a._2, b._2)])).flatten()
    rows.map(xs => {
      val tx = build(book.utxos, twins, (0, 1), 3, xs)
      val allowed = xs.indices().forall(i => {
        val value = xs.nth(i).tokens
        value.get("A") >= 2 and value.get("B") >= 1
      })
      { tx: tx, allowed: allowed }
    })
  }

  run distributionsTest = all { halfway, cases' = Set() }
    .then(all { unchanged, cases' = distributions })
    .expect(all {
      cases.size() == 420, cases.filter(c => c.allowed).size() == 36,
      cases.forall(c => {
        val u = book.utxos
        all {
          l::admissible(book, c.tx),
          twins.forall(ref => r::claimAllowed(u, u.get(ref), c.tx) == c.allowed),
          preservesI2(u, c.tx) == c.allowed,
        }
      }),
    })
}
