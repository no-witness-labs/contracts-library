module lifecycle_test {
  import lifecycle.* from "./lifecycle"
  import ledger as l from "./ledger"

  run lockTest = init.then(lock).expect(all {
    invariant, book.nextId == 2, book.fees == 1,
    book.utxos.get((1, 0)) == held(7),
    book.utxos.get((1, 1)) == l::wallet("Alice", 9, 0),
    book.utxos.get((0, 1)) == l::wallet("Bob", 10, 0),
  })

  run partial = init.then(lock).then(waitUntil(3)).then(claim(3, 2))
    .expect(all {
      invariant, locked == 5, paid == 2,
      book.utxos.get((2, 0)) == held(5),
      book.utxos.get((2, 1)) == l::wallet("Bob", 9, 2),
      not((1, 0).in(book.utxos.keys())),
    })

  run repeatTest = partial.then(claim(3, 1))
    .expect(invariant and locked == 4 and paid == 3 and book.fees == 3)
  run fullTest = repeatTest.then(waitUntil(5)).then(claim(5, 4))
    .expect(all {
      invariant, live.size() == 0, paid == 7, returned == 0,
      book.utxos.get((4, 0)) == l::wallet("Bob", 9, 7),
    })

  run expiryTest = partial.then(waitUntil(5)).expect(locked == 5 and paid == 2)
  // Reuse the same five-token output at each boundary.
  run closeAtEndTest = expiryTest.then(claim(5, 5))
    .expect(invariant and live.size() == 0 and paid == 7 and returned == 0)
  run claimAtRecoveryTest = partial.then(waitUntil(7)).then(claim(7, 5))
    .expect(invariant and live.size() == 0 and paid == 7 and returned == 0)
  run waitPastRecoveryTest = partial.then(waitUntil(8))
    .expect(invariant and book.utxos.get((2, 0)) == held(5) and returned == 0)
  run recoveryTest = waitPastRecoveryTest.then(cancel(8))
    .expect(all {
      invariant, live.size() == 0, paid == 2, returned == 5,
      book.utxos.get((3, 0)) == l::wallet("Alice", 10, 5),
    })
  run lateClaimTest = waitPastRecoveryTest.then(claim(8, 5))
    .expect(invariant and live.size() == 0 and paid == 7 and returned == 0)

  run delayedInclusionTest = init.then(lock).then(waitUntil(5)).then(claim(3, 3))
    .expect(invariant and locked == 4 and lastLower == 3 and book.clock == 5)
  run afterRecoveryTest = recoveryTest.then(withdraw((2, 0), (2, 1), 8, 5, false).fail())
  run afterLateClaimTest = lateClaimTest.then(withdraw((2, 0), (1, 1), 8, 5, true).fail())
  run recoveryBoundaryTest = partial.then(waitUntil(7)).then(cancel(7).fail())
  run earlyLowerBoundTest = partial.then(waitUntil(8)).then(cancel(7).fail())
  run earlierClaimTimeTest = init.then(lock).then(waitUntil(5)).then(claim(3, 4).fail())
  run repeatedWithdrawalTest = partial.then(claim(3, 2).fail())
  run zeroBeforeStartTest = init.then(lock).then(claim(0, 0))
    .expect(invariant and locked == 7 and paid == 0)
  run beforeStartTest = init.then(lock).then(claim(0, 1).fail())
  run atStartTest = init.then(lock).then(waitUntil(1)).then(claim(1, 0))
    .expect(invariant and paid == 0 and locked == 7)
  run staleReferenceTest = partial.then(withdraw((1, 0), (2, 1), 3, 1, false).fail())
  run claimSignerTest = partial.then(withdraw((2, 0), (1, 1), 3, 1, false).fail())
  run cancelSignerTest = partial.then(waitUntil(8)).then(withdraw((2, 0), (2, 1), 8, 5, true).fail())
}
