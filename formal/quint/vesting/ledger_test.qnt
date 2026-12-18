module ledger_test {
  import ledger.* from "./ledger"

  pure val funding = wallet("Alice", 7, 4)
  pure val untouched = wallet("Bob", 2, 0)
  pure val initial: Ledger = {
    utxos: Map((0, 0) -> funding, (0, 1) -> untouched),
    clock: 1, nextId: 1, fees: 0
  }
  pure val half = wallet("Alice", 3, 2)
  pure val split: Tx = {
    inputs: Set((0, 0)), outputs: [half, half], signers: Set("Alice"),
    validFrom: 1, fee: 1
  }
  pure val after = applyTx(initial, split)

  run distinctReferencesTest = assert(all {
    admissible(initial, split),
    after.utxos == Map((0, 1) -> untouched, (1, 0) -> half, (1, 1) -> half),
    after.fees == 1, after.nextId == 2, after.clock == 1,
  })

  run spentReferenceTest = assert(not(admissible(after, split)))
  run staleIdTest = assert(not(admissible(initial.with("nextId", 0), split)))
  run futureBoundTest = assert(not(admissible(initial, split.with("validFrom", 2))))
  run walletSignatureTest = assert(not(admissible(initial, split.with("signers", Set("Bob")))))
  run adaConservationTest = assert(not(admissible(initial, split.with("fee", 2))))
  run tokenConservationTest = assert(not(admissible(initial,
    split.with("outputs", [half, half.with("tokens", bundle(1, 0))]))))
  run transferTest = assert(admissible(
    initial.with("utxos", initial.utxos.put((0, 0), walletWith("Alice", 7, bundle(4, 2)))),
    split.with("outputs", [half, walletWith("Bob", 3, bundle(2, 2))])))
  run assetSubstitutionTest = assert(not(admissible(initial,
    split.with("outputs", [half, walletWith("Bob", 3, bundle(1, 1))]))))
  run negativeBalanceTest = assert(not(admissible(initial, split.with("outputs",
    [walletWith("Alice", 3, bundle(2, -1)), walletWith("Bob", 3, bundle(2, 1))]))))
  run missingBalanceTest = assert(not(admissible(initial,
    split.with("outputs", [half, half.with("tokens", Map("A" -> 2))]))))
  run minimumAdaTest = assert(not(admissible(initial,
    split.with("outputs", [half.with("ada", 1), half.with("ada", 5)]))))
}
