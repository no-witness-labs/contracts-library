module ledger {
  type Ref = (int, int)
  type Address = { payment: str, stake: str }

  // Every output records both balances. The datum lists only scheduled assets.
  type Bundle = str -> int
  pure val assets = Set("A", "B")
  pure def bundle(a: int, b: int): Bundle = Map("A" -> a, "B" -> b)

  type Terms = {
    locker: str, beneficiary: str, totals: Bundle,
    start: int, end: int, recovery: int
  }
  type Datum = NoDatum | Inline(Terms)
  type Output = { address: Address, ada: int, tokens: Bundle, datum: Datum }
  type Utxos = Ref -> Output
  type Ledger = { utxos: Utxos, clock: int, nextId: int, fees: int }
  type Tx = {
    inputs: Set[Ref], outputs: List[Output], signers: Set[str],
    validFrom: int, fee: int
  }

  // One unit of ADA denotes one million lovelace in this finite example.
  pure val minAda = 2
  pure val script = "vesting"

  pure def walletWith(owner: str, ada: int, tokens: Bundle): Output = {
    address: { payment: owner, stake: "" }, ada: ada, tokens: tokens, datum: NoDatum
  }

  pure def wallet(owner: str, ada: int, amount: int): Output =
    walletWith(owner, ada, bundle(amount, 0))

  pure def adaIn(u: Utxos, refs: Set[Ref]): int =
    refs.fold(0, (sum, ref) => sum + u.get(ref).ada)

  pure def tokensIn(u: Utxos, refs: Set[Ref]): Bundle =
    assets.mapBy(a => refs.fold(0, (sum, ref) => sum + u.get(ref).tokens.get(a)))

  pure def tokensOut(rows: List[Output]): Bundle =
    assets.mapBy(a => rows.foldl(0, (sum, row) => sum + row.tokens.get(a)))

  pure def subtractBundles(x: Bundle, y: Bundle): Bundle =
    assets.mapBy(a => x.get(a) - y.get(a))

  pure def completeBalances(rows: List[Output]): bool =
    rows.indices().forall(i => rows.nth(i).tokens.keys() == assets)

  // Check references before resolving them. A script spend also requires
  // the contract predicate at the call site.
  pure def admissible(l: Ledger, tx: Tx): bool =
    if (not(tx.inputs.subseteq(l.utxos.keys())) or
        tx.inputs.exists(r => l.utxos.get(r).tokens.keys() != assets) or
        not(completeBalances(tx.outputs))) false
    else all {
      tx.inputs.size() > 0,
      tx.fee > 0,
      tx.validFrom <= l.clock,
      tx.inputs.forall(ref => {
        val payment = l.utxos.get(ref).address.payment
        payment == script or payment.in(tx.signers)
      }),
      tx.outputs.indices().forall(i => {
        val o = tx.outputs.nth(i)
        all {
          o.ada >= minAda, assets.forall(a => o.tokens.get(a) >= 0),
          not((l.nextId, i).in(l.utxos.keys())),
        }
      }),
      adaIn(l.utxos, tx.inputs) == tx.outputs.foldl(tx.fee, (sum, o) => sum + o.ada),
      tokensIn(l.utxos, tx.inputs) == tokensOut(tx.outputs),
    }

  // Call only after both ledger and contract checks succeed.
  pure def applyTx(l: Ledger, tx: Tx): Ledger = {
    val retained = l.utxos.keys().exclude(tx.inputs).mapBy(ref => l.utxos.get(ref))
    val updated = tx.outputs.indices().fold(retained,
      (u, i) => u.put((l.nextId, i), tx.outputs.nth(i)))
    { ...l, utxos: updated, nextId: l.nextId + 1, fees: l.fees + tx.fee }
  }
}
