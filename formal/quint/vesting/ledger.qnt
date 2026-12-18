module ledger {
  type Ref = (int, int)
  type Address = { payment: str, stake: str }
  type Terms = {
    locker: str, beneficiary: str, total: int,
    start: int, end: int, recovery: int
  }
  type Datum = NoDatum | Inline(Terms)
  type Output = { address: Address, ada: int, token: int, datum: Datum }
  type Utxos = Ref -> Output
  type Ledger = { utxos: Utxos, clock: int, nextId: int, fees: int }
  type Tx = {
    inputs: Set[Ref], outputs: List[Output], signers: Set[str],
    validFrom: int, fee: int
  }

  // One unit of ADA denotes one million lovelace in this finite example.
  pure val minAda = 2
  pure val script = "vesting"

  pure def wallet(owner: str, ada: int, token: int): Output = {
    address: { payment: owner, stake: "" }, ada: ada, token: token, datum: NoDatum
  }

  pure def adaIn(u: Utxos, refs: Set[Ref]): int =
    refs.fold(0, (sum, ref) => sum + u.get(ref).ada)

  pure def tokenIn(u: Utxos, refs: Set[Ref]): int =
    refs.fold(0, (sum, ref) => sum + u.get(ref).token)

  // Check references before resolving them. A script spend also requires
  // the contract predicate at the call site.
  pure def admissible(l: Ledger, tx: Tx): bool =
    if (not(tx.inputs.subseteq(l.utxos.keys()))) false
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
        o.ada >= minAda and o.token >= 0 and not((l.nextId, i).in(l.utxos.keys()))
      }),
      adaIn(l.utxos, tx.inputs) == tx.outputs.foldl(tx.fee, (sum, o) => sum + o.ada),
      tokenIn(l.utxos, tx.inputs) == tx.outputs.foldl(0, (sum, o) => sum + o.token),
    }

  // Call only after both ledger and contract checks succeed.
  pure def applyTx(l: Ledger, tx: Tx): Ledger = {
    val retained = l.utxos.keys().exclude(tx.inputs).mapBy(ref => l.utxos.get(ref))
    val updated = tx.outputs.indices().fold(retained,
      (u, i) => u.put((l.nextId, i), tx.outputs.nth(i)))
    { ...l, utxos: updated, nextId: l.nextId + 1, fees: l.fees + tx.fee }
  }
}
