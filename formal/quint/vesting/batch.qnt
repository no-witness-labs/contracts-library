module batch {
  // One group of inputs and outputs sharing a full address and inline datum.
  pure val maxInputs = 3
  pure val maxOutputs = 4
  pure val totals = Map(1 -> 3, 2 -> 1)
  pure val assets = totals.keys()
  pure val balances = assets.setOfMaps(0.to(2))

  var inputs: int
  var outputs: int -> (int -> int)

  // Enumerate candidate partial claims halfway through the schedule.
  action init = {
    nondet k = 1.to(maxInputs).oneOf()
    nondet n = 0.to(maxOutputs).oneOf()
    nondet rows = 1.to(n).setOfMaps(balances).oneOf()
    all { inputs' = k, outputs' = rows }
  }

  // Each initial state is a complete candidate transaction.
  action step = all { inputs' = inputs, outputs' = outputs }

  val positions = outputs.keys()
  pure def required(asset: int): int =
    totals.get(asset) - totals.get(asset) / 2

  pure def enough(k, rows) = rows.keys().size() >= k
  pure def coversRemainders(rows) = rows.keys().forall(i =>
    assets.forall(a => rows.get(i).get(a) >= required(a)))

  val enoughOutputs = enough(inputs, outputs)
  val funded = coversRemainders(outputs)

  // Sum over positions so two identical outputs both contribute.
  def retained(asset: int): int =
    positions.fold(0, (sum, i) => sum + outputs.get(i).get(asset))

  val aggregate = assets.forall(a => retained(a) >= inputs * ((totals.get(a) + 1) / 2))
  val preservation = (enoughOutputs and funded) implies aggregate

  // Deliberately stronger claims for testing the limits of each rule.
  val countAlone = enoughOutputs implies aggregate
  val fundingAlone = (funded and positions.size() > 0) implies aggregate
  val aggregateAlone = (aggregate and enoughOutputs) implies funded
}
