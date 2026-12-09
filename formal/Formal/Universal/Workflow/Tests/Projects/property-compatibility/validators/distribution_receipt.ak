use aiken/crypto.{VerificationKeyHash}
use cardano/address.{VerificationKey}
use cardano/assets
use cardano/transaction.{Output, OutputReference, Transaction}

pub type Recipients {
  primary: VerificationKeyHash,
  secondary: VerificationKeyHash,
}

pub type Action {
  Indexed
  Unordered
}

fn pays(output: Output, recipient: VerificationKeyHash, amount: Int) -> Bool {
  output.address.payment_credential == VerificationKey(recipient) && assets.lovelace_of(
    output.value,
  ) == amount
}

validator distribution_receipt {
  spend(
    datum: Option<Recipients>,
    action: Action,
    _own_ref: OutputReference,
    self: Transaction,
  ) {
    expect Some(Recipients { primary, secondary }) = datum
    expect primary != secondary
    expect [first, second] = self.outputs
    let in_order =
      pays(first, primary, 3_000_000) && pays(second, secondary, 2_000_000)
    when action is {
      Indexed -> in_order
      Unordered ->
        in_order || pays(first, secondary, 2_000_000) && pays(
          second,
          primary,
          3_000_000,
        )
    }
  }

  else(_) {
    fail
  }
}
