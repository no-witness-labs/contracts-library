use cardano/transaction.{OutputReference, Transaction}
use fixture.{KeyDatum}

pub type Action {
  AtMost(Int)
  Pay
}

validator fee_limit {
  spend(
    datum: Option<KeyDatum>,
    action: Action,
    _own_ref: OutputReference,
    self: Transaction,
  ) {
    expect Some(KeyDatum { key: _ }) = datum
    when action is {
      AtMost(limit) -> self.fee <= limit
      Pay -> self.fee > 0
    }
  }

  else(_) {
    fail
  }
}
