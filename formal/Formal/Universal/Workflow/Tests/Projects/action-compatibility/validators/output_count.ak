use aiken/collection/list
use cardano/transaction.{OutputReference, Transaction}
use fixture.{KeyDatum}

pub type Action {
  Single
  Split
}

validator output_count {
  spend(
    datum: Option<KeyDatum>,
    action: Action,
    _own_ref: OutputReference,
    self: Transaction,
  ) {
    expect Some(KeyDatum { key: _ }) = datum
    let count = list.length(self.outputs)
    when action is {
      Single -> count == 1
      Split -> count == 2
    }
  }

  else(_) {
    fail
  }
}
