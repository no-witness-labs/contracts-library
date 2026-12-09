use aiken/collection/list
use aiken/crypto.{VerificationKeyHash}
use cardano/transaction.{OutputReference, Transaction}

pub type Committee {
  first: VerificationKeyHash,
  second: VerificationKeyHash,
  third: VerificationKeyHash,
}

pub type Action {
  Update
  Ratify
}

validator quorum_certificate {
  spend(
    datum: Option<Committee>,
    action: Action,
    _own_ref: OutputReference,
    self: Transaction,
  ) {
    expect Some(Committee { first, second, third }) = datum
    expect first != second && second != third && first != third
    let votes =
      list.count(
        [first, second, third],
        fn(member) { list.has(self.extra_signatories, member) },
      )
    when action is {
      Update -> votes >= 2
      Ratify -> votes == 3
    }
  }

  else(_) {
    fail
  }
}
