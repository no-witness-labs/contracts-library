use aiken/collection/list
use aiken/crypto.{VerificationKeyHash}
use cardano/transaction.{InlineDatum, OutputReference, Transaction, find_input}

pub type Committee {
  first: VerificationKeyHash,
  second: VerificationKeyHash,
  third: VerificationKeyHash,
}

pub type Action {
  Update
  Ratify
  Rotate { outgoing: VerificationKeyHash, incoming: VerificationKeyHash }
}

validator quorum_certificate {
  spend(
    datum: Option<Committee>,
    action: Action,
    own_ref: OutputReference,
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
      Rotate { outgoing, incoming } -> {
        expect votes == 3
        let members = [first, second, third]
        expect list.has(members, outgoing) && !list.has(members, incoming)
        expect Some(own) = find_input(self.inputs, own_ref)
        expect [successor] =
          list.filter(
            self.outputs,
            fn(output) { output.address == own.output.address },
          )
        expect InlineDatum(raw) = successor.datum
        expect next: Committee = raw
        let replace =
          fn(key) {
            if key == outgoing {
              incoming
            } else {
              key
            }
          }
        next == Committee {
          first: replace(first),
          second: replace(second),
          third: replace(third),
        }
      }
    }
  }

  else(_) {
    fail
  }
}
