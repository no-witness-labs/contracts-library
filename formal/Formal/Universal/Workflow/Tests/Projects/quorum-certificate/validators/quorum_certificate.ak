use aiken/collection/list
use aiken/crypto.{VerificationKeyHash}
use cardano/address
use cardano/assets
use cardano/transaction.{
  InlineDatum, Input, Output, OutputReference, Transaction, find_input,
}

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
        expect list.has(self.extra_signatories, incoming)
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

const committee =
  Committee {
    first: #"11111111111111111111111111111111111111111111111111111111",
    second: #"22222222222222222222222222222222222222222222222222222222",
    third: #"33333333333333333333333333333333333333333333333333333333",
  }

const nominee = #"44444444444444444444444444444444444444444444444444444444"

const unrelated = #"55555555555555555555555555555555555555555555555555555555"

fn rotate_with(signers: List<VerificationKeyHash>) -> Bool {
  let own_ref = OutputReference(transaction.placeholder.id, 0)
  let own_output =
    Output {
      address: address.from_script(
        #"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
      ),
      value: assets.from_lovelace(2_000_000),
      datum: InlineDatum(committee),
      reference_script: None,
    }
  let successor = Committee { ..committee, second: nominee }
  let tx =
    Transaction {
      ..transaction.placeholder,
      inputs: [Input(own_ref, own_output)],
      outputs: [Output { ..own_output, datum: InlineDatum(successor) }],
      extra_signatories: signers,
    }
  quorum_certificate.spend(
    Some(committee),
    Rotate { outgoing: committee.second, incoming: nominee },
    own_ref,
    tx,
  )
}

test rotate_with_current_members_and_nominee() {
  rotate_with([committee.first, committee.second, committee.third, nominee])
}

test rotate_without_nominee_consent() fail {
  rotate_with([committee.first, committee.second, committee.third])
}

test unrelated_signer_cannot_consent_for_nominee() fail {
  rotate_with([committee.first, committee.second, committee.third, unrelated])
}

test nominee_cannot_consent_for_outgoing_member() fail {
  rotate_with([committee.first, nominee, committee.third])
}
