use cardano/address.{Credential}
use cardano/assets.{PolicyId}
use cardano/certificate.{Certificate}
use cardano/governance.{ProposalProcedure, Voter}
use cardano/transaction.{OutputReference, Transaction}

validator all_declared {
  mint(_redeemer: Data, _own_policy: PolicyId, _transaction: Transaction) {
    True
  }

  spend(
    _datum: Option<Data>,
    _redeemer: Data,
    _ref: OutputReference,
    _transaction: Transaction,
  ) {
    True
  }

  withdraw(_redeemer: Data, _account: Credential, _transaction: Transaction) {
    True
  }

  publish(_redeemer: Data, _certificate: Certificate, _transaction: Transaction) {
    True
  }

  vote(_redeemer: Data, _voter: Voter, _transaction: Transaction) {
    True
  }

  propose(
    _redeemer: Data,
    _proposal: ProposalProcedure,
    _transaction: Transaction,
  ) {
    True
  }
}
