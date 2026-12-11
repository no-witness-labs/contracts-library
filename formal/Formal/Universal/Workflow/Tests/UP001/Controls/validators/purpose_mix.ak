use cardano/address.{Credential}
use cardano/assets.{PolicyId}
use cardano/script_context.{ScriptContext, Spending}
use cardano/transaction.{Transaction}

validator purpose_mix {
  mint(_redeemer: Data, _own_policy: PolicyId, _transaction: Transaction) {
    True
  }

  withdraw(_redeemer: Data, _account: Credential, _transaction: Transaction) {
    True
  }

  else(ctx: ScriptContext) {
    when ctx.info is {
      Spending { datum: Some(_), .. } -> True
      _ -> False
    }
  }
}
