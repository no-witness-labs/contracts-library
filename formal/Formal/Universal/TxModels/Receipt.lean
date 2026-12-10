import Formal.Universal.TxModels.SpendingShape
import Formal.Universal.TxModels.Runnable

namespace Formal.Universal.TxModels.Receipt

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext)
open PlutusCore.ByteString (ByteString)
open SpendingShape

structure Leaves where
  primary : PubKeyHash
  secondary : PubKeyHash
  paidPrimary : PubKeyHash
  paidSecondary : PubKeyHash
  secondaryFirst : Bool
  signers : List PubKeyHash

inductive Action where
  | indexed
  | unordered

def context (targetHash : ByteString) (action : Action) (p : Leaves) : ScriptContext :=
  let tag := match action with | .indexed => 0 | .unordered => 1
  let outputs : Outputs := if p.secondaryFirst then
    .two (.key p.paidSecondary) 2000000 0 (.key p.paidPrimary)
  else
    .two (.key p.paidPrimary) 3000000 0 (.key p.paidSecondary)
  SpendingShape.context {
    script := targetHash
    prevTx := ⟨String.mk (List.replicate 32 (Char.ofNat 10))⟩
    txId := ⟨String.mk (List.replicate 32 (Char.ofNat 11))⟩
    datum := .Constr 0 [.B p.primary, .B p.secondary]
    redeemer := .Constr tag []
    validFrom := 0, ownAda := 5200000, fee := 200000, outputs
  } p.signers

def description : String :=
  "One input at the target script hash funds two key outputs of 3 ADA and 2 ADA and a 0.2 ADA fee. " ++
  "Datum keys, paid keys, payment order and signers vary independently. Input reference, transaction ID, " ++
  "fee, amounts and the lower time bound are fixed. Outputs carry ADA only and have no staking credential."

/-- Frozen Aiken 1.1.21 receipt from the property-compatibility project in Workflow/Tests/Projects.
    Plutus V3 script hash 49b1db9baa9f895aea2a9a8b1a7bf4cfc2babef3b4a2e99ca62b35c8. -/
def compiledCode : String := "59021f01010029800aba2aba1aba0aab9faab9eaab9dab9a488888896600264653001300800198041804800cc0200092225980099b8748008c01cdd500144c8cc8a60022b30013001300a3754005132332259800cc004cdc7801000d28528a018899192cc004c0500063300130130029809800c8896600266ebcc058c04cdd5180b18099baa0033374a90001980a9ba90024bd7044cdc399199119801001000912cc00400600713233225980099b914881000028acc004cdc7a441000028800c01901744cc014014c0740110171bae3016001375a602e002603200280b8c8c8cc004004dd5980c980d180b1baa0062259800800c00e2646644b3001337229101000028acc004cdc7a441000028800c01901844cc014014c0780110181bae301700137566030002603400280c052f5bded8c029000000c52820224888c966002601460266ea803e2003159800800c528c5660033001004803d208092f401400919800801c02290404df70120048a50404880910122cc0066002007007a410137dc04800a330010028035208092f401400514a0808916404460260026eb0c044c048c048c038dd5003c5900c1bae300f001375c601e602000260166ea8c038c02cdd50014590094c028dd50034c03800d2225980098020014566002601c6ea802600716403d15980099b874800800a2b3001300e37540130038b201e8b20184030300c300d001370e900018041baa0028b200c180400098019baa0088a4d1365640041"

def admission : Admission := .pinnedSpending #[compiledCode]

end Formal.Universal.TxModels.Receipt
