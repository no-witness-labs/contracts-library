import Formal.Universal.TxModels.SpendingShape
import Formal.Universal.TxModels.Runnable

namespace Formal.Universal.TxModels.TxM014

open CardanoLedgerApi.V3 (PubKeyHash ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)
open PlutusCore.Data (Data)
open SpendingShape

structure Leaves where
  successorFirst : PubKeyHash
  successorSecond : PubKeyHash
  successorThird : PubKeyHash
  payoutKey : PubKeyHash
  continuationAda : Int
  payoutFirst : Bool

private def bytes (size byte : Nat) : ByteString :=
  ⟨String.mk (List.replicate size (Char.ofNat byte))⟩

private def committee (first second third : PubKeyHash) : Data :=
  .Constr 0 [.B first, .B second, .B third]

/-- Rotate the second committee member. The model supplies the proposed successor
    independently and balances a script output and a key payout in either order. -/
def rotate (targetHash : ByteString) (p : Leaves) : ScriptContext :=
  let first := bytes 28 3
  let outgoing := bytes 28 4
  let third := bytes 28 5
  let incoming := bytes 28 6
  let successor := Destination.continuation (committee p.successorFirst p.successorSecond p.successorThird)
  let payout := Destination.key p.payoutKey
  let outputs : Outputs := if p.payoutFirst then
    .two payout (5000000 - p.continuationAda) 0 successor
  else
    .two successor p.continuationAda 0 payout
  SpendingShape.context {
    script := targetHash
    prevTx := bytes 32 10
    txId := bytes 32 11
    datum := committee first outgoing third
    redeemer := .Constr 2 [.B outgoing, .B incoming]
    validFrom := 0, ownAda := 5200000, fee := 200000, outputs
  } [first, outgoing, third, incoming]

/-- Rotate locates the unique successor by full address and checks its inline datum. -/
def outputOrderAllowed : Leaves → List TxOut → Bool := fun _ _ => true

def metadata : Metadata := {
  id := "TxM-014"
  title := "Quorum certificate (Rotate)"
  plutus_version := "v3"
  description := "One 5.2 ADA input at the target script rotates the second member of a fixed three-key committee. " ++
    "All three members and the fixed nominee sign. The proposed successor keys, payout key, ADA split and " ++
    "order of the two outputs vary. The unstaked continuation and key payout share 5 ADA after a 0.2 ADA fee." }

/-- Frozen Aiken 1.1.21 quorum certificate from the property-compatibility project.
    Plutus V3 script hash 21b20a4aeeea7adf5ebf045476c3067a7490681837f34061dabc6c27. -/
def compiledCode : String := "5903a501010029800aba2aba1aba0aab9faab9eaab9dab9a488888896600264653001300800198041804800cdc3a400530080024888966002600460106ea800e2653001300d00198069807000cdc3a400091119912cc004c00c0062b3001300f37540150028b20208acc004c0200062b3001300f37540150028b20208acc004cdc3a400800313232332259800980b801c01a2c80a0dd7180a0009bae30140023014001300f3754015164034806900d0acc004c004c030dd500144c8ca60026eb8c0480066eb8c048c04c0066eb8c04800922259800acc006600266e3c00400e942945010456600330013371e0060054a14a28082330013371e0020054a14a280822941010452820208999119912cc004c028006266e2520040028acc004c03c006266e1c009200689919912cc004cdc3802a400d159800998031bac30073019375402200313259800acc004cc01c00400e3300133007001002a50a51406114a080c2264b3001300f301a37540031332232598009811000c4c96600266e1d2004301e375400313259800980a180f9baa00189919194c004dd71813000cdd71813001cdd718130012444b3001302a00489919baf0083374a9000198149ba930010163302937526002030660526ea4c00405d2f5c04b30013371e002021100f8800a04a8b204e1813000981280098101baa0018b203c3022301f37540031640746004603c6ea8c0840062c80f8c8cc004004dd61801180f1baa0162259800800c52f5c1133225980099baf302430213754004604860426ea8c090c094c084dd500344cc08c008cc01001000626600800800280f8c088004c08c005020180f180d9baa0012301f302030200018b203232330010013758603c60366ea804c896600200314c103d87a80008992cc004cdd79810180e9baa001013899ba548000cc07c0052f5c11330030033021002406c603e00280ea2c80c0cc06cdd48041980d9ba900a3301b375201297ae08b202e8b202e375c60340026eb8c068c06c004c058dd5008a028405064660020026602e6ea4010cc05cdd48031980b9ba90054bd70112cc0040062900044cc89660026600a6eb0c018c060dd500800144cdc0000a4005100140586eb8c064004cc008008c06800501718099baa00f23016301730173017301730173017301730170012232330010010032259800800c528456600266e3cdd7180c800801c528c4cc008008c068005014202e8b2020180900098069baa3010300d375400516402c60186ea802060126ea800e2c8038601000260066ea802229344d9590011"

def runnable : Runnable := {
  metadata, context := ``rotate, admission := .pinnedSpending #[compiledCode], bindTargetHash := true }

end Formal.Universal.TxModels.TxM014
