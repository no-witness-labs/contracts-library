import Formal.Universal.TxModels.Common
import Formal.Universal.TxModels.Runnable

namespace Formal.Universal.TxModels.TxM015

open CardanoLedgerApi.V3 (ScriptContext TxOut)
open PlutusCore.ByteString (ByteString)
open TxBuilder

private def bytes (size byte : Nat) : ByteString :=
  ⟨String.mk (List.replicate size (Char.ofNat byte))⟩

/-- Fix the owner-signed vault spend and vary its entire output list. -/
def spend (targetHash : ByteString) (outputs : List TxOut) : ScriptContext :=
  let owner := bytes 28 3
  let own := input (bytes 32 10) 0 (toScript targetHash (ada 5200000) (.Constr 0 [.B owner]))
  Spend.context {
    own, outputs, signatories := [owner], validFrom := 0
    fee := 200000, txId := bytes 32 11, redeemer := .Constr 0 [] }

/-- A balanced pair of distinct payments for the workflow's applicability search. -/
def orderWitness : List TxOut :=
  [toKey (bytes 28 7) (ada 2000000), toKey (bytes 28 8) (ada 3000000)]

/-- Vault authorizes its owner and permits any output order. -/
def outputOrderAllowed : List TxOut → List TxOut → Bool := fun _ _ => true

def metadata : Metadata := {
  id := "TxM-015"
  title := "Vault (Spend)"
  plutus_version := "v3"
  description := "One 5.2 ADA script input at the target hash carries a fixed owner's inline datum. " ++
    "The owner is the sole signer. The fee is 0.2 ADA, the redeemer is constructor zero with no fields, " ++
    "and the entire output list varies independently. The property guards on model validity." }

/-- Frozen Aiken 1.1.21 vault from the vault-demo project.
    Plutus V3 script hash 7ee33b926834bd7d983ca9d433cee0cc1918ed5bcb5f78ab795d7057. -/
def compiledCode : String := "58bc01010029800aba2aba1aab9faab9eaab9dab9a48888896600264646644b30013370e900118031baa00189919912cc004cdc3a400060126ea800626466446600400400244b30010018a508acc004cdc79bae300f0010038a518998010011808000a01640386eb0c034c038c038c038c038c038c038c038c038c02cdd518068041bae300c300a3754601860146ea80062c8040c028004c028c02c004c01cdd5000c59005180380098039804000980380098019baa0078a4d1365640041"

def runnable : Runnable := {
  metadata, context := ``spend, admission := .pinnedSpending #[compiledCode], bindTargetHash := true }

end Formal.Universal.TxModels.TxM015
