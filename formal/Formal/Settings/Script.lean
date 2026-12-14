/-
Settings — the compiled validator, with concrete parameters, loaded once and shared.

`#import_uplc` reads the flats produced by `just flats` (gitignored): the
unparameterized spend and mint handlers of the `settings` validator. Aiken compiles
both handlers into one script, so the two flats are expected to be the same
program. Each endpoint uses its own import, so that no proof depends on that.

The parameters are applied here as raw `Data` constants (`fixedParamsData`), in the
order of the validator. The values are fixed, because Blaster needs a concrete
program. This file does not import the spec: `TxBuilder.lean` connects
`fixedParamsData` to the typed parameters of the spec, and checks it.
-/
import PlutusCore.UPLC

namespace Formal.Settings.Script

open PlutusCore.Data (Data)
open PlutusCore.UPLC.Term (Program Term Const)
open PlutusCore.UPLC.CekMachine (applyParams)

#import_uplc settingsSpendScript PlutusV3 flat_hex "./Scripts/settings_spend.flat"
#import_uplc settingsMintScript PlutusV3 flat_hex "./Scripts/settings_mint.flat"

/-- The fixed parameters of the proofs, as `Data`, in the order of the validator. -/
def fixedParamsData : List Data :=
  [ Data.Constr 0 [Data.B "5eed", Data.I 0],   -- seed_utxo: OutputReference
    Data.Constr 0 [Data.B "b0"],               -- propose_auth: VerificationKey "b0"
    Data.Constr 0 [Data.B "a0"],               -- apply_auth: VerificationKey "a0"
    Data.I 1000,                               -- apply_delay
    Data.B "73657474696e6773" ]                -- settings_token_name: "settings"

/-- Apply `args` to the program, as `Data` constants, in order. -/
def applyDataParams (prog : Program) (args : List Data) : Program :=
  match prog with
  | .Program v body => .Program v (applyParams body (args.map fun d => .Const (.Data d)))

/-- The compiled spend handler, with the parameters `fixedParamsData`. -/
def spendValidator : Program :=
  applyDataParams settingsSpendScript.script fixedParamsData

/-- The compiled mint handler, with the parameters `fixedParamsData`. -/
def mintValidator : Program :=
  applyDataParams settingsMintScript.script fixedParamsData

end Formal.Settings.Script
