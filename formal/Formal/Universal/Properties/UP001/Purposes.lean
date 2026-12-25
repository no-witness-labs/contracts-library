import Formal.Universal.Properties.UP001.Definition
import Formal.Universal.TxModels.Definitions.TxM017

namespace Formal.Universal.Properties.UP001

open CardanoLedgerApi.V3 (ScriptContext TxInfo)
open PlutusCore.Data (Data)
open Formal.Universal.Workflow (Purpose)
open Formal.Universal.TxModels.TxM017 (Payload)

/-- The original nonacceptance statement on every purpose excluded from the handler list. -/
def undeclared (declared : Array Purpose) (accepts : ScriptContext → Prop)
    (context : (p : Purpose) → TxInfo × Payload p → Data → ScriptContext) : Prop :=
  ∀ p, declared.contains p = false → statement accepts (context p)

end Formal.Universal.Properties.UP001
