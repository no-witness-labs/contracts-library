import Formal.Universal.TxModels.Definitions.TxM001
import Formal.Universal.TxModels.Definitions.TxM002
import Formal.Universal.TxModels.Definitions.TxM003
import Formal.Universal.TxModels.Definitions.TxM004
import Formal.Universal.TxModels.Definitions.TxM005
import Formal.Universal.TxModels.Definitions.TxM006
import Formal.Universal.TxModels.Definitions.TxM007
import Formal.Universal.TxModels.Definitions.TxM008
import Formal.Universal.TxModels.Definitions.TxM009
import Formal.Universal.TxModels.Definitions.TxM010
import Formal.Universal.TxModels.Definitions.TxM011
import Formal.Universal.TxModels.Definitions.TxM012
import Formal.Universal.TxModels.Definitions.TxM013
import Formal.Universal.TxModels.Definitions.TxM014
import Formal.Universal.TxModels.Definitions.TxM015
import Formal.Universal.TxModels.Definitions.TxM016
import Formal.Universal.TxModels.Definitions.TxM017
import Formal.Universal.TxModels.Definitions.TxM018
import Formal.Universal.TxModels.Definitions.TxM019
import Formal.Universal.TxModels.Definitions.TxM020
import Formal.Universal.TxModels.Definitions.TxM021
import Formal.Universal.TxModels.Definitions.TxM022
import Formal.Universal.TxModels.Definitions.TxM023
import Formal.Universal.TxModels.Definitions.TxM024

namespace Formal.Universal.TxModels.Index

/-- Maintained model catalogue. Implementations and metadata live in the imported modules. -/
def metadata : Array Metadata := #[
  TxM001.metadata, TxM002.metadata, TxM003.metadata, TxM004.metadata, TxM005.metadata, TxM006.metadata, TxM007.metadata, TxM008.metadata, TxM009.metadata,
  TxM010.metadata, TxM011.metadata, TxM012.metadata, TxM013.metadata, TxM014.metadata, TxM015.metadata, TxM016.metadata, TxM017.metadata, TxM018.metadata, TxM019.metadata, TxM020.metadata, TxM021.metadata, TxM022.metadata, TxM023.metadata, TxM024.metadata]

/-- Export the catalogue for consumers of the transaction-model JSON schema. -/
def toJson : Lean.Json := .arr (metadata.map Metadata.toJson)

end Formal.Universal.TxModels.Index
