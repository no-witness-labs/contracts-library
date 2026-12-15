# Transaction-model bank

Each file in `Definitions/` contains a Lean context model and its metadata.
`Index.lean` imports the models and lists their metadata for legacy consumers.
The public command discovers each selected model's `runnable` export directly.
The runtime interface uses the pure purpose type in `Formal.Universal.Workflow.Types.Target`;
native context constructors keep their ledger input types.

```text
TxModels/
  README.md
  Index.lean
  Common.lean
  VestingTypes.lean
  Runnable.lean
  Artifacts/
    LinearVesting.lean
  Definitions/
    TxM001.lean
    ...
    TxM024.lean
```

| File | Contents |
| --- | --- |
| [Index.lean](Index.lean) | Legacy metadata index and `Index.toJson` export |
| [Common.lean](Common.lean) | Metadata fields, context assembly, and transaction builders |
| [SpendingShape.lean](SpendingShape.lean) | Shared spending context with one script input, an optional fee input, and one or two outputs |
| [OrderProfiles.lean](OrderProfiles.lean) | Exact program and action selection for output checks |
| [TimedProfiles.lean](TimedProfiles.lean) | Signer and range profile selection for the original vesting family and optional validity ends |
| [ContinuationProfiles.lean](ContinuationProfiles.lean) | Separate narrow and wider Claim profiles and the other seven spending actions |
| [ContinuationGuards.lean](ContinuationGuards.lean) | Proofs that original acceptance and redirect rejection cannot both hold on six action families |
| [SharedOutputs.lean](SharedOutputs.lean) | A sufficient condition for redirect rejection to be unreachable on the shared spending family |
| [OutputAcceptance.lean](OutputAcceptance.lean) | Acceptance for arbitrary output lists on fixed inputs |
| [OrderActions.lean](OrderActions.lean) | Output-parametric Spend, Cancel, Update and Ratify inputs |
| [Receipt.lean](Receipt.lean) | Two-payment receipt context and its pinned compiled program |
| [VestingTypes.lean](VestingTypes.lean) | Types, encodings, and datum helpers for the experimental vesting models |
| [Runnable.lean](Runnable.lean) | Native builder, admission policy, and optional fixed script purpose |
| [Artifacts/LinearVesting.lean](Artifacts/LinearVesting.lean) | Retained compiled-artifact allowlist shared by the vesting model exports |
| `Definitions/TxMNNN.lean` | One model implementation and its metadata |

The model IDs and constructors below belong to the `Formal.Universal.TxModels` namespace:

| ID | Constructor | Definition |
| --- | --- | --- |
| TxM-001 | `EveryMint.ctx` | [TxM001.lean](Definitions/TxM001.lean) |
| TxM-002 | `EveryWithdraw.ctx` | [TxM002.lean](Definitions/TxM002.lean) |
| TxM-003 | `EveryPublish.ctx` | [TxM003.lean](Definitions/TxM003.lean) |
| TxM-004 | `EveryVote.ctx` | [TxM004.lean](Definitions/TxM004.lean) |
| TxM-005 | `EveryPropose.ctx` | [TxM005.lean](Definitions/TxM005.lean) |
| TxM-006 | `EverySpend.ctx` | [TxM006.lean](Definitions/TxM006.lean) |
| TxM-007 | `TxM007.claim` | [TxM007.lean](Definitions/TxM007.lean) |
| TxM-008 | `TxM008.cancel` | [TxM008.lean](Definitions/TxM008.lean) |
| TxM-009 | `TxM009.spend` | [TxM009.lean](Definitions/TxM009.lean) |
| TxM-010 | `TxM010.boundSpend` | [TxM010.lean](Definitions/TxM010.lean) |
| TxM-011 | `TxM011.widerSpend` | [TxM011.lean](Definitions/TxM011.lean) |
| TxM-012 | `TxM012.indexed` | [TxM012.lean](Definitions/TxM012.lean) |
| TxM-013 | `TxM013.unordered` | [TxM013.lean](Definitions/TxM013.lean) |
| TxM-014 | `TxM014.rotate` | [TxM014.lean](Definitions/TxM014.lean) |
| TxM-015 | `TxM015.spend` | [TxM015.lean](Definitions/TxM015.lean) |
| TxM-016 | `TxM016.spend` | [TxM016.lean](Definitions/TxM016.lean) |
| TxM-017 | `TxM017.ctx` | [TxM017.lean](Definitions/TxM017.lean) |
| TxM-018 | `TxM018.spend` | [TxM018.lean](Definitions/TxM018.lean) |
| TxM-019 | `TxM019.context` | [TxM019.lean](Definitions/TxM019.lean) |
| TxM-020 | `TxM020.spend` | [TxM020.lean](Definitions/TxM020.lean) |
| TxM-021 | `TxM021.context` | [TxM021.lean](Definitions/TxM021.lean) |
| TxM-022 | `TxM022.context` | [TxM022.lean](Definitions/TxM022.lean) |
| TxM-023 | `TxM023.spend` | [TxM023.lean](Definitions/TxM023.lean) |
| TxM-024 | `TxM024.spend` | [TxM024.lean](Definitions/TxM024.lean) |

Each model maintains four metadata fields: `id`, `title`, `plutus_version`, and
`description`. Its `metadata` declaration stays in the same file as its constructor.
The exported array follows [transaction-model.schema.json](transaction-model.schema.json).
Keep an existing ID's meaning stable; a changed model receives a new numbered ID.
`plutus_version` identifies the context format, not the full execution environment.

Models describe families of script contexts. A description explains fixed features,
variable values, and constructed relationships. The open purpose families, including TxM-017, add no ledger-validity premise. Claim and Cancel remain experimental baseline vesting
models; their constructor does not establish the property's validity premises.
Property/model combinations own the resulting check's limitations.

To add a runnable model, create its `Definitions/TxMNNN.lean` module with its
constructor, metadata, and one `runnable` export. Enable it through a `ModelUse`
entry in a compatible property's `Run.lean`: `id` selects the model, and
`limitations` records that pairing's reviewed coverage and interpretation limits.
Shared Lean discovery supplies the imports and binding from this one list.
Update `Index.lean` when legacy metadata consumers also need the model.
The index does not infer compatibility or select executable code.

TxM-017 admits unparameterized Plutus V3 programs and supplies six typed purpose cases.
UP-001 checks the cases absent from each target’s declared handlers. The six earlier
models retain their original fixed-purpose meanings for historical evidence. Spending
schema requirements and pinned-artifact admission remain available for other models.

TxM-024 selects one broad spending profile per program for UP-012 and UP-013.
The two pinned vesting programs retain the open-ended `shared` profile from
TxM-020 and TxM-018. Other admitted programs use `timed` from TxM-023.
Both profiles bind the supplied script hash. Claim and Cancel keep their
vesting pins and symbolic script credentials. Only UP-012 adds `keyDatum`
for compatible schemas. [Profile selection and inclusion](../Properties/Tests/TimedProfiles.lean)

TxM-023 adds an optional exclusive end to the inclusive validity start
in TxM-016. With no end, every original input gives exactly the same context.
An end can be any later time. The [interval proofs](../Properties/Tests/SpendingTime.lean)
show that `validTxRange` requires at least 2 ms between start and end.
An existing acceptance or rejection witness transfers to TxM-023. A claim
that no such witness exists must cover the finite intervals too.

Use `Formal.Universal.TxModels.Index.toJson` when a JSON consumer needs the catalogue.
There is no separately authored model JSON list. The application checks the
exported records with its existing metadata reader; external schema policies for
required fields and list cardinality remain open.

TxM-009 models one script input with an inline `Constr 0 [B owner]` datum,
one key-recipient output containing input ADA minus the fee, a fixed
`Constr 0 []` redeemer, and one signer. Owner, signer, and recipient vary
independently. This native structural model is separate from the executable
reusable preparation path in `Formal.Universal.Workflow.Preparation.TxM009`; it does not imply ledger reachability.

TxM-010 and TxM-011 use the same datum and redeemer encodings as TxM-009.
Both request the actual validator hash through `Runnable.bindTargetHash`.
TxM-010 fixes the script credential of its single input to that hash. TxM-011
also permits a second ADA input held by the signer, returning total input ADA
minus the fee to the recipient. Each pairing has its own result.

[Requirements.lean](Requirements.lean) defines `DataShape.bytes`,
`DataShape.constr`, and `SpendingInputs`. `TxM009.inputs` declares its datum and
redeemer encodings independently of the four descriptive metadata fields. These
requirements describe every value the constructor can produce; compatibility
must not narrow that family to fit a validator schema. New models can declare
requirements in Lean and export the matching admission policy without changing
a central catalogue.
