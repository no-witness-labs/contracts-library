# Settings property review

The [property catalogue](properties.json) targets the reference `settings` validator at [IO commit `edf4628`](https://github.com/input-output-hk/contracts-library/commit/edf462893d0b766640fe80b8e1ca6726b3dd1708). [Pinned validator metadata](https://github.com/no-witness-labs/contracts-library/blob/d9721b320a5f133b0745a90767fa88c091a768fd/formal/Formal/Settings/validator-metadata.json)

## Catalogue decisions

Compiled claims use the pinned script and state the supported transaction shape and execution budget. Ledger premises apply independently of the Settings result. Trace claims cover one genuine instance and assume ledger-valid history, one-shot seed consumption, and asset conservation. The policy ID and token name identify the configured NFT. The validator counts Cardano’s native currency (ADA) in lovelace.

Each row gives a valid example and a planned distinguishing check. Single-action examples use one designated input and `out_ix = 0` where the action selects an output. [Aiken fixtures](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/settings.test.ak#L221-L566) · [Devnet lifecycle fixture](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/offchain/meshjs/e2e/test/settings.e2e.test.ts#L305-L356)

| Which property? | Why does this guarantee matter? | What is the exact claim and scope? | What example and boundary check support it? | What is the decision and why? |
| --- | --- | --- | --- | --- |
| `SET-001` | Prevents premature activation. | **Compiled validator.** `Apply` requires a pending `next_apply` and a finite lower bound at or after it. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L62-L71) | An otherwise valid apply at the deadline succeeds. An earlier or unbounded lower bound rejects. | Accept. The deadline boundary is explicit. |
| `SET-002` | Applies the staged value and clears pending state. | **Compiled validator.** `Apply` writes the pending value to `current` in the selected inline datum and clears both pending fields. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L66-L87) | An apply with the exact promoted datum succeeds. A different `current` or a retained pending field rejects. | Accept. The output datum has an exact expected value. |
| `SET-003` | Preserves the assets held during an update. | **Compiled validator.** `Propose` and `Apply` preserve every non-ADA quantity. The continuation keeps at least the input’s lovelace. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/utils.ak#L36-L55) | For each action, an ADA top-up with the same non-ADA assets succeeds. Reduced ADA or a different non-ADA bundle rejects. | Accept. The ADA floor and non-ADA equality are separately checkable. |
| `SET-004` | Preserves the configured waiting period. | **Compiled validator.** `Propose` requires a finite upper bound and a new deadline of at least `upper + apply_delay`. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L28-L49) | A proposal at the new deadline floor succeeds. A lower deadline or an unbounded upper bound rejects. | Accept. The new proposal has a precise deadline floor. |
| `SET-005` | Keeps staging separate from applying a change. | **Compiled validator.** `Propose` keeps `current` and writes a complete pending pair with a value distinct from `current`. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L32-L44) | Staging a distinct value with unchanged `current` succeeds. A changed `current`, missing pending field, or no-op proposal rejects. | Accept. Separate controls check the active and pending fields. |
| `SET-006` | Enforces the authority assigned to each action. | **Compiled validator.** `Propose` requires `propose_auth`. `Mint`, `Apply`, and `Close` require `apply_auth`. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/reference.ak#L25-L63) | With distinct configured credentials, each action with its required role succeeds. The other role alone fails. | Accept. Each action maps to a specific credential. |
| `SET-007` | Establishes the authentic initial record. | **Compiled validator.** Launch consumes the seed and mints one named NFT. The selected script output holds it as the sole non-ADA asset and starts with both pending fields empty. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/mint.ak#L29-L71) | Launch from the seed into the selected NFT output succeeds. A missing seed, wrong mint name or amount, or invalid initial output rejects. | Accept. Launch ties the seed and the mint to the initial output. |
| `SET-008` | Makes retirement final. | **Ledger trace.** A ledger-valid `Close` and `Burn` consume the genuine input and burn its configured NFT. Relaunch would require the spent seed. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L200-L212) | A genuine close with the paired burn succeeds. Close without the burn rejects, and the spent seed rules out relaunch. | Accept. The paired burn and the spent seed establish final retirement. |
| `SET-009` | Keeps the Settings address and datum form stable. | **Compiled validator.** The `Propose` or `Apply` continuation at `out_ix` preserves the full address and has an inline datum with no reference script. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/utils.ak#L36-L55) | The unchanged address with inline datum succeeds. A missing output, changed staking credential, hashed datum, or reference script rejects. | Accept. The full address and output form have direct controls. |
| `SET-010` | Allows updates to compose with other transaction activity. | **Paired compiled contexts.** Keep parameters, redeemer, datum, resolved input, selected output, authorization, and relevant validity bound fixed. Vary unrelated inputs or outputs within scope. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L19-L88) | An accepted update stays accepted when unrelated entries vary within the same bounds. A changed selected output address gives a rejection control. | Accept. The comparison fixes the fields the validator reads. |
| `SET-011` | Connects the two timing guards to elapsed time. | **Ledger trace.** When `Apply` spends a `Propose` output of the same instance, at least `apply_delay` elapses between their inclusions, for nonnegative delay. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L142-L158) | A linked proposal and apply at the recorded deadline give a valid pair. An earlier apply rejects. Check elapsed time from both ranges. | Accept. The linked transactions expose both time bounds. |
| `SET-012` | Keeps the authentic NFT at its launch address. | **Ledger trace.** Every live holder of the configured NFT uses the full launch address. This claim covers a ledger-valid lifecycle. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L288-L298) | A launch and its updates keep the NFT at the full launch address. An update with a changed address rejects. | Accept. The address guarantee extends across successive outputs. |
| `SET-013` | Bounds the total number of live NFT units. | **Ledger trace.** Start with zero supply and the seed unspent. The total across unspent outputs is one during the live phase and zero before launch and after close. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/mint.ak#L29-L88) | A launch, update, and close give supply `0 → 1 → 1 → 0`. Launch with a quantity above one rejects. | Accept. Supply is observable at each lifecycle step. |
| `SET-014` | Binds an authorization check to the configured credential. | **Authorization helper.** Key credentials use their hash in `extra_signatories`. Script credentials use a matching withdrawal key. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/authorization.ak#L23-L37) | For each credential kind, a matching entry satisfies authorization. An absent or different entry fails it. | Accept. Each credential kind has an exact matching rule. |
| `SET-015` | Prevents a superseded value from becoming active. | **Ledger trace.** In a genuine lifecycle, `Apply` uses the latest accepted proposal since launch or the previous `Apply`. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L185-L198) | Stage two distinct values. An apply using the latest succeeds. An apply using the superseded value rejects. | Accept. The trace distinguishes the latest proposal from the superseded one. |
| `SET-016` | Keeps authorized retirement available while a proposal waits. | **Compiled validator.** On a genuine input with a decoded idle or pending datum, an authorized `Close` and its paired `Burn` accept one `-1` entry for the configured NFT. [Close](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L93-L113) · [Burn](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/mint.ak#L74-L88) | An authorized close with the paired burn succeeds from idle and pending states. Close without the burn rejects. | Accept. Availability is checkable in both datum states. |
| `SET-017` | Keeps proposal replacement available before the old deadline. | **Compiled validator.** An authorized replacement uses a finite upper bound and a continuation meeting the new proposal’s value, datum, and timing checks. [Propose](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L19-L49) · [Continuation](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/utils.ak#L36-L55) | A valid replacement succeeds before the old deadline. A new deadline below its own floor rejects. | Accept. A pending deadline gives a concrete replacement case. |
| `SET-018` | Protects the applier’s authority to retire the instance. | **Ledger trace.** Any burn of the genuine Settings NFT requires an authorized `Close` of the same instance in that transaction. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L290-L292) | An authorized close burns the NFT. A burn without the matching authorized close must be impossible in a valid trace. | Accept. SET-008 starts from a close. This property starts from a burn. |
| `SET-019` | Keeps each pending value tied to a deadline. | **Lifecycle invariant.** From launch onward, each live Settings datum has both `next` and `next_apply` present or both absent. [Source](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L303-L305) | Launch clears both fields, Propose sets both, and Apply clears both. A datum with only one field present violates the invariant. | Accept. The pairing must hold across successive updates. |
| `SET-020` | Keeps actions identifiable and the live Settings state readable. | **Spend decoding.** Every spend needs a decodable redeemer. `Propose` needs `current`. `Apply` needs a pending value and an integer deadline. The genuine NFT holder always stores a well-formed inline datum. [Handlers](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/onchain/lib/settings/spend.ak#L28-L81) | A valid proposal can be applied at its deadline. Removing the deadline prevents acceptance. A datum hash cannot replace the live inline datum. | Accept. Each action needs the fields it reads. The NFT identifies the state that must remain fully readable. |

## Which properties apply to each redeemer?

The category names describe each guarantee. `SET-014` covers the shared authorization helper used by `Mint`, `Propose`, `Apply`, and `Close`.

`SET-007` covers initialization under `settings-nft-lifecycle`. Record liveness
in the proof scope for claims about eventual progress. State the assumptions
about transaction submission and ledger inclusion.

| Which redeemer? | Which properties cover its action or helper? | Which paired or lifecycle properties involve it? |
| --- | --- | --- |
| `Mint` | `SET-006`, `SET-007`, `SET-014` | `SET-008`, `SET-012`, `SET-013`, `SET-018`, `SET-019`, `SET-020` |
| `Propose` | `SET-003`, `SET-004`, `SET-005`, `SET-006`, `SET-009`, `SET-010`, `SET-014`, `SET-017`, `SET-020` | `SET-011`, `SET-012`, `SET-013`, `SET-015`, `SET-018`, `SET-019`, `SET-020` |
| `Apply` | `SET-001`, `SET-002`, `SET-003`, `SET-006`, `SET-009`, `SET-010`, `SET-014`, `SET-020` | `SET-011`, `SET-012`, `SET-013`, `SET-015`, `SET-018`, `SET-019`, `SET-020` |
| `Close` | `SET-006`, `SET-014`, `SET-020` (redeemer only) | `SET-008`, `SET-013`, `SET-016`, `SET-018`, `SET-019` |
| `Burn` | None | `SET-008`, `SET-013`, `SET-016`, `SET-018` |

## Proof evidence

The decisions above record catalogue acceptance. For a completed proof, record the checked theorem, its assumptions and bounds, and the commands and results for the controls. For compiled claims, link the artifact and a direct proof or checked agreement with the model. Record build and axiom checks.

## How do the theorem links support each property?

The [catalogue](properties.json) links 14 entries to theorem evidence. A link
can cover one part of a claim or a bounded transaction shape.

| Properties | What the linked theorems establish |
| --- | --- |
| SET-001, SET-002 | The Apply experiment proves the deadline and promoted datum directly. The model and Apply soundness cover the separate agreement shape. |
| SET-003, SET-009 | Both model rules preserve the full address, exact non-ADA assets and at least the input lovelace. The compiled shapes fix the staking credential to none and require an inline datum and no reference script by construction. |
| SET-004, SET-005 | The same proposal theorem gives the deadline floor, unchanged current value and distinct pending value. |
| SET-006, SET-014 | Four action rules require the configured credential. Compiled checks use fixed keys. `authorized_iff` covers keys and script withdrawals in the Lean model. |
| SET-007 | The Mint rules establish seed consumption, the named NFT quantity, and the initial output and datum. |
| SET-016 | Close and Burn each accept under the stated conditions. Pair them using the same transaction info and a single entry of −1 for the configured NFT under its policy. |
| SET-017 | Propose accepts a valid replacement regardless of the previous deadline. |
| SET-018 | [From launch](Properties/History.lean#L272), a net burn consumes the unique holder with the recorded Close and applier authorization. Supply falls from one to zero. The [compiled result](Agreement/History.lean#L146) uses bounded action proofs at each step. |
| SET-019 | [Each selected output](Properties/MultiTx.lean#L309) has both pending fields or neither. The [history proof](Agreement/History.lean#L139) covers every surviving NFT holder, including the final unspent output. |
| SET-020 | The [handler](Agreement/UpdateDatum.lean#L197) and [model](Agreement/UpdateDatum.lean#L229) agree on [rejection when required fields are missing](Agreement/UpdateDatum.lean#L254). Every [live NFT holder](Agreement/History.lean#L173) in a checked history carries a well-formed inline datum. |

For accepted transactions, `*_sound` carries compiled acceptance to the model.
For SET-016 and SET-017, `*_complete` carries model acceptance to the compiled
handler. Each direction requires the corresponding [transaction bounds](#which-proofs-use-the-compiled-script).

Six entries have no linked theorems.

| Properties | Remaining proof |
| --- | --- |
| SET-008, SET-013 | Track the configured NFT across all unspent outputs, pair Close with Burn, and use one-shot seed consumption to rule out relaunch. |
| SET-010 | Compare acceptance in two contexts that differ in unrelated inputs or outputs. |
| SET-011, SET-015 | [Linked steps](Properties/MultiTx.lean#L340) constrain validity bounds and the preceding proposal. The ledger claims require inclusion times and proposal ordering across the lifecycle. |
| SET-012 | [Launch custody](Properties/MultiTx.lean#L285) covers spent inputs along a linked chain. Account for every live holder, including the final unspent output. |

## Which proofs use the compiled script?

[Apply](Properties/Apply.lean), [Propose](Properties/Propose.lean), and the
[linked transactions](Properties/MultiTx.lean) prove properties of the Lean model.
The [Apply experiment](Experiments/ApplyCompiled.lean) checks the [pinned program](Script.lean)
with the fixture parameters below and a 100,000-step limit. It covers the two
catalogue theorems for `SET-001` and `SET-002`.

The five action proofs use [fixed synthetic parameters](TxBuilder.lean)
and a [5,000,000-step limit](../Common.lean).

SET-019 uses [Mint](Agreement/PendingPair.lean#L34),
[Propose](Agreement/PendingPair.lean#L70) and [Apply](Agreement/PendingPair.lean#L82)
soundness to prove the pending pair invariant for each accepted action under
the bounds below. These proofs inherit `Blaster.Tactic.blasterProven`.
The [linked model](Properties/MultiTx.lean#L27) assumes each spend uses the previous continuation. The history proof
below tracks the unspent outputs directly.

[Apply](Agreement/Apply.lean) and [Propose](Agreement/Propose.lean) put the
Settings input first and allow at most one output and one signer. The input's
`current` and any pending value are integers. The input and continuation have
valid values with ADA and one other token, script addresses without staking
credentials, inline datums and no reference scripts. The continuation datum
can be arbitrary `Data`. The two-output Apply experiment uses a different shape.

[Burn](Agreement/Burn.lean), [Close](Agreement/Close.lean), and
[Mint](Agreement/Mint.lean) each assume a valid mint value with
at most two token entries under the Settings policy. Burn and Close allow up to
one other policy on each side, each with one token entry. Close puts the Settings
input first with an inline datum and no staking credential. Close and Mint allow
up to two signatories. Mint uses one policy, up to two inputs and two outputs,
and assumes valid output values with ADA and one other token per output.
The full Close and Burn lifecycle in `SET-008` remains open.

[SET-020](Agreement/Decoding.lean) uses raw spending data with the same fixed
parameters. [Rejection](../Common.lean#L21-L24) means the handler does not
accept within 5,000,000 steps. Lean and Blaster checked 40 symbolic cases
using `Blaster.Tactic.blasterProven`.

- Every spend needs a decodable redeemer. SET-020 places no datum requirement on Close.
- Propose needs a datum constructor with a first field, `current`, of any `Data` type.
  [§5.b](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L185-L188) leaves previous pending values unused.
- [Apply](Agreement/Decoding.lean#L268) requires both `Some` tags, a pending
  value and an integer deadline. A decodable idle datum falls under R4.

The [deadline proof](Agreement/Deadline.lean#L126) uses the [CEK stack lemma](Agreement/Cek.lean#L95)
to reason about all possible results of the preceding checks. Lean verifies
this step without Blaster. The combined Apply result still depends on the
Blaster proofs for the option tags. When changing the pinned program, recheck
the lower-bound binder and the proof's step batches in `Deadline.lean`.

**Arbitrary inputs.** [P2 and A2](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L356-L373)
describe the input for each update. The [required fields](Agreement/UpdateDatum.lean#L189)
are necessary for acceptance. SET-020 leaves the result unspecified when
those fields are readable but the rest of the encoding is malformed.
The [stronger claim](Agreement/UpdateDatum.lean#L45) remains unproved for
nonempty Propose constructors that fail the model decoder and for [Apply
constructors with a wrong outer tag or extra fields](Agreement/UpdateDatum.lean#L124).
The [model](Spec.lean#L306-L311) decodes the full datum even for Close.
The [written Close rule](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L381-L393)
leaves it unconstrained. [#204](https://github.com/no-witness-labs/contracts-library/issues/204) tracks that difference.

**Datum storage.** [R9](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L435-L437)
requires inline data at launch and on each continuation. The raw spend proof
examines the datum delivered to the handler regardless of its source. It leaves
room for a resolved hash on an unrelated input. The pinned [V3 ledger model](https://github.com/input-output-hk/CardanoLedgerApiBlaster/blob/577e3eb03b5be09354cfdb1c0d0c12e9e16541a0/CardanoLedgerApi/V3/Contexts.lean#L826-L832)
only delivers a present datum from an inline output. The proofs give no
acceptance guarantee for spending a hash-backed input.

**Linked outputs.** The [spending reference](Agreement/UpdateDatum.lean#L150)
must name the SET-019 producer’s transaction ID and selected output index.
We assume [consistent resolution](Properties/Ledger.lean#L135) of inputs
from that producer and the V3 ledger model’s `validScriptInfo` rule. The
[lookup proof](Properties/Ledger.lean#L177) derives the resolved output and
inline datum delivery for any input position. The [raw datum](Agreement/UpdateDatum.lean#L92)
then has tag zero and exactly three fields, with the pending value and
integer deadline both present or both absent. This [excludes both noncanonical
families](Agreement/UpdateDatum.lean#L107) without assuming the spend succeeds.

For any accepted spend with valid script information, the [recorded
redeemer](Agreement/UpdateDatum.lean#L171) for its reference decodes to the
same action. This uses the existing Blaster-backed redeemer proof and
requires no producer assumption.

## What does the history proof assume?

The [history](Properties/History.lean#L42) starts with zero supply of every
token name under the Settings policy, an accepted launch and a canonical
value at its selected output. Each [transaction](Properties/Supply.lean#L30)
replaces its inputs with indexed outputs, preserves untouched entries,
has a valid mint value and conserves each token name under that policy.
Later transactions cannot reuse launch inputs.

The [model](Properties/History.lean#L233) derives the supply bound and
custody from these premises and accepted script purposes. The model's
[spend premise](Properties/Ledger.lean#L42) requires a datum witness for
the recorded redeemer. It permits unrelated transactions between updates.
[Zero supply](Properties/History.lean#L262)
persists after retirement.

The [compiled history](Agreement/History.lean#L87) uses the five existing
soundness results for any finite number of steps. Each invocation must
satisfy its own bounds. The launch uses the accepted Mint context directly.
Later policy changes and Settings spends use recorded redeemers. Each
spent Settings output must be the first input, with a decoded inline datum
and no staking credential. That excludes multiple Settings inputs in one
transaction and spends of staked launch outputs.

For a new spend of a [genuine NFT holder](Agreement/History.lean#L162),
inputs drawn from that history and valid V3 script information ensure
the resolved holder supplies a decodable, paired datum. The new spend need
not be accepted. The [inline storage guarantee](Agreement/History.lean#L173)
also covers unspent holders without assuming a future spend or datum lookup.

## Can the history premises hold together?

Lean proves existence for [immediate retirement](Agreement/HistoryExistence.lean#L262)
and for [retirement after both updates](Agreement/HistoryExistence.lean#L432).
In the second history, Propose stages a different integer value at the
earliest allowed deadline. Apply’s validity lower bound equals that deadline.
Each step consumes the preceding output. Close and Burn share one transaction.

Both proofs derive script acceptance from the existing completeness
theorems and inherit `Blaster.Tactic.blasterProven`. They assume a positive
lovelace amount and a policy ordered after ADA. The launch, proposal and
application IDs must each differ from the seed transaction ID. Inclusion
time, global ID uniqueness, transaction hashes, fees and full ledger
admission are outside the proof.

From `formal/`, run `lake build +Formal.Settings` to check all five actions
through the [catalogue entry point](../Settings.lean).

## How do we run the compiled fixture?

From `formal/`, use Lean 4.24.0 and Z3 4.15.2.

```sh
lake build +Formal.Settings.Settings
lake env lean --run Formal/Settings/Experiments/ApplyFixture.lean
```

The fixture applies five parameters to the pinned `edf4628` bytecode, in order.

| Parameter | Fixture value |
| --- | --- |
| Seed UTxO | Transaction ID of 32 `0x11` bytes, output 0 |
| Proposer | Key hash of 28 `0x22` bytes |
| Applier | Key hash of 28 `0x33` bytes |
| Apply delay | 60,000 ms |
| NFT name | UTF-8 `SET` |

The applier signs and supplies a 5 ADA fee input. The Settings input holds 4 ADA
and one Settings NFT. Output 0 keeps the address and value and carries an inline
datum. The applier receives 4.8 ADA in change, leaving a 0.2 ADA fee.
[Fixture](Experiments/ApplyFixture.lean) · [Validator metadata](validator-metadata.json)

At the deadline the model and compiled script accept. One second early, or with
the wrong promoted value, both reject. Each compiled rejection reaches a script
error within 100,000 CEK steps.

## What does the shared lemma prove?

On this transaction shape, compiled acceptance requires a complete pending pair,
a finite lower bound at or after its deadline, and the exact promoted datum with
both pending fields cleared. Those conditions also suffice. The pending value,
deadline, typed validity interval and raw inline output datum vary independently.
The bound is 100,000 CEK steps. Ledger admission and execution-unit costs are
outside the claim. [Settings spec §6.c](https://github.com/input-output-hk/contracts-library/blob/edf462893d0b766640fe80b8e1ca6726b3dd1708/docs/settings/spec.md#L366-L379) · [Shared lemma and model agreement](Experiments/ApplyCompiled.lean)

The catalogue links `requires_deadline` for SET-001 and `promotes_pending` for
SET-002. Both follow from `acceptance_iff`. The axiom reports include
`Blaster.Tactic.blasterProven` alongside Lean’s standard axioms.
