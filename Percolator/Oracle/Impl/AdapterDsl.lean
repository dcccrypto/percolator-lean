import LeanSVM.Math
import LeanSVM.Verify.DslPostStage
import Percolator.Layout

/-!
# Percolator.Oracle.Impl.AdapterDsl

Declarative `#128` DSL (`VerifiedPostStage`) specifications of the two `Percolator.OracleAdapter` opcodes.

Each opcode is a two-stage handler. The `prefixStage` argument holds the parsing, guards, feed decoding and
CPI of the opcode. The declarative post-stage declares the trailing account commit, and the compiled
`handleInitAdapter` and `handleCrank` run it through `unroll_post_stage`.

* Op 0 (`InitAdapter`): `initGuards` declares the guard block and parameter checks, and `initStage`
  commits `maxFeedAge`, `maxConfBps` and `fundingBpsPerStep`.
* Op 1 (`Crank`): `crankGuards` declares the adapter binding checks, and `crankStage` records an accepted
  base publication (`lastValidBaseSlot`, `lastBaseId`) after the CPI.
-/

namespace Percolator.OracleAdapter

open LeanSVM
open Percolator

def MAGIC_ADAPTER : UInt32 := 0x5044414F -- "OADP"
def MAGIC_FEED    : UInt32 := 0x44454546 -- "FEED"
def TAG_ORAC_AUTH : UInt32 := 0x6361726F -- "orac"

/-- F3: upper bound on adapter `maxFeedAge` (slots/seconds), matching `Market.maxStaleness <= MAX_STALENESS`. -/
def MAX_ORACLE_STALENESS : UInt64 := 9_000

/-- Supported on-chain oracle account formats. -/
def FEED_CUSTOM      : UInt8 := 0
def FEED_PYTH_V2     : UInt8 := 1
def FEED_CHAINLINK   : UInt8 := 2
def FEED_SWITCHBOARD : UInt8 := 3

/-- Exact Anchor 8-byte account discriminators (`sha256("account:<Name>")[..8]` LE). -/
def DISC_PYTH_V2     : UInt64 := 0xCDF47E9D6323F122 -- sha256("account:PriceUpdateV2")[..8]
def DISC_CHAINLINK   : UInt64 := 0x754981804245B360 -- sha256("account:Transmissions")[..8]
def DISC_SWITCHBOARD : UInt64 := 0x28DBD70AC46C1BC4 -- sha256("account:PullFeedAccountData")[..8]

/-- Adapter flag bits (`AdpOff.flags`). -/
def FLAG_HAS_QUOTE : UInt8 := 1
def FLAG_PIN_FID   : UInt8 := 2
def FLAG_PIN_QFID  : UInt8 := 4
def FLAG_HYBRID_AH : UInt8 := 8  -- Hybrid after-hours EWMA fallback when base feed is stale/wide-conf

namespace OErr
  def feedStale       : UInt64 := 300
  def feedWideConf    : UInt64 := 301
  def feedMismatch    : UInt64 := 302
  def progMismatch    : UInt64 := 303
  def badFeedFormat   : UInt64 := 304
  def badFeedId       : UInt64 := 305
end OErr

namespace AdpOff
  def size              : UInt64 := 312 -- original layout, still supported for non-hybrid adapters
  def hybridSize        : UInt64 := 328
  def magic             : UInt64 := 0   -- u32 ("OADP")
  def pdaBump           : UInt64 := 4   -- u8
  def feedType          : UInt64 := 5   -- u8 (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def quoteFeedType     : UInt64 := 6   -- u8 (same enum when FLAG_HAS_QUOTE set)
  def flags             : UInt64 := 7   -- u8 (bit0=hasQuote, bit1=pinFeedId, bit2=pinQuoteFeedId, bit3=hybridAH)
  def percProg          : UInt64 := 8   -- Pubkey (32)
  def market            : UInt64 := 40  -- Pubkey (32)
  def feedAccount       : UInt64 := 72  -- Pubkey (32)
  def maxFeedAge        : UInt64 := 104 -- u64 (slots for Custom/Chainlink/Switchboard, secs for Pyth)
  def maxConfBps        : UInt64 := 112 -- u64
  def fundingBpsPerStep : UInt64 := 120 -- u64 (0 = this adapter charges no funding; any other value turns it on)
  def feedOwner         : UInt64 := 128 -- Pubkey (32) — pinned owner of `feedAccount`
  def feedId            : UInt64 := 160 -- u8 x 32     — pinned Pyth `feed_id` (if FLAG_PIN_FID)
  def quoteFeed         : UInt64 := 192 -- Pubkey (32) — optional denominator feed (`base / quote`)
  def quoteFeedOwner    : UInt64 := 224 -- Pubkey (32) — pinned owner of `quoteFeed`
  def quoteFeedId       : UInt64 := 256 -- u8 x 32     — pinned Pyth `feed_id` for `quoteFeed`
  def ewmaAlphaBps      : UInt64 := 288 -- u64 (0=pass-through, 1..=10000 = EWMA weight on latest spot)
  def ewmaPrice         : UInt64 := 296 -- u64 (E6 current EWMA base price, 0 until seeded)
  def ewmaMaxDevBps     : UInt64 := 304 -- u64 (max per-slot outlier-spike deviation clamp in bps)
  def lastValidBaseSlot : UInt64 := 312 -- Clock slot of the last accepted new base publication
  def lastBaseId       : UInt64 := 320 -- publication identifier plus one, zero until first acceptance
end AdpOff

def validAdapterSize (len : UInt64) : Bool :=
  len == AdpOff.size || len == AdpOff.hybridSize


end Percolator.OracleAdapter

namespace Percolator.Oracle.Impl

open LeanSVM
open LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslBranch
open Percolator.OracleAdapter

/-! ### Guard blocks as declarative `Query` checks

Each `Query` lists the account and instruction guards of an opcode in evaluation order. They run after the
account walk and duplicate-marker checks, and before any write or clock read. -/

open LeanSVM.Verify

/-- Account roles of `InitAdapter`: `0` adapter, `1` admin, `2` percolator program, `3` market, `4` feed. -/
@[inline] def adapterSlots (a b c d e : AccountView) : Fin 5 → AccountView := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem adapterSlots_eval (a b c d e : AccountView) :
    adapterSlots a b c d e 0 = a ∧ adapterSlots a b c d e 1 = b ∧ adapterSlots a b c d e 2 = c ∧
    adapterSlots a b c d e 3 = d ∧ adapterSlots a b c d e 4 = e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Values `InitAdapter` carries from its guards into the writes. -/
structure InitArgs where
  adpLen      : UInt64
  pdaBump     : UInt8
  feedType    : UInt8
  qFeedType   : UInt8
  maxFeedAge  : UInt64
  maxConfBps  : UInt64
  fundBpsStep : UInt64

/-- Op 0 guards: signer, writable, owner and size of the adapter, the market binding, then the parameters. -/
@[inline] def initGuards : LeanSVM.Verify.Query (Fin 5) 28 InitArgs := do
  Query.check (← Query.signer 0) Err.missingRequiredSignature
  Query.check (← Query.writable 0) Err.invalidAccountData
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  Query.check ((← Query.lamports 0) != 0) Err.accountNotRentExempt
  Query.check ((← Query.lamports 4) != 0) Err.accountNotRentExempt
  let adpLen ← Query.size 0
  Query.check (validAdapterSize adpLen) Err.invalidAccountData
  Query.check ((← Query.tag 0 0) == 0) Err.accountAlreadyInitialized
  Query.check (← Query.same (.owner 3) (.account 2)) Err.illegalOwner
  Query.check ((← Query.size 3) == MktOff.size) Err.invalidAccountData
  Query.check ((← Query.tag 3 MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  Query.check ((← Query.byte 3 MktOff.status) != STATUS_TOMBSTONED) PErr.invalidStatus
  let oa0 ← Query.word 3 (MktOff.oracleAuth + 0)
  let oa1 ← Query.word 3 (MktOff.oracleAuth + 8)
  let oa2 ← Query.word 3 (MktOff.oracleAuth + 16)
  let oa3 ← Query.word 3 (MktOff.oracleAuth + 24)
  Query.check ((oa0 ||| oa1 ||| oa2 ||| oa3) != 0) PErr.unauthorized
  let pdaBump ← Query.argByteAt 1
  let feedType ← Query.argByteAt 2
  let qFeedType ← Query.argByteAt 3
  let maxFeedAge ← Query.argAt 4
  let maxConfBps ← Query.argAt 12
  let fundBpsStep ← Query.argAt 20
  Query.check (feedType <= FEED_SWITCHBOARD) OErr.badFeedFormat
  Query.check (maxFeedAge >= 1 && maxFeedAge <= MAX_ORACLE_STALENESS && maxConfBps <= BPS_DEN &&
    fundBpsStep <= BPS_DEN) PErr.invalidParams
  return ⟨adpLen, pdaBump, feedType, qFeedType, maxFeedAge, maxConfBps, fundBpsStep⟩

/-- Op 1 guards: adapter owner, size and magic, then the bound program and market. Returns the size.
    Account roles: `0` adapter, `1` market, `2` feed, `3` PDA signer, `4` percolator program. -/
@[inline] def crankGuards : LeanSVM.Verify.Query (Fin 5) 0 UInt64 := do
  Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
  let adpLen ← Query.size 0
  Query.check (validAdapterSize adpLen) Err.invalidAccountData
  Query.check ((← Query.tag 0 AdpOff.magic) == MAGIC_ADAPTER) PErr.invalidMagic
  Query.check (← Query.same (.account 4) (.field 0 AdpOff.percProg)) OErr.progMismatch
  Query.check (← Query.same (.account 1) (.field 0 AdpOff.market)) PErr.marketMismatch
  return adpLen

/-! `run` equations: each `Query` primitive is the corresponding `AccountView` or load operation. -/

section RunEqs
variable {ι α β : Type} {l : Nat} (p : LeanSVM.Verify.Query.Cursor ι)

theorem run_bind (q : LeanSVM.Verify.Query ι l α) (f : α → LeanSVM.Verify.Query ι l β) :
    (q >>= f).run p = q.run p >>= fun a => (f a).run p := rfl
theorem run_pure (a : α) : (Pure.pure a : LeanSVM.Verify.Query ι l α).run p = Pure.pure a := rfl
theorem run_check (b : Bool) (e : UInt64) : (Query.check b e : LeanSVM.Verify.Query ι l Unit).run p =
    SolanaM.require b e := rfl
theorem run_same (a b : Query.Key ι) : (Query.same a b : LeanSVM.Verify.Query ι l Bool).run p =
    pubkeyEq (a.ptr p) (b.ptr p) := rfl
theorem run_signer (i : ι) : (Query.signer i : LeanSVM.Verify.Query ι l Bool).run p =
    AccountView.isSigner (p.slot i) := rfl
theorem run_writable (i : ι) : (Query.writable i : LeanSVM.Verify.Query ι l Bool).run p =
    AccountView.isWritable (p.slot i) := rfl
theorem run_lamports (i : ι) : (Query.lamports i : LeanSVM.Verify.Query ι l UInt64).run p =
    AccountView.lamports (p.slot i) := rfl
theorem run_size (i : ι) : (Query.size i : LeanSVM.Verify.Query ι l UInt64).run p =
    AccountView.dataLen (p.slot i) := rfl
theorem run_tag (i : ι) (o : UInt64) : (Query.tag i o : LeanSVM.Verify.Query ι l UInt32).run p =
    loadU32 (AccountView.dataPtr (p.slot i)) o := rfl
theorem run_byte (i : ι) (o : UInt64) : (Query.byte i o : LeanSVM.Verify.Query ι l UInt8).run p =
    loadU8 (AccountView.dataPtr (p.slot i)) o := rfl
theorem run_word (i : ι) (o : UInt64) : (Query.word i o : LeanSVM.Verify.Query ι l UInt64).run p =
    loadU64 (AccountView.dataPtr (p.slot i)) o := rfl
theorem run_argByteAt (o : UInt64) : (Query.argByteAt o : LeanSVM.Verify.Query ι l UInt8).run p =
    loadU8 p.ix.ptr o := rfl
theorem run_argAt (o : UInt64) : (Query.argAt o : LeanSVM.Verify.Query ι l UInt64).run p =
    loadU64 p.ix.ptr o := rfl

end RunEqs

/-- Op 1 commit: `newId != 0` stores the accepting slot and the publication identifier, else nothing. -/
@[inline] def publicationWrites (newId curSlot : UInt64) : LeanSVM.Writes :=
  condWrites (newId != 0)
    (Writes.put AdpOff.lastValidBaseSlot curSlot (Writes.put AdpOff.lastBaseId newId Writes.nil))
    Writes.nil

/-- Op 1 (`Crank`). `prefixStage` returns `(newId, curSlot)`. Account `0` is the adapter. -/
@[inline] def crankStage (prefixStage : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64)) :
    VerifiedPostStage (Fin 1) 0 (UInt64 × UInt64) Unit Unit :=
  VerifiedPostStageN.mk1 prefixStage 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun g _ _ _ => publicationWrites g.1 g.2)

/-- Op 0 (`InitAdapter`). `prefixStage` returns `(maxFeedAge, maxConfBps, fundingBpsPerStep)`.
    Account `0` is the adapter. -/
@[inline] def initStage (prefixStage : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64 × UInt64)) :
    VerifiedPostStage (Fin 1) 0 (UInt64 × UInt64 × UInt64) Unit Unit :=
  VerifiedPostStageN.mk1 prefixStage 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun g _ _ _ =>
      Writes.put AdpOff.maxFeedAge g.1
        (Writes.put AdpOff.maxConfBps g.2.1
          (Writes.put AdpOff.fundingBpsPerStep g.2.2 Writes.nil)))

/-- `>>=` distributes over `if`, used to flatten a stage back into straight-line form. -/
theorem solanaM_ite_bind {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β) :
    ((if c then t else e) >>= f) = (if c then t >>= f else e >>= f) := by
  split
  · rfl
  · rfl

/-- The declarative `crankStage` runs as the prefix followed by the two guarded stores. -/
theorem crankStage_run (pre : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64))
    (p : LeanSVM.Verify.Query.Cursor (Fin 1)) :
    (crankStage pre).run (Pure.pure 0) p = pre p >>= fun g =>
      if g.1 != 0 then
        storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.lastValidBaseSlot g.2 >>= fun _ =>
          storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.lastBaseId g.1
      else Pure.pure () := by
  show (pre p >>= fun g => ((crankStage pre).postHandler g).run (Pure.pure 0) p) = _
  refine congrArg _ (funext fun g => funext fun s => ?_)
  show (publicationWrites g.1 g.2).emit (AccountView.dataPtr (p.slot 0)) (Pure.pure ()) s = _
  unfold publicationWrites LeanSVM.Verify.DslBranch.condWrites
  dsimp only
  split
  · rfl
  · rfl

/-- The declarative `initStage` runs as the prefix followed by the three config stores. -/
theorem initStage_run (pre : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64 × UInt64))
    (p : LeanSVM.Verify.Query.Cursor (Fin 1)) :
    (initStage pre).run (Pure.pure 0) p = pre p >>= fun g =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.maxFeedAge g.1 >>= fun _ =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.maxConfBps g.2.1 >>= fun _ =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.fundingBpsPerStep g.2.2 >>= fun _ =>
      Pure.pure () := by
  show (pre p >>= fun g => ((initStage pre).postHandler g).run (Pure.pure 0) p) = _
  refine congrArg _ (funext fun g => funext fun s => ?_)
  rfl

end Percolator.Oracle.Impl
