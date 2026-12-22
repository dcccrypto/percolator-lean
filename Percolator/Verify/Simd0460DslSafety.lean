import LeanSVM.Verify.Simd0460Bridge
import Percolator.Core.Impl.InitOpsDsl
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Governance.Impl.Handlers

/-!
# Percolator.Verify.Simd0460DslSafety

SIMD-0460 (`LeanSVM.Verify.Simd0460` + `Simd0460Bridge`) strict `data_len` read safety for ALL
Percolator `#128` `VerifiedHandlerEv` DSL handlers:
- Core Op 0 (`initDexCheckHandler`, `initDexWriteHandler`), Op 2 (`createMarketValidateHandler`,
  `createMarketInitHandler`), Op 4 (`updateOracleHandler`), Op 5 (`initPortfolioHandler`),
  Op 14 (`startWindDownHandler`), Op 22 (`clearMatcherHandler`, `bindMatcherHandler`)
- Governance Op 5 (`finalizeProposalHandler`)

Proves `VerifiedHandlerEv.simd0460_read_safe` (`Bounded`, `AccountRegion.load = true`,
`GrowthReserveIndependent`) and `VerifiedHandlerEv.strictDataReadSafe_of_strictQuery`
(`StrictDataReadSafe` under `Simd0460.StrictM` on every `serializeTx`, including short accounts).
For Core Op 2, `createMarketValidateHandler` uses `ix.size < 2 ^ 64` (discharged unconditionally by
`TxSlotBundle`), and stage-2 `createMarketInitHandler` uses the post-validation `Dex.size` guard
discharged by `createMarketValidateHandler` (`Percolator/Core/SimpleOps.lean:53-55`).
-/

set_option autoImplicit false

namespace Percolator.Verify.Simd0460Safety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.Simd0460
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core.Impl Percolator.Governance.Impl Percolator.GovernanceModule

/-- Combined SIMD-0460 read-safety bundle returned by `VerifiedHandlerEv.simd0460_read_safe`. -/
abbrev EvReadSafeBundle {ι α β : Type} {len : UInt64} (h : VerifiedHandlerEv ι len α β) : Prop :=
  h.toUpdateEv.Bounded ∧
  (∀ x (i : ι) (spec : AccountSpec ι) (off : UInt64) (w : Nat) (delta : Int),
    spec.Sat x i → 0 < w → off.toNat + w ≤ spec.minSize.toNat →
    (Query.region x i delta).load off.toNat w = true) ∧
  (∀ x p s, len.toNat ≤ x.ix.size →
    GrowthReserveIndependent len.toNat x p h.toUpdateEv.read.run s)

/-- `StrictQuery` mirror of `Percolator.Core.Impl.readKey` (32-byte header pubkey read). -/
def strictReadKey {ι : Type} {l : Nat} (i : ι) : StrictQuery ι l Pubkey :=
  ⟨readKey i,
   fun p => StrictM.loadPubkey (AccountView.keyPtr (p.slot i)) 0,
   fun h _ => h.key (.account i) trivial⟩

/-- `StrictQuery` mirror of `Percolator.Core.Impl.optArgU64` (guarded optional `ix` word read). -/
def strictOptArgU64 {ι : Type} {l : Nat} (off : UInt64) : StrictQuery ι l UInt64 :=
  ⟨optArgU64 off,
   fun p => if p.ix.len >= off + 8 then StrictM.loadU64 p.ix.ptr off else StrictM.pure 0,
   fun {x _ _} h fit => by
     rw [h.ixLen]
     by_cases hGe : (UInt64.ofNat x.ix.size ≥ off + 8)
     · simp only [hGe, ↓reduceIte, optArgU64, StrictStep.ofExcept]
       have hN := UInt64.le_iff_toNat_le.mp hGe
       rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit.1,
         UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt fit.2] at hN
       exact h.argAt off hN
     · simp only [hGe, ↓reduceIte, optArgU64, StrictStep.ofExcept]
       rfl⟩

/-- `StrictQuery` mirror of `Percolator.Core.Impl.optArgPubkeyOr` (guarded optional `ix` pubkey). -/
def strictOptArgPubkeyOr {ι : Type} {l : Nat} (off : UInt64) : StrictQuery ι l UInt64 :=
  ⟨optArgPubkeyOr off,
   fun p => if p.ix.len >= off + 32 then do
       let w0 ← StrictM.loadU64 p.ix.ptr off
       let w1 ← StrictM.loadU64 p.ix.ptr (off + 8)
       let w2 ← StrictM.loadU64 p.ix.ptr (off + 16)
       let w3 ← StrictM.loadU64 p.ix.ptr (off + 24)
       StrictM.pure (w0 ||| w1 ||| w2 ||| w3)
     else StrictM.pure 0,
   fun {x _ _} h fit => by
     rw [h.ixLen]
     by_cases hGe : (UInt64.ofNat x.ix.size ≥ off + 32)
     · simp only [hGe, ↓reduceIte, optArgPubkeyOr, StrictStep.ofExcept]
       have hFit2 := fit.2
       have hN := UInt64.le_iff_toNat_le.mp hGe
       rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit.1,
         UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt hFit2] at hN
       have hO : ∀ k : UInt64, k.toNat ≤ 24 → (off + k).toNat + 8 ≤ x.ix.size := fun k hk => by
         rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
         omega
       simp only [Bind.bind, StrictM.bind, h.argAt off (by omega),
         h.argAt (off + 8) (hO 8 (by decide)), h.argAt (off + 16) (hO 16 (by decide)),
         h.argAt (off + 24) (hO 24 (by decide)), StrictM.pure]
     · simp only [hGe, ↓reduceIte, optArgPubkeyOr, StrictStep.ofExcept]
       rfl⟩

private theorem sat_fits {ι : Type} {x : Inputs ι} {i : ι} {spec : AccountSpec ι}
    {off : UInt64} {w : Nat} (hSat : spec.Sat x i) (hw : 0 < w)
    (hLe : off.toNat + w ≤ spec.minSize.toNat) : Fits x i off w :=
  hSat.fits hw hLe

private theorem sat_keyFits {ι : Type} {x : Inputs ι} {i : ι} {spec : AccountSpec ι}
    {off : UInt64} (hSat : spec.Sat x i) (hLe : off.toNat + 32 ≤ spec.minSize.toNat) :
    Query.Key.fits x (.field i off) :=
  hSat.fits (by decide) hLe

private theorem startWindDown_wf : ∀ q ∈ startWindDownHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [startWindDownHandler] at hq
  rw [hq]
  dsimp only [AccountSpec.WellFormed, marketSpec]
  exact ⟨trivial, by decide⟩

private theorem startWindDown_read_bounded (x : Inputs (Fin 1)) (_ : 1 ≤ x.ix.size)
    (hSat : ∀ q ∈ startWindDownHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ startWindDownHandler.distinct, x.key q.1 ≠ x.key q.2) :
    startWindDownHandler.read.bounded x := by
  have hM := hSat (0, marketSpec) (by simp [startWindDownHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 14 (`startWindDownHandler.read`). -/
def startWindDownStrictRead : StrictQuery (Fin 1) 1 (UInt64 × UInt64 × UInt64) := do
  let sz ← StrictQuery.size 0
  StrictQuery.check (sz == Market.size) Err.invalidAccountData
  let st ← StrictQuery.byte 0 Market.statusOff
  StrictQuery.check (st == STATUS_ACTIVE) PErr.invalidStatus
  let w0 ← StrictQuery.word 0 Market.magicOff
  let last ← StrictQuery.word 0 Market.lastOracleSlotOff
  let limit ← StrictQuery.word 0 Market.maxStalenessOff
  return (w0, last, limit)

theorem startWindDown_simd0460_read_safe : EvReadSafeBundle startWindDownHandler :=
  VerifiedHandlerEv.simd0460_read_safe startWindDownHandler startWindDown_wf startWindDown_read_bounded

theorem startWindDown_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 1 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 1) startWindDownHandler.specs startWindDownHandler.errAlias
        startWindDownHandler.distinct startWindDownStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery startWindDownHandler startWindDownStrictRead
    rfl startWindDown_wf startWindDown_read_bounded b index full delta

private theorem clearMatcher_wf : ∀ q ∈ clearMatcherHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [clearMatcherHandler] at hq
  rcases hq with rfl | rfl
  · dsimp only [AccountSpec.WellFormed, portfolioSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩

private theorem clearMatcher_read_bounded (x : Inputs (Fin 2)) (_ : 1 ≤ x.ix.size)
    (hSat : ∀ q ∈ clearMatcherHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ clearMatcherHandler.distinct, x.key q.1 ≠ x.key q.2) :
    clearMatcherHandler.read.bounded x := by
  have hP := hSat (0, portfolioSpec) (by simp [clearMatcherHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨sat_keyFits hP (by decide), trivial⟩,
    fun _ _ => trivial⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 22 (`clearMatcherHandler.read`). -/
def clearMatcherStrictRead : StrictQuery (Fin 2) 1 Unit := do
  let sz ← StrictQuery.size 0
  StrictQuery.check (sz == PflOff.size) Err.invalidAccountData
  let ok ← StrictQuery.same (.field 0 PortfolioHeader.ownerOff) (.account 1)
  StrictQuery.check ok PErr.ownerMismatch

theorem clearMatcher_simd0460_read_safe : EvReadSafeBundle clearMatcherHandler :=
  VerifiedHandlerEv.simd0460_read_safe clearMatcherHandler clearMatcher_wf clearMatcher_read_bounded

theorem clearMatcher_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 2 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 1) clearMatcherHandler.specs clearMatcherHandler.errAlias
        clearMatcherHandler.distinct clearMatcherStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery clearMatcherHandler clearMatcherStrictRead
    rfl clearMatcher_wf clearMatcher_read_bounded b index full delta

private theorem bindMatcher_wf : ∀ q ∈ bindMatcherHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [bindMatcherHandler] at hq
  rcases hq with rfl | rfl
  · dsimp only [AccountSpec.WellFormed, portfolioSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩

private theorem bindMatcher_read_bounded (x : Inputs (Fin 3)) (_ : 1 ≤ x.ix.size)
    (hSat : ∀ q ∈ bindMatcherHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ bindMatcherHandler.distinct, x.key q.1 ≠ x.key q.2) :
    bindMatcherHandler.read.bounded x := by
  have hP := hSat (0, portfolioSpec) (by simp [bindMatcherHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨sat_keyFits hP (by decide), trivial⟩,
    fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 22 (`bindMatcherHandler.read`). -/
def bindMatcherStrictRead : StrictQuery (Fin 3) 1 Pubkey := do
  let sz ← StrictQuery.size 0
  StrictQuery.check (sz == PflOff.size) Err.invalidAccountData
  let ok ← StrictQuery.same (.field 0 PortfolioHeader.ownerOff) (.account 1)
  StrictQuery.check ok PErr.ownerMismatch
  strictReadKey 2

theorem bindMatcher_simd0460_read_safe : EvReadSafeBundle bindMatcherHandler :=
  VerifiedHandlerEv.simd0460_read_safe bindMatcherHandler bindMatcher_wf bindMatcher_read_bounded

theorem bindMatcher_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 3 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 1) bindMatcherHandler.specs bindMatcherHandler.errAlias
        bindMatcherHandler.distinct bindMatcherStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery bindMatcherHandler bindMatcherStrictRead
    rfl bindMatcher_wf bindMatcher_read_bounded b index full delta

private theorem updateOracle_wf : ∀ q ∈ updateOracleHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [updateOracleHandler] at hq
  rcases hq with rfl | rfl
  · dsimp only [AccountSpec.WellFormed, marketSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩

private theorem updateOracle_read_bounded (x : Inputs (Fin 2)) (_ : 18 ≤ x.ix.size)
    (hSat : ∀ q ∈ updateOracleHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ updateOracleHandler.distinct, x.key q.1 ≠ x.key q.2) :
    updateOracleHandler.read.bounded x := by
  have hM := hSat (0, marketSpec) (by simp [updateOracleHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => ⟨⟨sat_keyFits hM (by decide), trivial⟩,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide),
    fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 4 (`updateOracleHandler.read`). -/
def updateOracleStrictRead : StrictQuery (Fin 2) 18 OracleRead := do
  StrictQuery.check ((← StrictQuery.size 0) == Market.size) Err.invalidAccountData
  StrictQuery.check ((← StrictQuery.byte 0 Market.statusOff) == STATUS_ACTIVE) PErr.invalidStatus
  StrictQuery.check (← StrictQuery.same (.field 0 Market.oracleAuthOff) (.account 1)) PErr.unauthorized
  let ix ← StrictQuery.pure (← StrictQuery.arg 1, ((← StrictQuery.arg 9) &&& 0xFF).toUInt8,
    ← StrictQuery.arg 10)
  let core ← StrictQuery.pure (← StrictQuery.word 0 Market.lastOracleSlotOff,
    ← StrictQuery.word 0 Market.markPriceOff, ← StrictQuery.word 0 Market.maxMoveBpsOff,
    ← StrictQuery.word 0 Market.fundingCfgOff)
  let book ← StrictQuery.pure (← StrictQuery.word 0 Market.oiLongOff,
    ← StrictQuery.word 0 Market.oiShortOff, ← StrictQuery.word 0 Market.rawBasisLongOff,
    ← StrictQuery.word 0 Market.rawBasisShortOff)
  let ks ← StrictQuery.pure (← StrictQuery.word 0 Market.kLongOff,
    ← StrictQuery.word 0 Market.kShortOff, ← StrictQuery.word 0 Market.premiumEwmaOff)
  StrictQuery.pure (ix, core, book, ks)

theorem updateOracle_simd0460_read_safe : EvReadSafeBundle updateOracleHandler :=
  VerifiedHandlerEv.simd0460_read_safe updateOracleHandler updateOracle_wf updateOracle_read_bounded

theorem updateOracle_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 2 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 18) updateOracleHandler.specs updateOracleHandler.errAlias
        updateOracleHandler.distinct updateOracleStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery updateOracleHandler updateOracleStrictRead
    rfl updateOracle_wf updateOracle_read_bounded b index full delta

private theorem initPortfolio_wf : ∀ q ∈ initPortfolioHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [initPortfolioHandler] at hq
  rcases hq with rfl | rfl | rfl
  · dsimp only [AccountSpec.WellFormed, simpleDexSpec]
    exact ⟨trivial, by decide⟩
  · dsimp only [AccountSpec.WellFormed, freshPflSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩

private theorem initPortfolio_read_bounded (x : Inputs (Fin 3)) (_ : 1 ≤ x.ix.size)
    (_ : ∀ q ∈ initPortfolioHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ initPortfolioHandler.distinct, x.key q.1 ≠ x.key q.2) :
    initPortfolioHandler.read.bounded x :=
  ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 5 (`initPortfolioHandler.read`). -/
def initPortfolioStrictRead : StrictQuery (Fin 3) 1 (Pubkey × Pubkey) := do
  StrictQuery.check ((← StrictQuery.size 0) == Dex.size) Err.invalidAccountData
  StrictQuery.check ((← StrictQuery.size 1) == PflOff.size) Err.invalidAccountData
  return (← strictReadKey 0, ← strictReadKey 2)

theorem initPortfolio_simd0460_read_safe : EvReadSafeBundle initPortfolioHandler :=
  VerifiedHandlerEv.simd0460_read_safe initPortfolioHandler initPortfolio_wf initPortfolio_read_bounded

theorem initPortfolio_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 3 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 1) initPortfolioHandler.specs initPortfolioHandler.errAlias
        initPortfolioHandler.distinct initPortfolioStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery initPortfolioHandler initPortfolioStrictRead
    rfl initPortfolio_wf initPortfolio_read_bounded b index full delta

private theorem initDexCheck_wf : ∀ q ∈ initDexCheckHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [initDexCheckHandler] at hq
  rcases hq with rfl | rfl | rfl
  · dsimp only [AccountSpec.WellFormed, freshAccountSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

private theorem initDexCheck_read_bounded (x : Inputs (Fin 6)) (_ : 12 ≤ x.ix.size)
    (_ : ∀ q ∈ initDexCheckHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ initDexCheckHandler.distinct, x.key q.1 ≠ x.key q.2) :
    initDexCheckHandler.read.bounded x :=
  ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩

/-- `StrictQuery` mirror of Core Op 0 (`initDexCheckHandler.read`). -/
def initDexCheckStrictRead : StrictQuery (Fin 6) 12 (Pubkey × Pubkey × UInt8 × UInt64) := do
  StrictQuery.check ((← StrictQuery.size 0) == Dex.size) Err.invalidAccountData
  StrictQuery.check (!(← StrictQuery.signer 3)) PErr.invalidParams
  let tokKey ← strictReadKey 4
  let sysKey ← strictReadKey 5
  let hdr ← StrictQuery.arg 0
  let rent ← StrictQuery.arg 4
  StrictQuery.pure (tokKey, sysKey, ((hdr >>> 24) &&& 0xFF).toUInt8, rent)

theorem initDexCheck_simd0460_read_safe : EvReadSafeBundle initDexCheckHandler :=
  VerifiedHandlerEv.simd0460_read_safe initDexCheckHandler initDexCheck_wf initDexCheck_read_bounded

theorem initDexCheck_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 6 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 12) initDexCheckHandler.specs initDexCheckHandler.errAlias
        initDexCheckHandler.distinct initDexCheckStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery initDexCheckHandler initDexCheckStrictRead
    rfl initDexCheck_wf initDexCheck_read_bounded b index full delta

/-- `StrictQuery` mirror of Core Op 0 (`initDexWriteHandler.read`, zero account-data reads). -/
def initDexWriteStrictRead : StrictQuery (Fin 6) 12 (UInt64 × Pubkey × Pubkey) := do
  let hdr ← StrictQuery.arg 0
  let mintKey ← strictReadKey 2
  let vaultKey ← strictReadKey 3
  StrictQuery.pure (hdr, mintKey, vaultKey)

theorem initDexWrite_simd0460_read_safe : EvReadSafeBundle initDexWriteHandler :=
  VerifiedHandlerEv.simd0460_read_safe initDexWriteHandler
    (by
      intro q hq
      simp [initDexWriteHandler] at hq)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)

theorem initDexWrite_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 6 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 12) initDexWriteHandler.specs initDexWriteHandler.errAlias
        initDexWriteHandler.distinct initDexWriteStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery initDexWriteHandler initDexWriteStrictRead
    rfl
    (by
      intro q hq
      simp [initDexWriteHandler] at hq)
    (fun _ _ _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩)
    b index full delta

/-- `StrictQuery` mirror of Core Op 2 (`createMarketValidateHandler.read`). -/
def createMarketValidateStrictRead : StrictQuery (Fin 4) 81 CreateMktValRead := do
  StrictQuery.check ((← StrictQuery.size 0) == Dex.size) Err.invalidAccountData
  StrictQuery.check ((← StrictQuery.size 1) == Market.size) Err.invalidAccountData
  StrictQuery.check (← StrictQuery.same (.field 0 Dex.quoteMintOff) (.account 2)) PErr.mintMismatch
  let p1 ← StrictQuery.pure (← StrictQuery.arg 1, ← StrictQuery.arg 9, ← StrictQuery.arg 17,
    ← StrictQuery.arg 25, ← StrictQuery.arg 33)
  let p2 ← StrictQuery.pure (← StrictQuery.arg 41, ← StrictQuery.arg 49, ← StrictQuery.arg 65,
    ← StrictQuery.arg 73)
  let fundingCfg ← strictOptArgU64 113
  let mfWord ← strictOptArgU64 115
  let maxFrontBps : UInt64 := (mfWord >>> 48) &&& 0xFFFF
  let mid ← StrictQuery.word 0 Dex.nextMarketIdOff
  let rewKeyOr ← strictOptArgPubkeyOr 81
  StrictQuery.pure (p1, p2, (fundingCfg, maxFrontBps, mid, rewKeyOr))

theorem createMarketValidateStrictRead_toQuery :
    createMarketValidateStrictRead.toQuery = createMarketValidateHandler.read := rfl

private theorem createMarketValidate_wf :
    ∀ q ∈ createMarketValidateHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [createMarketValidateHandler] at hq
  rcases hq with rfl | rfl
  · dsimp only [AccountSpec.WellFormed, adminDexSpec]
    exact ⟨trivial, by decide⟩
  · dsimp only [AccountSpec.WellFormed, freshAccountSpec]
    exact ⟨trivial, by decide⟩

private theorem createMarketValidate_read_bounded (x : Inputs (Fin 4)) (hIxLt64 : x.ix.size < 2 ^ 64)
    (hSat : ∀ q ∈ createMarketValidateHandler.specs, q.2.Sat x q.1) :
    createMarketValidateHandler.read.bounded x := by
  have hD := hSat (0, adminDexSpec) (by simp [createMarketValidateHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨⟨sat_keyFits hD (by decide), trivial⟩, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨⟨hIxLt64, by decide⟩, fun _ _ => ⟨⟨hIxLt64, by decide⟩,
    fun _ _ => ⟨sat_fits hD (by decide) (by decide),
    fun _ _ => ⟨⟨hIxLt64, by decide⟩, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem createMarketValidate_toUpdateEv_bounded (x : Inputs (Fin 4))
    (_hLen : 81 ≤ x.ix.size) (hIxLt64 : x.ix.size < 2 ^ 64) :
    createMarketValidateHandler.toUpdateEv.read.bounded x := by
  refine ⟨checkSpecs_bounded createMarketValidateHandler.specs createMarketValidate_wf x,
    fun _ hOk => ?_⟩
  have hSat := (checkSpecs_eval_ok_iff createMarketValidateHandler.specs x).mp hOk
  exact ⟨trivial, fun _ _ => createMarketValidate_read_bounded x hIxLt64 hSat⟩

/-- Core Op 2 (`createMarketValidateHandler`) SIMD-0460 read safety bundle (under `ix.size < 2 ^ 64`,
    which holds unconditionally for every `TxSlotBundle`). -/
theorem createMarketValidate_simd0460_read_safe :
    (∀ x, 81 ≤ x.ix.size → x.ix.size < 2 ^ 64 →
      createMarketValidateHandler.toUpdateEv.read.bounded x) ∧
    (∀ x (i : Fin 4) (spec : AccountSpec (Fin 4)) (off : UInt64) (w : Nat) (delta : Int),
      spec.Sat x i → 0 < w → off.toNat + w ≤ spec.minSize.toNat →
      (Query.region x i delta).load off.toNat w = true) ∧
    (∀ x p s, 81 ≤ x.ix.size → x.ix.size < 2 ^ 64 →
      GrowthReserveIndependent 81 x p createMarketValidateHandler.toUpdateEv.read.run s) :=
  ⟨fun x hLen hLt => createMarketValidate_toUpdateEv_bounded x hLen hLt,
   fun _ _ _ _ _ delta hSat hw hFit => Query.Fits.load (hSat.fits hw hFit) delta,
   fun x _ _ hLen hLt =>
     Query.growthReserveIndependent_of_bounded createMarketValidateHandler.toUpdateEv.read
       (createMarketValidate_toUpdateEv_bounded x hLen hLt)⟩

theorem createMarketValidate_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 4 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 81) createMarketValidateHandler.specs
        createMarketValidateHandler.errAlias createMarketValidateHandler.distinct
        createMarketValidateStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) := by
  have hIxLt64 : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  unfold StrictQuery.runGuarded
  have hEnough : decide ((Query.slotCursor b index).ix.len ≥ 81) = true ↔ 81 ≤ ix.size := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    change (81 : UInt64).toNat ≤ b.ixSlice.len.toNat ↔ 81 ≤ ix.size
    rw [b.ixSlice_len_toNat]
    rfl
  by_cases hLen : 81 ≤ ix.size
  · have hCond : decide ((Query.slotCursor b index).ix.len ≥ 81) = true := hEnough.mpr hLen
    simp only [Bind.bind, StrictM.require, hCond, ↓reduceIte]
    have hBound : (StrictQuery.guardedRead createMarketValidateHandler.specs
        createMarketValidateHandler.errAlias createMarketValidateHandler.distinct
        createMarketValidateStrictRead).toQuery.bounded (Query.inputs c ms sg ix pid index) := by
      rw [StrictQuery.guardedRead_toQuery, createMarketValidateStrictRead_toQuery]
      exact createMarketValidate_toUpdateEv_bounded _ hLen hIxLt64
    exact (StrictQuery.guardedRead createMarketValidateHandler.specs
        createMarketValidateHandler.errAlias createMarketValidateHandler.distinct
        createMarketValidateStrictRead).strictDataReadSafe_of_bounded
      (StrictDecodes.ofTxSlotBundle b index full hLen delta) hBound
  · have hCond : decide ((Query.slotCursor b index).ix.len ≥ 81) = false :=
      Bool.eq_false_iff.mpr (fun hc => hLen (hEnough.mp hc))
    simp only [Bind.bind, StrictM.require, hCond, Bool.false_eq_true, ↓reduceIte]
    exact strictDataReadSafe_of_programError rfl

/-- `StrictQuery` mirror of Core Op 2 stage 2 (`createMarketInitHandler.read`). -/
def createMarketInitStrictRead : StrictQuery (Fin 4) 81 CreateMktInitRead := do
  let p1 ← StrictQuery.pure (← StrictQuery.arg 1, ← StrictQuery.arg 9, ← StrictQuery.arg 17,
    ← StrictQuery.arg 25, ← StrictQuery.arg 33)
  let p2 ← StrictQuery.pure (← StrictQuery.arg 41, ← StrictQuery.arg 49, ← StrictQuery.arg 65,
    ← StrictQuery.arg 73)
  let fundingCfg ← strictOptArgU64 113
  let mfWord ← strictOptArgU64 115
  let maxFrontBps : UInt64 := (mfWord >>> 48) &&& 0xFFFF
  let nextMid ← StrictQuery.word 0 Dex.nextMarketIdOff
  let dexKey ← strictReadKey 0
  let oracleKey ← strictReadKey 3
  StrictQuery.pure (p1, p2, (fundingCfg, maxFrontBps, nextMid - 1), (dexKey, oracleKey))

theorem createMarketInitStrictRead_toQuery :
    createMarketInitStrictRead.toQuery = createMarketInitHandler.read := rfl

private theorem createMarketInit_read_bounded (x : Inputs (Fin 4)) (hIxLt64 : x.ix.size < 2 ^ 64)
    (hDexFit : Query.Fits x 0 Dex.nextMarketIdOff 8) :
    createMarketInitHandler.read.bounded x :=
  ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨hIxLt64, by decide⟩,
    fun _ _ => ⟨⟨hIxLt64, by decide⟩, fun _ _ => ⟨hDexFit, fun _ _ => ⟨trivial,
    fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Core Op 2 stage 2 (`createMarketInitHandler`) SIMD-0460 `StrictDataReadSafe` &
    `GrowthReserveIndependent` on `serializeTx`, under the post-validation `Dex.size` length
    precondition discharged by stage 1 (`createMarketValidateHandler`, `SimpleOps.lean:53-55`). -/
theorem createMarketInit_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 4 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (hLen : 81 ≤ ix.size)
    (hDexSz : (b.acct (index 0)).data.size = Dex.size.toNat) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 81) createMarketInitHandler.specs
        createMarketInitHandler.errAlias createMarketInitHandler.distinct
        createMarketInitStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) ∧
    GrowthReserveIndependent 81 (Query.inputs c ms sg ix pid index) (Query.slotCursor b index)
      createMarketInitHandler.toUpdateEv.read.run b.sPre := by
  have hIxLt64 : ix.size < 2 ^ 64 := by
    have := b.hB.2.2
    omega
  have hDexFit : Query.Fits (Query.inputs c ms sg ix pid index) 0 Dex.nextMarketIdOff 8 := by
    unfold Query.Fits AccountRegion.fits
    change Dex.nextMarketIdOff.toNat + 8 ≤ (UInt64.ofNat (b.acct (index 0)).data.size).toNat
    rw [hDexSz]
    decide
  have hBound : createMarketInitHandler.toUpdateEv.read.bounded (Query.inputs c ms sg ix pid index) :=
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => createMarketInit_read_bounded _ hIxLt64 hDexFit⟩⟩
  refine ⟨?_, Query.growthReserveIndependent_of_bounded createMarketInitHandler.toUpdateEv.read hBound⟩
  unfold StrictQuery.runGuarded
  have hCond : decide ((Query.slotCursor b index).ix.len ≥ 81) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    change (81 : UInt64).toNat ≤ b.ixSlice.len.toNat
    rw [b.ixSlice_len_toNat]
    exact hLen
  simp only [Bind.bind, StrictM.require, hCond, ↓reduceIte]
  have hBoundSq : (StrictQuery.guardedRead createMarketInitHandler.specs
      createMarketInitHandler.errAlias createMarketInitHandler.distinct
      createMarketInitStrictRead).toQuery.bounded (Query.inputs c ms sg ix pid index) := by
    rw [StrictQuery.guardedRead_toQuery, createMarketInitStrictRead_toQuery]
    exact hBound
  exact (StrictQuery.guardedRead createMarketInitHandler.specs
      createMarketInitHandler.errAlias createMarketInitHandler.distinct
      createMarketInitStrictRead).strictDataReadSafe_of_bounded
    (StrictDecodes.ofTxSlotBundle b index full hLen delta) hBoundSq

private theorem finalizeProposal_wf :
    ∀ q ∈ finalizeProposalHandler.specs, q.2.WellFormed := by
  intro q hq
  simp [finalizeProposalHandler] at hq
  rcases hq with rfl | rfl | rfl
  · dsimp only [AccountSpec.WellFormed, propWritableSpec]
    exact ⟨trivial, by decide⟩
  · dsimp only [AccountSpec.WellFormed, realmReadSpec]
    exact ⟨trivial, by decide⟩
  · exact ⟨trivial, trivial⟩

private theorem finalizeProposal_read_bounded (x : Inputs (Fin 3)) (_ : 1 ≤ x.ix.size)
    (hSat : ∀ q ∈ finalizeProposalHandler.specs, q.2.Sat x q.1)
    (_ : ∀ q ∈ finalizeProposalHandler.distinct, x.key q.1 ≠ x.key q.2) :
    finalizeProposalHandler.read.bounded x := by
  have hP := hSat (0, propWritableSpec) (by simp [finalizeProposalHandler])
  have hR := hSat (1, realmReadSpec) (by simp [finalizeProposalHandler])
  have hM := hSat (2, mintMinSpec) (by simp [finalizeProposalHandler])
  refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
    fun _ _ => ⟨⟨sat_keyFits hP (by decide), trivial⟩, fun _ _ => ⟨trivial,
    fun _ _ => ⟨⟨sat_keyFits hR (by decide), trivial⟩, fun _ _ => ⟨trivial,
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hP (by decide) (by decide),
    fun _ _ => ⟨sat_fits hR (by decide) (by decide),
    fun _ _ => ⟨sat_fits hM (by decide) (by decide), fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `StrictQuery` mirror of Governance Op 5 (`finalizeProposalHandler.read`). -/
def finalizeProposalStrictRead : StrictQuery (Fin 3) 1 FinalizeRead := do
  StrictQuery.check ((← StrictQuery.size 0) == GovProposal.size) Err.invalidAccountData
  StrictQuery.check ((← StrictQuery.size 1) == GovRealm.size) Err.invalidAccountData
  StrictQuery.check (← StrictQuery.same (.field 0 GovProposal.realmOff) (.account 1)) GErr.realmMismatch
  StrictQuery.check (← StrictQuery.same (.field 1 GovRealm.mintOff) (.account 2)) GErr.mintMismatch
  let w0 ← StrictQuery.word 0 0
  let passed ← StrictQuery.byte 0 GovProposal.passedOff
  let actionKind ← StrictQuery.byte 0 GovProposal.actionKindOff
  let endSlot ← StrictQuery.word 0 GovProposal.votingEndSlotOff
  let snapshot ← StrictQuery.word 0 GovProposal.snapshotSupplyOff
  let yesVotes ← StrictQuery.word 0 GovProposal.yesVotesOff
  let period ← StrictQuery.word 1 GovRealm.votingPeriodSlotsOff
  let liveSupply ← StrictQuery.word 2 36
  return ⟨w0, passed, actionKind, endSlot, snapshot, yesVotes, period, liveSupply⟩

theorem finalizeProposal_simd0460_read_safe : EvReadSafeBundle finalizeProposalHandler :=
  VerifiedHandlerEv.simd0460_read_safe finalizeProposalHandler
    finalizeProposal_wf finalizeProposal_read_bounded

theorem finalizeProposal_strictDataReadSafe {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c ms sg ix pid ms.length) (index : Fin 3 → Fin ms.length)
    (full : ∀ j, b.nonDup (index j) = true) (delta : Int := 0) :
    StrictDataReadSafe
      (StrictQuery.runGuarded (len := 1) finalizeProposalHandler.specs
        finalizeProposalHandler.errAlias finalizeProposalHandler.distinct
        finalizeProposalStrictRead (Query.slotCursor b index))
      (StrictState.ofSerializeTx c ms sg ix pid delta) :=
  VerifiedHandlerEv.strictDataReadSafe_of_strictQuery finalizeProposalHandler
    finalizeProposalStrictRead rfl finalizeProposal_wf finalizeProposal_read_bounded
    b index full delta

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Simd0460Safety."

end Percolator.Verify.Simd0460Safety
