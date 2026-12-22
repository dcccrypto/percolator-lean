import Percolator.Core.Proofs.LiquidateDslMode1
import Percolator.Core.Abi.Fixtures
import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreTradeFwd

/-!
# Op 12 (`Liquidate`) Non-Vacuity Witnesses & Complete Promise Bundle

Proves concrete outer-existential non-vacuity witnesses for all 3 Op 12 promises:
- `LiquidateMode0BankruptcySafetyNV` (Mode 0 bankrupt long, `oiLong` drops `2_000_000 -> 0`, leg 0 closed)
- `LiquidateMode1TakeoverAndPartialNV` (Mode 1 full `reqQty = 0` AND Mode 1 partial `reqQty = 500_000`)
- `LiquidateRejectsInvalidNV` (unsigned Mode 1 rejection)
and assembles `liquidateDsl_complete : LiquidateDslPromises`.
-/

namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels.Specs
  (PFrame Ctx Wall legLayout legLayout_ptr inFieldSpans_inSpan)
open Percolator.Verify.PromiseCoreKernelFootprints (Rec)
open Percolator.Verify.PromiseCoreKernelFwd
  (Synced SyncFits refHdr refLeg freeLegIfEmpty_fwd syncLegMargins_fwd settleAndRefreshLeg_fwd
   debitLegRaw_fwd findLegLoop_fwd debitLeg debitMkt clock_eq room_sub40 allocAt so64 soSp
   leg_in_pfl wall_sub other_of)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route)
open Percolator.Core.Proofs.LiqHelpers

/-! ### 1. Concrete Fixtures (`liq0Chain` Mode 0 Bankrupt, `liq1Chain` Mode 1 Full/Partial/Reject) -/

abbrev liqPid : Pubkey := Core.Abi.abiVaultPid
abbrev liqDexK : Pubkey := Core.Abi.abiDexKey
abbrev liqVaultK : Pubkey := Core.Abi.abiVaultKey
abbrev liqMktK : Pubkey := Core.Abi.abiWMktKey
abbrev liqPflK : Pubkey := Core.Abi.abiWPflKey
abbrev liqDestK : Pubkey := Core.Abi.abiWDestKey
abbrev liqMintK : Pubkey := Core.Abi.abiWMintKey
abbrev liqOwnK : Pubkey := Core.Abi.abiWOwnerKey
abbrev liqTakPflK : Pubkey := ⟨11, 11, 11, 11⟩
abbrev liqTakOwnK : Pubkey := ⟨12, 12, 12, 12⟩

def mkLiqMktAcct : ChainAcct :=
  ⟨liqMktK, liqPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++
    pubkeyToBytes liqDexK ++ List.replicate 32 0 ++
    u64ToLeBytes 10_000_000 ++ u64ToLeBytes 1 ++ List.replicate 16 0 ++
    u64ToLeBytes 10 ++ List.replicate 8 0 ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 500 ++ List.replicate 64 0 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes ADL_ONE ++ u64ToLeBytes ADL_ONE ++
    u64ToLeBytes K_ZERO ++ u64ToLeBytes K_ZERO ++ List.replicate 16 0 ++
    u64ToLeBytes 1 ++ u64ToLeBytes 100 ++ List.replicate 160 0⟩⟩, false⟩

def mkLiqVicPflAcct (lockedMm entryK : UInt64) : ChainAcct :=
  ⟨liqPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F, 1] ++ List.replicate 11 0 ++
    u64ToLeBytes lockedMm ++ pubkeyToBytes liqDexK ++ pubkeyToBytes liqOwnK ++
    u64ToLeBytes 0 ++ u64ToLeBytes 1_000_000 ++ u64ToLeBytes 2_000_000 ++ List.replicate 32 0 ++
    [1, 1, 0, 1] ++ List.replicate 12 0 ++ pubkeyToBytes liqMktK ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes entryK ++ u64ToLeBytes 0 ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 2_000_000 ++ u64ToLeBytes 1 ++
    u64ToLeBytes lockedMm ++ List.replicate 728 0⟩⟩, false⟩

def liqTakPflAcct : ChainAcct :=
  ⟨liqTakPflK, liqPid, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 20 0 ++
    pubkeyToBytes liqDexK ++ pubkeyToBytes liqTakOwnK ++
    u64ToLeBytes 5_000_000 ++ List.replicate 880 0⟩⟩, false⟩

def liqTakOwnAcct : ChainAcct :=
  ⟨liqTakOwnK, Pubkey.zero, 1, ByteArray.empty, false⟩

def liq0DexAcct : ChainAcct := Core.Abi.mkDexAcct 0 0
def liq0VaultAcct : ChainAcct := Core.Abi.mkTokAcct liqVaultK liqVaultK 0
def liq0DestAcct : ChainAcct := Core.Abi.mkTokAcct liqDestK liqOwnK 0
def liq0PflAcct : ChainAcct := mkLiqVicPflAcct 0 (K_ZERO + 1_000_000_000)
def liq0Accts : List ChainAcct :=
  [liq0DexAcct, mkLiqMktAcct, liq0PflAcct, liq0DestAcct, Core.Abi.abiMintAcct, liq0VaultAcct]
def liq0Chain : Chain := WitnessAuto.mkChain 2 liq0Accts
def liq0Metas : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK

def mkLiq1MktAcct : ChainAcct :=
  ⟨liqMktK, liqPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++
    pubkeyToBytes liqDexK ++ List.replicate 32 0 ++
    u64ToLeBytes 10_000_000 ++ u64ToLeBytes 1 ++ List.replicate 16 0 ++
    u64ToLeBytes 10 ++ List.replicate 8 0 ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 500 ++ u64ToLeBytes 100 ++ List.replicate 56 0 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes 2_000_000 ++ u64ToLeBytes 2_000_000 ++
    u64ToLeBytes ADL_ONE ++ u64ToLeBytes ADL_ONE ++
    u64ToLeBytes K_ZERO ++ u64ToLeBytes K_ZERO ++ List.replicate 16 0 ++
    u64ToLeBytes 1 ++ u64ToLeBytes 100 ++ List.replicate 160 0⟩⟩, false⟩

def liq1DexAcct : ChainAcct := Core.Abi.mkDexAcct 5_900_000 5_900_000
def liq1VaultAcct : ChainAcct := Core.Abi.mkTokAcct liqVaultK liqVaultK 5_900_000
def liq1PflAcct : ChainAcct := mkLiqVicPflAcct 900_000 K_ZERO
def liq1Accts : List ChainAcct :=
  [liq1DexAcct, mkLiq1MktAcct, liq1PflAcct, liq0DestAcct, Core.Abi.abiMintAcct,
   liq1VaultAcct, liqTakPflAcct, liqTakOwnAcct]
def liq1Chain : Chain := WitnessAuto.mkChain 2 liq1Accts
def liq1Metas : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqDestK liqMintK liqVaultK splTokenProgId
    (some (liqTakPflK, liqTakOwnK))
def liq1AliasMetas : List TxAccMeta :=
  liquidateMetas liqDexK liqMktK liqPflK liqVaultK liqMintK liqVaultK splTokenProgId
    (some (liqTakPflK, liqTakOwnK))

theorem liq0_setup :
    LocalTxSetup liq0Chain liq0Metas [] (liquidateIx 0 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1_setup_full :
    LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1_setup_part :
    LocalTxSetup liq1Chain liq1Metas [liqTakOwnK] (liquidateIx 1 500_000) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1_setup_rej :
    LocalTxSetup liq1Chain liq1Metas [] (liquidateIx 1 0) liqPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem liq1_bounds_alias :
    AgaveTxBounds liq1Chain liq1AliasMetas [liqTakOwnK] (liquidateIx 1 0) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

theorem liq0_vaultLive : VaultLive liq0Chain liq0Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq0Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq0Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liq0VaultAcct.splIsNative = 0) hNat

theorem liq1_vaultLive : VaultLive liq1Chain liq1Metas := by
  refine ⟨?_, ?_⟩
  · intro k _ a ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel
  · intro k _ a ha hOwn hSz hNat
    have hMem := List.mem_of_find?_eq_some ha
    simp only [liq1Accts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)
    · exact absurd (by decide +kernel : liq0DestAcct.splIsNative = 0) hNat
    · exact absurd hSz (by decide +kernel)
    · exact absurd (by decide +kernel : liq1VaultAcct.splIsNative = 0) hNat
    · exact absurd hOwn (by decide +kernel)
    · exact absurd hOwn (by decide +kernel)

/-! ### 2. Guard Rejection Non-Vacuity (`LiquidateRejectsInvalidNV`) -/

theorem liquidateRejectsInvalidNV_proved : LiquidateRejectsInvalidNV := by
  have hUnsig := liquidateRejectsInvalid_proved liq1Chain liqPid
    ⟨liqDexK, true⟩ ⟨liqMktK, true⟩ ⟨liqPflK, true⟩ ⟨liqDestK, true⟩
    ⟨liqMintK, false⟩ ⟨liqVaultK, true⟩ ⟨splTokenProgId, false⟩
    [⟨liqTakPflK, true⟩, ⟨liqTakOwnK, false⟩] [] (liquidateIx 1 0)
    liq1_setup_rej.bounds (by decide) (by decide)
    (.inr (.inr (.inr ⟨by decide, by decide, .inr (fun _ _ _ _ => by simp)⟩)))
  have hAlias := liquidateRejectsInvalid_proved liq1Chain liqPid
    ⟨liqDexK, true⟩ ⟨liqMktK, true⟩ ⟨liqPflK, true⟩ ⟨liqVaultK, true⟩
    ⟨liqMintK, false⟩ ⟨liqVaultK, true⟩ ⟨splTokenProgId, false⟩
    [⟨liqTakPflK, true⟩, ⟨liqTakOwnK, false⟩] [liqTakOwnK] (liquidateIx 1 0)
    liq1_bounds_alias (by decide) (by decide)
    (.inr (.inr (.inl rfl)))
  exact ⟨liq1Chain, liqPid, liqDexK, liqMktK, liqPflK, liqDestK, liqMintK, liqVaultK,
    liqTakPflK, liqTakOwnK, liq1_setup_rej.bounds, hUnsig.1, hUnsig.2,
    liq1_bounds_alias, hAlias.1, hAlias.2⟩

/-! ### 3. Shared Forward Execution Helpers -/

theorem u64_ofNat_small (n : Nat) (hn : n ≤ 255) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
    change n < 2 ^ 64
    omega)]

theorem unpackLiq7Flat_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length) :
    unpackLiq7Flat ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
        S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
  have hParse := VerifiedHandler.parsePrefixStrict_valid_mem (s := S.slots.sPre)
    7 PErr.aliasedAccounts S.slots h7 (fun _ => rfl) rfl
  change (DslGenericEntry.withPrefixFlat 7 ACC_MEM_LO PErr.aliasedAccounts (fun cur =>
    Pure.pure (cur.slot LIQ_DEX, cur.slot LIQ_MKT, cur.slot LIQ_PFL,
      cur.slot LIQ_TOK, cur.slot LIQ_MINT, cur.slot LIQ_VAULT,
      cur.slot LIQ_TOKPROG, cur.ix, cur.pid))) S.slots.sPre = _
  rw [DslGenericEntry.withPrefixFlat_eq_parsePrefixStrict, bind_ok hParse]
  rfl

theorem checkLiqStateDsl_fwd {dex mkt pfl : AccountView} {pid : Ptr} {s : SvmState}
    (hw0 : s.readU8 (dex + ABI.accIsWritableOffset) ≠ 0)
    (hw1 : s.readU8 (mkt + ABI.accIsWritableOffset) ≠ 0)
    (hw2 : s.readU8 (pfl + ABI.accIsWritableOffset) ≠ 0)
    (ho0 : readPubkey s (AccountView.ownerPtr dex) = readPubkey s pid)
    (hl0 : s.readU64 (dex + ABI.accDataLenOffset) = Dex.size)
    (hm0 : s.readU32 (AccountView.dataPtr dex + Dex.magicOff) = MAGIC_DEX)
    (ho1 : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pid)
    (hl1 : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hm1 : s.readU32 (AccountView.dataPtr mkt + Market.magicOff) = MAGIC_MARKET)
    (ho2 : readPubkey s (AccountView.ownerPtr pfl) = readPubkey s pid)
    (hl2 : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hm2 : s.readU32 (AccountView.dataPtr pfl + PortfolioHeader.magicOff) = MAGIC_PORTFOLIO)
    (hne01 : readPubkey s (AccountView.keyPtr dex) ≠ readPubkey s (AccountView.keyPtr mkt))
    (hne02 : readPubkey s (AccountView.keyPtr dex) ≠ readPubkey s (AccountView.keyPtr pfl))
    (hne12 : readPubkey s (AccountView.keyPtr mkt) ≠ readPubkey s (AccountView.keyPtr pfl))
    (hd1 : readPubkey s (AccountView.dataPtr mkt + Market.dexOff) = readPubkey s (AccountView.keyPtr dex))
    (hd2 : readPubkey s (AccountView.dataPtr pfl + PortfolioHeader.dexOff) = readPubkey s (AccountView.keyPtr dex))
    (hst : s.readU8 (AccountView.dataPtr mkt + Market.statusOff) = STATUS_ACTIVE) :
    checkLiqStateDsl dex mkt pfl pid s = .ok (s.readU64 (AccountView.dataPtr mkt + Market.marketIdOff)) s := by
  unfold checkLiqStateDsl LeanSVM.Verify.DslEvent.verifiedBody
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hpe : ∀ a b : Ptr, pubkeyEq a b s = .ok (decide (readPubkey s a = readPubkey s b)) s :=
    fun a b => (pubkeyEq_ok_iff a b _ s s).mpr ⟨rfl, rfl⟩
  have hm0' : s.readU32 dex.dataPtr = MAGIC_DEX := by simpa [Dex.magicOff] using hm0
  have hm1' : s.readU32 mkt.dataPtr = MAGIC_MARKET := by simpa [Market.magicOff] using hm1
  have hm2' : s.readU32 pfl.dataPtr = MAGIC_PORTFOLIO := by simpa [PortfolioHeader.magicOff] using hm2
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
    AccountView.isWritable, AccountView.dataLen,
    rawLoadU8, rawLoadU32, rawLoadU64, loadU8, loadU32, loadU64, UInt64.add_zero, hpe,
    hw0, hw1, hw2, hl0, hl1, hl2, hm0', hm1', hm2', hst, ho0, ho1, ho2, hne01, hne02, hne12, hd1, hd2,
    beq_self_eq_true, bne_iff_ne, decide_true, decide_false, Bool.not_false, ↓reduceIte, ne_eq, not_false_eq_true]

theorem checkLiqCustodyDsl_fwd {dex liqTok mint vault tokProg : AccountView} {s : SvmState}
    (htok : readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId)
    (hmint : readPubkey s (AccountView.dataPtr dex + Dex.quoteMintOff) = readPubkey s (AccountView.keyPtr mint))
    (hvault : readPubkey s (AccountView.dataPtr dex + Dex.vaultPdaOff) = readPubkey s (AccountView.keyPtr vault))
    (hom : readPubkey s (AccountView.ownerPtr mint) = readPubkey s (AccountView.keyPtr tokProg))
    (hov : readPubkey s (AccountView.ownerPtr vault) = readPubkey s (AccountView.keyPtr tokProg))
    (hne : readPubkey s (AccountView.keyPtr liqTok) ≠ readPubkey s (AccountView.keyPtr vault)) :
    checkLiqCustodyDsl dex liqTok mint vault tokProg s = .ok () s := by
  unfold checkLiqCustodyDsl LeanSVM.Verify.DslEvent.verifiedBody checkTokenProg
  have h3 : (3 : Fin 5).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  have hTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg s = .ok () s :=
    (LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr
      ⟨rfl, .inl (show accKey s tokProg = splTokenProgId from htok)⟩
  have hpe : ∀ a b : Ptr, pubkeyEq a b s = .ok (decide (readPubkey s a = readPubkey s b)) s :=
    fun a b => (pubkeyEq_ok_iff a b _ s s).mpr ⟨rfl, rfl⟩
  rw [bind_ok hTok]
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, hpe,
    hmint, hvault, hom, hov, hne, decide_true, decide_false, Bool.not_false, ↓reduceIte]

theorem verifyLegFresh_std_fwd {p mkt pidPtr fc : Ptr} {s : SvmState} {rl : Bool}
    {rawB expMm expIm : UInt64}
    (hFc0 : s.readU64 (fc + FreshCtx.progIdOff) = pidPtr)
    (hFc1 : s.readU64 (fc + FreshCtx.mktArrOff) = fc + 40)
    (hFc2 : s.readU64 (fc + FreshCtx.nArrOff) = 1)
    (hArr0 : s.readU64 (fc + 40) = mkt)
    (hMktNe0 : mkt ≠ 0)
    (hKeyEq : readPubkey s (AccountView.keyPtr mkt) = readPubkey s (legPtrAt p 0 + Leg.marketOff))
    (hOwn : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pidPtr)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (hMag : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET)
    (hLast : (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot = 1)
    (hK : (Market.read s (AccountView.dataPtr mkt)).kLong = K_ZERO)
    (hOi : (Market.read s (AccountView.dataPtr mkt)).oiLong = 2_000_000)
    (hRaw : (Market.read s (AccountView.dataPtr mkt)).rawBasisLong = 2_000_000)
    (hMark : (Market.read s (AccountView.dataPtr mkt)).markPrice = 10_000_000)
    (hMmBps : (Market.read s (AccountView.dataPtr mkt)).mmBps = 500)
    (hImBps : (Market.read s (AccountView.dataPtr mkt)).imBps = 1000)
    (hMinMm : (Market.read s (AccountView.dataPtr mkt)).minMm = 100)
    (hSide : (Leg.read s (legPtrAt p 0)).side = SIDE_LONG)
    (hEk : (Leg.read s (legPtrAt p 0)).entryK = K_ZERO)
    (hBk : (Leg.read s (legPtrAt p 0)).bankruptMark = 0)
    (hLegRaw : (Leg.read s (legPtrAt p 0)).rawBasis = rawB)
    (hLegMm : (Leg.read s (legPtrAt p 0)).cachedMm = expMm)
    (hLegIm : (Leg.read s (legPtrAt p 0)).cachedIm = expIm)
    (hVals : (rawB = 2_000_000 ∧ expMm = 1_000_000 ∧ expIm = 2_000_000) ∨
      (rawB = 500_000 ∧ expMm = 250_000 ∧ expIm = 500_000)) :
    verifyLegMktFresh p (legPtrAt p 0) fc 2 rl s = .ok () s := by
  unfold verifyLegMktFresh
  have g0 : FreshCtx.get_progId fc s = .ok pidPtr s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.progIdOff)) s = _
    rw [hFc0]
  have g1 : FreshCtx.get_mktArr fc s = .ok (fc + 40) s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.mktArrOff)) s = _
    rw [hFc1]
  have g2 : FreshCtx.get_nArr fc s = .ok 1 s := by
    change SvmStep.ok (s.readU64 (fc + FreshCtx.nArrOff)) s = _
    rw [hFc2]
  rw [bind_ok g0, bind_ok g1, bind_ok g2]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩⟩
  rw [ite_eq_left (by decide)]
  have hFind : findMktInArrLoop (fc + 40) (legPtrAt p 0 + Leg.marketOff) 0 1 s = .ok mkt s := by
    rw [findMktInArrLoop, dite_eq_left (by decide)]
    have hLd : loadU64 (fc + 40) (0 * 8) s = .ok mkt s := by
      change SvmStep.ok (s.readU64 (fc + 40 + 0)) s = _
      rw [UInt64.add_zero, hArr0]
    rw [bind_ok hLd]
    have hPk : pubkeyEq (AccountView.keyPtr mkt) (legPtrAt p 0 + Leg.marketOff) s = .ok true s :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hKeyEq], rfl⟩
    rw [bind_ok hPk, ite_eq_left rfl]
    rfl
  rw [bind_ok hFind]
  dsimp only
  have hNeB : (mkt != 0) = true := bne_iff_ne.mpr hMktNe0
  rw [ite_eq_left hNeB, bind_ok (rfl : (Pure.pure mkt : SolanaM Ptr) s = .ok mkt s),
    bind_ok (require_succeeds _ _ s hNeB)]
  unfold verifyLegFreshAgainstMkt
  rw [bind_ok ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩)]
  have hDL : AccountView.dataLen mkt s = .ok Market.size s := by
    change SvmStep.ok (s.readU64 (mkt + ABI.accDataLenOffset)) s = _
    rw [hLen]
  rw [bind_ok hDL, bind_ok (require_succeeds _ _ s (by decide))]
  have gMag : Market.get_magic (AccountView.dataPtr mkt) s = .ok MAGIC_MARKET s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).magic s = _
    rw [hMag]
  have gSide : Leg.get_side (legPtrAt p 0) s = .ok SIDE_LONG s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).side s = _
    rw [hSide]
  have gK : loadU64 (AccountView.dataPtr mkt) Market.kLongOff s = .ok K_ZERO s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).kLong s = _
    rw [hK]
  have gEk : Leg.get_entryK (legPtrAt p 0) s = .ok K_ZERO s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).entryK s = _
    rw [hEk]
  have gBk : Leg.get_bankruptMark (legPtrAt p 0) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).bankruptMark s = _
    rw [hBk]
  have gLast : Market.get_lastOracleSlot (AccountView.dataPtr mkt) s = .ok 1 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).lastOracleSlot s = _
    rw [hLast]
  have gRaw : Leg.get_rawBasis (legPtrAt p 0) s = .ok rawB s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).rawBasis s = _
    rw [hLegRaw]
  have gOi : loadU64 (AccountView.dataPtr mkt) Market.oiLongOff s = .ok 2_000_000 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).oiLong s = _
    rw [hOi]
  have gMraw : loadU64 (AccountView.dataPtr mkt) Market.rawBasisLongOff s = .ok 2_000_000 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).rawBasisLong s = _
    rw [hRaw]
  have gMark : Market.get_markPrice (AccountView.dataPtr mkt) s = .ok 10_000_000 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).markPrice s = _
    rw [hMark]
  have gMmB : Market.get_mmBps (AccountView.dataPtr mkt) s = .ok 500 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).mmBps s = _
    rw [hMmBps]
  have gMin : Market.get_minMm (AccountView.dataPtr mkt) s = .ok 100 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).minMm s = _
    rw [hMinMm]
  have gImB : Market.get_imBps (AccountView.dataPtr mkt) s = .ok 1000 s := by
    change SvmStep.ok (Market.read s (AccountView.dataPtr mkt)).imBps s = _
    rw [hImBps]
  have gCMm : Leg.get_cachedMm (legPtrAt p 0) s = .ok expMm s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).cachedMm s = _
    rw [hLegMm]
  have gCIm : Leg.get_cachedIm (legPtrAt p 0) s = .ok expIm s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).cachedIm s = _
    rw [hLegIm]
  rw [bind_ok gMag, bind_ok (require_succeeds _ _ s (by decide)), bind_ok gSide,
    ite_eq_left (by decide), bind_ok gK, bind_ok gEk, bind_ok gBk,
    ite_eq_left (by simp), bind_ok (require_succeeds _ _ s (by decide)),
    bind_ok (require_succeeds _ _ s (by decide)), bind_ok gLast]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  rw [bind_ok (require_succeeds _ _ s (by simp)),
    bind_ok gRaw, ite_eq_left (by decide), bind_ok gOi, ite_eq_left (by decide),
    bind_ok gMraw, bind_ok gMark, bind_ok gMmB, bind_ok gMin, bind_ok gImB]
  rcases hVals with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hEff : effQtyCeil 2_000_000 2_000_000 2_000_000 s = .ok 2_000_000 s := rfl
    have hMm : computeMarginWithAdlFloor 2_000_000 2_000_000 2_000_000 10_000_000 500 100 s =
        .ok 1_000_000 s := rfl
    rw [bind_ok hEff, bind_ok hMm, bind_ok gCMm, bind_ok (require_succeeds _ _ s (by decide))]
    cases rl with
    | false => rfl
    | true =>
      have hIm : computeMarginWithAdlFloor 2_000_000 2_000_000 2_000_000 10_000_000 1000 100 s =
          .ok 2_000_000 s := rfl
      rw [ite_eq_left rfl, bind_ok hIm, bind_ok gCIm, require_succeeds _ _ s (by decide)]
  · have hEff : effQtyCeil 500_000 2_000_000 2_000_000 s = .ok 500_000 s := rfl
    have hMm : computeMarginWithAdlFloor 500_000 2_000_000 2_000_000 10_000_000 500 100 s =
        .ok 250_000 s := rfl
    rw [bind_ok hEff, bind_ok hMm, bind_ok gCMm, bind_ok (require_succeeds _ _ s (by decide))]
    cases rl with
    | false => rfl
    | true =>
      have hIm : computeMarginWithAdlFloor 500_000 2_000_000 2_000_000 10_000_000 1000 100 s =
          .ok 500_000 s := rfl
      rw [ite_eq_left rfl, bind_ok hIm, bind_ok gCIm, require_succeeds _ _ s (by decide)]

theorem freshLoop_one_fresh_fwd {p fc : Ptr} {s : SvmState} {rl : Bool}
    (hFcNe0 : fc ≠ 0)
    (hSlot0 : (Leg.read s (legPtrAt p 0)).lastRefreshSlot = 2)
    (hLockOk : rl = true → (Leg.read s (legPtrAt p 0)).bankruptMark = 0 ∧
      (Leg.read s (legPtrAt p 0)).cachedMm ≤ (Leg.read s (legPtrAt p 0)).lockedMm)
    (hVer0 : verifyLegMktFresh p (legPtrAt p 0) fc 2 rl s = .ok () s)
    (hTail : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0) :
    checkAllLegsFreshLoop p fc 2 0 rl s = .ok () s := by
  have hTailRun : ∀ k : Nat, k ≤ 7 →
      checkAllLegsFreshLoop p fc 2 (UInt64.ofNat (8 - k)) rl s = .ok () s := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [checkAllLegsFreshLoop, dite_eq_left (by decide)]
      rfl
    | succ k' ih =>
      intro hk
      have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
        intro h
        have := UInt64.le_iff_toNat_le.mp h
        rw [u64_ofNat_small _ (by omega)] at this
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      rw [checkAllLegsFreshLoop, dite_eq_right hNotGe]
      have hAct0 : (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active = 0 :=
        hTail _ (UInt64.le_iff_toNat_le.mpr (by
          rw [u64_ofNat_small _ (by omega)]
          have : (1 : UInt64).toNat = 1 := rfl
          omega)) (by
          rw [u64_ofNat_small _ (by omega)]
          omega)
      have hGet : Leg.get_active (legPtrAt p (UInt64.ofNat (8 - (k' + 1)))) s = .ok 0 s := by
        change SvmStep.ok (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active s = _
        rw [hAct0]
      rw [bind_ok hGet, ite_eq_right (by decide)]
      have hNext : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (by
          rw [u64_ofNat_small _ (by omega)]
          change _ + 1 < 2 ^ 64
          omega), u64_ofNat_small _ (by omega), u64_ofNat_small _ (by omega)]
        change 8 - (k' + 1) + 1 = 8 - k'
        omega
      rw [hNext]
      exact ih (by omega)
  rw [checkAllLegsFreshLoop, dite_eq_right (by decide)]
  refine (bind_ok_iff ..).mpr ⟨(Leg.read s (legPtrAt p 0)).active, s, rfl, ?_⟩
  by_cases hA : ((Leg.read s (legPtrAt p 0)).active != 0) = true
  · rw [ite_eq_left hA]
    refine (bind_ok_iff ..).mpr ⟨(Leg.read s (legPtrAt p 0)).side, s, rfl, ?_⟩
    by_cases hS : ((Leg.read s (legPtrAt p 0)).side != SIDE_FLAT) = true
    · rw [ite_eq_left hS]
      have hGetSl : Leg.get_lastRefreshSlot (legPtrAt p 0) s = .ok 2 s := by
        change SvmStep.ok (Leg.read s (legPtrAt p 0)).lastRefreshSlot s = _
        rw [hSlot0]
      rw [bind_ok hGetSl, bind_ok (require_succeeds _ _ s (by decide))]
      cases rl with
      | false =>
        rw [ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok hVer0]
        exact hTailRun 7 (Nat.le_refl 7)
      | true =>
        obtain ⟨hBk0, hLkGe⟩ := hLockOk rfl
        have gBk : Leg.get_bankruptMark (legPtrAt p 0) s = .ok 0 s := by
          change SvmStep.ok (Leg.read s (legPtrAt p 0)).bankruptMark s = _
          rw [hBk0]
        rw [ite_eq_left rfl, bind_ok gBk]
        refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩⟩
        have hGeB : (decide (s.readU64 (legPtrAt p 0 + Leg.lockedMmOff) ≥
            s.readU64 (legPtrAt p 0 + Leg.cachedMmOff))) = true := decide_eq_true hLkGe
        rw [bind_ok (require_succeeds _ _ s (by simp [hGeB]))]
        dsimp only
        rw [ite_eq_left (bne_iff_ne.mpr hFcNe0), bind_ok hVer0]
        exact hTailRun 7 (Nat.le_refl 7)
    · rw [ite_eq_right hS]
      exact hTailRun 7 (Nat.le_refl 7)
  · rw [ite_eq_right hA]
    exact hTailRun 7 (Nat.le_refl 7)

theorem findLegLoop_none_all_zero {p mid : UInt64} {s : SvmState}
    (hAll : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0) :
    findLegLoop p mid 0 s = .ok MAX_LEGS s := by
  have hGen : ∀ k : Nat, k ≤ 8 → findLegLoop p mid (UInt64.ofNat (8 - k)) s = .ok MAX_LEGS s := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [findLegLoop, dite_eq_left (by decide)]
      rfl
    | succ k' ih =>
      intro hk
      have hNotGe : ¬ (UInt64.ofNat (8 - (k' + 1)) ≥ MAX_LEGS) := by
        intro h
        have := UInt64.le_iff_toNat_le.mp h
        rw [u64_ofNat_small _ (by omega)] at this
        have : MAX_LEGS.toNat = 8 := rfl
        omega
      rw [findLegLoop, dite_eq_right hNotGe]
      have hAct0 : (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active = 0 :=
        hAll _ (by
          rw [u64_ofNat_small _ (by omega)]
          omega)
      have hGet : Leg.get_active (legPtrAt p (UInt64.ofNat (8 - (k' + 1)))) s = .ok 0 s := by
        change SvmStep.ok (Leg.read s (legPtrAt p (UInt64.ofNat (8 - (k' + 1))))).active s = _
        rw [hAct0]
      rw [bind_ok hGet, ite_eq_right (by decide)]
      have hNext : UInt64.ofNat (8 - (k' + 1)) + 1 = UInt64.ofNat (8 - k') := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (by
          rw [u64_ofNat_small _ (by omega)]
          change _ + 1 < 2 ^ 64
          omega), u64_ofNat_small _ (by omega), u64_ofNat_small _ (by omega)]
        change 8 - (k' + 1) + 1 = 8 - k'
        omega
      rw [hNext]
      exact ih (by omega)
  exact hGen 8 (Nat.le_refl 8)

theorem findEmptySlotLoop_zero {p : UInt64} {s : SvmState}
    (h0 : (Leg.read s (legPtrAt p 0)).active = 0) :
    findEmptySlotLoop p 0 s = .ok 0 s := by
  rw [findEmptySlotLoop, dite_eq_right (by decide)]
  have hGet : Leg.get_active (legPtrAt p 0) s = .ok 0 s := by
    change SvmStep.ok (Leg.read s (legPtrAt p 0)).active s = _
    rw [h0]
  rw [bind_ok hGet, ite_eq_left (by decide)]
  rfl

private theorem initLegTail_fwd {d m p : Ptr} (pf : PFrame d m p)
    {s0 s4 : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L4 : Leg}
    (c4 : Ctx s0 s4 d m p (legPtrAt p 0) D M H L4) :
    let lp := legPtrAt p 0
    ∃ s11,
      (do
        Leg.set_rawBasis lp 0
        Leg.set_entryK lp K_ZERO
        Leg.set_posPnl lp 0
        Leg.set_cachedMm lp 0
        Leg.set_cachedIm lp 0
        Leg.set_lastRefreshSlot lp 0
        Leg.set_lockedMm lp 0
        Pure.pure (0 : UInt64)) s4 = .ok 0 s11 ∧
      s11.stackSp = s4.stackSp ∧
      MemStackOr s4 s11 (inSpan lp Leg.size) ∧
      Ctx s0 s11 d m p lp D M H
        { L4 with
          rawBasis := 0
          entryK := K_ZERO
          posPnl := 0
          cachedMm := 0
          cachedIm := 0
          lastRefreshSlot := 0
          lockedMm := 0 } := by
  have f := pf.leg (i := 0) (by decide)
  let lp := legPtrAt p 0
  have hVl : SpanValid lp Leg.size := f.vl
  let s5 := s4.writeU64 (lp + Leg.rawBasisOff) 0
  have h5 := Leg.read_after_set_rawBasis lp 0 s4 s5 f.vl rfl
  let s6 := s5.writeU64 (lp + Leg.entryKOff) K_ZERO
  have h6 := Leg.read_after_set_entryK lp K_ZERO s5 s6 f.vl rfl
  let s7 := s6.writeU64 (lp + Leg.posPnlOff) 0
  have h7 := Leg.read_after_set_posPnl lp 0 s6 s7 f.vl rfl
  let s8 := s7.writeU64 (lp + Leg.cachedMmOff) 0
  have h8 := Leg.read_after_set_cachedMm lp 0 s7 s8 f.vl rfl
  let s9 := s8.writeU64 (lp + Leg.cachedImOff) 0
  have h9 := Leg.read_after_set_cachedIm lp 0 s8 s9 f.vl rfl
  let s10 := s9.writeU64 (lp + Leg.lastRefreshSlotOff) 0
  have h10 := Leg.read_after_set_lastRefreshSlot lp 0 s9 s10 f.vl rfl
  let s11 := s10.writeU64 (lp + Leg.lockedMmOff) 0
  have h11 := Leg.read_after_set_lockedMm lp 0 s10 s11 f.vl rfl
  have toSpan {u v : SvmState} {fs : FieldSpan} (hw : StructMemWrites lp [fs] u v)
      (hFit : fs.off.toNat + fs.size.toNat ≤ Leg.size.toNat) :
      MemStackOr u v (inSpan lp Leg.size) := fun x hOut =>
    hw x fun hW => hOut (hW.elim .inl fun hIn => .inr (inFieldSpans_inSpan hVl (fun g hg => by
      simp only [List.mem_singleton] at hg
      subst hg
      exact hFit) hIn))
  have toWall {u v : SvmState} {fs : FieldSpan} (hw : StructMemWrites lp [fs] u v)
      (hMem : fs ∈ Leg.fieldSpans) : MemStackOr u v (Wall d m p lp) := fun x hOut =>
    hw x fun hW => hOut (hW.elim .inl fun ⟨g, hg, hIn⟩ => .inr (.inr (.inr (.inr ⟨g, by
      simp only [List.mem_singleton] at hg
      subst hg
      exact hMem, hIn⟩))))
  have hMso : MemStackOr s4 s11 (inSpan lp Leg.size) :=
    ((((((toSpan h5.2 (by decide)).trans_same
      (toSpan h6.2 (by decide))).trans_same
      (toSpan h7.2 (by decide))).trans_same
      (toSpan h8.2 (by decide))).trans_same
      (toSpan h9.2 (by decide))).trans_same
      (toSpan h10.2 (by decide))).trans_same
      (toSpan h11.2 (by decide))
  have hWall : MemStackOr s4 s11 (Wall d m p lp) :=
    ((((((toWall h5.2 (by decide)).trans_same
      (toWall h6.2 (by decide))).trans_same
      (toWall h7.2 (by decide))).trans_same
      (toWall h8.2 (by decide))).trans_same
      (toWall h9.2 (by decide))).trans_same
      (toWall h10.2 (by decide))).trans_same
      (toWall h11.2 (by decide))
  have hL11 : Leg.read s11 lp =
      { L4 with
        rawBasis := 0
        entryK := K_ZERO
        posPnl := 0
        cachedMm := 0
        cachedIm := 0
        lastRefreshSlot := 0
        lockedMm := 0 } := by
    rw [h11.1, h10.1, h9.1, h8.1, h7.1, h6.1, h5.1, c4.rl]
  have hD11 : Dex.read s11 d = D := by
    rw [← c4.rd]
    exact Dex.read_eq_of_mem_agree pf.vd fun x hx =>
      (hMso x fun hW => hW.elim
        (fun hSt => by
          have := pf.vd.1
          unfold inSpan at hx
          omega)
        (fun hInL => not_inSpan_of_spansDisjoint pf.dp (leg_in_pfl pf (by decide) hInL) hx)).symm
  have hM11 : Market.read s11 m = M := by
    rw [← c4.rm]
    exact Market.read_eq_of_mem_agree pf.vm fun x hx =>
      (hMso x fun hW => hW.elim
        (fun hSt => by
          have := pf.vm.1
          unfold inSpan at hx
          omega)
        (fun hInL => not_inSpan_of_spansDisjoint pf.mp (leg_in_pfl pf (by decide) hInL) hx)).symm
  have hH11 : PortfolioHeader.read s11 p = H := by
    rw [← c4.rh]
    have hVh : SpanValid p PortfolioHeader.size := legLayout.hdrSpan_valid pf.vp
    exact PortfolioHeader.read_eq_of_mem_agree hVh fun x hx =>
      (hMso x fun hW => hW.elim
        (fun hSt => by
          have := pf.vp.1
          unfold inSpan at hx
          omega)
        (fun hInL => by
          have hLp0 := legPtrAt_toNat pf.vp (by decide : (0 : UInt64) < MAX_LEGS)
          have hH144 : PortfolioHeader.size.toNat = 144 := by decide
          change lp.toNat = p.toNat + 144 + (0 : UInt64).toNat * 104 at hLp0
          have h0N : (0 : UInt64).toNat = 0 := rfl
          unfold inSpan at hx hInL
          omega)).symm
  exact ⟨s11, rfl, rfl, hMso, ⟨hD11, hM11, hH11, hL11, c4.w.trans_same hWall⟩⟩

theorem findOrAllocLegSlot_empty0_fwd {d m p key mid : Ptr} (pf : PFrame d m p)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L)
    (hAll : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0)
    (hKeyV : SpanValid key 32)
    (hDisjKey : spansDisjoint (legPtrAt p 0) Leg.size key 32)
    (_hTop : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {mktKey : Pubkey} (hKeyRd : readPubkey s key = mktKey) :
    let L' : Leg :=
      { L with
        active := 1
        side := SIDE_FLAT
        marketId := mid
        market := mktKey
        rawBasis := 0
        entryK := K_ZERO
        posPnl := 0
        cachedMm := 0
        cachedIm := 0
        lastRefreshSlot := 0
        lockedMm := 0 }
    ∃ t, findOrAllocLegSlot p key mid s = .ok 0 t ∧ t.stackSp = s.stackSp ∧
      (∀ j : UInt64, 1 ≤ j → j.toNat < 8 → (Leg.read t (legPtrAt p j)).active = 0) ∧
      Ctx s0 t d m p (legPtrAt p 0) D M H L' := by
  have f := pf.leg (i := 0) (by decide)
  let lp := legPtrAt p 0
  have hVl : SpanValid lp Leg.size := f.vl
  let s1 := s.writeU8 (lp + Leg.activeOff) 1
  have h1 := Leg.read_after_set_active lp 1 s s1 f.vl rfl
  let s2 := s1.writeU8 (lp + Leg.sideOff) SIDE_FLAT
  have h2 := Leg.read_after_set_side lp SIDE_FLAT s1 s2 f.vl rfl
  let s3 := s2.writeU64 (lp + Leg.marketIdOff) mid
  have h3 := Leg.read_after_set_marketId lp mid s2 s3 f.vl rfl
  have hSpMkt := sub_span_valid f.vl (off := Leg.marketOff) (len := 32) (by decide)
  have hMktNW : (lp + Leg.marketOff).toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt hSpMkt.2
  have hKeyNW : key.toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt hKeyV.2
  have hDisjMkt : spansDisjoint (lp + Leg.marketOff) 32 key 32 := by
    have h16 : Leg.marketOff.toNat = 16 := rfl
    have hLeg : Leg.size.toNat = 104 := by decide
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hVl2 : lp.toNat + Leg.size.toNat < 2 ^ 64 := f.vl.2
    have hAdd : (lp + Leg.marketOff).toNat = lp.toNat + 16 := u64_add_toNat_noWrap (by omega)
    have hDk : lp.toNat + Leg.size.toNat ≤ key.toNat ∨ key.toNat + (32 : UInt64).toNat ≤ lp.toNat := hDisjKey
    unfold spansDisjoint
    omega
  have toSpan0 {u v : SvmState} {fs : FieldSpan} (hw : StructMemWrites lp [fs] u v)
      (hFit : fs.off.toNat + fs.size.toNat ≤ Leg.size.toNat) :
      MemStackOr u v (inSpan lp Leg.size) := fun x hOut =>
    hw x fun hW => hOut (hW.elim .inl fun hIn => .inr (inFieldSpans_inSpan hVl (fun g hg => by
      simp only [List.mem_singleton] at hg
      subst hg
      exact hFit) hIn))
  have hMso03 : MemStackOr s s3 (inSpan lp Leg.size) :=
    ((toSpan0 h1.2 (by decide)).trans_same (toSpan0 h2.2 (by decide))).trans_same
      (toSpan0 h3.2 (by decide))
  have hKey3 : readPubkey s3 key = mktKey := by
    have hAgr := readPubkey_eq_of_mem_agree hKeyNW fun x hx =>
      hMso03 x fun hW => hW.elim
        (fun hSt => by
          have := hKeyV.1
          unfold inSpanNat at hx
          omega)
        (fun hInL =>
          not_inSpan_of_spansDisjoint hDisjKey (by
            unfold inSpanNat at hx
            unfold inSpan
            have : (32 : UInt64).toNat = 32 := rfl
            omega) hInL)
    exact hAgr.trans hKeyRd
  let s4 := writePubkey s3 (lp + Leg.marketOff) (readPubkey s3 key)
  have hCopyOk : pubkeyCopy (lp + Leg.marketOff) key s3 = .ok () s4 :=
    (pubkeyCopy_ok_iff (lp + Leg.marketOff) key s3 s4 hDisjMkt hMktNW hKeyNW).mpr rfl
  have hCopyMso : MemStackOr s3 s4 (inSpan (lp + Leg.marketOff) 32) :=
    MemStackOr.of_acc_writesWithin (WritesWithin.pubkeyCopy (lp + Leg.marketOff) key hMktNW) hCopyOk
  have hSp4 : s4.stackSp = s.stackSp := rfl
  have hCopyW : StructMemWrites lp [⟨Leg.marketOff, 32⟩] s3 s4 :=
    hCopyMso.weaken fun x hx => ⟨⟨Leg.marketOff, 32⟩, by simp, hx⟩
  have hMkt4 : Leg.read s4 lp =
      ({ L with active := 1, side := SIDE_FLAT, marketId := mid, market := mktKey } : Leg) := by
    have hRdPk : readPubkey s4 (lp + Leg.marketOff) = mktKey := by
      have hR := readPubkey_of_pubkeyCopy hDisjMkt hMktNW hKeyNW hCopyOk (fun _ _ => rfl)
      rw [hR, hKey3]
    have hAgr (off len : UInt64) (hFit : off.toNat + len.toNat ≤ Leg.size.toNat)
        (hDisj : off.toNat + len.toNat ≤ 16 ∨ 48 ≤ off.toNat) :
        ∀ x, inSpanNat (lp + off) len.toNat x → s4.mem x = s3.mem x := fun x hx => by
      have hSp := sub_span_valid hVl hFit
      refine hCopyMso x fun hW => hW.elim
        (fun hSt => by
          have := hSp.1
          unfold inSpanNat at hx
          omega)
        (fun hIn => by
          have h16 : Leg.marketOff.toNat = 16 := rfl
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hLeg : Leg.size.toNat = 104 := by decide
          have hA1 : (lp + off).toNat = lp.toNat + off.toNat := u64_add_toNat_noWrap (by
            have := hVl.2
            omega)
          have hA2 : (lp + Leg.marketOff).toNat = lp.toNat + 16 := u64_add_toNat_noWrap (by
            have := hVl.2
            omega)
          unfold inSpanNat at hx
          unfold inSpan at hIn
          omega)
    have hU8 (off : UInt64) (hFit : off.toNat + 1 ≤ Leg.size.toNat)
        (hDisj : off.toNat + 1 ≤ 16 ∨ 48 ≤ off.toNat) :
        s4.readU8 (lp + off) = s3.readU8 (lp + off) :=
      hAgr off 1 hFit hDisj (lp + off) (by
        unfold inSpanNat
        have : (1 : UInt64).toNat = 1 := rfl
        omega)
    have hU64 (off : UInt64) (hFit : off.toNat + 8 ≤ Leg.size.toNat)
        (hDisj : off.toNat + 8 ≤ 16 ∨ 48 ≤ off.toNat) :
        s4.readU64 (lp + off) = s3.readU64 (lp + off) :=
      readU64_eq_of_mem_agree (Nat.le_of_lt (sub_span_valid f.vl (off := off) (len := 8) hFit).2)
        (hAgr off 8 hFit hDisj)
    have h3Eq : Leg.read s3 lp = ({ L with active := 1, side := SIDE_FLAT, marketId := mid } : Leg) := by
      rw [h3.1, h2.1, h1.1, c.rl]
    have hFld :
        s4.readU8 (lp + Leg.activeOff) = 1 ∧
        s4.readU8 (lp + Leg.sideOff) = SIDE_FLAT ∧
        s4.readU8 (lp + Leg.bankruptMarkOff) = L.bankruptMark ∧
        s4.readU8 (lp + Leg.postOracleOff) = L.postOracle ∧
        s4.readU64 (lp + Leg.marketIdOff) = mid ∧
        readPubkey s4 (lp + Leg.marketOff) = mktKey ∧
        s4.readU64 (lp + Leg.rawBasisOff) = L.rawBasis ∧
        s4.readU64 (lp + Leg.entryKOff) = L.entryK ∧
        s4.readU64 (lp + Leg.posPnlOff) = L.posPnl ∧
        s4.readU64 (lp + Leg.cachedMmOff) = L.cachedMm ∧
        s4.readU64 (lp + Leg.cachedImOff) = L.cachedIm ∧
        s4.readU64 (lp + Leg.lastRefreshSlotOff) = L.lastRefreshSlot ∧
        s4.readU64 (lp + Leg.lockedMmOff) = L.lockedMm :=
      ⟨(hU8 Leg.activeOff (by decide) (by decide)).trans (congrArg Leg.active h3Eq),
        (hU8 Leg.sideOff (by decide) (by decide)).trans (congrArg Leg.side h3Eq),
        (hU8 Leg.bankruptMarkOff (by decide) (by decide)).trans (congrArg Leg.bankruptMark h3Eq),
        (hU8 Leg.postOracleOff (by decide) (by decide)).trans (congrArg Leg.postOracle h3Eq),
        (hU64 Leg.marketIdOff (by decide) (by decide)).trans (congrArg Leg.marketId h3Eq),
        hRdPk,
        (hU64 Leg.rawBasisOff (by decide) (by decide)).trans (congrArg Leg.rawBasis h3Eq),
        (hU64 Leg.entryKOff (by decide) (by decide)).trans (congrArg Leg.entryK h3Eq),
        (hU64 Leg.posPnlOff (by decide) (by decide)).trans (congrArg Leg.posPnl h3Eq),
        (hU64 Leg.cachedMmOff (by decide) (by decide)).trans (congrArg Leg.cachedMm h3Eq),
        (hU64 Leg.cachedImOff (by decide) (by decide)).trans (congrArg Leg.cachedIm h3Eq),
        (hU64 Leg.lastRefreshSlotOff (by decide) (by decide)).trans (congrArg Leg.lastRefreshSlot h3Eq),
        (hU64 Leg.lockedMmOff (by decide) (by decide)).trans (congrArg Leg.lockedMm h3Eq)⟩
    rcases hFld with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    unfold Leg.read
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
  have toWall {u v : SvmState} {fs : FieldSpan} (hw : StructMemWrites lp [fs] u v)
      (hMem : fs ∈ Leg.fieldSpans) : MemStackOr u v (Wall d m p lp) := fun x hOut =>
    hw x fun hW => hOut (hW.elim .inl fun ⟨g, hg, hIn⟩ => .inr (.inr (.inr (.inr ⟨g, by
      simp only [List.mem_singleton] at hg
      subst hg
      exact hMem, hIn⟩))))
  have hW04 : MemStackOr s s4 (Wall d m p lp) :=
    (((toWall h1.2 (by decide)).trans_same (toWall h2.2 (by decide))).trans_same
      (toWall h3.2 (by decide))).trans_same (toWall hCopyW (by decide))
  have hMso04 : MemStackOr s s4 (inSpan lp Leg.size) :=
    hMso03.trans_same (toSpan0 hCopyW (by decide))
  have hD4 : Dex.read s4 d = D := by
    rw [← c.rd]
    exact Dex.read_eq_of_mem_agree pf.vd fun x hx =>
      (hMso04 x fun hW => hW.elim
        (fun hSt => by
          have := pf.vd.1
          unfold inSpan at hx
          omega)
        (fun hInL => not_inSpan_of_spansDisjoint pf.dp (leg_in_pfl pf (by decide) hInL) hx)).symm
  have hM4 : Market.read s4 m = M := by
    rw [← c.rm]
    exact Market.read_eq_of_mem_agree pf.vm fun x hx =>
      (hMso04 x fun hW => hW.elim
        (fun hSt => by
          have := pf.vm.1
          unfold inSpan at hx
          omega)
        (fun hInL => not_inSpan_of_spansDisjoint pf.mp (leg_in_pfl pf (by decide) hInL) hx)).symm
  have hH4 : PortfolioHeader.read s4 p = H := by
    rw [← c.rh]
    have hVh : SpanValid p PortfolioHeader.size := legLayout.hdrSpan_valid pf.vp
    exact PortfolioHeader.read_eq_of_mem_agree hVh fun x hx =>
      (hMso04 x fun hW => hW.elim
        (fun hSt => by
          have := pf.vp.1
          unfold inSpan at hx
          omega)
        (fun hInL => by
          have hLp0 := legPtrAt_toNat pf.vp (by decide : (0 : UInt64) < MAX_LEGS)
          have hH144 : PortfolioHeader.size.toNat = 144 := by decide
          change lp.toNat = p.toNat + 144 + (0 : UInt64).toNat * 104 at hLp0
          have h0N : (0 : UInt64).toNat = 0 := rfl
          unfold inSpan at hx hInL
          omega)).symm
  have c4 : Ctx s0 s4 d m p lp D M H
      { L with active := 1, side := SIDE_FLAT, marketId := mid, market := mktKey } :=
    ⟨hD4, hM4, hH4, hMkt4, c.w.trans_same hW04⟩
  obtain ⟨s11, hTailRun, hSpTail, hMsoTail, c11⟩ := initLegTail_fwd pf c4
  have hMso11 : MemStackOr s s11 (inSpan lp Leg.size) := hMso04.trans_same hMsoTail
  have hRun : findOrAllocLegSlot p key mid s = .ok 0 s11 := by
    unfold findOrAllocLegSlot
    rw [bind_ok (findLegLoop_none_all_zero hAll), ite_eq_right (by decide),
      bind_ok (findEmptySlotLoop_zero (hAll 0 (by decide))),
      bind_ok (require_succeeds _ _ s (by decide))]
    refine (bind_ok_iff ..).mpr ⟨(), s1, rfl, (bind_ok_iff ..).mpr ⟨(), s2, rfl,
      (bind_ok_iff ..).mpr ⟨(), s3, rfl, (bind_ok_iff ..).mpr ⟨(), s4, hCopyOk, hTailRun⟩⟩⟩⟩
  have hTailZero : ∀ j : UInt64, 1 ≤ j → j.toNat < 8 → (Leg.read s11 (legPtrAt p j)).active = 0 := by
    intro j hj1 hj8
    have hVlj := legSpanValid pf.vp (UInt64.lt_iff_toNat_lt.mpr hj8)
    have hEqJ : (Leg.read s11 (legPtrAt p j)).active = (Leg.read s (legPtrAt p j)).active := by
      refine hMso11 (legPtrAt p j + Leg.activeOff) fun hW => hW.elim
        (fun hSt => by
          have := (sub_span_valid hVlj (off := Leg.activeOff) (len := 1) (by decide)).1
          omega)
        (fun hIn => by
          have hLp0 : lp.toNat = p.toNat + 144 + 0 * 104 := by
            have := legPtrAt_toNat pf.vp (by decide : (0 : UInt64) < MAX_LEGS)
            have h0N : (0 : UInt64).toNat = 0 := rfl
            change lp.toNat = p.toNat + 144 + (0 : UInt64).toNat * 104 at this
            omega
          have hLpJ := legPtrAt_toNat pf.vp (UInt64.lt_iff_toNat_lt.mpr hj8)
          have h1 : 1 ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj1
          have hLeg : Leg.size.toNat = 104 := by decide
          have h0 : Leg.activeOff.toNat = 0 := rfl
          unfold inSpan at hIn
          rw [UInt64.add_zero] at hIn
          omega)
    exact hEqJ.trans (hAll j hj8)
  exact ⟨s11, hRun, hSpTail.trans hSp4, hTailZero, c11⟩

theorem creditLegRaw_fromFlat_fwd {d m p : Ptr} (pf : PFrame d m p)
    {rawAdd : UInt64} {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p 0) D M H L) (room : StackRoom s 40)
    (hFlat : L.side = SIDE_FLAT) (hRaw0 : L.rawBasis = 0)
    (hActFit : M.activeLegs.toNat + 1 < 2 ^ 64)
    (hFit : SyncFits ({ L with side := SIDE_LONG, entryK := M.kLong, rawBasis := rawAdd } : Leg)
      ({ M with activeLegs := M.activeLegs + 1 } : Market) H) :
    ∃ t, creditLegRaw m p 0 SIDE_LONG rawAdd 2 s = .ok () t ∧ StackStep s t 40 ∧
      Ctx s0 t d m p (legPtrAt p 0) D ({ M with activeLegs := M.activeLegs + 1 } : Market)
        (refHdr H ({ L with side := SIDE_LONG, entryK := M.kLong, rawBasis := rawAdd } : Leg)
          ({ M with activeLegs := M.activeLegs + 1 } : Market))
        (refLeg H ({ L with side := SIDE_LONG, entryK := M.kLong, rawBasis := rawAdd } : Leg)
          ({ M with activeLegs := M.activeLegs + 1 } : Market) 2) := by
  have f := pf.leg (i := 0) (by decide)
  let lp := legPtrAt p 0
  have hVl : SpanValid lp Leg.size := f.vl
  let s1 := s.writeU8 (lp + Leg.sideOff) SIDE_LONG
  have h1 := Leg.read_after_set_side lp SIDE_LONG s s1 f.vl rfl
  have c1 := c.wL f (by decide) (by decide) (by rw [h1.1, c.rl]) h1.2
  let s2 := s1.writeU64 (lp + Leg.entryKOff) M.kLong
  have h2 := Leg.read_after_set_entryK lp M.kLong s1 s2 f.vl rfl
  have c2 := c1.wL f (by decide) (by decide) (by rw [h2.1, c1.rl]) h2.2
  let s3 := s2.writeU64 (m + Market.activeLegsOff) (M.activeLegs + 1)
  have hAddAct : Market.add_activeLegs m 1 Err.arithmeticOverflow s2 = .ok (M.activeLegs + 1) s3 := by
    unfold Market.add_activeLegs addU64AtErr
    rw [ite_eq_left (by decide)]
    unfold addU64At
    have hLd : loadU64 m Market.activeLegsOff s2 = .ok M.activeLegs s2 := by
      change SvmStep.ok (Market.read s2 m).activeLegs s2 = _
      rw [c2.rm]
    rw [bind_ok hLd, bind_ok (checkedAdd64_succeeds M.activeLegs 1 s2 hActFit)]
    rfl
  have h3 := Market.read_after_set_activeLegs m (M.activeLegs + 1) s2 s3 f.vm rfl
  have c3 := c2.wM f (by decide) (by decide) (by rw [h3.1, c2.rm]) h3.2
  let s4 := s3.writeU64 (lp + Leg.rawBasisOff) rawAdd
  have hAddRaw : Leg.add_rawBasis lp rawAdd Err.arithmeticOverflow s3 = .ok rawAdd s4 := by
    unfold Leg.add_rawBasis addU64AtErr
    rw [ite_eq_left (by decide)]
    unfold addU64At
    have hLd : loadU64 lp Leg.rawBasisOff s3 = .ok 0 s3 := by
      change SvmStep.ok (Leg.read s3 lp).rawBasis s3 = _
      rw [c3.rl, hRaw0]
    have h0Add : (0 : UInt64).toNat + rawAdd.toNat < 2 ^ 64 := by
      have : (0 : UInt64).toNat = 0 := rfl
      have := rawAdd.toNat_lt
      omega
    rw [bind_ok hLd, bind_ok (checkedAdd64_succeeds 0 rawAdd s3 h0Add)]
    have : (0 : UInt64) + rawAdd = rawAdd := UInt64.zero_add rawAdd
    rw [this]
    rfl
  have h4 := Leg.read_after_set_rawBasis lp rawAdd s3 s4 f.vl rfl
  have c4 := c3.wL f (by decide) (by decide) (by rw [h4.1, c3.rl]) h4.2
  have hRoom4 : StackRoom s4 40 := room
  obtain ⟨t, hSync, sy⟩ := syncLegMargins_fwd pf (i := 0) (by decide) 2 c4 hRoom4 hFit
  have hRun : creditLegRaw m p 0 SIDE_LONG rawAdd 2 s = .ok () t := by
    unfold creditLegRaw
    have gSide : Leg.get_side lp s = .ok SIDE_FLAT s := by
      change SvmStep.ok (Leg.read s lp).side s = _
      rw [c.rl, hFlat]
    have gK : loadU64 m Market.kLongOff s1 = .ok M.kLong s1 := by
      change SvmStep.ok (Market.read s1 m).kLong s1 = _
      rw [c1.rm]
    rw [bind_ok gSide, ite_eq_left (by decide)]
    refine (bind_ok_iff ..).mpr ⟨(), s1, rfl, ?_⟩
    rw [ite_eq_left (by decide), bind_ok gK]
    refine (bind_ok_iff ..).mpr ⟨(), s2, rfl, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨_, s3, hAddAct, ?_⟩
    refine (bind_ok_iff ..).mpr ⟨_, s4, hAddRaw, hSync⟩
  exact ⟨t, hRun, sy.ref.1, sy.ref.2⟩

theorem requirePortfolioIm_one_fwd {p fc : Ptr} {s : SvmState}
    (hFresh : checkAllLegsFreshLoop p fc 2 0 true s = .ok () s)
    (hFit : (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat < 2 ^ 64)
    (hIm : (PortfolioHeader.read s p).totalIm.toNat ≤
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat) :
    requirePortfolioIm p fc 2 s = .ok () s := by
  unfold requirePortfolioIm
  rw [bind_ok hFresh]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl,
    (bind_ok_iff ..).mpr ⟨_, s, checkedAdd64_succeeds _ _ s hFit,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))⟩⟩⟩⟩
  change (PortfolioHeader.read s p).totalIm.toNat ≤
    ((PortfolioHeader.read s p).capital + (PortfolioHeader.read s p).totalLockedMm).toNat
  rw [u64_add_toNat_noWrap hFit]
  exact hIm

theorem loadOptU8_1_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h2 : 2 ≤ ix.size) :
    loadOptU8 (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len 1 S.slots.sPre =
      .ok (byteArrayRead ix 1) S.slots.sPre := by
  unfold loadOptU8
  have hLen := S.ixLen
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h1Lt : (1 : UInt64) < (TxBuilderAuto.ixSlice S.slots).len :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  rw [ite_eq_left h1Lt]
  have hB := S.ixByte 1 (by omega)
  rw [h1] at hB
  change SvmStep.ok (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)) S.slots.sPre = _
  rw [hB]

theorem loadOptU64_2_fwd {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ix.size) :
    loadOptU64 (TxBuilderAuto.ixSlice S.slots).ptr (TxBuilderAuto.ixSlice S.slots).len 2 S.slots.sPre =
      .ok (byteArrayReadU64 ix 2) S.slots.sPre := by
  unfold loadOptU64
  have hLen := S.ixLen
  have hGe : (2 : UInt64) + 8 ≤ (TxBuilderAuto.ixSlice S.slots).len :=
    UInt64.le_iff_toNat_le.mpr (by
      have : ((2 : UInt64) + 8).toNat = 10 := rfl
      omega)
  rw [ite_eq_left hGe]
  have hb (k : UInt64) (hk : k.toNat < 8) :
      S.slots.sPre.mem ((TxBuilderAuto.ixSlice S.slots).ptr + 2 + k) = byteArrayRead ix (2 + k.toNat) := by
    have hEq : (TxBuilderAuto.ixSlice S.slots).ptr + 2 + k =
        (TxBuilderAuto.ixSlice S.slots).ptr + (2 + k) := UInt64.add_assoc _ _ _
    have h2k : (2 + k).toNat = 2 + k.toNat := u64_add_toNat_noWrap (by
      have : (2 : UInt64).toNat = 2 := rfl
      omega)
    have hB := S.ixByte (2 + k) (by omega)
    rw [hEq]
    change S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + (2 + k)) = _
    rw [hB, h2k]
  change SvmStep.ok (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 2)) S.slots.sPre = _
  apply congrArg (fun v => SvmStep.ok v S.slots.sPre)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have hb0 := hb 0 (by decide)
  have hb1 := hb 1 (by decide)
  have hb2 := hb 2 (by decide)
  have hb3 := hb 3 (by decide)
  have hb4 := hb 4 (by decide)
  have hb5 := hb 5 (by decide)
  have hb6 := hb 6 (by decide)
  have hb7 := hb 7 (by decide)
  rw [UInt64.add_zero] at hb0
  have h41 : (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 4 + 1 = (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 5 := by
    rw [UInt64.add_assoc]
    rfl
  have h42 : (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 4 + 2 = (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 6 := by
    rw [UInt64.add_assoc]
    rfl
  have h43 : (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 4 + 3 = (TxBuilderAuto.ixSlice S.slots).ptr + 2 + 7 := by
    rw [UInt64.add_assoc]
    rfl
  rw [h41, h42, h43, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  rfl

theorem wall_sub_dirty {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) (h3 : 3 ≤ n)
    (nd0 : b.nonDup ⟨0, by omega⟩ = true) (nd1 : b.nonDup ⟨1, by omega⟩ = true)
    (nd2 : b.nonDup ⟨2, by omega⟩ = true)
    (hSz0 : (b.acct ⟨0, by omega⟩).data.size = Dex.size.toNat)
    (hSz1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat)
    (hSz2 : (b.acct ⟨2, by omega⟩).data.size = PflOff.size.toNat)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {dirty : List Nat} (h0 : 0 ∈ dirty) (h1 : 1 ∈ dirty) (h2 : 2 ∈ dirty)
    {x : Ptr} (hW : Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x) :
    b.inDirtyDataSlots dirty x := by
  have hSub := wall_sub pf (i := 0) (by decide) hW
  rcases hSub with hD | hM | hP
  · refine ⟨⟨0, by omega⟩, h0, nd0, ?_⟩
    unfold inSpan at hD
    unfold inSpanNat
    change (b.dataPtr 0).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr 0).toNat + ((b.acct ⟨0, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
    omega
  · refine ⟨⟨1, by omega⟩, h1, nd1, ?_⟩
    unfold inSpan at hM
    unfold inSpanNat
    change (b.dataPtr 1).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr 1).toNat + ((b.acct ⟨1, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
    omega
  · refine ⟨⟨2, by omega⟩, h2, nd2, ?_⟩
    unfold inSpan at hP
    unfold inSpanNat
    change (b.dataPtr 2).toNat ≤ x.toNat ∧
      x.toNat < (b.dataPtr 2).toNat + ((b.acct ⟨2, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat)
    omega


theorem setup_fresh_stack {s : SvmState} {mkt pidPtr : Ptr}
    (hSp : s.stackSp.toNat ≥ 600 ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let mktArr := s.stackSp - 8
    let fc := mktArr - 40
    let s1 := ({ s with stackSp := mktArr } : SvmState).writeU64 mktArr mkt
    let s2 := ({ s1 with stackSp := fc } : SvmState)
    let s3 := ((((s2.writeU64 (fc + 0) pidPtr).writeU64 (fc + 8) mktArr).writeU64
      (fc + 16) 1).writeU64 (fc + 24) 0).writeU64 (fc + 32) 0
    stackAlloc 8 s = .ok mktArr { s with stackSp := mktArr } ∧
    stackAlloc 40 s1 = .ok fc s2 ∧
    s3.stackSp = fc ∧ fc ≠ 0 ∧ fc + 40 = mktArr ∧
    MemStackOr s s3 (fun _ => False) ∧
    s3.readU64 (fc + FreshCtx.progIdOff) = pidPtr ∧
    s3.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 ∧
    s3.readU64 (fc + FreshCtx.nArrOff) = 1 ∧
    s3.readU64 (fc + 40) = mkt := by
  intro mktArr fc s1 s2 s3
  have hSpLo := hSp.1
  have hSpHi := hSp.2
  have hMA : mktArr.toNat = s.stackSp.toNat - 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
  have hFc : fc.toNat = s.stackSp.toNat - 48 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMA, h40]
    omega
  have hFc40 : fc + 40 = mktArr := UInt64.toNat_inj.mp (by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hNW : fc.toNat + 40 < 2 ^ 64 := by
      have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      omega
    rw [u64_add_toNat_noWrap hNW, hFc, hMA, h40]
    omega)
  have hAlloc1 : stackAlloc 8 s = .ok mktArr { s with stackSp := mktArr } := rfl
  have hAlloc2 : stackAlloc 40 s1 = .ok fc s2 := rfl
  have hFcNe0 : fc ≠ 0 := by
    intro e
    have : fc.toNat = 0 := by
      rw [e]
      rfl
    omega
  have hHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hOff (k : UInt64) (hk : k.toNat ≤ 40) : (fc + k).toNat = fc.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hMso : MemStackOr s s3 (fun _ => False) := by
    have m0 : MemStackOr s s1 (fun _ => False) :=
      so64 (soSp (MemStackOr.refl _ _) mktArr) mktArr mkt (by omega)
    have m1 := soSp m0 fc
    have m2 := so64 m1 (fc + 0) pidPtr (by
      rw [UInt64.add_zero]
      omega)
    have m3 := so64 m2 (fc + 8) mktArr (by
      have := hOff 8 (by decide)
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have m4 := so64 m3 (fc + 16) 1 (by
      have := hOff 16 (by decide)
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
    have m5 := so64 m4 (fc + 24) 0 (by
      have := hOff 24 (by decide)
      have : (24 : UInt64).toNat = 24 := rfl
      omega)
    exact so64 m5 (fc + 32) 0 (by
      have := hOff 32 (by decide)
      have : (32 : UInt64).toNat = 32 := rfl
      omega)
  have hDisj (a b : UInt64) (ha : a.toNat ≤ 40) (hb : b.toNat ≤ 40)
      (hNe : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
      (fc + a).toNat + 8 ≤ (fc + b).toNat ∨ (fc + b).toNat + 8 ≤ (fc + a).toNat := by
    rw [hOff a ha, hOff b hb]
    omega
  have hNw (a : UInt64) (ha : a.toNat ≤ 40) : (fc + a).toNat + 8 ≤ 2 ^ 64 := by
    rw [hOff a ha]
    omega
  have hR0 : s3.readU64 (fc + FreshCtx.progIdOff) = pidPtr := by
    change s3.readU64 (fc + 0) = pidPtr
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 0 (by decide))
          (hDisj 32 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 0 (by decide))
          (hDisj 24 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 0 (by decide))
          (hDisj 16 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 8 (by decide)) (hNw 0 (by decide))
          (hDisj 8 0 (by decide) (by decide) (by decide)),
        readU64_writeU64_same']
  have hR1 : s3.readU64 (fc + FreshCtx.mktArrOff) = fc + 40 := by
    change s3.readU64 (fc + 8) = fc + 40
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 8 (by decide))
          (hDisj 32 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 8 (by decide))
          (hDisj 24 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 8 (by decide))
          (hDisj 16 8 (by decide) (by decide) (by decide)),
        readU64_writeU64_same', hFc40]
  have hR2 : s3.readU64 (fc + FreshCtx.nArrOff) = 1 := by
    change s3.readU64 (fc + 16) = 1
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 16 (by decide))
          (hDisj 32 16 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 16 (by decide))
          (hDisj 24 16 (by decide) (by decide) (by decide)),
        readU64_writeU64_same']
  have hRArr : s3.readU64 (fc + 40) = mkt := by
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNw 32 (by decide)) (hNw 40 (by decide))
          (hDisj 32 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 24 (by decide)) (hNw 40 (by decide))
          (hDisj 24 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 16 (by decide)) (hNw 40 (by decide))
          (hDisj 16 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 8 (by decide)) (hNw 40 (by decide))
          (hDisj 8 40 (by decide) (by decide) (by decide)),
        readU64_writeU64_disjoint_span _ _ _ _ (hNw 0 (by decide)) (hNw 40 (by decide))
          (hDisj 0 40 (by decide) (by decide) (by decide)),
        hFc40]
    exact readU64_writeU64_same' _ _ _
  exact ⟨hAlloc1, hAlloc2, rfl, hFcNe0, hFc40, hMso, hR0, hR1, hR2, hRArr⟩


end Percolator.Core.Proofs
