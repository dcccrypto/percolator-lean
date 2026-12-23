import Percolator.Verify.AbstractVaultDepositPre
import LeanSVM.Verify.Hygiene

/-! # Core Callee Run, `CpiStepBundle`, and Dispatch Prefix Bridge (Issue #171)

`Core.dispatch ACC_MEM_LO cs` (including its nested SPL `TransferChecked`) is evaluated by the
kernel on `cs`. `cpi_bundle` packages the linked `sysInvokeSignedC` step via `CpiStepBundle`, and
`dispatch_eq_preStage` bridges `PercolatorVault.dispatch` through `sMid` to `sysInvokeSignedC` on `sPre`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultDepositCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WitnessAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractCpiWitnessKit Percolator.Verify.AbstractVaultDepositPre

private instance : DecidableEq LeanSVM.ByteSlice := fun a b =>
  if h : a.ptr = b.ptr ∧ a.len = b.len then
    isTrue (by
      cases a
      cases b
      cases h.1
      cases h.2
      rfl)
  else
    isFalse fun heq => h (by
      subst heq
      exact ⟨rfl, rfl⟩)

private theorem bind_at {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (run : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, run]

private theorem req_at (c : Bool) (e : UInt64) (s : SvmState) (h : c = true) :
    SolanaM.require c e s = .ok () s := by
  simp only [SolanaM.require, h, ↓reduceIte]
  rfl

private theorem nc_ok {a b : AccountView} {s : SvmState} (h : stepOkVal (AccountView.nextCursor a s) b = true) :
    AccountView.nextCursor a s = .ok b s := by
  have hp : PureM (AccountView.nextCursor a) := fun st r st' hr => by
    unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hr
    simp only [Bind.bind, SolanaM.bind, Pure.pure] at hr
    split at hr
    all_goals cases hr
    all_goals rfl
  have h1 := of_stepOkVal h
  rwa [hp.eq_state h1] at h1

private theorem parse_s0 :
    Input.parseIxOnly ACC_MEM_LO s0 = .ok (13, vault, ⟨17180008016, 9⟩, 17180008025) s0 := by
  have h1 := of_stepOkVal (step := Input.parseIxOnly ACC_MEM_LO s0)
    (r := (13, vault, ⟨17180008016, 9⟩, 17180008025)) (by decide +kernel)
  rwa [(PureM.parseIxOnly ACC_MEM_LO).eq_state h1] at h1

def preHdr : SolanaM (UInt64 × UInt32) := do
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup depositor
  PercolatorVault.requireNonDup token
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup perc
  SolanaM.require (← AccountView.isSigner depositor) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  checkPvVault vault 17180008025
  SolanaM.require (← pubkeyEq perc.keyPtr (vault.dataPtr + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq dex.keyPtr (vault.dataPtr + PvOff.dex)) PErr.dexMismatch
  checkSplTokenProg tokProg
  let amount ← loadU64 17180008016 1
  SolanaM.require (amount > 0) PErr.invalidParams
  SolanaM.require (← pubkeyEq receipt.ownerPtr 17180008025) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData; SolanaM.require ((← AccountView.lamports receipt) != 0) Err.accountNotRentExempt
  pure (amount, ← loadU32 receipt.dataPtr PvRecOff.magic)

theorem preHdr_ok : preHdr s0 = .ok (1000, MAGIC_PVREC) s0 := by
  have hPure : PureM preHdr := by
    unfold preHdr PercolatorVault.requireNonDup checkPvVault checkSplTokenProg
    repeat first | exact SvmPeel.PureOp.pureM | apply PureM.bind | intro
  have h := of_stepOkVal (step := preHdr s0) (r := (1000, MAGIC_PVREC)) (by decide +kernel)
  rwa [hPure.eq_state h] at h

private def cpiTail (amount : UInt64) : SolanaM Unit := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 dex
  storeU64 accs7 8 vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 token
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 perc accs7 IxOp.depositCollateral amount 0 0 0

private def preNavAt (mktStart slot nMkts amount : UInt64) : SolanaM (UInt64 × UInt64 × UInt64) := do
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0 mktStart
  storeU64 mCtx 8 perc.keyPtr
  storeU64 mCtx 16 nMkts
  let (totCap, navDep) ← loadFreshPvNav vault.dataPtr vaultPfl perc mCtx slot 1
  pvCheckDepositSpotAligned vault.dataPtr vaultPfl perc mCtx
  SolanaM.require (navDep == totCap) PErr.nonzeroState
  pure (navDep, ← loadU64 vault.dataPtr PvOff.depositCap, ← checkedAdd64 navDep amount)

private def afterNav (amount : UInt64) (rMagic : UInt32) (minSh slot navDep depCap postNav : UInt64) :
    SolanaM Unit := do
  if depCap > 0 then SolanaM.require (postNav <= depCap) VErr.capExceeded
  let totSh ← loadU64 vault.dataPtr PvOff.totalShares
  let (mintSh, newTotSh) ← if totSh == 0 then do
      let minDep ← loadU64 vault.dataPtr PvOff.minDeposit
      SolanaM.require (amount >= minDep && amount > DEAD_PV_SHARES) PErr.invalidParams
      let tot ← checkedAdd64 navDep amount
      pure (amount - DEAD_PV_SHARES, tot)
    else do
      SolanaM.require (navDep > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 amount totSh navDep
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 totSh m
      pure (m, tot)
  SolanaM.require (mintSh >= minSh) VErr.minSharesNotMet
  pvApplyDepositReceipt receipt.dataPtr vault.dataPtr (rMagic != 0) slot amount mintSh newTotSh
  cpiTail amount

private def afterMkt (amount : UInt64) (rMagic : UInt32) (minSh slot nMkts : UInt64) : SolanaM Unit := do
  let mktStart ← if nMkts > 0 then AccountView.nextCursor perc else pure 0
  let (navDep, depCap, postNav) ← preNavAt mktStart slot nMkts amount
  afterNav amount rMagic minSh slot navDep depCap postNav

private def afterHdr (amount : UInt64) (rMagic : UInt32) : SolanaM Unit := do
  if rMagic == 0 then
    SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
    CPI.zeroWords receipt.dataPtr 0 (PvRecOff.size >>> 3)
    storeU32 receipt.dataPtr PvRecOff.magic MAGIC_PVREC
    pubkeyCopy (receipt.dataPtr + PvRecOff.vault) vault.keyPtr
    pubkeyCopy (receipt.dataPtr + PvRecOff.owner) depositor.keyPtr
  else
    SolanaM.require (rMagic == MAGIC_PVREC) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (receipt.dataPtr + PvRecOff.vault) vault.keyPtr) VErr.vaultMismatch
    SolanaM.require (← pubkeyEq (receipt.dataPtr + PvRecOff.owner) depositor.keyPtr) PErr.ownerMismatch
  let minSharesOut ← OracleAmmMatcher.ammOptIxU64 ⟨17180008016, 9⟩ 17 9
  let curSlot ← PercolatorVault.getClockSlot
  let nMkts ← pvDepositMktCount vault.dataPtr vaultPfl 13
  afterMkt amount rMagic minSharesOut curSlot nMkts

theorem dispatch_eq_preStage :
    PercolatorVault.dispatch ACC_MEM_LO s0 =
      (preStage >>= fun bi => sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc =>
        SolanaM.require (rc == 0) rc) sMid := by
  have hOp : loadU8 17180008016 0 s0 = .ok 2 s0 := by
    change SvmStep.ok (s0.readU8 (17180008016 + 0)) s0 = .ok 2 s0
    rw [show s0.readU8 (17180008016 + 0) = 2 from by decide +kernel]
  unfold PercolatorVault.dispatch
  rw [bind_at parse_s0]
  dsimp only
  rw [bind_at (req_at _ _ s0 (by decide)), bind_at hOp]
  simp only [show ((2 : UInt8) == 0) = false from by decide, show ((2 : UInt8) == 1) = false from by decide,
    show ((2 : UInt8) == 2) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  have hShape : handleDepositVault ACC_MEM_LO s0 = (preHdr >>= fun am => afterHdr am.1 am.2) s0 := by
    unfold handleDepositVault
    rw [bind_at parse_s0]
    dsimp only
    rw [bind_at (req_at _ _ s0 (by decide)),
      bind_at (nc_ok (a := vault) (b := receipt) (by decide +kernel)),
      bind_at (nc_ok (a := receipt) (b := depositor) (by decide +kernel)),
      bind_at (nc_ok (a := depositor) (b := token) (by decide +kernel)),
      bind_at (nc_ok (a := token) (b := dex) (by decide +kernel)),
      bind_at (nc_ok (a := dex) (b := vaultPfl) (by decide +kernel)),
      bind_at (nc_ok (a := vaultPfl) (b := mint) (by decide +kernel)),
      bind_at (nc_ok (a := mint) (b := dexVault) (by decide +kernel)),
      bind_at (nc_ok (a := dexVault) (b := tokProg) (by decide +kernel)),
      bind_at (nc_ok (a := tokProg) (b := perc) (by decide +kernel))]
    simp only [preHdr, afterHdr, afterMkt, afterNav, preNavAt, cpiTail, bind_assoc, pure_bind]
  rw [hShape, bind_at preHdr_ok]
  have hMktEq : afterHdr 1000 MAGIC_PVREC =
      (preMkt MAGIC_PVREC >>= fun x => afterMkt 1000 MAGIC_PVREC x.1 x.2.1 x.2.2) := by
    simp only [afterHdr, preMkt, show (MAGIC_PVREC == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
      bind_assoc, pure_bind]
  rw [hMktEq, bind_at sMkt_ok]
  let sA : SvmState := stepPost (stackAlloc 24 sMkt)
  have hAlloc : stackAlloc 24 sMkt = .ok sA.stackSp sA := rfl
  have hNc0 : AccountView.nextCursor perc sMkt = .ok mkt sMkt := nc_ok (by decide +kernel)
  have hNc1 : AccountView.nextCursor perc sA = .ok mkt sA := nc_ok (by decide +kernel)
  have hNavEq : preNavAt mkt 100 1 1000 sMkt = .ok (1000, 0, 2000) sNav := by
    have h := sNav_ok
    unfold preNav at h
    rw [bind_at hAlloc, bind_at hNc1] at h
    unfold preNavAt
    rw [bind_at hAlloc]
    simpa only [bind_assoc, pure_bind] using h
  have hMktRun : afterMkt 1000 MAGIC_PVREC 0 100 1 sMkt = afterNav 1000 MAGIC_PVREC 0 100 1000 0 2000 sNav := by
    unfold afterMkt
    simp only [show ((1 : UInt64) > 0) = true from by decide, ↓reduceIte]
    rw [bind_at hNc0, bind_at hNavEq]
  rw [hMktRun]
  unfold afterNav
  have hTotSh : loadU64 vault.dataPtr PvOff.totalShares sNav = .ok 1000 sNav := by
    change SvmStep.ok (sNav.readU64 (vault.dataPtr + PvOff.totalShares)) sNav = .ok 1000 sNav
    rw [show sNav.readU64 (vault.dataPtr + PvOff.totalShares) = 1000 from by decide +kernel]
  simp only [show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte, pure_bind]
  rw [bind_at hTotSh]
  simp only [show ((1000 : UInt64) == 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
    show (MAGIC_PVREC != 0) = true from by decide]
  have hAppBind : (do
      SolanaM.require ((1000 : UInt64) > 0) PErr.nonzeroState
      let m ← Math.mulDiv64 1000 1000 1000
      SolanaM.require (m > 0) PErr.invalidParams
      let tot ← checkedAdd64 1000 m
      SolanaM.require (m >= 0) VErr.minSharesNotMet
      pvApplyDepositReceipt receipt.dataPtr vault.dataPtr true 100 1000 m tot
      cpiTail 1000) = (preApply 0 100 1000 1000 >>= fun _ => cpiTail 1000) := by
    simp only [preApply, show (MAGIC_PVREC != 0) = true from by decide, bind_assoc]
  rw [hAppBind, bind_at sMid_ok]
  simp only [preStage, storeU64List, cpiTransfer7Pre, cpiTail, cpiVaultTransfer7, writeMetasList, writeInfosList,
    bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd, show ¬ ((0 : UInt64) > 0) from by decide,
    show ((0 : UInt8) != 0) = false from by decide, Bool.false_eq_true, ↓reduceIte, u64_add_0]

def cIxCore : ByteArray := ByteArray.mk #[IxOp.depositCollateral] ++ wWord 1000
def cSpecs : List SerializedAccSpec :=
  [specs[4], specs[5], specs[2], specs[3], specs[6], specs[7], specs[8]]
def cDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexPieces 1000 1000, 136, cSpecs[0]), (pflPieces 1000, 976, cSpecs[1]),
   ([], 0, cSpecs[2]), (tokPieces depositorKey 1000, 165, cSpecs[3]),
   (mintPieces, 82, cSpecs[4]), (tokPieces dexVaultKey 1000, 165, cSpecs[5]),
   ([], 0, cSpecs[6])]
def cPostDpairs : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(dexPieces 2000 2000, 136, cSpecs[0]), (pflPieces 2000, 976, cSpecs[1]),
   ([], 0, cSpecs[2]), (tokPieces depositorKey 0, 165, cSpecs[3]),
   (mintPieces, 82, cSpecs[4]), (tokPieces dexVaultKey 2000, 165, cSpecs[5]),
   ([], 0, cSpecs[6])]
def cs : SvmState := calleeFast percKey cSpecs cDpairs cIxCore defaultCpiHandler 0
def cu : SvmState := stepPost (Core.dispatch ACC_MEM_LO cs)
theorem core_ok : Core.dispatch ACC_MEM_LO cs = .ok () cu := of_stepOkVal (r := ()) (by decide +kernel)
theorem core_diff :
    cpiDirectDiffValid (cu.cpiBaselineMem.getD cs.mem) cu.mem (pubkeyToBytes percKey)
      (cpiBaselineSlotsOf cSpecs) = true := by
  decide +kernel
theorem core_regions : regionsOk cu.mem (slotRegions cSpecs cPostDpairs) = true := by
  decide +kernel
def sPreN : SvmState := over sPre preRegions
def cuN : SvmState := over cu (slotRegions cSpecs cPostDpairs)
private theorem sPre_marshal :
    cpiMarshalChecks percKey sPreN sPreBuf sPreInfos 7 0 0 cSpecs cDpairs cIxCore = true := by
  decide +kernel
private theorem sPre_writeback :
    cpiWritebackChecks sPreN cuN (cpiInv sPreN sPreBuf sPreInfos 7 0 0) cSpecs = true := by
  decide +kernel

theorem cpi_bundle :
    CpiStepBundle percKey Core.dispatch defaultCpiHandler sPre cu sPreBuf sPreInfos 7 0 0 cSpecs cDpairs cIxCore where
  handler := sPre_handler
  marshal := by
    have hM := sPre_marshal
    unfold sPreN at hM
    rwa [over_eq sPre_regions] at hM
  run := by
    rw [sPre_alloc]
    exact core_ok
  diff := by
    rw [sPre_alloc]
    exact core_diff
  writeback := by
    have hW := sPre_writeback
    unfold sPreN cuN at hW
    rwa [over_eq sPre_regions, over_eq core_regions] at hW

def postMem : Ptr → UInt8 := cpiPostMem sPreN cuN (cpiInv sPreN sPreBuf sPreInfos 7 0 0) cSpecs

end Percolator.Verify.AbstractVaultDepositCpi
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDepositCpi."