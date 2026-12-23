import Percolator.Verify.AbstractRewardOpenWitnessStartExec

/-!
Preconditions and stack-write transport for forward execution of `RewardModule.dispatch` Op 1
(`handleStartEpoch`) under the real linked Core CPI handler (`rewardLinkedCpi`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartPre

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.AbstractRewardOpenDefs
open Percolator.Verify.AbstractRewardOpenWitnessCoreSpl
open Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal
open Percolator.Verify.AbstractRewardOpenWitnessCpi
open Percolator.Verify.AbstractRewardOpenWitnessStartExec

theorem agree_u64 {s t : SvmState} {p : Ptr}
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_agree hNW fun x hx => h x (by
    unfold inSpanNat at hx
    omega)

theorem agree_u32 {s t : SvmState} {p : Ptr}
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
    t.readU32 p = s.readU32 p :=
  readU32_eq_of_mem_agree hNW fun x hx => h x (by
    unfold inSpanNat at hx
    omega)

theorem agree_pk {s t : SvmState} {p : Ptr}
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_agree hNW fun x hx => h x (by
    unfold inSpanNat at hx
    omega)

theorem agree_key {s t : SvmState} {a : AccountView} (hm : inAccMem a 88)
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    accKey t a = accKey s a := by
  have h1 := hm.1
  have h2 := hm.2
  have hK : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  exact agree_pk h (by omega) (by omega)

theorem agree_owner {s t : SvmState} {a : AccountView} (hm : inAccMem a 88)
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    accOwner t a = accOwner s a := by
  have h1 := hm.1
  have h2 := hm.2
  have hO : a.ownerPtr.toNat = a.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  exact agree_pk h (by omega) (by omega)

theorem agree_len {s t : SvmState} {a : AccountView} (hm : inAccMem a 88)
    (h : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) :
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := by
  have h1 := hm.1
  have h2 := hm.2
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hL : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := u64_add_toNat_noWrap (by omega)
  exact agree_u64 h (by omega) (by omega)

theorem pre_transport {s t : SvmState} {prog dex mkt auth mint vault dest tok : AccountView}
    {amt : UInt64} (hProg : inAccMem prog 88) (hTx : t.txDataAllocated = s.txDataAllocated)
    (hMem : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (P : ClaimCallerPre s prog dex mkt auth mint vault dest tok amt) :
    ClaimCallerPre t prog dex mkt auth mint vault dest tok amt := by
  have hL : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) := fun a ha =>
    agree_len (P.mems a ha) hMem
  have hK : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], accKey t a = accKey s a := fun a ha =>
    agree_key (P.mems a ha) hMem
  have hD : ∀ (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, dest, tok])
      (off : UInt64) (w : Nat),
      off.toNat + w ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat →
      STACK_MEM_HI.toNat ≤ (a.dataPtr + off).toNat ∧ (a.dataPtr + off).toNat + w ≤ 2 ^ 64 := by
    intro a ha off w hw
    have hm := P.mems a ha
    have hl := (P.lens a ha).1
    have hD0 : a.dataPtr.toNat = a.toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by
        have := hm.2
        omega)
    have hDO : (a.dataPtr + off).toNat = a.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have := hm.1
    omega
  have d8 (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, dest, tok]) (off : UInt64)
      (hw : off.toNat + 1 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      t.mem (a.dataPtr + off) = s.mem (a.dataPtr + off) := hMem _ (hD a ha off 1 hw).1
  have d32 (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, dest, tok]) (off : UInt64)
      (hw : off.toNat + 4 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      t.readU32 (a.dataPtr + off) = s.readU32 (a.dataPtr + off) :=
    agree_u32 hMem (hD a ha off 4 hw).1 (hD a ha off 4 hw).2
  have d64 (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, dest, tok]) (off : UInt64)
      (hw : off.toNat + 8 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      t.readU64 (a.dataPtr + off) = s.readU64 (a.dataPtr + off) :=
    agree_u64 hMem (hD a ha off 8 hw).1 (hD a ha off 8 hw).2
  have dPk (a : AccountView) (ha : a ∈ [dex, mkt, auth, mint, vault, dest, tok]) (off : UInt64)
      (hw : off.toNat + 32 ≤ (s.readU64 (a + ABI.accDataLenOffset)).toNat) :
      readPubkey t (a.dataPtr + off) = readPubkey s (a.dataPtr + off) :=
    agree_pk hMem (hD a ha off 32 hw).1 (hD a ha off 32 hw).2
  have hM0 : accKey t prog = accKey s prog := agree_key hProg hMem
  have hMap : [dex, mkt, auth, mint, vault, dest, tok].map (accKey t) =
      [dex, mkt, auth, mint, vault, dest, tok].map (accKey s) := List.map_congr_left hK
  exact
    { txAlloc := hTx.symm ▸ P.txAlloc
      mems := P.mems
      nodup := hMap.symm ▸ P.nodup
      lens := fun a ha => (hL a ha).symm ▸ P.lens a ha
      slotsDisj := P.slotsDisj.imp_of_mem fun {a b} ha hb h => by
        rw [hL a ha, hL b hb]
        exact h
      dexOwn := (agree_owner (P.mems dex (by simp)) hMem).trans (P.dexOwn.trans hM0.symm)
      dexLen := (hL dex (by simp)).trans P.dexLen
      dexMagic := (d32 dex (by simp) DexOff.magic (P.dexLen.symm ▸ by decide)).trans P.dexMagic
      mktOwn := (agree_owner (P.mems mkt (by simp)) hMem).trans (P.mktOwn.trans hM0.symm)
      mktLen := (hL mkt (by simp)).trans P.mktLen
      mktMagic := (d32 mkt (by simp) MktOff.magic (P.mktLen.symm ▸ by decide)).trans P.mktMagic
      mktDex := (hK dex (by simp)).trans
        (P.mktDex.trans (dPk mkt (by simp) MktOff.dex (P.mktLen.symm ▸ by decide)).symm)
      authNZ :=
        (dPk mkt (by simp) MktOff.rewardRecipient (P.mktLen.symm ▸ by decide)).symm ▸ P.authNZ
      authEq := (hK auth (by simp)).trans
        (P.authEq.trans (dPk mkt (by simp) MktOff.rewardRecipient (P.mktLen.symm ▸ by decide)).symm)
      tokKey := (hK tok (by simp)).trans P.tokKey
      dexMint := (hK mint (by simp)).trans
        (P.dexMint.trans (dPk dex (by simp) DexOff.quoteMint (P.dexLen.symm ▸ by decide)).symm)
      dexVault := (hK vault (by simp)).trans
        (P.dexVault.trans (dPk dex (by simp) DexOff.vaultPda (P.dexLen.symm ▸ by decide)).symm)
      mintOwn := (agree_owner (P.mems mint (by simp)) hMem).trans P.mintOwn
      vaultOwn := (agree_owner (P.mems vault (by simp)) hMem).trans P.vaultOwn
      destOwn := (agree_owner (P.mems dest (by simp)) hMem).trans P.destOwn
      mintSz := (hL mint (by simp)).trans P.mintSz
      vaultSz := (hL vault (by simp)).trans P.vaultSz
      destSz := (hL dest (by simp)).trans P.destSz
      mintInit := (d8 mint (by simp) 45 (P.mintSz.symm ▸ by decide)).trans P.mintInit
      mintDec := (d8 mint (by simp) 44 (P.mintSz.symm ▸ by decide)).trans
        (P.mintDec.trans (d8 dex (by simp) DexOff.decimals (P.dexLen.symm ▸ by decide)).symm)
      vaultInit := (d8 vault (by simp) 108 (P.vaultSz.symm ▸ by decide)).trans P.vaultInit
      destInit := (d8 dest (by simp) 108 (P.destSz.symm ▸ by decide)).trans P.destInit
      vaultMint := by
        have h := dPk vault (by simp) 0 (P.vaultSz.symm ▸ by decide)
        rw [u64_add_0] at h
        exact h.trans (P.vaultMint.trans (hK mint (by simp)).symm)
      destMint := by
        have h := dPk dest (by simp) 0 (P.destSz.symm ▸ by decide)
        rw [u64_add_0] at h
        exact h.trans (P.destMint.trans (hK mint (by simp)).symm)
      vaultNN := (d32 vault (by simp) 109 (P.vaultSz.symm ▸ by decide)).trans P.vaultNN
      destNN := (d32 dest (by simp) 109 (P.destSz.symm ▸ by decide)).trans P.destNN
      vaultAuth := (dPk vault (by simp) 32 (P.vaultSz.symm ▸ by decide)).trans
        (P.vaultAuth.trans (hK vault (by simp)).symm)
      noDel := by
        rw [d32 vault (by simp) 72 (P.vaultSz.symm ▸ by decide),
          dPk vault (by simp) 76 (P.vaultSz.symm ▸ by decide), hK vault (by simp)]
        exact P.noDel
      amtPos := P.amtPos
      rewGe := (d64 mkt (by simp) MktOff.rewardAccrued (P.mktLen.symm ▸ by decide)).symm ▸ P.rewGe
      totGe := (d64 dex (by simp) DexOff.totalRewards (P.dexLen.symm ▸ by decide)).symm ▸ P.totGe
      vBalGe := (d64 dex (by simp) DexOff.vaultBalance (P.dexLen.symm ▸ by decide)).symm ▸ P.vBalGe
      debit := by
        change amt.toNat ≤ (t.readU64 (vault.dataPtr + 64)).toNat
        rw [d64 vault (by simp) 64 (P.vaultSz.symm ▸ by decide)]
        exact P.debit
      credit := by
        change (t.readU64 (dest.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64
        rw [d64 dest (by simp) 64 (P.destSz.symm ▸ by decide)]
        exact P.credit
      dexVaultPda := by
        rw [hK dex (by simp), d8 dex (by simp) DexOff.vaultBump (P.dexLen.symm ▸ by decide),
          hM0, hK vault (by simp)]
        exact P.dexVaultPda
      dexVaultOffCurve := (hK vault (by simp)).symm ▸ P.dexVaultOffCurve }

structure StartLinkedPre (s : SvmState)
    (cfg ep dex mkt auth mint vault qVault tok prog : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : Prop where
  parse : parseIxOnly ACC_MEM_LO s = .ok (10, cfg, ix, progId) s
  ixLen : ix.len = 1
  ixOp : s.mem (ix.ptr + 0) = 1
  c1 : AccountView.nextCursor cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok dex s
  c3 : AccountView.nextCursor dex s = .ok mkt s
  c4 : AccountView.nextCursor mkt s = .ok auth s
  c5 : AccountView.nextCursor auth s = .ok mint s
  c6 : AccountView.nextCursor mint s = .ok vault s
  c7 : AccountView.nextCursor vault s = .ok qVault s
  c8 : AccountView.nextCursor qVault s = .ok tok s
  c9 : AccountView.nextCursor tok s = .ok prog s
  ndAll : ∀ a ∈ [cfg, ep, dex, mkt, auth, mint, vault, qVault, tok, prog], s.mem a = ABI.nonDupMarker
  wCfg : s.mem (cfg + ABI.accIsWritableOffset) ≠ 0
  wEp : s.mem (ep + ABI.accIsWritableOffset) ≠ 0
  cfgMem : inAccMem cfg 88
  epMem : inAccMem ep 88
  progMem : inAccMem prog 88
  cfgValid : SpanValid cfg.dataPtr 400
  epValid : SpanValid ep.dataPtr 112
  cfgEpDisj : spansDisjoint cfg.dataPtr 400 ep.dataPtr 112
  cfgDisj7 : ∀ a ∈ [dex, mkt, auth, mint, vault, qVault, tok],
    ∀ x, inSpan cfg.dataPtr 400 x → ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x
  epDisj7 : ∀ a ∈ [dex, mkt, auth, mint, vault, qVault, tok],
    ∀ x, inSpan ep.dataPtr 112 x → ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x
  hdrDisj7 : ∀ b ∈ [cfg, ep], ∀ a ∈ [dex, mkt, auth, mint, vault, qVault, tok],
    ∀ x, inSpan (b + ABI.accDataLenOffset) 8 x →
      ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x
  tailDisj : ∀ a ∈ [mkt, vault, qVault],
    (∀ x, inSpan (a + ABI.accDataLenOffset) 8 x →
      ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x) ∧
    (∀ x, inSpan (a.dataPtr + 64) 8 x → ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x)
  mktRewDisj : ∀ x, inSpan (mkt.dataPtr + MktOff.rewardAccrued) 8 x →
    ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x
  cfgHdrDisj : ∀ b ∈ [cfg, ep], ∀ x, inSpan (b + ABI.accDataLenOffset) 8 x →
    ¬ inSpan cfg.dataPtr 400 x ∧ ¬ inSpan ep.dataPtr 112 x
  cfgOwn : accOwner s cfg = readPubkey s progId
  cfgLen : s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size
  cfgMagic : s.readU32 (cfg.dataPtr + RewOff.magic) = MAGIC_REWARD
  epOwn : accOwner s ep = readPubkey s progId
  epLen : s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size
  epFunded : s.readU64 (ep + ABI.accLamportsOffset) ≠ 0
  epMagic0 : s.readU32 (ep.dataPtr + 0) = 0
  cfgAct0 : s.readU64 (cfg.dataPtr + RewOff.activeQuote) = 0
  cfgProg : accKey s prog = readPubkey s (cfg.dataPtr + RewOff.percProg)
  cfgDex : accKey s dex = readPubkey s (cfg.dataPtr + RewOff.dex)
  cfgMkt : accKey s mkt = readPubkey s (cfg.dataPtr + RewOff.market)
  cfgMint : accKey s mint = readPubkey s (cfg.dataPtr + RewOff.quoteMint)
  cfgQV : accKey s qVault = readPubkey s (cfg.dataPtr + RewOff.quoteVault)
  cfgBump : s.mem (cfg.dataPtr + RewOff.pdaBump) = 0
  cfgRoll : s.readU64 (cfg.dataPtr + RewOff.rolloverQuote) = 10
  cfgMin : s.readU64 (cfg.dataPtr + RewOff.minBatchQuote) = 100
  cfgRate : s.readU64 (cfg.dataPtr + RewOff.reserveRateE6) = 1000000
  cfgEpSl : s.readU64 (cfg.dataPtr + RewOff.epochSlots) = 11
  cfgActId : s.readU64 (cfg.dataPtr + RewOff.activeEpochId) = 0
  mktRew : s.readU64 (mkt.dataPtr + MktOff.rewardAccrued) = 500
  mktStatus : s.mem (mkt.dataPtr + MktOff.status) = 0
  preQ : s.readU64 (qVault.dataPtr + 64) = 10
  preV : s.readU64 (vault.dataPtr + 64) = 1000
  «sp» : s.stackSp = STACK_MEM_HI
  slot : s.slot = 10
  baseNone : s.cpiBaselineMem = none
  callerL : s.callerProgramId.length = 32
  linked : s.linkedCalleeProgs = [pubkeyToBytes (accKey s prog)]
  handler : s.cpiHandler = rewardLinkedCpi (accKey s prog)
  cw0 : SplTokenSpecs.accCallerWritable s dex = true
  cw1 : SplTokenSpecs.accCallerWritable s mkt = true
  cw4 : SplTokenSpecs.accCallerWritable s vault = true
  cw5 : SplTokenSpecs.accCallerWritable s qVault = true
  slots7 : ∀ a ∈ [dex, mkt, auth, mint, vault, qVault, tok], CallerAccount s a
  rewPda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (accKey s cfg) 0) s.callerProgramId = pubkeyToBytes (accKey s auth)
  rewOff : ConcreteIsOffCurvePda (accKey s auth)
  claimPre : ClaimCallerPre s prog dex mkt auth mint vault qVault tok 500

end Percolator.Verify.AbstractRewardOpenWitnessStartPre

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartPre.pre_transport
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartPre."
