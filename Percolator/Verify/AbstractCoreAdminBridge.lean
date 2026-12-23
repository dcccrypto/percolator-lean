/- Percolator.Verify.AbstractCoreAdminBridge: `AbsRel` bridges & `InitDex` readback. -/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.TypedSimpleWire
import Percolator.Verify.TypedToken2022Guard

namespace Percolator.Verify.AbstractCoreAdminBridge
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SplTokenSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.SimpleOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedSimpleSpecs Percolator.Verify.TypedSimpleWire Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open TxForward FrameAuto TxCommitFrame HandlerAuto WireAuto SymExec LeanSVM.Verify.SvmPeel

/-! ## 1. `AbsRel` Update Bridges for Admin Creation Ops -/

private theorem not_of_empty_and_165 {P : ChainAcct → Prop} {c c' : AccountDb} {k : Pubkey} {aV' : ChainAcct}
    (hE : ∀ a, c.accts k = some a → a.data.size = 0) (hV' : c'.accts k = some aV') (hSz' : aV'.data.size = 165)
    (h0 : ∀ a, P a → a.data.size ≠ 0) (h165 : ∀ a, P a → a.data.size ≠ 165) :
    (∃ a, c.accts k = some a ∧ P a) ↔ (∃ a, c'.accts k = some a ∧ P a) := by
  constructor
  · rintro ⟨a, ha, hP⟩
    exact absurd (hE a ha) (h0 a hP)
  · rintro ⟨a, ha, hP⟩
    have hEq := Option.some.inj (ha.symm.trans hV')
    subst hEq
    exact absurd hSz' (h165 a hP)

/-- `AbsRel` update bridge for `InitDex` (Op 0): creates a new DEX at `kDex` (previously uninit
    size `136`) and initializes its SPL Token v1 vault at `kVault` (previously size `0`) with balance `0`. -/
theorem absRel_initDex_step {progId : Pubkey} {c c' : AccountDb} {w : AbstractWorld}
    {kDex kVault : Pubkey} {aD aD' aV' : ChainAcct} {d' : Dex}
    (hR : AbsRel progId c w) (hSlot : c'.slot = c.slot)
    (hD : c.accts kDex = some aD) (hDSz : aD.data.size = 136)
    (hVEmpty : ∀ a, c.accts kVault = some a → a.data.size = 0)
    (hD' : c'.accts kDex = some aD') (hIsD' : IsDexAcct progId aD') (hRdD' : dexOf aD' = d')
    (hV' : c'.accts kVault = some aV') (hIsV' : aV'.isInitSplTokenV1) (hAmtV' : aV'.splAmount.toNat = 0)
    (hOth : ∀ k, k ≠ kDex → k ≠ kVault → AcctUntouched c c' k) :
    AbsRel progId c' { w with
      dex := mapUpdate w.dex kDex d'
      splBalances := mapUpdate w.splBalances kVault 0 } := by
  have szD : AcctHasSize c c' kDex 136 := ⟨aD, aD', hD, hD', hDSz, dex_size_val ▸ hIsD'.2.1⟩
  refine ⟨by rw [hSlot, hR.slotEq], fun k d => ?_, fun k m => ?_, fun k p => ?_, fun k bal => ?_⟩
  · dsimp only
    by_cases h0 : k = kDex
    · subst h0
      rw [mapUpdate_self]
      exact acct_updated_at hD' hIsD' hRdD' d
    · rw [mapUpdate_ne _ _ h0]
      by_cases h1 : k = kVault
      · subst h1
        exact (hR.dexRel k d).trans (not_of_empty_and_165 hVEmpty hV' hIsV'.2.1
          (fun _ h => (dex_size_val ▸ h.1.2.1) ▸ by decide) (fun _ h => (dex_size_val ▸ h.1.2.1) ▸ by decide))
      · exact dex_rel_of_other hR (Or.inl (hOth k h0 h1)) d
  · by_cases h0 : k = kDex
    · exact mkt_rel_of_other hR (Or.inr ⟨136, by decide, h0 ▸ szD⟩) m
    · by_cases h1 : k = kVault
      · subst h1
        exact (hR.mktRel k m).trans (not_of_empty_and_165 hVEmpty hV' hIsV'.2.1
          (fun _ h => (mkt_size_val ▸ h.1.2.1) ▸ by decide) (fun _ h => (mkt_size_val ▸ h.1.2.1) ▸ by decide))
      · exact mkt_rel_of_other hR (Or.inl (hOth k h0 h1)) m
  · by_cases h0 : k = kDex
    · exact pfl_rel_of_other hR (Or.inr ⟨136, by decide, h0 ▸ szD⟩) p
    · by_cases h1 : k = kVault
      · subst h1
        exact (hR.pflRel k p).trans (not_of_empty_and_165 hVEmpty hV' hIsV'.2.1
          (fun _ h => (pfl_size_val ▸ h.1.2.1) ▸ by decide) (fun _ h => (pfl_size_val ▸ h.1.2.1) ▸ by decide))
      · exact pfl_rel_of_other hR (Or.inl (hOth k h0 h1)) p
  · dsimp only
    by_cases h1 : k = kVault
    · subst h1
      rw [mapUpdate_self]
      exact acct_updated_at (P := ChainAcct.isInitSplTokenV1) (rd := fun a => a.splAmount.toNat) hV' hIsV' hAmtV' bal
    · rw [mapUpdate_ne _ _ h1]
      by_cases h0 : k = kDex
      · exact spl_rel_of_other hR (Or.inr ⟨136, by decide, h0 ▸ szD⟩) bal
      · exact spl_rel_of_other hR (Or.inl (hOth k h0 h1)) bal

/-! ## 2. Commit-Level Readback for `handleInitDex` (SPL Token v1) -/

local notation "vaultW " b:max => (fun x : Ptr =>
  inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  inSpan (AccountView.ownerPtr (TxSlotBundle.slotPtr b 3)) 213 x)

private theorem initDex_vault_cpi {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix progId)
    {top s2 s3 s4 : SvmState} {bump : UInt8} {cur rent : UInt64}
    (tokId : accKey b.tx.sPre (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey b.tx.sPre (b.tx.slotPtr 4) = splToken2022ProgId)
    (sysId : accKey b.tx.sPre (b.tx.slotPtr 5) = systemProgId)
    (transfer : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) b.tx.sPre = .ok () top)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump top = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    (b.tx.acct 3).data.size = 0 ∧ accOwner s4 (b.tx.slotPtr 3) = splTokenProgId ∧
      s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
      splBalance s4 (b.tx.slotPtr 3) = 0 ∧ splState s4 (b.tx.slotPtr 3) = 1 ∧
      MemStackOr b.tx.sPre s4 (vaultW b.tx) ∧ AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧
      readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6).val)) = b.mintKey ∧
      readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6).val)) = b.vaultPdaKey := by
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave progId
  have nd := b.allNonDup
  have sysKey : b.tx.key 5 = systemProgId := (b.tx.lift_read_keyPtr (nd 5)).symm.trans sysId
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩),
      b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have kConst : ABI.maxPermittedDataIncrease.toNat = 10240 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl⟩
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, kConst.1])
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, kConst.1])
  obtain ⟨topFrame, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = defaultCpiHandler ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    let hSp : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
    split at transfer
    · have hKey13 : accKey b.tx.sPre (b.tx.slotPtr 1) ≠ accKey b.tx.sPre (b.tx.slotPtr 3) :=
        fun he => b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩)
          (nd ⟨1, by decide⟩) (nd ⟨3, by decide⟩) (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨stack, handler, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol rfl
        (show 200 ≤ STACK_MEM_HI.toNat by decide) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
        i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
        (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hKey13 transfer
      let h200 : top.stackSp = STACK_MEM_HI - 200 := stack.trans (congrArg (· - 200) hSp)
      exact ⟨mem, handler, h200 ▸ by decide, h200 ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp transfer
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega),
    ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  have W1 : MemStackOr b.tx.sPre top (vaultW b.tx) := by svm_frame_close
  have hdr {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) (i : Fin 6) (h : i.val ∉ [1, 3]) :
      AccMemUnchanged b.tx.sPre s (b.tx.slotPtr i.val) 88 := by
    have head := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, kConst.1])
    exact fr.accMemUnchanged (FrameAuto.slot_spanValid head (nd i)) fun _ hx hm =>
      hm.elim (fun h1 => not_inSpan_of_spansDisjoint (slots_disjoint (fits 1) head
          (fun eq => h (congrArg Fin.val eq ▸ by decide)) (nd 1) (nd i)) hx h1)
        (fun h3 => not_inSpan_of_spansDisjoint (slots_disjoint hVault head
          (fun eq => h (congrArg Fin.val eq ▸ by decide)) (nd 3) (nd i)) hx h3)
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, _, _, _, allocFrame⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre s2 (vaultW b.tx) := by svm_frame_close
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), kConst.2.2.1]
  obtain ⟨sp3, _, h3, _, _, _, assignFrame⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), kConst.2.2.2]
  have W3 : MemStackOr b.tx.sPre s3 (vaultW b.tx) := by svm_frame_close
  have tokKey : b.tx.key 4 = splTokenProgId := by
    rcases tokId with h1 | h22
    · exact (b.tx.lift_read_keyPtr (nd 4)).symm.trans h1
    · have h4Lo : ACC_MEM_LO.toNat ≤ (b.tx.slotPtr 4).toNat := i4.1
      have h4Hi : (b.tx.slotPtr 4).toNat + 88 < 2 ^ 64 := by omega
      exact absurd ((keyAt W3 4 (by decide)).trans ((b.tx.lift_read_keyPtr (nd 4)).symm.trans h22))
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 (h3.trans (h2.trans hH1)) (by omega) (by omega)
          h4Lo h4Hi i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit)
  obtain ⟨_, _, _, _, own, len, _, _, _, bal, state, _, _, initFrame⟩ :=
    tokenInitializeAccount3_memStackOr hPol (h3.trans (h2.trans hH1)) (by omega) (by omega)
    i4.1 (by omega) (keyAt W3 4 (by decide) |>.trans tokKey) i3.1 (by omega) i2.1 (by omega)
    (by omega) (by omega) hInit
  have W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx) := by svm_frame_close
  have d31 := slots_disjoint (slot_subspan (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, kConst.1])) (fits 1) (by decide) (nd 3) (nd 1)
  have vaultKey : readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 :=
    (readPubkey_eq_of_disj_W (pk := AccountView.keyPtr (b.tx.slotPtr 3))
      (b.tx.keyPtr_spanValid (i := 3) (nd 3)) W4 fun x hKey h =>
        h.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hKey) fun hv => by
          simp only [inSpan, k3, own3, UInt64.reduceToNat] at hKey hv
          omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  have vEmpty : (b.tx.acct 3).data.size = 0 := by
    have lenSpan := slot_subspan (b := b.tx) (i := 3) (off := ABI.accDataLenOffset) (w := 8) (nd 3)
      (by simp [slotSize, ABI.accDataLenOffset, kConst.1])
    have head := slot_spanValid (slot_base_span (i := 3) (b := b.tx) (w := 88) (by simp [slotSize, kConst.1])) (nd 3)
    have hL := topFrame.readU64_disjoint (FrameAuto.slot_spanValid lenSpan (nd 3)) fun _ hx hm =>
      hm.elim (fun h1 => not_inSpan_of_spansDisjoint (slots_disjoint (fits 1) lenSpan (by decide) (nd 1) (nd 3)) hx h1)
        (fun h3 => not_inSpan_of_spansDisjoint
          (spansDisjoint_symm (fields_disjoint head (by decide) (by decide) (by decide))) h3 hx)
    have hE := congrArg UInt64.toNat (preLen.symm.trans (hL.trans i3.2.2.2.2.2.2.1))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hE
    exact hE.symm
  exact ⟨vEmpty, own, len, bal, state, W4, hdr W4 0 (by decide), keyAt W4 2 (by decide), vaultKey⟩

/-- Commit-level readback for `handleInitDex` under canonical `defaultCpiHandler`: extracts the
    genesis `Dex` record, the initialized SPL Token v1 vault account (balance `0`), and `AcctUntouched`
    for every other account. -/
theorem initDex_commit_spl {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ (kDex kVault kMint : Pubkey) (old aD' aV' : ChainAcct) (bump dec freeze : UInt8),
      kDex ≠ kVault ∧
      c.accts kDex = some old ∧ old.data.size = 136 ∧ byteArrayReadU32 old.data 0 = 0 ∧
      (∀ a, c.accts kVault = some a → a.data.size = 0) ∧
      (commitTx c metas signers post).accts kDex = some aD' ∧ IsDexAcct progId aD' ∧
      dexOf aD' = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := dec, allowFreeze := freeze
        nextMarketId := 1, quoteMint := kMint, vaultPda := kVault } ∧
      (commitTx c metas signers post).accts kVault = some aV' ∧
      aV'.isInitSplTokenV1 ∧ aV'.splAmount.toNat = 0 ∧
      ∀ k, k ≠ kDex → k ≠ kVault → AcctUntouched c (commitTx c metas signers post) k := by
  unfold handleInitDex at hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, hUnp, hRun⟩ := bind_pureM_ok (pureM_unpack_initDex _) hRun
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound hB hUnp
  have nd := b.allNonDup
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.requireSigner _) hRun
  obtain ⟨_, hWV, hRun⟩ := bind_pureM_ok (PureM.requireWritable _) hRun
  have hWrtV := (b.tx.lift_checkWritable (nd 3) hWV).1
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.isSigner _) hRun
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨_, hFD, hRun⟩ := bind_pureM_ok (PureM.bind (PureM.requireWritable _) fun _ =>
    PureM.bind (pureOwnedCM _ _ _) fun _ => PureM.bind (pureUninitCM _ _) fun _ => PureM.bind (PureM.lamports _) fun _ => PureM.require _ _) hRun
  obtain ⟨-, hWrtD, old, hd, hDOwn, sd, hMag0, vd⟩ := fresh_slot b.tx (nd 0) (by decide) hFD
  replace vd : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size := vd
  obtain ⟨⟨⟩, _, hCT, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨tokId, rfl⟩ := core_checkTokenProg_ok hCT
  obtain ⟨⟨⟩, _, hCS, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sysId, rfl⟩ := core_checkSysProg_ok hCS
  iterate 5 svm_step_one hRun
  obtain ⟨⟨⟩, _, hMint, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, _⟩ := Token2022Specs.requireCollateralMint_sound hMint
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.lamports _) hRun
  obtain ⟨top, transfer, hRun⟩ := KernelSpecs.do_if_jp_ok hRun
  obtain ⟨⟨⟩, s2, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s3, hAssign, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s4, hInit, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨vEmpty, own, len, bal, state, W4, hdr0, hM4, hV4⟩ :=
    initDex_vault_cpi b tokId sysId transfer hAlloc hAssign hInit
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad])
  have fit : Dex.size.toNat ≤ (b.tx.acct 0).data.size := Nat.le_of_eq (acct_eq b.tx hd ▸ sd).symm
  obtain ⟨record, tailFrame⟩ := genesisRecord vd (b.tx.keyPtr_spanValid (i := 2) (nd 2))
    (b.tx.keyPtr_spanValid (i := 3) (nd 3)) (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) hRun
  have hdrTail : AccMemUnchanged s4 post (b.tx.slotPtr 0) 88 := by
    apply tailFrame.accMemUnchanged ((WireAuto.CpiBufAuto.inAccMem_slot (nd 0)).spanValid (by
      change 88 ≤ 88 + _ + _
      omega))
    intro _ hx hit
    exact (Nat.not_le_of_lt hx.2) (dataPtr_toNat_of_lt (FrameAuto.header_end_lt (b := b.tx) (nd 0)) ▸ hit.1)
  have dRead := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩ (hdr0.trans hdrTail)).1
  have oldEq := acct_eq b.tx hd
  have dSize : (postAcct b.tx post 0).data.size = Dex.size.toNat := dRead.data_size_eq.trans (oldEq ▸ sd)
  have dRec := (commitSlot_readStruct dRead (svm_codec Percolator.Dex) fit).trans record
  rw [hM4, hV4] at dRec
  have hvPost : (commitTx c metas signers post).accts b.vaultPdaKey =
      some (readChainAcctFromSlot post b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    commitTx_writable_at_slot c metas signers post hWrtV
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) rfl (b.tx.hNonDup _ (nd 3))
  have vaultSlot : WithinSlot b.tx 3 (b.tx.slotPtr 3) 253 := slot_base_span (by simp [slotSize, pad])
  have vaultValid := FrameAuto.slot_spanValid vaultSlot (nd 3)
  have vaultSame := tailFrame.accMemUnchanged vaultValid fun _ hv hw => not_inSpan_of_spansDisjoint
    (slots_disjoint (slot_data_span (nd 0) (Nat.le_trans fit (Nat.le_add_right ..))) vaultSlot (by decide) (nd 0)
      (nd 3)) hv hw
  have vLen : (post.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
    rw [← vaultSame.readU64 (off := ABI.accDataLenOffset) vaultValid (by decide), len]
    rfl
  have dataValid := FrameAuto.slot_spanValid (slot_data_span (w := 165) (nd 3) (by simp [pad])) (nd 3)
  have same := vaultSame.subspan vaultValid (off := 88) (subSz := 165) (by decide)
  have hI3 := b.tx.slot_info (nd ⟨3, by decide⟩)
  dsimp only at hI3
  have data3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
  let D : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have frame := accountFrame_of_avoid (p := progId) (D := D) hB (W4.trans tailFrame)
    fun j hj hnd clean x hx write => by
      rcases write with (h | h) | h
      · exact lamports_disj_inSlotHeaderOrData b.tx (nd 1) j hj hnd x hx h
      · exact disj_of_inDirtySlots b.tx D (dirty := [3]) (fun i hi => Or.inr (congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi)))) j hj hnd clean x hx ⟨3, by decide, nd 3, withinSlot_full hVault h⟩
      · exact disj_of_inDirtyDataSlots b.tx D (dirty := [0]) (fun i hi => Or.inl (congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi)))) j hj hnd clean x hx
          (inDirtyDataSlots_sub b.tx (nd 0) (List.mem_singleton_self _) fit h)
  refine ⟨b.dexKey, b.vaultPdaKey, b.mintKey, old, postAcct b.tx post 0,
    readChainAcctFromSlot post b.vaultPdaKey (b.tx.slotPtr 3) (b.tx.acct 3).executable,
    _, _, _, b.tx.key_ne (by decide) (nd 0) (nd 3), hd, sd.trans dex_size_val, hMag0,
    fun a ha => (congrArg ChainAcct.data (acct_eq b.tx (i := 3) ha)) ▸ vEmpty,
    dRead.lookup, ⟨dRead.owner_eq.trans (oldEq ▸ hDOwn), dSize, congrArg Dex.magic dRec⟩, dRec, hvPost,
    ⟨(vaultSame.readPubkey (off := ABI.accOwnerOffset) vaultValid (by decide)).symm.trans own,
      (readChainAcctFromSlot_size ..).trans vLen,
      (readChainAcctFromSlot_byte post b.vaultPdaKey _ _ 108 (by omega)).trans
        ((same.readU8 (off := 108) dataValid (by decide)).symm.trans state)⟩,
    congrArg UInt64.toNat ((readChainAcctFromSlot_readU64 post b.vaultPdaKey _ _ 64 (by omega) (by omega)).trans
      ((same.readU64 (off := 64) dataValid (by decide)).symm.trans bal)),
    fun k h0 h1 => ⟨fun a ha =>
      let ⟨a', ha', hO, hD⟩ := AccountFrame.present frame k a (fun h => h.elim h0 h1) ha
      ⟨a', ha', hO, hD⟩,
      fun hN a' ha' => (AccountFrame.absent frame k (fun h => h.elim h0 h1) hN a' ha').2⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreAdminBridge."

end Percolator.Verify.AbstractCoreAdminBridge
