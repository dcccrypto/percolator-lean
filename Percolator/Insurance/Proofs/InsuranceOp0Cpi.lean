/-
  Percolator.Insurance.Proofs.InsuranceOp0Cpi — Op 0 (`InitPool`) system-program CPI frame
  helpers (`defaultCpi_slot0_only_preserves_slot`, `allocAssign_suffix_preserves`).
-/
import Percolator.Insurance.Proofs.InsuranceFrameKit
import Percolator.Insurance.Proofs.Insurance

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.InsuranceModule Percolator.Insurance.Audit

theorem sysInvoke_mem_eq_of_prop_eq {s t : SvmState}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    (hDirect : s.linkedCalleeProgs = [])
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (P : Ptr → Prop)
    (hProp : ∀ inv prop, s.cpiHandler s.mem inv = (0, prop) →
      inv.progKeyPtr = memReadU64 s.mem ixPtr →
      inv.metasPtr = memReadU64 s.mem (ixPtr + 8) →
      inv.metasLen = memReadU64 s.mem (ixPtr + 16) →
      inv.dataPtr = memReadU64 s.mem (ixPtr + 24) →
      inv.dataLen = memReadU64 s.mem (ixPtr + 32) →
      inv.infos = decodeCpiInfos s.mem infosPtr infosLen.toNat →
      ∀ x, P x → prop x = s.mem x) :
    t.linkedCalleeProgs = [] ∧ t.cpiHandler = s.cpiHandler ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.stackSp = s.stackSp ∧
    (∀ x, P x → t.mem x = s.mem x) := by
  unfold sysInvokeSignedC at hRun
  split at hRun
  · cases hRun
  · dsimp only at hRun
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
      s.slot s.epochStartTimestamp s.epoch s.leaderScheduleEpoch s.unixTimestamp s.rent
      s.callerSlotOrigDataLens
    change (if (!cpiPrivilegesValid s.mem inv || !cpiAccountInfosValid s.mem inv) = true then
      SvmStep.err 1 s else _) = SvmStep.ok 0 t at hRun
    split at hRun
    · cases hRun
    · split at hRun
      · cases hRun
      · split at hRun
        · cases hRun
        · rename_i hRc
          have hRc0 : (s.cpiHandler s.mem inv).1 = 0 := by
            cases hC : ((s.cpiHandler s.mem inv).1 == 0) with
            | true => exact beq_iff_eq.mp hC
            | false =>
              exfalso
              apply hRc
              show (!((s.cpiHandler s.mem inv).1 == 0)) = true
              rw [hC]
              rfl
          split at hRun
          · cases hRun
          · split at hRun
            · cases hRun
            · split at hRun
              · cases hRun
              · obtain ⟨_, rfl⟩ := SvmStep.ok.inj hRun
                refine ⟨hDirect, rfl, rfl, rfl, fun x hx => ?_⟩
                dsimp only
                split
                · exact hProp inv (s.cpiHandler s.mem inv).2 (Prod.ext hRc0 rfl)
                    rfl rfl rfl rfl rfl rfl x hx
                · rfl

theorem defaultCpi_slot0_only_preserves_slot {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    (j : Fin ms.length) (hj0 : j ≠ ⟨0, by omega⟩)
    {s t : SvmState} {ixPtr infosPtr seedsPtr seedsLen : UInt64}
    (hDirect : s.linkedCalleeProgs = []) (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSysProg : memReadPubkey s.mem (memReadU64 s.mem ixPtr) = Pubkey.zero)
    (hMetasLen : memReadU64 s.mem (ixPtr + 16) = 1)
    (hMeta0Key : memReadU64 s.mem (memReadU64 s.mem (ixPtr + 8)) =
      AccountView.keyPtr (S.slots.slotPtr 0))
    (hInfo0Key : memReadU64 s.mem infosPtr = AccountView.keyPtr (S.slots.slotPtr 0))
    (hInfo0Lam : memReadU64 s.mem (infosPtr + 8) = S.slots.slotPtr 0 + ABI.accLamportsOffset)
    (hInfo0Own : memReadU64 s.mem (infosPtr + 32) = S.slots.slotPtr 0 + ABI.accOwnerOffset)
    (hInfo0Dat : memReadU64 s.mem (infosPtr + 24) = S.slots.slotPtr 0 + ABI.accDataOffset)
    (hInfoStk : infosPtr.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hRun : sysInvokeSignedC ixPtr infosPtr 1 seedsPtr seedsLen s = .ok 0 t) :
    t.linkedCalleeProgs = [] ∧ t.cpiHandler = defaultCpiHandler ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.stackSp = s.stackSp ∧
    (∀ x : Ptr, (S.slots.slotPtr j.val).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size →
      t.mem x = s.mem x) := by
  have hRes := sysInvoke_mem_eq_of_prop_eq hDirect hRun
    (fun x => (S.slots.slotPtr j.val).toNat ≤ x.toNat ∧
      x.toNat < (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size)
    fun inv prop hH hPk hMp hMl _ _ hInfos x hx => by
      rw [hCpi] at hH
      have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
      have hLoJ := (S.slots.slot_info (S.nonDup j)).1
      have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
      dsimp only at hInf0
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hLamNW0 : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hOwnNW0 : (S.slots.slotPtr 0 + ABI.accOwnerOffset).toNat = (S.slots.slotPtr 0).toNat + 40 :=
        u64_add_toNat_noWrap (by omega)
      have hDatNW0 : (S.slots.slotPtr 0 + ABI.accDataOffset).toNat = (S.slots.slotPtr 0).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      have hDisj0J := TxCommitFrame.slotDisjoint hj0.symm
        (S.nonDup ⟨0, by omega⟩) (S.nonDup j)
      have hSysT : ((memReadU64 s.mem inv.progKeyPtr ||| memReadU64 s.mem (inv.progKeyPtr + 8) |||
          memReadU64 s.mem (inv.progKeyPtr + 16) ||| memReadU64 s.mem (inv.progKeyPtr + 24)) == 0) =
          true := by
        rw [hPk]
        have hZ0 : memReadU64 s.mem (memReadU64 s.mem ixPtr) = 0 := congrArg Pubkey.w0 hSysProg
        have hZ1 : memReadU64 s.mem (memReadU64 s.mem ixPtr + 8) = 0 := congrArg Pubkey.w1 hSysProg
        have hZ2 : memReadU64 s.mem (memReadU64 s.mem ixPtr + 16) = 0 := congrArg Pubkey.w2 hSysProg
        have hZ3 : memReadU64 s.mem (memReadU64 s.mem ixPtr + 24) = 0 := congrArg Pubkey.w3 hSysProg
        rw [hZ0, hZ1, hZ2, hZ3]
        rfl
      unfold defaultCpiHandler at hH
      cases hR : resolveDefaultCpiInfos s.mem inv with
      | none =>
        rw [hR] at hH
        cases hH
      | some resolved =>
        rw [hR] at hH
        have hRes1 : ∃ acc, resolved = [acc] ∧
            acc.infoPtr = infosPtr ∧
            acc.lamportsPtr = S.slots.slotPtr 0 + ABI.accLamportsOffset ∧
            acc.ownerPtr = S.slots.slotPtr 0 + ABI.accOwnerOffset ∧
            acc.dataPtr = S.slots.slotPtr 0 + ABI.accDataOffset := by
          unfold resolveDefaultCpiInfos at hR
          split at hR
          · cases hR
          · rw [hInfos, hMl, hMetasLen, hMp] at hR
            change resolveCpiMetaInfos s.mem (decodeCpiInfos s.mem infosPtr 1)
              (decodeCpiMetas s.mem (memReadU64 s.mem (ixPtr + 8)) 1) inv.callerSlots =
              some resolved at hR
            unfold decodeCpiInfos decodeCpiMetas resolveCpiMetaInfos at hR
            dsimp only [List.find?] at hR
            have hEqK : memEq32 s.mem (memReadU64 s.mem infosPtr)
                (memReadU64 s.mem (memReadU64 s.mem (ixPtr + 8))) = true := by
              rw [hInfo0Key, hMeta0Key]
              unfold memEq32
              simp
            rw [hEqK] at hR
            dsimp only at hR
            obtain hEq := Option.some.inj hR
            exact ⟨_, hEq.symm, rfl, hInfo0Lam, hInfo0Own, hInfo0Dat⟩
        obtain ⟨acc, rfl, hAccInfo, hAccLam, hAccOwn, hAccDat⟩ := hRes1
        dsimp only at hH
        rw [ite_eq_left hSysT] at hH
        split at hH
        · cases hH
        · split at hH
          · -- op == 2 (Transfer): needs 2 accounts, impossible for `[acc]`
            split at hH
            · cases hH
            · cases hH
          · split at hH
            · -- op == 8 (Allocate)
              split at hH
              · cases hH
              · split at hH
                · cases hH
                · rename_i hPre
                  have hPropEq := (Prod.mk.inj hH).2
                  rw [← hPropEq]
                  have hSpLe : (memReadU64 s.mem (inv.dataPtr + 4)).toNat ≤
                      ABI.maxPermittedDataIncrease.toNat := by
                    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
                      decide_eq_true_eq, not_or] at hPre
                    exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hPre.1.1.2)
                  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
                  have h16 : (16 : UInt64).toNat = 16 := rfl
                  have hInfoNW : (acc.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 := by
                    rw [hAccInfo]
                    have hA : (infosPtr + 16).toNat = infosPtr.toNat + 16 :=
                      u64_add_toNat_noWrap (by omega)
                    omega
                  have hLam8NW : (acc.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 := by
                    rw [hAccLam]
                    have hA : (S.slots.slotPtr 0 + ABI.accLamportsOffset + 8).toNat =
                        (S.slots.slotPtr 0).toNat + 80 := by
                      rw [UInt64.add_assoc]
                      exact u64_add_toNat_noWrap (by
                        have : (ABI.accLamportsOffset + 8).toNat = 80 := rfl
                        omega)
                    omega
                  have hDatNW : acc.dataPtr.toNat + (memReadU64 s.mem (inv.dataPtr + 4)).toNat ≤ 2 ^ 64 := by
                    rw [hAccDat]
                    omega
                  have hNotDat : ¬ inSpanNat acc.dataPtr (memReadU64 s.mem (inv.dataPtr + 4)).toNat x := by
                    unfold inSpanNat
                    rw [hAccDat]
                    rcases hDisj0J with hL | hR
                    · dsimp only at hL
                      omega
                    · dsimp only at hR
                      omega
                  have hNotLam : ¬ inSpan (acc.lamportsPtr + 8) 8 x := by
                    unfold inSpan
                    rw [hAccLam]
                    have hA : (S.slots.slotPtr 0 + ABI.accLamportsOffset + 8).toNat =
                        (S.slots.slotPtr 0).toNat + 80 := by
                      rw [UInt64.add_assoc]
                      exact u64_add_toNat_noWrap (by
                        have : (ABI.accLamportsOffset + 8).toNat = 80 := rfl
                        omega)
                    have : (8 : UInt64).toNat = 8 := rfl
                    rcases hDisj0J with hL | hR
                    · dsimp only at hL
                      omega
                    · dsimp only at hR
                      omega
                  have hNotInfo : ¬ inSpan (acc.infoPtr + 16) 8 x := by
                    unfold inSpan
                    rw [hAccInfo]
                    have hA : (infosPtr + 16).toNat = infosPtr.toNat + 16 :=
                      u64_add_toNat_noWrap (by omega)
                    have : (8 : UInt64).toNat = 8 := rfl
                    omega
                  rw [memZeroBytes_outside _ _ _ _ hDatNW hNotDat,
                    memWriteU64_outside _ _ _ _ hLam8NW hNotLam,
                    memWriteU64_outside _ _ _ _ hInfoNW hNotInfo]
            · split at hH
              · -- op == 1 (Assign)
                split at hH
                · cases hH
                · split at hH
                  · exact (Prod.mk.inj hH).2 ▸ rfl
                  · split at hH
                    · cases hH
                    · have hPropEq := (Prod.mk.inj hH).2
                      rw [← hPropEq]
                      have hOwn32NW : acc.ownerPtr.toNat + 32 ≤ 2 ^ 64 := by
                        rw [hAccOwn]
                        omega
                      have hNotOwn : ¬ inSpanNat acc.ownerPtr 32 x := by
                        unfold inSpanNat
                        rw [hAccOwn]
                        rcases hDisj0J with hL | hR
                        · dsimp only at hL
                          omega
                        · dsimp only at hR
                          omega
                      exact memCopyBytes_outside _ _ _ _ _ hOwn32NW hNotOwn
              · cases hH
  exact ⟨hRes.1, hRes.2.1.trans hCpi, hRes.2.2.1, hRes.2.2.2.1,
    fun x hx1 hx2 => hRes.2.2.2.2 x ⟨hx1, hx2⟩⟩

private theorem writeAccountInfo_fields {dst : Ptr} {acc : AccountView} {s t : SvmState}
    (hNW : dst.toNat + 56 ≤ 2 ^ 64)
    (hRun : writeAccountInfo dst acc s = .ok () t) :
    memReadU64 t.mem dst = AccountView.keyPtr acc ∧
    memReadU64 t.mem (dst + 8) = acc + ABI.accLamportsOffset ∧
    memReadU64 t.mem (dst + 32) = acc + ABI.accOwnerOffset ∧
    memReadU64 t.mem (dst + 24) = acc + ABI.accDataOffset := by
  unfold writeAccountInfo at hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_dataLen _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, _, hRun⟩ := ro_peel (ro_rawLoadU8 _) hRun
  obtain ⟨_, u1, hu1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u2, hu2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u3, hu3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u4, hu4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u5, hu5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u6, hu6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u7, hu7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u8, hu8, hu9⟩ := (bind_ok_iff ..).mp hRun
  have hGe (o1 o2 : UInt64) (h12 : o1.toNat ≤ o2.toNat) (ho2 : o2.toNat + 8 ≤ 56)
      {u v : SvmState} {w : UInt64} (h : storeU64 dst o2 w u = .ok () v) :
      MemOnlyIn (fun x => dst.toNat + o1.toNat ≤ x.toNat) u v := by
    have hA : (dst + o2).toNat = dst.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 _ => by omega
  have hGe8 (o1 o2 : UInt64) (h12 : o1.toNat ≤ o2.toNat) (ho2 : o2.toNat < 56)
      {u v : SvmState} {w : UInt8} (h : storeU8 dst o2 w u = .ok () v) :
      MemOnlyIn (fun x => dst.toNat + o1.toNat ≤ x.toNat) u v := by
    have hA : (dst + o2).toNat = dst.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU8 h (by omega)
  have hRd (o : UInt64) (ho : o.toNat + 8 ≤ 56) (val : UInt64) {u v : SvmState}
      (hSt : storeU64 dst o val u = .ok () v)
      (hMW : MemOnlyIn (fun x => dst.toNat + o.toNat + 8 ≤ x.toNat) v t) :
      memReadU64 t.mem (dst + o) = val := by
    rw [memReadU64_eq_readU64 (s := t)]
    have hV : v.readU64 (dst + o) = val := by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt
      exact readU64_writeU64_same' u _ val
    rw [← hV]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAo : (dst + o).toNat = dst.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := dst + o) (b := UInt64.ofNat k) (by omega)
    exact hMW.memOut _ (by omega)
  refine ⟨by
      have h0 := hRd 0 (by decide) _ hu1 (moi_trans (hGe 8 8 (by decide) (by decide) hu2)
        (moi_trans (hGe 8 16 (by decide) (by decide) hu3)
          (moi_trans (hGe 8 24 (by decide) (by decide) hu4)
            (moi_trans (hGe 8 32 (by decide) (by decide) hu5)
              (moi_trans (hGe 8 40 (by decide) (by decide) hu6)
                (moi_trans (hGe8 8 48 (by decide) (by decide) hu7)
                  (moi_trans (hGe8 8 49 (by decide) (by decide) hu8)
                    (hGe8 8 50 (by decide) (by decide) hu9))))))))
      simpa only [UInt64.add_zero] using h0,
    hRd 8 (by decide) _ hu2 (moi_trans (hGe 16 16 (by decide) (by decide) hu3)
      (moi_trans (hGe 16 24 (by decide) (by decide) hu4)
        (moi_trans (hGe 16 32 (by decide) (by decide) hu5)
          (moi_trans (hGe 16 40 (by decide) (by decide) hu6)
            (moi_trans (hGe8 16 48 (by decide) (by decide) hu7)
              (moi_trans (hGe8 16 49 (by decide) (by decide) hu8)
                (hGe8 16 50 (by decide) (by decide) hu9))))))),
    hRd 32 (by decide) _ hu5 (moi_trans (hGe 40 40 (by decide) (by decide) hu6)
      (moi_trans (hGe8 40 48 (by decide) (by decide) hu7)
        (moi_trans (hGe8 40 49 (by decide) (by decide) hu8)
          (hGe8 40 50 (by decide) (by decide) hu9)))),
    hRd 24 (by decide) _ hu4 (moi_trans (hGe 32 32 (by decide) (by decide) hu5)
      (moi_trans (hGe 32 40 (by decide) (by decide) hu6)
        (moi_trans (hGe8 32 48 (by decide) (by decide) hu7)
          (moi_trans (hGe8 32 49 (by decide) (by decide) hu8)
            (hGe8 32 50 (by decide) (by decide) hu9)))))⟩

private theorem writeMeta_key {dst : Ptr} {acc : AccountView} {w sg0 : UInt8} {s t : SvmState}
    (hNW : dst.toNat + 16 ≤ 2 ^ 64)
    (hRun : writeMeta dst acc w sg0 s = .ok () t) :
    memReadU64 t.mem dst = AccountView.keyPtr acc ∧ t.stackSp = s.stackSp := by
  unfold writeMeta at hRun
  obtain ⟨_, u1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u2, h2, h3⟩ := (bind_ok_iff ..).mp hRun
  have h1Eq : u1.readU64 dst = AccountView.keyPtr acc := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
    simpa only [UInt64.add_zero] using readU64_writeU64_same' s (dst + 0) (AccountView.keyPtr acc)
  have hA8 : (dst + 8).toNat = dst.toNat + 8 := u64_add_toNat_noWrap (by
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
  have hA9 : (dst + 9).toNat = dst.toNat + 9 := u64_add_toNat_noWrap (by
    have : (9 : UInt64).toNat = 9 := rfl
    omega)
  have hM23 : MemOnlyIn (fun x => dst.toNat + 8 ≤ x.toNat) u1 t :=
    moi_trans (moi_storeU8 h2 (by omega)) (moi_storeU8 h3 (by omega))
  have hRd : memReadU64 t.mem dst = AccountView.keyPtr acc := by
    rw [memReadU64_eq_readU64 (s := t), ← h1Eq]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := dst) (b := UInt64.ofNat k) (by omega)
    exact hM23.memOut _ (by omega)
  have hSp : t.stackSp = s.stackSp := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
    rfl
  exact ⟨hRd, hSp⟩

private theorem writeInstruction_fields {dst pk mp ml dp dl : UInt64} {s t : SvmState}
    (hNW : dst.toNat + 40 ≤ 2 ^ 64)
    (hRun : writeInstruction dst pk mp ml dp dl s = .ok () t) :
    memReadU64 t.mem (dst + 8) = mp ∧ memReadU64 t.mem (dst + 16) = ml ∧ t.stackSp = s.stackSp := by
  unfold writeInstruction at hRun
  obtain ⟨_, u1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, u4, h4, h5⟩ := (bind_ok_iff ..).mp hRun
  have hGe (o1 o2 : UInt64) (h12 : o1.toNat ≤ o2.toNat) (ho2 : o2.toNat + 8 ≤ 40)
      {u v : SvmState} {w : UInt64} (h : storeU64 dst o2 w u = .ok () v) :
      MemOnlyIn (fun x => dst.toNat + o1.toNat ≤ x.toNat) u v := by
    have hA : (dst + o2).toNat = dst.toNat + o2.toNat := u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 _ => by omega
  have hRd (o : UInt64) (ho : o.toNat + 8 ≤ 40) (val : UInt64) {u v : SvmState}
      (hSt : storeU64 dst o val u = .ok () v)
      (hMW : MemOnlyIn (fun x => dst.toNat + o.toNat + 8 ≤ x.toNat) v t) :
      memReadU64 t.mem (dst + o) = val := by
    rw [memReadU64_eq_readU64 (s := t)]
    have hV : v.readU64 (dst + o) = val := by
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt
      exact readU64_writeU64_same' u _ val
    rw [← hV]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAo : (dst + o).toNat = dst.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := dst + o) (b := UInt64.ofNat k) (by omega)
    exact hMW.memOut _ (by omega)
  have hSp : t.stackSp = s.stackSp := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
    rfl
  exact ⟨hRd 8 (by decide) mp h2 (moi_trans (hGe 16 16 (by decide) (by decide) h3)
      (moi_trans (hGe 16 24 (by decide) (by decide) h4) (hGe 16 32 (by decide) (by decide) h5))),
    hRd 16 (by decide) ml h3 (moi_trans (hGe 24 24 (by decide) (by decide) h4)
      (hGe 24 32 (by decide) (by decide) h5)), hSp⟩

theorem allocAssign_suffix_preserves {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    {sInit s4 s5 s6 s7 s8 sInv : SvmState} {buf seedsOff dataLen mkPtr cdPtr delayPtr tag : UInt64}
    {bump : UInt8}
    (hBufHi : buf.toNat + seedsOff.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hSeedsGe : 112 ≤ seedsOff.toNat)
    (hDir : sInit.linkedCalleeProgs = []) (hCpi : sInit.cpiHandler = defaultCpiHandler)
    (hSysInit : memReadPubkey sInit.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero)
    (hM04 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sInit s4)
    (h5 : writeMeta (buf + 40) (S.slots.slotPtr 0) 1 1 s4 = .ok () s5)
    (h6 : writeAccountInfo (buf + 56) (S.slots.slotPtr 0) s5 = .ok () s6)
    (h7s : writeInstruction buf (AccountView.keyPtr (S.slots.slotPtr 6))
      (buf + 40) 1 (buf + 112) dataLen s6 = .ok () s7)
    (h8s : writeInsPoolPdaSeedsD (buf + seedsOff) mkPtr cdPtr delayPtr bump tag s7 = .ok () s8)
    (hInv : sysInvokeSignedC buf (buf + 56) 1 (buf + seedsOff + 80) 1 s8 = .ok 0 sInv) :
    sInv.linkedCalleeProgs = [] ∧ sInv.cpiHandler = defaultCpiHandler ∧
    sInv.stackSp = s4.stackSp ∧
    memReadPubkey sInv.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero ∧
    (∀ x : Ptr, (S.slots.slotPtr 1).toNat ≤ x.toNat →
      x.toNat < (S.slots.slotPtr 1).toNat + 88 + (S.slots.acct ⟨1, by omega⟩).data.size →
      sInv.mem x = sInit.mem x) := by
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
  have hLo6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).1
  have hInf6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).2.1
  dsimp only at hLo1 hLo6 hInf6
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl
  have hA40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hA56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by omega)
  have hASd : (buf + seedsOff).toNat = buf.toNat + seedsOff.toNat := u64_add_toNat_noWrap (by omega)
  have hM5' := moi_writeMeta h5 (by omega)
  have hM6' := moi_writeAccountInfo h6 (by omega)
  obtain ⟨hM7', hBufPk⟩ := moi_writeInstruction h7s (by omega)
  have hM8' := moi_writeInsPoolPdaSeedsD h8s (by omega)
  have hMPre := moi_trans hM04 (moi_trans (moi_stackWrite (by omega) hM5')
    (moi_trans (moi_stackWrite (by omega) hM6')
      (moi_trans (moi_stackWrite (by omega) hM7') (moi_stackWrite (by omega) hM8'))))
  obtain ⟨hMetaK5, hSp5⟩ := writeMeta_key (by omega) h5
  have hInfo6 := writeAccountInfo_fields (by omega) h6
  obtain ⟨hIxMp7, hIxMl7, hSp7⟩ := writeInstruction_fields (by omega) h7s
  have hPres68 (o : UInt64) (ho : o.toNat + 8 ≤ 56) :
      memReadU64 s8.mem (buf + 56 + o) = memReadU64 s6.mem (buf + 56 + o) := by
    rw [memReadU64_eq_readU64 (s := s8), memReadU64_eq_readU64 (s := s6)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAo : (buf + 56 + o).toNat = (buf + 56).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := buf + 56 + o) (b := UInt64.ofNat k) (by omega)
    exact (hM8'.memOut _ (by omega)).trans (hM7'.memOut _ (by omega))
  have hPres78 (o : UInt64) (ho : o.toNat + 8 ≤ 40) :
      memReadU64 s8.mem (buf + o) = memReadU64 s7.mem (buf + o) := by
    rw [memReadU64_eq_readU64 (s := s8), memReadU64_eq_readU64 (s := s7)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hAo : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := buf + o) (b := UInt64.ofNat k) (by omega)
    exact hM8'.memOut _ (by omega)
  have hBufPk8 : memReadU64 s8.mem buf = AccountView.keyPtr (S.slots.slotPtr 6) := by
    have h0 := hPres78 0 (by decide)
    rw [UInt64.add_zero] at h0
    exact h0.trans hBufPk
  have hMeta0K8 : memReadU64 s8.mem (memReadU64 s8.mem (buf + 8)) =
      AccountView.keyPtr (S.slots.slotPtr 0) := by
    rw [(hPres78 8 (by decide)).trans hIxMp7, ← hMetaK5,
      memReadU64_eq_readU64 (s := s8), memReadU64_eq_readU64 (s := s5)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAk := u64_add_toNat_noWrap (a := buf + 40) (b := UInt64.ofNat k) (by omega)
    exact (hM8'.memOut _ (by omega)).trans ((hM7'.memOut _ (by omega)).trans (hM6'.memOut _ (by omega)))
  have hSys8 : memReadPubkey s8.mem (memReadU64 s8.mem buf) = Pubkey.zero := by
    rw [hBufPk8, ← hSysInit]
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW6 : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    exact memReadPubkey_eq_of_mem_bytes (s1 := s8) (s2 := sInit)
      (p := AccountView.keyPtr (S.slots.slotPtr 6)) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 6))
          (b := UInt64.ofNat k) (by omega)
        exact hMPre.memOut _ (by omega)
  have hInfK8 : memReadU64 s8.mem (buf + 56) = AccountView.keyPtr (S.slots.slotPtr 0) := by
    have h0 := hPres68 0 (by decide)
    rw [UInt64.add_zero] at h0
    exact h0.trans hInfo6.1
  have hInv1 := defaultCpi_slot0_only_preserves_slot S h7 ⟨1, by omega⟩
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide))
    (hMPre.direct.trans hDir) (hMPre.cpi.trans hCpi) hSys8
    ((hPres78 16 (by decide)).trans hIxMl7) hMeta0K8 hInfK8
    ((hPres68 8 (by decide)).trans hInfo6.2.1)
    ((hPres68 32 (by decide)).trans hInfo6.2.2.1)
    ((hPres68 24 (by decide)).trans hInfo6.2.2.2) (by omega) hInv
  have hInv6 := defaultCpi_slot0_only_preserves_slot S h7 ⟨6, by omega⟩
    (Fin.ne_of_val_ne (show (6 : Nat) ≠ 0 by decide))
    (hMPre.direct.trans hDir) (hMPre.cpi.trans hCpi) hSys8
    ((hPres78 16 (by decide)).trans hIxMl7) hMeta0K8 hInfK8
    ((hPres68 8 (by decide)).trans hInfo6.2.1)
    ((hPres68 32 (by decide)).trans hInfo6.2.2.1)
    ((hPres68 24 (by decide)).trans hInfo6.2.2.2) (by omega) hInv
  have hSysInv : memReadPubkey sInv.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero := by
    rw [← hSys8, hBufPk8]
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW6 : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hI6 := hInv6.2.2.2.2
    dsimp only at hI6
    exact memReadPubkey_eq_of_mem_bytes (s1 := sInv) (s2 := s8)
      (p := AccountView.keyPtr (S.slots.slotPtr 6)) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 6))
          (b := UInt64.ofNat k) (by omega)
        exact hI6 _ (by omega) (by omega)
  have hSp6 : s6.stackSp = s5.stackSp := by
    have hSt64 : ∀ {p o w : UInt64} {u v : SvmState}, storeU64 p o w u = .ok () v → v.stackSp = u.stackSp := by
      intro _ _ _ _ _ h
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl
    have hSt8 : ∀ {p o : UInt64} {w : UInt8} {u v : SvmState}, storeU8 p o w u = .ok () v → v.stackSp = u.stackSp := by
      intro _ _ _ _ _ h
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl
    unfold writeAccountInfo at h6
    obtain ⟨_, _, h6⟩ := ro_peel (ro_dataLen _) h6
    obtain ⟨_, _, h6⟩ := ro_peel (ro_rawLoadU8 _) h6
    obtain ⟨_, _, h6⟩ := ro_peel (ro_rawLoadU8 _) h6
    obtain ⟨_, _, h6⟩ := ro_peel (ro_rawLoadU8 _) h6
    obtain ⟨_, _, hu1, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu2, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu3, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu4, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu5, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu6, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu7, h6⟩ := (bind_ok_iff ..).mp h6
    obtain ⟨_, _, hu8, hu9⟩ := (bind_ok_iff ..).mp h6
    exact (hSt8 hu9).trans ((hSt8 hu8).trans ((hSt8 hu7).trans ((hSt64 hu6).trans
      ((hSt64 hu5).trans ((hSt64 hu4).trans ((hSt64 hu3).trans ((hSt64 hu2).trans (hSt64 hu1))))))))
  have hSp8 : s8.stackSp = s7.stackSp := by
    have hSt64 : ∀ {p o w : UInt64} {u v : SvmState}, storeU64 p o w u = .ok () v → v.stackSp = u.stackSp := by
      intro _ _ _ _ _ h
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl
    have hSt8 : ∀ {p o : UInt64} {w : UInt8} {u v : SvmState}, storeU8 p o w u = .ok () v → v.stackSp = u.stackSp := by
      intro _ _ _ _ _ h
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
      rfl
    unfold writeInsPoolPdaSeedsD at h8s
    obtain ⟨dlVal, _, h8s⟩ := ro_peel (ro_loadU64 _ _) h8s
    by_cases h0 : (dlVal == 0) = true
    · rw [ite_eq_left h0] at h8s
      obtain ⟨_, _, h8s, hP⟩ := (bind_ok_iff ..).mp h8s
      rw [ro_pure () _ _ _ hP]
      unfold writeInsPoolPdaSeeds at h8s
      obtain ⟨_, _, hu1, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu2, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu3, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu4, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu5, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu6, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu7, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu8, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu9, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu10, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu11, hu12⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu12a, hP2⟩ := (bind_ok_iff ..).mp hu12
      rw [ro_pure _ _ _ _ hP2]
      exact (hSt64 hu12a).trans ((hSt64 hu11).trans ((hSt64 hu10).trans ((hSt64 hu9).trans
        ((hSt64 hu8).trans ((hSt64 hu7).trans ((hSt64 hu6).trans ((hSt64 hu5).trans
          ((hSt64 hu4).trans ((hSt64 hu3).trans ((hSt8 hu2).trans (hSt64 hu1)))))))))))
    · rw [ite_eq_right h0] at h8s
      unfold writeInsPoolPdaSeeds5 at h8s
      obtain ⟨_, _, hu1, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu2, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu3, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu4, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu5, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu6, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu7, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu8, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu9, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu10, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu11, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu12, h8s⟩ := (bind_ok_iff ..).mp h8s
      obtain ⟨_, _, hu13, hu14⟩ := (bind_ok_iff ..).mp h8s
      exact (hSt64 hu14).trans ((hSt64 hu13).trans ((hSt64 hu12).trans ((hSt64 hu11).trans
        ((hSt64 hu10).trans ((hSt64 hu9).trans ((hSt64 hu8).trans ((hSt64 hu7).trans
          ((hSt64 hu6).trans ((hSt64 hu5).trans ((hSt64 hu4).trans ((hSt64 hu3).trans
            ((hSt8 hu2).trans (hSt64 hu1)))))))))))))
  exact ⟨hInv1.1, hInv1.2.1, hInv1.2.2.2.1.trans (hSp8.trans (hSp7.trans (hSp6.trans hSp5))),
    hSysInv, fun x hx1 hx2 => (hInv1.2.2.2.2 x hx1 hx2).trans (hMPre.memOut x (by omega))⟩


end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
