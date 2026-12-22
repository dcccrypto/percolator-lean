import Percolator.Vault.Proofs.VaultExitFwd
import Percolator.Verify.PromiseVaultWithdrawStack

/-!
# Percolator.Vault.Proofs.VaultSettleClock

Pre-apply execution infrastructure for universal permissionless Op 9
(`SettleMaturedWithdrawVault`, `#253`):
- `pendChain` / `pendPrefix`: patches only `PvOff.totalPendingShares` while preserving
  `txAccSpecs` identically so `withdrawClock_idle_tail` / `withdrawClock_open_tail` apply with
  zero re-peeling of `loadFreshPvNav` or Pyth V2 spot alignment.
- `closedRecWords` / `settleVaultWords` / `settlePartialRecWords`: word-level contracts for
  `QueryMultiUpdate.encode_words2`.
- `op9_to_apply`: executes `PercolatorVault.dispatch` opcode 9 up to `pvApplyWithdrawReceipt`.
-/
namespace Percolator.Vault.Proofs.SettleClock

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.CpiCallerTransport LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiSlotEffect
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels.Specs
open Percolator.Vault.Audit Percolator.Vault.CrossAudit Percolator.Vault.Proofs.ExitFwd
open Percolator.Verify Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd Percolator.Verify.PromiseCoreDebitFwd

/-! ### 0. Byte-Level `writeU64` In-Span Helper -/

theorem mem_writeU64_in_span (s : SvmState) (a v x : UInt64)
    (hLim : a.toNat + 8 ≤ 2 ^ 64) (hIn : inSpan a 8 x) :
    (s.writeU64 a v).mem x = u64Byte v (x.toNat - a.toNat) := by
  have hLo : a.toNat ≤ x.toNat := hIn.1
  have hHi : x.toNat < a.toNat + 8 := hIn.2
  have hK : x.toNat - a.toNat < 8 := by omega
  have hX : a + UInt64.ofNat (x.toNat - a.toNat) = x := by
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (k := x.toNat - a.toNat) (by omega)]
    omega
  have hRd : (s.writeU64 a v).readU64 a = v := readU64_writeU64_same' s a v
  have hG := HandlerCpiWriteback.u64ToLeBytes_readU64_get (s.writeU64 a v) a (x.toNat - a.toNat) hK
  rw [hRd, hX] at hG
  have hByte : (u64ToLeBytes v)[x.toNat - a.toNat]? = some (u64Byte v (x.toNat - a.toNat)) := by
    have hCase : x.toNat - a.toNat = 0 ∨ x.toNat - a.toNat = 1 ∨ x.toNat - a.toNat = 2 ∨
        x.toNat - a.toNat = 3 ∨ x.toNat - a.toNat = 4 ∨ x.toNat - a.toNat = 5 ∨
        x.toNat - a.toNat = 6 ∨ x.toNat - a.toNat = 7 := by omega
    rcases hCase with h | h | h | h | h | h | h | h
    all_goals rw [h]
    all_goals rfl
  exact Option.some.inj (hG.symm.trans hByte)

/-! ### 1. Patched-Pending Chain (`pendChain`) -/

def pendChain (c : Chain) (vault : Pubkey) (newPend : UInt64) : Chain where
  accts k :=
    if k = vault then
      some { c.acctOrEmpty vault with
        data := patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat (u64ToLeBytes newPend) }
    else c.accts k
  keysConsistent k a ha := by
    by_cases hk : k = vault
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at ha
      rw [← ha]
      cases hLk : c.accts k with
      | none => simp [Chain.acctOrEmpty, hLk]
      | some a0 =>
        have hK := c.keysConsistent k a0 hLk
        simp [Chain.acctOrEmpty, hLk, hK]
    · simp only [hk, ↓reduceIte] at ha
      exact c.keysConsistent k a ha
  slot := c.slot
  epoch := c.epoch
  unixTimestamp := c.unixTimestamp

theorem pendChain_acctOrEmpty (c : Chain) (vault : Pubkey) (newPend : UInt64) (k : Pubkey) :
    (pendChain c vault newPend).acctOrEmpty k =
      if k = vault then
        { c.acctOrEmpty vault with
          data := patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat (u64ToLeBytes newPend) }
      else c.acctOrEmpty k := by
  by_cases hk : k = vault
  · subst hk
    simp [Chain.acctOrEmpty, pendChain]
  · simp [Chain.acctOrEmpty, pendChain, hk]

theorem pendChain_meta (c : Chain) (vault : Pubkey) (newPend : UInt64) (k : Pubkey) :
    ((pendChain c vault newPend).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
    ((pendChain c vault newPend).acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports ∧
    ((pendChain c vault newPend).acctOrEmpty k).executable = (c.acctOrEmpty k).executable ∧
    ((pendChain c vault newPend).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
  by_cases hk : k = vault
  · subst hk
    simp [pendChain_acctOrEmpty, patch_size]
  · simp [pendChain_acctOrEmpty, hk]

theorem pendChain_txAccSpecs (c : Chain) (vault : Pubkey) (newPend : UInt64)
    (wm : List TxAccMeta) (sg : List Pubkey) :
    txAccSpecs (pendChain c vault newPend) wm sg = txAccSpecs c wm sg := by
  have hAux (seen : List Pubkey) (rest : List TxAccMeta) :
      txAccSpecsAux (pendChain c vault newPend) wm sg seen rest = txAccSpecsAux c wm sg seen rest := by
    induction rest generalizing seen with
    | nil => rfl
    | cons m0 tl ih =>
      simp only [txAccSpecsAux]
      cases findKeyIdx m0.key seen.reverse with
      | some _ => exact congrArg _ (ih (m0.key :: seen))
      | none =>
        obtain ⟨hO, hL, hE, hS⟩ := pendChain_meta c vault newPend m0.key
        rw [hO, hL, hE, hS, ih (m0.key :: seen)]
  exact hAux [] wm

theorem pendPrefix {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length) (newPend : UInt64) :
    Prefix (11 + m) (pendChain c (wm[0]'(by omega)).key newPend) wm sg ix pid :=
  ⟨⟨S.bounds.1, fun m0 hm0 => by
      rw [(pendChain_meta c _ newPend m0.key).2.2.2]
      exact S.bounds.2.1 m0 hm0, by
      rw [pendChain_txAccSpecs]
      exact S.bounds.2.2⟩, S.2⟩

private theorem readAccsMem_pendChain_tail {c : Chain} {vault : Pubkey} {newPend : UInt64}
    {pairs : List (TxAccMeta × SerializedAccSpec)}
    (hNe : ∀ p ∈ pairs, p.1.key ≠ vault) (rel : Nat) :
    readAccsMem (pendChain c vault newPend) rel pairs = readAccsMem c rel pairs := by
  induction pairs generalizing rel with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [readAccsMem]
    by_cases hLt : rel < hd.2.stride.toNat
    · rw [ite_eq_left hLt, ite_eq_left hLt, pendChain_acctOrEmpty, ite_eq_right (hNe hd List.mem_cons_self)]
    · rw [ite_eq_right hLt, ite_eq_right hLt]
      exact ih (fun p hp => hNe p (List.mem_cons_of_mem _ hp)) (rel - hd.2.stride.toNat)

theorem pendChain_sPre_mem {c : Chain} {wm : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {m : Nat} (S : Prefix (11 + m) c wm sg ix pid) (hLenM : 11 + m ≤ wm.length)
    (hNodup : (wm.map TxAccMeta.key).Nodup) (newPend : UInt64)
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (x : Ptr) :
    (pendPrefix S hLenM newPend).slots.sPre.mem x =
      (S.slots.sPre.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) newPend).mem x := by
  let vault := (wm[0]'(by omega)).key
  let cP := pendChain c vault newPend
  let SP := pendPrefix S hLenM newPend
  have hSpecEq : txAccSpecs cP wm sg = txAccSpecs c wm sg := pendChain_txAccSpecs c vault newPend wm sg
  have hLenS : 11 + m ≤ S.slots.specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hLenM
  have hNd0 : (S.slots.specs[0]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨0, by omega⟩
      (S.full ⟨0, by omega⟩ (Nat.lt_of_lt_of_le (by decide : 0 < 11) (Nat.le_add_right 11 m)))
  have hB0 := slot_bounds S.slots.validInput (show 0 < S.slots.specs.length by omega) hNd0
  have hImg0 := AccountImage.of_input (bundleM S hLenM) (st := S.slots.sPre) rfl ⟨0, by omega⟩ rfl
  have hPvPend : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have h0End : (S.slots.slotPtr 0).toNat + 88 + PvOff.size.toNat < 2 ^ 64 := by
    have h0 := hB0.1.2
    have hL : (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat = PvOff.size.toNat :=
      hImg0.2.size.trans hSzV
    change (S.slots.slotPtr 0).toNat +
      (88 + (S.slots.sPre.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hOff : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
      (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
  have hSpanLim : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
  by_cases hIn : inSpan (S.slots.dataPtr 0 + PvOff.totalPendingShares) 8 x
  · have hInNat : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 := hIn
    let k := x.toNat - (S.slots.dataPtr 0).toNat
    have hkLt : k < PvOff.size.toNat := by omega
    have hPtrEq : SP.slots.slotPtr 0 = S.slots.slotPtr 0 := by
      change accPtr ACC_MEM_LO (txAccSpecs cP wm sg) 0 = accPtr ACC_MEM_LO (txAccSpecs c wm sg) 0
      rw [hSpecEq]
    have hDEq : SP.slots.dataPtr 0 = S.slots.dataPtr 0 := congrArg AccountView.dataPtr hPtrEq
    have hXEq : x = SP.slots.dataPtr 0 + UInt64.ofNat k := by
      rw [hDEq]
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (k := k) (by omega)]
      omega
    have hImgP0 := AccountImage.of_input (bundleM SP hLenM) (st := SP.slots.sPre) rfl ⟨0, by omega⟩ rfl
    have hSzVP : (cP.acctOrEmpty vault).data.size = PvOff.size.toNat :=
      (pendChain_meta c vault newPend vault).2.2.2.trans hSzV
    have hPByte : byteArrayRead (cP.acctOrEmpty vault).data k =
        SP.slots.sPre.mem (SP.slots.dataPtr 0 + UInt64.ofNat k) :=
      hImgP0.2.bytes k (hSzVP.symm ▸ hkLt)
    rw [← hXEq] at hPByte
    rw [← hPByte, pendChain_acctOrEmpty, ite_eq_left rfl]
    have hOffIdx : k - PvOff.totalPendingShares.toNat < 8 := by omega
    have hPat : byteArrayRead
        (patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat (u64ToLeBytes newPend)) k =
        u64Byte newPend (k - PvOff.totalPendingShares.toNat) := by
      rw [patch_byte (hSzV.symm ▸ hkLt), ite_eq_left (by omega)]
      have hLen8 : (u64ToLeBytes newPend).length = 8 := rfl
      have hGet := List.getElem?_eq_getElem (l := u64ToLeBytes newPend)
        (i := k - PvOff.totalPendingShares.toNat) (by omega)
      rw [hGet]
      have hCase : k - PvOff.totalPendingShares.toNat = 0 ∨ k - PvOff.totalPendingShares.toNat = 1 ∨
          k - PvOff.totalPendingShares.toNat = 2 ∨ k - PvOff.totalPendingShares.toNat = 3 ∨
          k - PvOff.totalPendingShares.toNat = 4 ∨ k - PvOff.totalPendingShares.toNat = 5 ∨
          k - PvOff.totalPendingShares.toNat = 6 ∨ k - PvOff.totalPendingShares.toNat = 7 := by omega
      rcases hCase with h | h | h | h | h | h | h | h
      all_goals simp [h, u64ToLeBytes, u64Byte]
    rw [hPat, mem_writeU64_in_span S.slots.sPre (S.slots.dataPtr 0 + PvOff.totalPendingShares)
      newPend x hSpanLim hIn]
    have hIdxEq : k - PvOff.totalPendingShares.toNat =
        x.toNat - (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat := by omega
    rw [hIdxEq]
  · rw [mem_writeU64_outside_span _ _ _ _ hSpanLim hIn]
    dsimp only [SP, pendPrefix, TxSlotBundle.sPre, serializeTx, serializeMem]
    rw [hSpecEq]
    by_cases hLo : x.toNat < ACC_MEM_LO.toNat
    · rw [ite_eq_left hLo, ite_eq_left hLo]
    · rw [ite_eq_right hLo, ite_eq_right hLo]
      by_cases h8 : x.toNat - ACC_MEM_LO.toNat < 8
      · rw [ite_eq_left h8, ite_eq_left h8]
      · rw [ite_eq_right h8, ite_eq_right h8]
        by_cases hAccs : x.toNat - ACC_MEM_LO.toNat < 8 + totalAccsBytes (txAccSpecs c wm sg)
        · rw [ite_eq_left hAccs, ite_eq_left hAccs]
          have hWmCons : ∃ m0 tl, wm = m0 :: tl := by
            cases wm with
            | nil => simp at hLenM
            | cons m0 tl => exact ⟨m0, tl, rfl⟩
          obtain ⟨m0, tl, hWmEq⟩ := hWmCons
          have hVault0 : m0.key = vault := by
            have h0 : (wm[0]'(by omega)).key = m0.key := by simp [hWmEq]
            exact h0.symm
          have hNdCons : m0.key ∉ tl.map TxAccMeta.key := by
            rw [hWmEq, List.map_cons, List.nodup_cons] at hNodup
            exact hNodup.1
          have hSpCons : ∃ s0 stTail, txAccSpecs c wm sg = s0 :: stTail := by
            cases hS : txAccSpecs c wm sg with
            | nil =>
              have hL := txAccSpecs_length c wm sg
              rw [hS, hWmEq] at hL
              simp at hL
            | cons s0 stTail => exact ⟨s0, stTail, rfl⟩
          obtain ⟨s0, stTail, hSpEq⟩ := hSpCons
          have hZip : wm.zip (txAccSpecs c wm sg) = (m0, s0) :: tl.zip stTail := by
            rw [hSpEq, hWmEq, List.zip_cons_cons]
          rw [hZip]
          dsimp only [readAccsMem]
          by_cases hRel0 : x.toNat - ACC_MEM_LO.toNat - 8 < s0.stride.toNat
          · rw [ite_eq_left hRel0, ite_eq_left hRel0, pendChain_acctOrEmpty, ite_eq_left hVault0]
            have hSlotByteEq (spec : SerializedAccSpec) (d1 d2 : ByteArray) (off : Nat)
                (hSz : d1.size = d2.size)
                (hAt : 88 ≤ off → off < 88 + d2.size → byteArrayRead d1 (off - 88) = byteArrayRead d2 (off - 88)) :
                slotByte spec d1 off = slotByte spec d2 off := by
              unfold slotByte
              by_cases hDup : spec.isDup = true
              · simp [hDup]
              · simp only [hDup, Bool.false_eq_true, ↓reduceIte, hSz]
                by_cases h0 : (off == 0) = true
                · simp [h0]
                · simp only [h0]
                  by_cases h1 : (off == 1) = true
                  · simp [h1]
                  · simp only [h1]
                    by_cases h2 : (off == 2) = true
                    · simp [h2]
                    · simp only [h2]
                      by_cases h3 : (off == 3) = true
                      · simp [h3]
                      · simp only [h3]
                        by_cases h8 : off < 8
                        · simp [h8]
                        · simp only [h8, ↓reduceIte]
                          by_cases h40 : off < 40
                          · simp [h40]
                          · simp only [h40, ↓reduceIte]
                            by_cases h72 : off < 72
                            · simp [h72]
                            · simp only [h72, ↓reduceIte]
                              by_cases h80 : off < 80
                              · simp [h80]
                              · simp only [h80, ↓reduceIte]
                                by_cases h88 : off < 88
                                · simp [h88]
                                · simp only [h88, ↓reduceIte]
                                  by_cases hD : off < 88 + d2.size
                                  · simp only [hD, ↓reduceIte]
                                    exact hAt (Nat.le_of_not_lt h88) hD
                                  · simp [hD]
            refine hSlotByteEq s0 _ _ _ (by rw [patch_size, hVault0]) (fun hGe88 hLtData => ?_)
            have hP0 : (S.slots.slotPtr 0).toNat = ACC_MEM_LO.toNat + 8 := by
              have h := S.slots.validInput.accPtr_toNat (k := 0) (by omega)
              have hZ : accOffsetNat S.slots.specs 0 = 0 := by
                cases S.slots.specs with
                | nil => rfl
                | cons _ _ => rfl
              rw [hZ, Nat.add_zero] at h
              exact h
            have hLtV : x.toNat - ACC_MEM_LO.toNat - 8 - 88 < (c.acctOrEmpty vault).data.size := by
              rw [← hVault0]
              omega
            rw [hVault0, patch_byte hLtV]
            by_cases hGeP : PvOff.totalPendingShares.toNat ≤ x.toNat - ACC_MEM_LO.toNat - 8 - 88
            · rw [ite_eq_left hGeP]
              have hNone : (u64ToLeBytes newPend)[x.toNat - ACC_MEM_LO.toNat - 8 - 88 -
                  PvOff.totalPendingShares.toNat]? = none := by
                apply List.getElem?_eq_none
                have hL8 : (u64ToLeBytes newPend).length = 8 := rfl
                exact Nat.le_of_not_lt fun hBad => hIn ⟨by
                  change (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat ≤ x.toNat
                  omega, by
                  change x.toNat < (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8
                  omega⟩
              rw [hNone]
              simp [byteArrayRead, hLtV]
            · rw [ite_eq_right hGeP]
              simp [byteArrayRead, hLtV]
          · rw [ite_eq_right hRel0, ite_eq_right hRel0]
            refine readAccsMem_pendChain_tail (fun p hp hEq => ?_) _
            have hMem : p.1 ∈ tl := (List.of_mem_zip hp).1
            exact hNdCons (by
              change m0.key ∈ List.map TxAccMeta.key tl
              rw [hVault0]
              change (wm[0]'(by omega)).key ∈ List.map TxAccMeta.key tl
              rw [← hEq]
              exact List.mem_map_of_mem hMem)
        · rw [ite_eq_right hAccs, ite_eq_right hAccs]

/-! ### 2. `loadFreshPvNav` First Component & `VaultClockReady` Preservation -/

theorem loadFreshPvNav_fst_eq {d mCtx : Ptr} {pfl perc : AccountView} {slot cap nav : UInt64}
    {mode : UInt8} {s t : SvmState} (h : loadFreshPvNav d pfl perc mCtx slot mode s = .ok (cap, nav) t) :
    cap = t.readU64 (AccountView.dataPtr pfl + PflOff.capital) +
      t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) := by
  unfold loadFreshPvNav at h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s1, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨freeCap, s2, hFree, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨lockedMm, s3, hLock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨totCap, s4, hAdd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s5, hNavAdd, hPure⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hPair, rfl⟩ := (pure_ok_iff ..).mp hPure
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hS5 : t = s4 := (checkedAdd64_ok_iff ..).mp hNavAdd |>.2.2.2
  have hS4 : s4 = s3 := (checkedAdd64_ok_iff ..).mp hAdd |>.2.2.2
  have hTotEq : cap = freeCap + lockedMm := (checkedAdd64_ok_iff ..).mp hAdd |>.2.1
  have hF : s1.readU64 (AccountView.dataPtr pfl + PflOff.capital) = freeCap ∧ s1 = s2 := SvmStep.ok.inj hFree
  have hL : s2.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) = lockedMm ∧ s2 = s3 := SvmStep.ok.inj hLock
  rw [hS5, hS4, ← hL.2, ← hF.2, hTotEq, ← hF.1, ← hL.1, ← hF.2]

theorem pendChain_clockReady {c : Chain} {wm : List TxAccMeta} {m : Nat} {hLenM : 11 + m ≤ wm.length}
    (hNodup : (wm.map TxAccMeta.key).Nodup)
    (hSzV : (c.acctOrEmpty (wm[0]'(by omega)).key).data.size = PvOff.size.toNat)
    (newPend : UInt64) (clkReady : VaultClockReady c wm m hLenM) :
    VaultClockReady (pendChain c (wm[0]'(by omega)).key newPend) wm m hLenM := by
  let vault := (wm[0]'(by omega)).key
  let cP := pendChain c vault newPend
  have hNe0 (j : Nat) (hj : j < wm.length) (hPos : 0 < j) : (wm[j]'hj).key ≠ vault :=
    (nodup_key_ne hNodup (by omega) hj hPos).symm
  have hPflEq : cP.acctOrEmpty (wm[5]'(by omega)).key = c.acctOrEmpty (wm[5]'(by omega)).key := by
    rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 5 (by omega) (by decide))]
  have hVData (off : Nat) (ho : off + 32 ≤ PvOff.size.toNat)
      (hDisj : off + 32 ≤ PvOff.totalPendingShares.toNat ∨ PvOff.totalPendingShares.toNat + 8 ≤ off) :
      byteArrayReadPubkey (cP.acctOrEmpty vault).data off = byteArrayReadPubkey (c.acctOrEmpty vault).data off := by
    rw [pendChain_acctOrEmpty, ite_eq_left rfl]
    refine byteArrayReadPubkey_eq_of_bytes fun j hj => ?_
    have hLtV : off + j < (c.acctOrEmpty vault).data.size := by
      rw [hSzV]
      omega
    rw [patch_byte hLtV]
    by_cases hGeP : PvOff.totalPendingShares.toNat ≤ off + j
    · rw [ite_eq_left hGeP]
      have hNone : (u64ToLeBytes newPend)[off + j - PvOff.totalPendingShares.toNat]? = none := by
        apply List.getElem?_eq_none
        have hL8 : (u64ToLeBytes newPend).length = 8 := rfl
        rcases hDisj with h1 | h2
        · omega
        · omega
      rw [hNone]
      simp [byteArrayRead, hLtV]
    · rw [ite_eq_right hGeP]
      simp [byteArrayRead, hLtV]
  cases clkReady with
  | idle hIm0 hFlat hPnl hCap hNav =>
    exact VaultClockReady.of_idle_flat hLenM (hPflEq ▸ hIm0) (fun i hi => by
      dsimp only
      rw [hPflEq]
      exact hFlat i hi) (hPflEq ▸ hPnl) (hPflEq ▸ hCap) (hPflEq ▸ hNav)
  | openPfl hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmNd hAmmK hAmmO hAmmSz hAmmMag hSpot =>
    refine VaultClockReady.of_open hLenM (hPflEq ▸ hImNz) hMPos hMLe hLenEq ?_ (hPflEq ▸ hPnl)
      (hPflEq ▸ hCap) (hPflEq ▸ hNav) hAmmNd (hPflEq ▸ hAmmK) ?_ ?_ ?_ ?_
    · intro i hi
      dsimp only
      rw [hPflEq]
      intro hAct hSide
      obtain ⟨hRef, hBk, hMm, ⟨k, hk⟩, hOwn, hSz, hMag, hEk, hPost, hMR, hI1, hI2, hI3⟩ := hOpen i hi hAct hSide
      have hMktEq : cP.acctOrEmpty (TypedChainComposition.legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i).market =
          c.acctOrEmpty (TypedChainComposition.legOf (c.acctOrEmpty (wm[5]'(by omega)).key) i).market := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hk ▸ hNe0 (11 + k.val) (by omega) (by omega))]
      refine ⟨hRef, hBk, hMm, ⟨k, hk⟩, hMktEq ▸ hOwn, hMktEq ▸ hSz, hMktEq ▸ hMag,
        hMktEq ▸ hEk, hMktEq ▸ hPost, hMktEq ▸ hMR, hMktEq ▸ hI1, hMktEq ▸ hI2, hMktEq ▸ hI3⟩
    · have hAmmEq : cP.acctOrEmpty (wm[11 + m]'(by omega)).key = c.acctOrEmpty (wm[11 + m]'(by omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (11 + m) (by omega) (by omega))]
      rw [hAmmEq, hVData PvOff.allowedMatcherProg.toNat (by decide) (by decide)]
      exact hAmmO
    · have hAmmEq : cP.acctOrEmpty (wm[11 + m]'(by omega)).key = c.acctOrEmpty (wm[11 + m]'(by omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (11 + m) (by omega) (by omega))]
      exact hAmmEq ▸ hAmmSz
    · have hAmmEq : cP.acctOrEmpty (wm[11 + m]'(by omega)).key = c.acctOrEmpty (wm[11 + m]'(by omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (11 + m) (by omega) (by omega))]
      exact hAmmEq ▸ hAmmMag
    · intro k
      have hMktEq : cP.acctOrEmpty (wm[11 + k.val]'(by omega)).key = c.acctOrEmpty (wm[11 + k.val]'(by omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (11 + k.val) (by omega) (by omega))]
      have hAmmEq : cP.acctOrEmpty (wm[11 + m]'(by omega)).key = c.acctOrEmpty (wm[11 + m]'(by omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (11 + m) (by omega) (by omega))]
      have hFeedEq : cP.acctOrEmpty (wm[12 + m + k.val]'(by
          have := k.isLt
          omega)).key = c.acctOrEmpty (wm[12 + m + k.val]'(by
          have := k.isLt
          omega)).key := by
        rw [pendChain_acctOrEmpty, ite_eq_right (hNe0 (12 + m + k.val) (by
          have := k.isLt
          omega) (by omega))]
      have hDexEq : byteArrayReadPubkey (cP.acctOrEmpty vault).data PvOff.dex.toNat =
          byteArrayReadPubkey (c.acctOrEmpty vault).data PvOff.dex.toNat :=
        hVData PvOff.dex.toNat (by decide) (by decide)
      obtain ⟨⟨hOwn, hSz, hMag, hDex, hStat⟩, hNdF⟩ := hSpot k
      refine ⟨⟨hMktEq ▸ hOwn, hMktEq ▸ hSz, hMktEq ▸ hMag, ?_, ?_⟩,
        fun hAct => hNdF (hMktEq ▸ hAct)⟩
      · rw [hMktEq]
        change (Market.readBytes (c.acctOrEmpty (wm[11 + k.val]'(by omega)).key).data).dex =
          Percolator.Vault.Audit.readVaultDex (cP.acctOrEmpty vault).data
        rw [show Percolator.Vault.Audit.readVaultDex (cP.acctOrEmpty vault).data =
          byteArrayReadPubkey (cP.acctOrEmpty vault).data PvOff.dex.toNat from rfl, hDexEq]
        exact hDex
      · rcases hStat with hW | hR | ⟨hAct, hRest⟩
        · exact Or.inl (hMktEq ▸ hW)
        · exact Or.inr (Or.inl (hMktEq ▸ hR))
        · refine Or.inr (Or.inr ⟨hMktEq ▸ hAct, ?_⟩)
          have hRest' := hRest
          dsimp only at hRest' ⊢
          rw [hMktEq, hAmmEq, hFeedEq]
          exact hRest'

/-! ### 3. Word-Level Local Contracts & Closed Receipt Words -/

def closedRecWords : Contract.Words :=
  List.ofFn fun k : Fin 19 => (UInt64.ofNat (k.val * 8), if k.val = 0 then MAGIC_CLOSED.toUInt64 else 0)

theorem closedRecWords_fits : Contract.Fits PvRecOff.size.toNat closedRecWords := by
  intro p hp
  simp only [closedRecWords, List.mem_ofFn] at hp
  obtain ⟨k, rfl⟩ := hp
  have hk := k.isLt
  have hMod : (k.val * 8) % 2 ^ 64 = k.val * 8 := Nat.mod_eq_of_lt (by omega)
  change (UInt64.ofNat (k.val * 8)).toNat + 8 ≤ PvRecOff.size.toNat
  rw [UInt64.toNat_ofNat', hMod]
  have hSz : PvRecOff.size.toNat = 152 := rfl
  omega

theorem writeWords_closedRecWords_mem (s : SvmState) (base : Ptr)
    (hBound : base.toNat + PvRecOff.size.toNat ≤ 2 ^ 64) (x : Ptr) :
    (Contract.writeWords base s closedRecWords).mem x =
      if base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + PvRecOff.size.toNat then
        closedReceiptBytes[x.toNat - base.toNat]?.getD 0
      else s.mem x := by
  have hAux (n : Nat) (hn : n ≤ 19) :
      (Contract.writeWords base s (List.ofFn fun k : Fin n =>
        (UInt64.ofNat (k.val * 8), if k.val = 0 then MAGIC_CLOSED.toUInt64 else 0))).mem x =
      if base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + n * 8 then
        closedReceiptBytes[x.toNat - base.toNat]?.getD 0
      else s.mem x := by
    induction n with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      rw [ite_eq_right (by omega)]
      rfl
    | succ n' ih =>
      have hAppend (ws : Contract.Words) (w : UInt64 × UInt64) (st0 : SvmState) :
          Contract.writeWords base st0 (ws ++ [w]) =
            (Contract.writeWords base st0 ws).writeU64 (base + w.1) w.2 := by
        induction ws generalizing st0 with
        | nil => rfl
        | cons hd tl ihW => exact ihW _
      have hSn : List.ofFn (fun k : Fin (n' + 1) =>
          (UInt64.ofNat (k.val * 8), if k.val = 0 then MAGIC_CLOSED.toUInt64 else 0)) =
          List.ofFn (fun k : Fin n' =>
            (UInt64.ofNat (k.val * 8), if k.val = 0 then MAGIC_CLOSED.toUInt64 else 0)) ++
          [(UInt64.ofNat (n' * 8), if n' = 0 then MAGIC_CLOSED.toUInt64 else 0)] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          by_cases hi : i < n'
          · rw [List.getElem_append_left (by simp [hi])]
            simp only [List.getElem_ofFn]
          · have heq : i = n' := by
              simp at h1
              omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      rw [hSn, hAppend]
      have hOff : (base + UInt64.ofNat (n' * 8)).toNat = base.toNat + n' * 8 :=
        u64_add_ofNat_toNat_noWrap (k := n' * 8) (by
          have : PvRecOff.size.toNat = 152 := rfl
          omega)
      have hLim : (base + UInt64.ofNat (n' * 8)).toNat + 8 ≤ 2 ^ 64 := by
        have : PvRecOff.size.toNat = 152 := rfl
        omega
      by_cases hIn : inSpan (base + UInt64.ofNat (n' * 8)) 8 x
      · rw [mem_writeU64_in_span _ _ _ x hLim hIn]
        have hIn' : base.toNat + n' * 8 ≤ x.toNat ∧ x.toNat < base.toNat + (n' + 1) * 8 := by
          change (base + UInt64.ofNat (n' * 8)).toNat ≤ x.toNat ∧
            x.toNat < (base + UInt64.ofNat (n' * 8)).toNat + 8 at hIn
          omega
        have hInOut : base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + (n' + 1) * 8 := ⟨by omega, by omega⟩
        rw [ite_eq_left hInOut]
        have hSub : x.toNat - (base + UInt64.ofNat (n' * 8)).toNat = x.toNat - base.toNat - n' * 8 := by omega
        rw [hSub]
        cases n' with
        | zero =>
          simp only [↓reduceIte, Nat.zero_mul, Nat.sub_zero]
          have hJ : x.toNat - base.toNat < 8 := by omega
          have hCheck : ∀ j : Fin 8,
              u64Byte MAGIC_CLOSED.toUInt64 j.val = closedReceiptBytes[j.val]?.getD 0 := by decide
          exact hCheck ⟨x.toNat - base.toNat, hJ⟩
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [u64Byte_zero]
          have hGe4 : 4 ≤ x.toNat - base.toNat := by omega
          have hLt152 : x.toNat - base.toNat < 152 := by omega
          unfold closedReceiptBytes
          have hLen4 : (PromiseVaultPayFwd.u32ToLeBytes MAGIC_CLOSED).length = 4 := rfl
          rw [List.getElem?_append_right (by omega), hLen4, List.getElem?_replicate]
          rw [ite_eq_left (by
            have : PvRecOff.size.toNat = 152 := rfl
            omega)]
          rfl
      · rw [mem_writeU64_outside_span _ _ _ _ hLim hIn, ih (by omega)]
        by_cases hPrev : base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + n' * 8
        · rw [ite_eq_left hPrev, ite_eq_left ⟨hPrev.1, by omega⟩]
        · rw [ite_eq_right hPrev, ite_eq_right (by
            intro hBig
            apply hIn
            change (base + UInt64.ofNat (n' * 8)).toNat ≤ x.toNat ∧
              x.toNat < (base + UInt64.ofNat (n' * 8)).toNat + 8
            omega)]
  exact hAux 19 (Nat.le_refl _)

def settleVaultWords (v0 : VaultView) (burn : UInt64) : Contract.Words :=
  [(PvOff.totalPendingShares, v0.totalPendingShares - burn),
   (PvOff.totalShares, v0.totalShares - burn)]

def settlePartialRecWords (r0 : ReceiptView) (slot burn : UInt64) : Contract.Words :=
  let active := if r0.shares ≥ r0.pendingWithdrawShares then r0.shares - r0.pendingWithdrawShares else 0
  let dt := if slot > r0.lastAccrualSlot then slot - r0.lastAccrualSlot else 0
  let newCum := PercolatorVault.satAdd64 r0.cumShareSlots (PercolatorVault.satMul64 active dt)
  let remSh := r0.shares - burn
  let newMin := if r0.minShares ≤ remSh then r0.minShares else remSh
  [(PvRecOff.cumShareSlots, newCum),
   (PvRecOff.lastAccrualSlot, slot),
   (PvRecOff.shares, remSh),
   (PvRecOff.minShares, newMin),
   (PvRecOff.pendingWithdrawShares, 0),
   (PvRecOff.withdrawRequestSlot, 0),
   (PvRecOff.withdrawUnlockSlot, 0),
   (PvRecOff.exitCapPayout, 0)]

def settlePartialLocal (vault receipt : Pubkey) (v0 : VaultView) (r0 : ReceiptView)
    (slot burn : UInt64) : Contract :=
  .seq (Contract.words vault (settleVaultWords v0 burn))
    (Contract.words receipt (settlePartialRecWords r0 slot burn))

def settleCloseDataLocal (vault receipt : Pubkey) (v0 : VaultView) (burn : UInt64) : Contract :=
  .seq (Contract.words vault (settleVaultWords v0 burn))
    (Contract.words receipt closedRecWords)

theorem settle_partial_words_fits :
    ∀ (r0 : ReceiptView) (slot burn : UInt64),
      Contract.Fits PvRecOff.size.toNat (settlePartialRecWords r0 slot burn) := by
  intro r0 slot burn p hp
  simp only [settlePartialRecWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide

theorem settle_vault_words_fits :
    ∀ (v0 : VaultView) (burn : UInt64), Contract.Fits PvOff.size.toNat (settleVaultWords v0 burn) := by
  intro v0 burn p hp
  simp only [settleVaultWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  all_goals dsimp only
  all_goals decide

/-- Pull `loadU8 (dataPtr slot0) PvOff.pdaBump` across the 7 stack stores of `accs7` (`56` bytes). -/
theorem loadBump_after_accs7 {s post : SvmState} {s0 s3 s4 s5 s6 s7 s8 s9 s10 mktS nMkts pay : UInt64}
    {bump : UInt8}
    (hRoom : StackRoom s 56)
    (hS0Lo : STACK_MEM_HI.toNat ≤ s0.toNat)
    (hS0End : s0.toNat + 88 + PvOff.size.toNat < 2 ^ 64)
    (hBump : s.readU8 (AccountView.dataPtr s0 + PvOff.pdaBump) = bump)
    (hCpi : (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  s4
        storeU64 accs7 8  s5
        storeU64 accs7 16 s6
        storeU64 accs7 24 s3
        storeU64 accs7 32 s7
        storeU64 accs7 40 s8
        storeU64 accs7 48 s9
        cpiVaultTransfer7 s10 accs7 IxOp.withdrawCollateral pay (AccountView.keyPtr s0) bump 1 mktS nMkts
        pvRequireExitGate (AccountView.dataPtr s5) pay) s = .ok () post) :
    (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0  s4
        storeU64 accs7 8  s5
        storeU64 accs7 16 s6
        storeU64 accs7 24 s3
        storeU64 accs7 32 s7
        storeU64 accs7 40 s8
        storeU64 accs7 48 s9
        let b ← loadU8 (AccountView.dataPtr s0) PvOff.pdaBump
        cpiVaultTransfer7 s10 accs7 IxOp.withdrawCollateral pay (AccountView.keyPtr s0) b 1 mktS nMkts
        pvRequireExitGate (AccountView.dataPtr s5) pay) s = .ok () post := by
  have hD0 : (AccountView.dataPtr s0).toNat = s0.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hOffB : (AccountView.dataPtr s0 + PvOff.pdaBump).toNat = (AccountView.dataPtr s0).toNat + PvOff.pdaBump.toNat :=
    u64_add_toNat_noWrap (by
      have : PvOff.pdaBump.toNat < PvOff.size.toNat := by decide
      omega)
  obtain ⟨accs7, u0, hSt0, _, u1, hSt1, _, u2, hSt2, _, u3, hSt3, _, u4, hSt4, _, u5, hSt5,
    _, u6, hSt6, _, u7, hSt7, hRest⟩ := by
    simp only [bind_ok_iff] at hCpi
    exact hCpi
  have hU7Bump : u7.readU8 (AccountView.dataPtr s0 + PvOff.pdaBump) = bump := by
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hSt0
    obtain ⟨_, h1⟩ := SvmStep.ok.inj hSt1
    obtain ⟨_, h2⟩ := SvmStep.ok.inj hSt2
    obtain ⟨_, h3⟩ := SvmStep.ok.inj hSt3
    obtain ⟨_, h4⟩ := SvmStep.ok.inj hSt4
    obtain ⟨_, h5⟩ := SvmStep.ok.inj hSt5
    obtain ⟨_, h6⟩ := SvmStep.ok.inj hSt6
    obtain ⟨_, h7⟩ := SvmStep.ok.inj hSt7
    have hSub : (s.stackSp - 56).toNat = s.stackSp.toNat - 56 := u64_sub_toNat_noWrap hRoom.1
    have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
    have hStepOut (u : SvmState) (off val : UInt64) (ho : off.toNat ≤ 48) :
        (u.writeU64 (s.stackSp - 56 + off) val).mem (AccountView.dataPtr s0 + PvOff.pdaBump) =
          u.mem (AccountView.dataPtr s0 + PvOff.pdaBump) := by
      have hA : (s.stackSp - 56 + off).toNat = (s.stackSp - 56).toNat + off.toNat :=
        u64_add_toNat_noWrap (by
          have : STACK_MEM_HI.toNat = 0x300000000 := rfl
          omega)
      refine mem_writeU64_outside_span _ _ _ _ (by
        have : STACK_MEM_HI.toNat = 0x300000000 := rfl
        have := hRoom.1
        omega) fun h => ?_
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have := h.2
      have := hD0
      have := hOffB
      have := hS0Lo
      have := hRoom.1
      omega
    have hm7 : u7.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u6.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h7 ▸ hStepOut u6 48 s9 (by decide)
    have hm6 : u6.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u5.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h6 ▸ hStepOut u5 40 s8 (by decide)
    have hm5 : u5.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u4.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h5 ▸ hStepOut u4 32 s7 (by decide)
    have hm4 : u4.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u3.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h4 ▸ hStepOut u3 24 s3 (by decide)
    have hm3 : u3.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u2.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h3 ▸ hStepOut u2 16 s6 (by decide)
    have hm2 : u2.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = u1.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h2 ▸ hStepOut u1 8 s5 (by decide)
    have hm1 : u1.mem (AccountView.dataPtr s0 + PvOff.pdaBump) = s.mem (AccountView.dataPtr s0 + PvOff.pdaBump) :=
      h1 ▸ hStepOut { s with stackSp := s.stackSp - 56 } 0 s4 (by decide)
    exact (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))).trans hBump
  have hLd : loadU8 (AccountView.dataPtr s0) PvOff.pdaBump u7 = .ok bump u7 := by
    change SvmStep.ok (u7.readU8 (AccountView.dataPtr s0 + PvOff.pdaBump)) u7 = _
    rw [hU7Bump]
  simp only [bind_ok_iff]
  exact ⟨accs7, u0, hSt0, (), u1, hSt1, (), u2, hSt2, (), u3, hSt3, (), u4, hSt4, (), u5, hSt5,
    (), u6, hSt6, (), u7, hSt7, bump, u7, hLd, hRest⟩

/-! ### 5. Op 9 Post-Pending NAV + Pyth V2 Spot Alignment Execution -/

theorem op9_nav_spot
    {c : Chain} {pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey}
    {trail : List Pubkey} {m : Nat}
    (hLenM : 11 + m ≤ (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail).length)
    (hSetup : LocalTxSetup c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (hPre : AuditVaultExitPre c pid corePid vault receipt owner dex pfl
      (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares)
    (hFresh : AuditPortfolioFresh c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) vault pfl corePid m hLenM)
    (S : Prefix (11 + m) c (withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail) [] settleMaturedIx pid)
    (s1 : SvmState)
    (hAgree1 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      s1.mem x = (swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre).mem x)
    (hSl1 : s1.slot = c.slot) (hTs1 : s1.unixTimestamp = c.unixTimestamp)
    (hS1Hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hS1Lo : 1337 ≤ s1.stackSp.toNat) (hS1Al : s1.stackSp.toNat % 8 = 0)
    (newPend : UInt64) :
    let wm := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let sPend := s1.writeU64 (S.slots.dataPtr 0 + PvOff.totalPendingShares) newPend
    let capNat := (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital +
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm
    let mktStart : UInt64 := if UInt64.ofNat wm.length > 11 then S.slots.slotPtr 11 else 0
    ∃ wClk,
      (∃ mW spW, wClk = { sPend with mem := mW, stackSp := spW }) ∧
      MemStackOr (pendPrefix S hLenM newPend).slots.sPre wClk (fun _ => False) ∧
      StackRoom wClk 1265 ∧
      (do
        let nMkts ← pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (UInt64.ofNat wm.length - 1)
        let mktS ← if UInt64.ofNat wm.length > 11 then AccountView.nextCursor (S.slots.slotPtr 10) else pure 0
        let mCtx ← stackAlloc 24
        storeU64 mCtx 0 mktS
        storeU64 mCtx 8 (AccountView.keyPtr (S.slots.slotPtr 10))
        storeU64 mCtx 16 nMkts
        let loadedCount ← loadU64 mCtx 16
        SolanaM.require ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0 ||
          loadedCount <= MAX_LEGS) Err.invalidInstructionData
        let nMkts' := if (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0
          then UInt64.ofNat wm.length - 11 else loadedCount
        SolanaM.require (UInt64.ofNat wm.length >= 11 + nMkts') Err.notEnoughAccountKeys
        let (cap, _) ← loadFreshPvNav (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) mCtx c.slot
        pvCheckDepositSpotAligned (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
          (S.slots.slotPtr 10) mCtx true
        pure (cap, mktS, nMkts')) sPend = .ok (capNat, mktStart, UInt64.ofNat m) wClk := by
  intro wm sPend capNat mktStart
  have hLen11 : 11 ≤ wm.length := Nat.le_trans (Nat.le_add_right 11 m) hLenM
  have hK0 : (wm[0]'(by omega)).key = vault := rfl
  have hK5 : (wm[5]'(by omega)).key = pfl := rfl
  have hK10 : (wm[10]'(by omega)).key = corePid := rfl
  let st := swapCpi (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid] S.slots.sPre
  have hValidSt : ValidSerializedInput st ACC_MEM_LO S.slots.specs (UInt64.ofNat settleMaturedIx.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := S.slots.sPre) rfl S.slots.validInput
  have hSpLen : S.slots.specs.length = wm.length := by
    simp only [TxSlotBundle.specs, txAccSpecs_length]
    rfl
  have hS1Hi' : sPend.stackSp.toNat ≤ STACK_MEM_HI.toNat := hS1Hi
  have hS1Lo' : 1337 ≤ sPend.stackSp.toNat := hS1Lo
  have hS1Al' : sPend.stackSp.toNat % 8 = 0 := hS1Al
  have hLenS : 11 + m ≤ S.slots.specs.length := hSpLen.symm ▸ hLenM
  have hNdSpec (j : Nat) (hj : j < 11 + m) : (S.slots.specs[j]'(by omega)).isDup = false :=
    S.slots.hNonDup ⟨j, by omega⟩ (S.full ⟨j, by omega⟩ hj)
  have hWmLt64 : wm.length < 2 ^ 64 := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using S.slots.validInput.lenLt64
  have hImg (j : Nat) (hj : j < 11 + m) := AccountImage.of_input (bundleM S hLenM) (st := st) rfl ⟨j, hj⟩ rfl
  have hBnd (j : Nat) (hj : j < 11 + m) := slot_bounds hValidSt (Nat.lt_of_lt_of_le hj hLenS) (hNdSpec j hj)
  have hEnd (j : Nat) (hj : j < 11 + m) :
      (S.slots.slotPtr j).toNat + 88 + (c.acctOrEmpty (wm[j]'(by omega)).key).data.size < 2 ^ 64 := by
    have h0 := (hBnd j hj).1.2
    have hL : (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat =
        (c.acctOrEmpty (wm[j]'(by omega)).key).data.size := (hImg j hj).2.size
    change (S.slots.slotPtr j).toNat +
      (88 + (st.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat) < 2 ^ 64 at h0
    rw [hL] at h0
    omega
  have hDPtr (j : Nat) (hj : j < 11 + m) : (S.slots.dataPtr j).toNat = (S.slots.slotPtr j).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by
      have := hEnd j hj
      omega)
  let SP := pendPrefix S hLenM newPend
  have hSpecEq : txAccSpecs (pendChain c vault newPend) wm [] = txAccSpecs c wm [] :=
    pendChain_txAccSpecs c vault newPend wm []
  have hPtrEq (j : Nat) : SP.slots.slotPtr j = S.slots.slotPtr j := by
    change accPtr ACC_MEM_LO (txAccSpecs (pendChain c vault newPend) wm []) j =
      accPtr ACC_MEM_LO (txAccSpecs c wm []) j
    rw [hSpecEq]
  have hDPtrEq (j : Nat) : SP.slots.dataPtr j = S.slots.dataPtr j := congrArg AccountView.dataPtr (hPtrEq j)
  have hPvPendFit : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hMemSP : MemStackOr SP.slots.sPre sPend (fun _ => False) := by
    intro x hx
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
    rw [pendChain_sPre_mem S hLenM hSetup.keys newPend hPre.vaultSize x]
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    rw [hK0, hPre.vaultSize] at hE0
    have hOff : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
        (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
    have hLim : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
    by_cases hIn : inSpan (S.slots.dataPtr 0 + PvOff.totalPendingShares) 8 x
    · rw [mem_writeU64_in_span _ _ _ x hLim hIn, mem_writeU64_in_span _ _ _ x hLim hIn]
    · rw [mem_writeU64_outside_span _ _ _ _ hLim hIn, mem_writeU64_outside_span _ _ _ _ hLim hIn]
      exact hAgree1 x hGe
  have hSzVP : ((pendChain c vault newPend).acctOrEmpty vault).data.size = PvOff.size.toNat :=
    (pendChain_meta c vault newPend vault).2.2.2.trans hPre.vaultSize
  have hNe05 : (wm[5]'(by omega)).key ≠ vault :=
    (nodup_key_ne hSetup.keys (i := 0) (j := 5) (by omega) (by omega) (by decide)).symm
  have hPflEq : (pendChain c vault newPend).acctOrEmpty pfl = c.acctOrEmpty pfl := by
    rw [pendChain_acctOrEmpty, ite_eq_right (hK5 ▸ hNe05)]
  have hVPflP : (PvVault.readBytes ((pendChain c vault newPend).acctOrEmpty vault).data).portfolio = pfl := by
    rw [pendChain_acctOrEmpty, ite_eq_left rfl]
    change byteArrayReadPubkey (patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat
      (u64ToLeBytes newPend)) PvOff.vaultPortfolio.toNat = pfl
    have hEq : byteArrayReadPubkey (patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat
        (u64ToLeBytes newPend)) PvOff.vaultPortfolio.toNat =
        byteArrayReadPubkey (c.acctOrEmpty vault).data PvOff.vaultPortfolio.toNat :=
      byteArrayReadPubkey_eq_of_bytes fun j hj => by
        have hLtV : PvOff.vaultPortfolio.toNat + j < (c.acctOrEmpty vault).data.size := by
          rw [hPre.vaultSize]
          have : PvOff.vaultPortfolio.toNat + 32 ≤ PvOff.size.toNat := by decide
          omega
        rw [patch_byte hLtV]
        have hLtP : ¬ (PvOff.totalPendingShares.toNat ≤ PvOff.vaultPortfolio.toNat + j) := by
          have : PvOff.vaultPortfolio.toNat + 32 ≤ PvOff.totalPendingShares.toNat := by decide
          omega
        rw [ite_eq_right hLtP]
        simp [byteArrayRead, hLtV]
    exact hEq.trans hPre.vaultPfl
  have hClkP := pendChain_clockReady hSetup.keys hPre.vaultSize newPend
    (auditPortfolioFresh_to_clockReady hSetup.keys hK0 hK5 hK10 hFresh)
  have hAgreeSP (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPend.mem x = SP.slots.sPre.mem x :=
    hMemSP x fun bad => by
      rcases bad with hLo | hF
      · exact Nat.not_lt_of_ge hx hLo
      · exact hF
  have hKeySP : readPubkey sPend (AccountView.keyPtr (S.slots.slotPtr 5)) =
      readPubkey sPend (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) := by
    have hImgP5 := AccountImage.of_input (bundleM SP hLenM) (st := SP.slots.sPre) rfl ⟨5, by omega⟩ rfl
    have hImgP0 := AccountImage.of_input (bundleM SP hLenM) (st := SP.slots.sPre) rfl ⟨0, by omega⟩ rfl
    have hB5 := hBnd 5 (by omega)
    have hB0 := hBnd 0 (by omega)
    have hE5 := hEnd 5 (by omega)
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    have hK5Eq : readPubkey sPend (AccountView.keyPtr (S.slots.slotPtr 5)) = pfl := by
      have hKP : (AccountView.keyPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hEq : readPubkey sPend (AccountView.keyPtr (S.slots.slotPtr 5)) =
          readPubkey SP.slots.sPre (AccountView.keyPtr (SP.slots.slotPtr 5)) := by
        rw [hPtrEq 5]
        exact readPubkey_eq_of_mem_agree (by omega) fun z hz => hAgreeSP z (by
          have hB51 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat := hB5.1.1
          have := hz.1
          omega)
      exact hEq.trans hImgP5.1
    have hVP : readPubkey sPend (AccountView.dataPtr (S.slots.slotPtr 0) + PvOff.vaultPortfolio) = pfl := by
      rw [hK0, hPre.vaultSize] at hE0
      have hB01 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 0).toNat := hB0.1.1
      have hD0' : (AccountView.dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 := hD0
      have hSpan0V : SpanValid (AccountView.dataPtr (S.slots.slotPtr 0)) PvVault.size :=
        ⟨by omega, by
          have : PvVault.size.toNat = 304 := rfl
          have : PvOff.size.toNat = 304 := rfl
          omega⟩
      have hVRead : PvVault.read sPend (AccountView.dataPtr (S.slots.slotPtr 0)) =
          PvVault.readBytes ((pendChain c vault newPend).acctOrEmpty vault).data := by
        refine (((svm_codec PvVault) : TypedStructCodec PvVault).readBytes_eq hSpan0V fun k hk => ?_).symm
        have hkLe : k < PvOff.size.toNat := Nat.lt_of_lt_of_le hk (by decide)
        have hB : byteArrayRead ((pendChain c vault newPend).acctOrEmpty vault).data k =
            SP.slots.sPre.mem (SP.slots.dataPtr 0 + UInt64.ofNat k) := hImgP0.2.bytes k (hSzVP.symm ▸ hkLe)
        have hAdd : (AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k).toNat =
            (AccountView.dataPtr (S.slots.slotPtr 0)).toNat + k :=
          u64_add_ofNat_toNat_noWrap (k := k) (by omega)
        rw [hDPtrEq 0] at hB
        exact hB.trans (hAgreeSP _ (by
          change STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k).toNat
          rw [hAdd]
          omega)).symm
      change (PvVault.read sPend (AccountView.dataPtr (S.slots.slotPtr 0))).portfolio = _
      rw [hVRead]
      exact hVPflP
    exact hK5Eq.trans hVP.symm
  have hLenSP : sPend.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) = PflOff.size := by
    have hB5 := hBnd 5 (by omega)
    have hE5 := hEnd 5 (by omega)
    have hB51 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat := hB5.1.1
    have hOff : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
    have hImgP5 := AccountImage.of_input (bundleM SP hLenM) (st := SP.slots.sPre) rfl ⟨5, by omega⟩ rfl
    have hEq : sPend.readU64 (S.slots.slotPtr 5 + ABI.accDataLenOffset) =
        SP.slots.sPre.readU64 (SP.slots.slotPtr 5 + ABI.accDataLenOffset) := by
      rw [hPtrEq 5]
      exact readU64_eq_of_mem_agree (by omega) fun z hz => hAgreeSP z (by
        have := hz.1
        omega)
    have hSz5P : ((bundleM SP hLenM).acct ⟨5, by omega⟩).data.size = PflOff.size.toNat := by
      change ((pendChain c vault newPend).acctOrEmpty pfl).data.size = PflOff.size.toNat
      rw [hPflEq]
      exact hPre.pflSize
    exact hEq.trans (hImgP5.2.length hSz5P)
  have hRdPflSP (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) (u : SvmState)
      (hMu : MemStackOr SP.slots.sPre u (fun _ => False)) :
      u.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + off) =
        byteArrayReadU64 (c.acctOrEmpty pfl).data off.toNat := by
    have hB5 := hBnd 5 (by omega)
    have hE5 := hEnd 5 (by omega)
    have hD5' : (AccountView.dataPtr (S.slots.slotPtr 5)).toNat = (S.slots.slotPtr 5).toNat + 88 := hDPtr 5 (by omega)
    rw [hK5, hPre.pflSize] at hE5
    have hB51 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 5).toNat := hB5.1.1
    have hSpan5 : SpanValid (AccountView.dataPtr (S.slots.slotPtr 5)) PflOff.size := ⟨by omega, by omega⟩
    have hImgP5 := AccountImage.of_input (bundleM SP hLenM) (st := SP.slots.sPre) rfl ⟨5, by omega⟩ rfl
    have hBytes : ∀ k, k < PflOff.size.toNat →
        byteArrayRead (c.acctOrEmpty pfl).data k =
          u.mem (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k) := by
      intro k hk
      have hB : byteArrayRead ((pendChain c vault newPend).acctOrEmpty pfl).data k =
          SP.slots.sPre.mem (SP.slots.dataPtr 5 + UInt64.ofNat k) :=
        hImgP5.2.bytes k (by
          change k < ((pendChain c vault newPend).acctOrEmpty pfl).data.size
          rw [hPflEq, hPre.pflSize]
          exact hk)
      rw [hPflEq, hDPtrEq 5] at hB
      have hAdd : (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k).toNat =
          (AccountView.dataPtr (S.slots.slotPtr 5)).toNat + k := u64_add_ofNat_toNat_noWrap (k := k) (by omega)
      exact hB.trans (hMu _ fun bad => by
        rcases bad with hLo | hF
        · have : STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (S.slots.slotPtr 5) + UInt64.ofNat k).toNat := by
            rw [hAdd]
            omega
          exact Nat.not_lt_of_ge this hLo
        · exact hF).symm
    exact (rb_u64_of_mem hBytes hSpan5 ho).symm
  have hPreImSP : sPend.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm :=
    hRdPflSP PflOff.totalIm (by decide) sPend hMemSP
  have hNc10Gt (hGtU : UInt64.ofNat wm.length > 11) :
      AccountView.nextCursor (S.slots.slotPtr 10) sPend = .ok (S.slots.slotPtr 11) sPend := by
    have hGt : 11 < wm.length := by
      have h1 := UInt64.lt_iff_toNat_lt.mp hGtU
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64] at h1
      exact h1
    have hB10 := hBnd 10 (by omega)
    have hE10 := hEnd 10 (by omega)
    have hE0 := hEnd 0 (by omega)
    have hD0 := hDPtr 0 (by omega)
    rw [hK0, hPre.vaultSize] at hE0
    have hOffP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat =
        (S.slots.dataPtr 0).toNat + PvOff.totalPendingShares.toNat := u64_add_toNat_noWrap (by omega)
    have hLimP : (S.slots.dataPtr 0 + PvOff.totalPendingShares).toNat + 8 ≤ 2 ^ 64 := by omega
    have hDisj010 := slot_disj_of_nonDup S (a := 0) (b := 10) (by omega) (by omega) (by decide)
      (hNdSpec 0 (by omega)) (hNdSpec 10 (by omega))
    have hAgree10 (z : Ptr) (hz1 : (S.slots.slotPtr 10).toNat ≤ z.toNat)
        (hz2 : z.toNat < (S.slots.slotPtr 10).toNat + 88) : sPend.mem z = st.mem z := by
      have hOut : ¬ inSpan (S.slots.dataPtr 0 + PvOff.totalPendingShares) 8 z := by
        intro hIn
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rcases hDisj010 with hLt | hGt'
        · change (S.slots.slotPtr 0).toNat + 88 + (c.acctOrEmpty vault).data.size ≤ (S.slots.slotPtr 10).toNat at hLt
          rw [hPre.vaultSize] at hLt
          have := hIn.2
          omega
        · change (S.slots.slotPtr 10).toNat + 88 + (c.acctOrEmpty corePid).data.size ≤ (S.slots.slotPtr 0).toNat at hGt'
          have := hIn.1
          omega
      dsimp only [sPend]
      have hB101 : STACK_MEM_HI.toNat ≤ (S.slots.slotPtr 10).toNat := hB10.1.1
      exact (mem_writeU64_outside_span s1 _ z newPend hLimP hOut).trans (hAgree1 z (by omega))
    have hMark : sPend.readU8 (S.slots.slotPtr 10) = st.readU8 (S.slots.slotPtr 10) :=
      hAgree10 _ (Nat.le_refl _) (by omega)
    have hDL : sPend.readU64 (S.slots.slotPtr 10 + ABI.accDataLenOffset) =
        st.readU64 (S.slots.slotPtr 10 + ABI.accDataLenOffset) := by
      have hOff : (S.slots.slotPtr 10 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 10).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      exact readU64_eq_of_mem_agree (by omega) fun z hz => hAgree10 z (by
        have := hz.1
        omega) (by
        have := hz.2
        omega)
    refine (nextCursor_ok_iff ..).mpr ⟨rfl, ?_⟩
    rw [hMark, hDL]
    exact ((nextCursor_ok_iff ..).mp (hValidSt.nextCursor_at (k := 10) (by omega))).2
  have hMktCntEq := auditPortfolioFresh_mktCount (auditPortfolioFresh_len_le64 hFresh) hK5 hFresh
  cases hClkP with
  | idle hIm0 hFlat hPnl hCap hNav =>
    have hIm0' : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm = 0 := hPflEq ▸ hIm0
    have hPreIm0 : sPend.readU64 (AccountView.dataPtr (S.slots.slotPtr 5) + PflOff.totalIm) = 0 :=
      hPreImSP.trans hIm0'
    let nMktU := UInt64.ofNat wm.length - 1 - 10
    have hMktCnt : pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) sPend = .ok nMktU sPend := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKeySP).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ sPend = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLenSP))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm sPend = _)).trans ?_
      rw [hPreIm0]
      rfl
    obtain ⟨hMem2, hTail⟩ := withdrawClock_idle_tail SP hLenM hMemSP hSzVP (hPflEq ▸ hPre.pflSize)
      (hPflEq ▸ hPre.pflOwner) hVPflP (hPflEq ▸ hPre.pflMagic) hIm0 hFlat hPnl hCap hNav
      (by omega) hS1Hi' mktStart
    rw [hPtrEq 10] at hMem2
    rw [hPtrEq 0, hPtrEq 5, hPtrEq 10] at hTail
    obtain ⟨mCtx, s2a, hA, _, s2b, hB, _, s2c, hC, _, s2, hD, lCnt, s2d, hE, _, s2e, hF,
      _, s2f, hG, ⟨capV, navV⟩, sMid, hNavOk, hSpotRest⟩ := by
      simp only [bind_ok_iff] at hTail
      exact hTail
    obtain ⟨_, s3, hSpotOk, hPureOk⟩ := hSpotRest
    obtain ⟨_, hS3Eq⟩ := (pure_ok_iff ..).mp hPureOk
    have hSub24 : (sPend.stackSp - 24).toNat = sPend.stackSp.toNat - 24 :=
      u64_sub_toNat_noWrap (by
        change 24 ≤ sPend.stackSp.toNat
        omega)
    have hCapEq : capV = capNat := by
      have hFst := loadFreshPvNav_fst_eq hNavOk
      have hS2Eq : s2f = s2 := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hE
        obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hF
        obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hG
        rfl
      have hS2Def : s2 = (({ sPend with stackSp := sPend.stackSp - 24 }.writeU64 (sPend.stackSp - 24 + 0)
          mktStart).writeU64 (sPend.stackSp - 24 + 8) (AccountView.keyPtr (S.slots.slotPtr 10))).writeU64
          (sPend.stackSp - 24 + 16) nMktU := by
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hB
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hC
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD
        rfl
      have hRoomS2 : StackRoom s2f 192 := by
        rw [hS2Eq, hS2Def]
        exact ⟨by
          change 192 ≤ (sPend.stackSp - 24).toNat
          omega, by
          change (sPend.stackSp - 24).toNat ≤ STACK_MEM_HI.toNat
          omega⟩
      have hMemMid : MemStackOr SP.slots.sPre sMid (fun _ => False) := by
        have nP := PromiseVaultWithdrawStack.navUses _ _ _ _ _ _ s2f (capV, navV) sMid hRoomS2.1 hNavOk
        have hNavFrame : MemStackOr s2f sMid (fun _ => False) := fun x hx =>
          nP.mem_out (fun f => f) (by
            have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
            have := hRoomS2.2
            omega)
        have hMemS2 : MemStackOr sPend s2 (fun _ => False) := by
          rw [hS2Def]
          exact hMem2
        rw [hS2Eq] at hNavFrame
        exact (hMemSP.trans_same hMemS2).trans_same hNavFrame
      rw [hFst, hRdPflSP PflOff.capital (by decide) sMid hMemMid,
        hRdPflSP PflOff.totalLockedMm (by decide) sMid hMemMid]
      rfl
    have hNMktEq : UInt64.ofNat wm.length - 11 = UInt64.ofNat m := by
      have h1 := hMktCntEq.1
      rw [hK5, hIm0', beq_self_eq_true, ite_eq_left rfl] at h1
      apply UInt64.toNat_inj.mp
      rw [← h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hMemS3 : MemStackOr SP.slots.sPre s3 (fun _ => False) := by
      rw [← hS3Eq]
      exact hMemSP.trans_same hMem2
    have hPlS3 : ∃ mW spW, s3 = { sPend with mem := mW, stackSp := spW } := by
      have hW3 (u : SvmState) (sp a1 v1 a2 v2 a3 v3 : UInt64) :
          ∃ m, (({ u with stackSp := sp }.writeU64 a1 v1).writeU64 a2 v2).writeU64 a3 v3 =
            { u with mem := m, stackSp := sp } := by
        cases u
        exact ⟨_, rfl⟩
      rw [← hS3Eq]
      obtain ⟨mW, hmW⟩ := hW3 sPend (sPend.stackSp - 24) (sPend.stackSp - 24 + 0) mktStart
        (sPend.stackSp - 24 + 8) (AccountView.keyPtr (S.slots.slotPtr 10)) (sPend.stackSp - 24 + 16) nMktU
      exact ⟨mW, sPend.stackSp - 24, hmW⟩
    have hRoomS3 : StackRoom s3 1265 := by
      rw [← hS3Eq]
      exact ⟨by
        change 1265 ≤ (sPend.stackSp - 24).toNat
        omega, by
        change (sPend.stackSp - 24).toNat ≤ STACK_MEM_HI.toNat
        omega⟩
    refine ⟨s3, hPlS3, hMemS3, hRoomS3, ?_⟩
    refine (bind_ok hMktCnt).trans ?_
    by_cases hGt : UInt64.ofNat wm.length > 11
    · rw [ite_eq_left hGt]
      have hMktS : mktStart = S.slots.slotPtr 11 := ite_eq_left hGt
      refine (bind_ok (hNc10Gt hGt)).trans ?_
      simp only [hIm0', beq_self_eq_true, ↓reduceIte, bind_ok_iff]
      rw [← hMktS, ← hCapEq, ← hNMktEq]
      exact ⟨mCtx, s2a, hA, (), s2b, hB, (), s2c, hC, (), s2, hD, lCnt, s2d, hE, (), s2e, hF,
        (), s2f, hG, (capV, navV), sMid, hNavOk, (), s3, hSpotOk, rfl⟩
    · rw [ite_eq_right hGt]
      have hMktS : mktStart = 0 := ite_eq_right hGt
      refine (bind_ok (rfl : (Pure.pure (0 : UInt64) : SolanaM UInt64) sPend = .ok 0 sPend)).trans ?_
      simp only [hIm0', beq_self_eq_true, ↓reduceIte, bind_ok_iff]
      rw [hMktS] at hB
      rw [hMktS, ← hCapEq, ← hNMktEq]
      exact ⟨mCtx, s2a, hA, (), s2b, hB, (), s2c, hC, (), s2, hD, lCnt, s2d, hE, (), s2e, hF,
        (), s2f, hG, (capV, navV), sMid, hNavOk, (), s3, hSpotOk, rfl⟩
  | openPfl hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmNd hAmmK hAmmO hAmmSz hAmmMag hSpot =>
    have hImNz' : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm ≠ 0 := hPflEq ▸ hImNz
    have hMktCnt : pvDepositMktCount (AccountView.dataPtr (S.slots.slotPtr 0)) (S.slots.slotPtr 5)
        (UInt64.ofNat wm.length - 1) sPend = .ok (UInt64.ofNat m) sPend := by
      unfold pvDepositMktCount
      refine (bind_ok ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true hKeySP).symm, rfl⟩)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ rfl)).trans ?_
      refine (bind_ok (rfl : AccountView.dataLen _ sPend = _)).trans ?_
      refine (bind_ok (require_succeeds _ _ _ (beq_iff_eq.mpr hLenSP))).trans ?_
      refine (bind_ok (rfl : loadU64 _ PflOff.totalIm sPend = _)).trans ?_
      rw [hPreImSP, ite_eq_right (by
        rw [beq_false_of_ne hImNz']
        decide)]
      have hWmSub1 : UInt64.ofNat wm.length - 1 = UInt64.ofNat (11 + 2 * m) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
            change 1 ≤ wm.length
            omega)),
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64, Nat.mod_eq_of_lt (by omega)]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, hLenEq]
        omega
      rw [hWmSub1]
      have hFinCheck : ∀ x : Fin 8,
          (decide (UInt64.ofNat (11 + 2 * (x.val + 1)) ≥ 13) &&
            ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) &&& 1 == 0)) = true ∧
          ((UInt64.ofNat (11 + 2 * (x.val + 1)) - 11) >>> 1) = UInt64.ofNat (x.val + 1) := by decide
      obtain ⟨hCond, hDiv⟩ := hFinCheck ⟨m - 1, by omega⟩
      have hEqM : m - 1 + 1 = m := by omega
      rw [hEqM] at hCond hDiv
      refine (bind_ok (require_succeeds _ _ _ hCond)).trans ?_
      rw [hDiv]
      rfl
    have hGt11 : UInt64.ofNat wm.length > 11 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hWmLt64]
      change 11 < wm.length
      omega)
    obtain ⟨wClk, hPl3, hMem3, hSp3, hTail⟩ := withdrawClock_open_tail SP hLenM hMemSP hSl1 hTs1
      hSzVP (hPflEq ▸ hPre.pflSize) (hPflEq ▸ hPre.pflOwner) hVPflP (hPflEq ▸ hPre.pflMagic)
      hImNz hMPos hMLe hLenEq hOpen hPnl hCap hNav hAmmNd hAmmK hAmmO hAmmSz hAmmMag hSpot
      hS1Lo' hS1Hi' hS1Al'
    rw [hPtrEq 0, hPtrEq 5, hPtrEq 10, hPtrEq 11] at hTail
    have hPfl5 : (pendChain c (wm[0]'(by omega)).key newPend).acctOrEmpty (wm[5]'(by omega)).key =
        c.acctOrEmpty pfl := hPflEq
    rw [hPfl5] at hTail
    obtain ⟨mCtx, s2a, hA, _, s2b, hB, _, s2c, hC, _, s2, hD, lCnt, s2d, hE, _, s2e, hF,
      _, s2f, hG, ⟨capV, navV⟩, sMid, hNavOk, hSpotRest⟩ := by
      simp only [bind_ok_iff] at hTail
      exact hTail
    obtain ⟨_, s3, hSpotOk, hPureOk⟩ := hSpotRest
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPureOk
    have hSub24 : (sPend.stackSp - 24).toNat = sPend.stackSp.toNat - 24 :=
      u64_sub_toNat_noWrap (by
        change 24 ≤ sPend.stackSp.toNat
        omega)
    have hCapEq : capV = capNat := by
      have hFst := loadFreshPvNav_fst_eq hNavOk
      have hS2Eq : s2f = s2 := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hE
        obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hF
        obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hG
        rfl
      have hAl24 : (24 + 7 &&& (18446744073709551608 : UInt64)) = 24 := rfl
      have hMem2 : MemStackOr sPend s2 (fun _ => False) := by
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hB
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hC
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD
        intro x hx
        have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
        have hStepOut (u : SvmState) (off val : UInt64) (ho : off.toNat ≤ 16) :
            (u.writeU64 (sPend.stackSp - 24 + off) val).mem x = u.mem x := by
          have hA' : (sPend.stackSp - 24 + off).toNat = (sPend.stackSp - 24).toNat + off.toNat :=
            u64_add_toNat_noWrap (by
              have : STACK_MEM_HI.toNat = 0x300000000 := rfl
              omega)
          refine mem_writeU64_outside_span _ _ _ _ (by
            have : STACK_MEM_HI.toNat = 0x300000000 := rfl
            omega) fun h => ?_
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have := h.2
          omega
        rw [hAl24]
        rw [hStepOut _ 16 _ (by decide), hStepOut _ 8 _ (by decide), hStepOut _ 0 _ (by decide)]
      have hRoomS2 : StackRoom s2f 192 := by
        rw [hS2Eq]
        obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hB
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hC
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD
        rw [hAl24]
        exact ⟨by
          change 192 ≤ (sPend.stackSp - 24).toNat
          omega, by
          change (sPend.stackSp - 24).toNat ≤ STACK_MEM_HI.toNat
          omega⟩
      have hMemMid : MemStackOr SP.slots.sPre sMid (fun _ => False) := by
        have nP := PromiseVaultWithdrawStack.navUses _ _ _ _ _ _ s2f (capV, navV) sMid hRoomS2.1 hNavOk
        have hNavFrame : MemStackOr s2f sMid (fun _ => False) := fun x hx =>
          nP.mem_out (fun f => f) (by
            have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hx (Or.inl hLt)
            have := hRoomS2.2
            omega)
        rw [hS2Eq] at hNavFrame
        exact (hMemSP.trans_same hMem2).trans_same hNavFrame
      rw [hFst, hRdPflSP PflOff.capital (by decide) sMid hMemMid,
        hRdPflSP PflOff.totalLockedMm (by decide) sMid hMemMid]
      rfl
    have hLCntEq : lCnt = UInt64.ofNat m := by
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hB
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hC
      obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD
      obtain ⟨hR, _⟩ := SvmStep.ok.inj hE
      rw [← hR]
      exact readU64_writeU64_same' _ _ _
    have hMktS : mktStart = S.slots.slotPtr 11 := ite_eq_left hGt11
    have hImF : ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm == 0) = false :=
      beq_false_of_ne hImNz'
    refine ⟨_, hPl3, hMemSP.trans_same hMem3, ⟨by omega, by omega⟩, ?_⟩
    refine (bind_ok hMktCnt).trans ?_
    rw [ite_eq_left hGt11]
    refine (bind_ok (hNc10Gt hGt11)).trans ?_
    rw [hMktS, ← hCapEq]
    simp only [bind_ok_iff]
    exact ⟨mCtx, s2a, hA, (), s2b, hB, (), s2c, hC, (), s2, hD, lCnt, s2d, hE, (), s2e, hF,
      (), s2f, hG, (capV, navV), sMid, hNavOk, (), _, hSpotOk, by
        simp only [hImF, Bool.false_eq_true, ↓reduceIte, hLCntEq]
        rfl⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Vault.Proofs.SettleClock."

end Percolator.Vault.Proofs.SettleClock
