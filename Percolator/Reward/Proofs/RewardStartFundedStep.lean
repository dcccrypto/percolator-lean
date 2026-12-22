import Percolator.Reward.Proofs.RewardStartCpiFrame
import Percolator.Reward.Proofs.RewardFwdUtil

/-!
# Percolator.Reward.Proofs.RewardStartFundedStep

Post-commit readback & 6-account frame for fee-funded Op 1 (`StartEpoch`) under ANY
`VerifyCpiHandler`, built on `RewardStartCpiFrame.startEpoch_funded_pull_tail`.

ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

private theorem startEpoch_peel_prefix {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} {cfg0 : ChainAcct} (S : LocalTxSetup c ms [] ix pid) (hLen : 10 ≤ ms.length)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hCfg0 : c.accts cfgKey = some cfg0) (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    {s0 sPost : SvmState} (hS0Mem : s0.mem = S.slots.sPre.mem)
    (hRun : handleStartEpoch ACC_MEM_LO s0 = .ok () sPost) :
    startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 = .ok () sPost ∧
    metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true ∧
    metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true ∧
    (c.acctOrEmpty (ms[1]'(by omega)).key).owner = pid ∧
    (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 112 ∧
    epMagic (c.acctOrEmpty (ms[1]'(by omega)).key).data = 0 ∧
    rewActiveQuote cfg0.data = 0 ∧
    (ms[7]'(by omega)).key = rewQuoteVault cfg0.data ∧
    165 ≤ (c.acctOrEmpty (ms[7]'(by omega)).key).data.size := by
  have hParse0 : Input.parseIxOnly ACC_MEM_LO s0 =
      .ok (UInt64.ofNat ms.length, S.slots.slotPtr 0,
        ⟨afterAccsPtr ACC_MEM_LO S.slots.specs + 8, UInt64.ofNat ix.size⟩,
        afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + UInt64.ofNat ix.size) s0 :=
    funded_parseIxOnly_mem_eq hS0Mem.symm (TxForward.fwd_parseIxOnly S.slots).run
  have hNext (k : Nat) (hk : k < ms.length) {q : Ptr}
      (hN : AccountView.nextCursor (S.slots.slotPtr k) s0 = .ok q s0) :
      q = S.slots.slotPtr (k + 1) :=
    slotPtr_of_nextCursor S hk (funded_nextCursor_mem_eq hS0Mem hN)
  have hRd64S0 (p : Ptr) : s0.readU64 p = S.slots.sPre.readU64 p := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hS0Mem]
  have hRd32S0 (p : Ptr) : s0.readU32 p = S.slots.sPre.readU32 p := by
    unfold SvmState.readU32
    rw [hS0Mem]
  have hRdPkS0 (p : Ptr) : readPubkey s0 p = readPubkey S.slots.sPre p := by
    unfold readPubkey
    rw [hRd64S0, hRd64S0, hRd64S0, hRd64S0]
  have hK0Eq : S.slots.key ⟨0, by omega⟩ = cfgKey := by
    obtain ⟨m0, rest, hMs⟩ : ∃ m0 rest, ms = m0 :: rest := by
      cases ms with
      | nil => exact absurd hLen (by decide)
      | cons m0 rest => exact ⟨m0, rest, rfl⟩
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs, hHead]
  have hK1Eq : S.slots.key ⟨1, by omega⟩ = (ms[1]'(by omega)).key := rfl
  have hK7Eq : S.slots.key ⟨7, by omega⟩ = (ms[7]'(by omega)).key := rfl
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp [TxSlotBundle.acct, hK0Eq, Chain.acctOrEmpty, hCfg0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty (ms[1]'(by omega)).key := rfl
  have hAc7 : S.slots.acct ⟨7, by omega⟩ = c.acctOrEmpty (ms[7]'(by omega)).key := rfl
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f7 := S.facts 7 (by omega)
  unfold handleStartEpoch checkRewardCfg at hRun
  simp only [bind_assoc] at hRun
  svm_symexec hRun
  obtain ⟨n', cfg', ix', prog'⟩ := v
  cases hparse.symm.trans hParse0
  cases hNext 0 (by omega) hcursor
  cases hNext 1 (by omega) hcursor_1
  cases hNext 2 (by omega) hcursor_2
  cases hNext 3 (by omega) hcursor_3
  cases hNext 4 (by omega) hcursor_4
  cases hNext 5 (by omega) hcursor_5
  cases hNext 6 (by omega) hcursor_6
  cases hNext 7 (by omega) hcursor_7
  cases hNext 8 (by omega) hcursor_8
  have hWr0M : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true :=
    f0.writable.mp (by
      change S.slots.sPre.mem (S.slots.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0
      rw [← hS0Mem]
      exact hreq_1)
  have hWr1M : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true :=
    f1.writable.mp (by
      change S.slots.sPre.mem (S.slots.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0
      rw [← hS0Mem]
      exact hreq_2)
  have hEpOwn : (c.acctOrEmpty (ms[1]'(by omega)).key).owner = pid := by
    have hP : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 1)) =
        readPubkey S.slots.sPre (afterAccsPtr ACC_MEM_LO S.slots.specs + 8 + UInt64.ofNat ix.size) := by
      rw [← hRdPkS0, ← hRdPkS0]
      exact hreq_6
    have hO1 : readPubkey S.slots.sPre (ownerPtr (S.slots.slotPtr 1)) =
        (c.acctOrEmpty (ms[1]'(by omega)).key).owner := by
      have h := f1.owner
      rw [hAc1] at h
      exact h
    exact hO1.symm.trans (hP.trans (serializeTx_progId_eq c ms [] ix pid S.bounds))
  have hLt64 : ∀ j : Fin ms.length, (S.slots.acct j).data.size < 2 ^ 64 := fun j =>
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem j.isLt))
  have hSz1 : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 112 := by
    have hL : S.slots.sPre.readU64 (S.slots.slotPtr 1 + 80) = EpochOff.size := by
      rw [← hRd64S0]
      exact hreq_7
    have hN := congrArg UInt64.toNat (f1.dataLen.symm.trans hL)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨1, by omega⟩), hAc1] at hN
    exact hN
  have hMag1 : epMagic (c.acctOrEmpty (ms[1]'(by omega)).key).data = 0 := by
    have hM0 : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 1) + 0) = 0 := by
      rw [← hRd32S0]
      simpa [UInt64.add_zero] using hreq_8
    have hRd := f1.readU32 0 (by
      rw [hAc1, hSz1]
      decide)
    rw [hAc1] at hRd
    exact hRd.symm.trans hM0
  have hAct0 : rewActiveQuote cfg0.data = 0 := by
    have hA0 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) = 0 := by
      rw [← hRd64S0]
      exact hreq_9
    have hRd := f0.readU64 RewOff.activeQuote (by
      rw [hAc0, hCfgSz]
      decide)
    rw [hAc0] at hRd
    exact hRd.symm.trans hA0
  have hQVKey : (ms[7]'(by omega)).key = rewQuoteVault cfg0.data := by
    have hP : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 7)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault) := by
      rw [← hRdPkS0, ← hRdPkS0]
      exact hreq_14
    have hPk7 : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 7)) = (ms[7]'(by omega)).key :=
      f7.key.trans hK7Eq
    have hPk0 : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.quoteVault) =
        rewQuoteVault cfg0.data := by
      have h := f0.readPubkey RewOff.quoteVault (by
        rw [hAc0, hCfgSz]
        decide)
      rw [hAc0] at h
      exact h
    exact hPk7.symm.trans (hP.trans hPk0)
  have hSz7Ge : 165 ≤ (c.acctOrEmpty (ms[7]'(by omega)).key).data.size := by
    have hL : (165 : UInt64) ≤ S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) := by
      rw [← hRd64S0]
      exact hreq_15
    rw [f7.dataLen] at hL
    have hLe := UInt64.le_iff_toNat_le.mp hL
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hLt64 ⟨7, by omega⟩), hAc7] at hLe
    exact hLe
  exact ⟨hRun, hWr0M, hWr1M, hEpOwn, hSz1, hMag1, hAct0, hQVKey, hSz7Ge⟩

private theorem startEpoch_funded_tail_readback {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} {cfg0 qv' : ChainAcct} {sAfter sPost : SvmState} {pulled : UInt64} {mktTerminal : Bool}
    (S : LocalTxSetup c ms [] ix pid) (hLive : RewardLive c ms) (hLen : 10 ≤ ms.length)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hWr0M : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true)
    (hWr1M : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true)
    (hWr7 : (ms[7]'(by omega)).isWritable = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data) (hRMax : rewReserveRate cfg0.data ≤ MAX_RATE_E6)
    (hEpOwnPre : (c.acctOrEmpty (ms[1]'(by omega)).key).owner = pid)
    (hSz1 : (c.acctOrEmpty (ms[1]'(by omega)).key).data.size = 112)
    (hSz7Ge : 165 ≤ (c.acctOrEmpty (ms[7]'(by omega)).key).data.size)
    (hQVKey : (ms[7]'(by omega)).key = rewQuoteVault cfg0.data)
    (hQvLk' : (commitTx c ms [] sPost).accts (rewQuoteVault cfg0.data) = some qv')
    (hQvSz' : qv'.data.size = 165)
    (hTailRun : startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled sAfter = .ok () sPost)
    (hCpiFr : MemStackOr S.slots.sPre sAfter (S.slots.inDirtySlots [2, 3, 6, 7]))
    (hAfterSp : StackRoom sAfter 64)
    (hQvAdd : (S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat + pulled.toNat =
      (sAfter.readU64 (dataPtr (S.slots.slotPtr 7) + 64)).toNat) :
    let c' := commitTx c ms [] sPost
    let epKey := (ms[1]'(by omega)).key
    ∃ cfg' ep',
      c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewPendingClaims cfg'.data = rewPendingClaims cfg0.data ∧
      rewActiveEpochAcc cfg'.data = epKey ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + pulled.toNat ∧
      qv'.splAmount.toNat = (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + pulled.toNat ∧
      ep'.owner = pid ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epCfg ep'.data = cfgKey ∧
      epSettled ep'.data = 0 ∧ epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
      (∀ k, k ≠ cfgKey → k ≠ epKey →
        k ≠ (ms[2]'(by omega)).key → k ≠ (ms[3]'(by omega)).key →
        k ≠ (ms[6]'(by omega)).key → k ≠ rewQuoteVault cfg0.data →
        c'.accts k = c.accts k) := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, rest, hMs⟩ := list_ge10_funded hLen
  have hCfgKeyEq : m0.key = cfgKey := by
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    exact hHead
  subst hCfgKeyEq
  simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero] at hEpOwnPre hSz1 hSz7Ge hQVKey ⊢
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f7 := S.facts 7 (by omega)
  have hK0 : S.slots.key ⟨0, by omega⟩ = m0.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK1 : S.slots.key ⟨1, by omega⟩ = m1.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK2 : S.slots.key ⟨2, by omega⟩ = m2.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK3 : S.slots.key ⟨3, by omega⟩ = m3.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK6 : S.slots.key ⟨6, by omega⟩ = m6.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hK7 : S.slots.key ⟨7, by omega⟩ = m7.key := by simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs]
  have hAc0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by simp [TxSlotBundle.acct, hK0, Chain.acctOrEmpty, hCfg0]
  have hAc1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty m1.key := by simp [TxSlotBundle.acct, hK1]
  have hAc7 : S.slots.acct ⟨7, by omega⟩ = c.acctOrEmpty m7.key := by simp [TxSlotBundle.acct, hK7]
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  dsimp only at hI0 hI1
  have hRew408 : RewOff.size.toNat = 408 := rfl
  rw [hRew408] at hCfgSz
  rw [hAc0, hCfgSz] at hI0
  rw [hAc1, hSz1] at hI1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hKey0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hKey1N : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hSpC := f0.spanValid (w := 408) (by
      rw [hAc0, hCfgSz]
      decide)
  have hSpE := f1.spanValid (w := 112) (by
      rw [hAc1, hSz1]
      decide)
  have hDisj01 : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have hd := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
      (oi := 0) (wi := 408) (oj := 0) (wj := 112)
      (by
        rw [hAc0, hCfgSz]
        decide) (by
        rw [hAc1, hSz1]
        decide)
    simpa only [UInt64.add_zero] using hd
  have hFullDisj {i j : Fin ms.length} (hij : i ≠ j) {x : UInt64}
      (hx : inSlotFull (S.slots.slotPtr i.val) (S.slots.acct i).data.size x) :
      ¬ inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x :=
    fun hj => slot_inSlotFull_disjoint S i.isLt j.isLt (Fin.val_ne_of_ne hij) hx hj
  have hInFull01 (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1) (p : Ptr) (w : Nat)
      (hLo : (S.slots.slotPtr j.val).toNat ≤ p.toNat)
      (hHi : p.toNat + w ≤ (S.slots.slotPtr j.val).toNat + 88 + (S.slots.acct j).data.size) :
      ∀ x, inSpan p (UInt64.ofNat w) x → inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
    intro x hx
    unfold inSpan at hx
    unfold inSlotFull inSpanNat
    have hLt : w < 2 ^ 64 := by
      rcases hj with h | h
      · have hE : j = ⟨0, by omega⟩ := Fin.ext h
        rw [hE] at hLo hHi
        dsimp only at hLo hHi
        rw [hAc0, hCfgSz] at hHi
        omega
      · have hE : j = ⟨1, by omega⟩ := Fin.ext h
        rw [hE] at hLo hHi
        dsimp only at hLo hHi
        rw [hAc1, hSz1] at hHi
        omega
    have hw : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    rw [hw] at hx
    omega
  have hInFull0 (p : Ptr) (w : Nat) (hLo : (S.slots.slotPtr 0).toNat ≤ p.toNat)
      (hHi : p.toNat + w ≤ (S.slots.slotPtr 0).toNat + 88 + 408) :=
    hInFull01 ⟨0, by omega⟩ (Or.inl rfl) p w hLo (by
      rw [hAc0, hCfgSz]
      exact hHi)
  have hInFull1 (p : Ptr) (w : Nat) (hLo : (S.slots.slotPtr 1).toNat ≤ p.toNat)
      (hHi : p.toNat + w ≤ (S.slots.slotPtr 1).toNat + 88 + 112) :=
    hInFull01 ⟨1, by omega⟩ (Or.inr rfl) p w hLo (by
      rw [hAc1, hSz1]
      exact hHi)
  have hSlotD := slotDisjoint (b := S.slots) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 1))
    (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
  unfold SlotDisjoint at hSlotD
  dsimp only at hSlotD
  rw [hAc0, hCfgSz, hAc1, hSz1] at hSlotD
  have hDisj01Full : (S.slots.slotPtr 0).toNat + 88 + 408 ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + 88 + 112 ≤ (S.slots.slotPtr 0).toNat := by omega
  have hDisjKC : spansDisjoint (keyPtr (S.slots.slotPtr 0)) 32 (dataPtr (S.slots.slotPtr 1)) 112 := by
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    exact hDisj01Full.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))
  have hDisjKE : spansDisjoint (keyPtr (S.slots.slotPtr 1)) 32 (dataPtr (S.slots.slotPtr 1)) 112 :=
    Or.inl (by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega)
  have hDisjCKE : spansDisjoint (dataPtr (S.slots.slotPtr 0)) 408 (keyPtr (S.slots.slotPtr 1)) 32 := by
    have h408 : (408 : UInt64).toNat = 408 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    exact hDisj01Full.elim (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))
  have hSlot01NotDirty (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1) {x : UInt64}
      (hx : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x) :
      ¬ S.slots.inDirtySlots [2, 3, 6, 7] x := by
    rintro ⟨k, hk, _, hInK⟩
    have hNe : j ≠ k := by
      intro he
      subst he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    exact hFullDisj hNe hx hInK
  have hNotStOr {W : Ptr → Prop} {x : UInt64} (hHi : STACK_MEM_HI.toNat ≤ x.toNat) (hNot : ¬ W x) :
      ¬ stackOrRegion W x := fun h => h.elim (Nat.not_lt.mpr hHi) hNot
  have hAfterEq01 (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1) :
      ∀ x, inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x →
        sAfter.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSlotFull inSpanNat at hx
      rcases hj with h | h
      · rw [h] at hx
        omega
      · rw [h] at hx
        omega
    exact hCpiFr x (hNotStOr hHi (hSlot01NotDirty j hj hx))
  have hAfterEq0 := hAfterEq01 ⟨0, by omega⟩ (Or.inl rfl)
  have hAfterEq1 := hAfterEq01 ⟨1, by omega⟩ (Or.inr rfl)
  have hAfterRd0 (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      sAfter.readU64 (dataPtr (S.slots.slotPtr 0) + o) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hAfterEq0 x (hInFull0 _ 8 (by omega) (by omega) x hx)
  have hAfterKey0 : readPubkey sAfter (keyPtr (S.slots.slotPtr 0)) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hAfterEq0 x (hInFull0 _ 32 (by omega) (by omega) x hx)
  have hAfterKey1 : readPubkey sAfter (keyPtr (S.slots.slotPtr 1)) =
      readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 1)) :=
    readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hAfterEq1 x (hInFull1 _ 32 (by omega) (by omega) x hx)
  have hMinPre : 1 ≤ sAfter.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.minBatchQuote) := by
    rw [hAfterRd0 RewOff.minBatchQuote (by decide),
      f0.readU64 RewOff.minBatchQuote (by
      rw [hAc0, hCfgSz]
      decide), hAc0]
    exact hMin1
  have hRMaxPre : sAfter.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.reserveRateE6) ≤ MAX_RATE_E6 := by
    rw [hAfterRd0 RewOff.reserveRateE6 (by decide),
      f0.readU64 RewOff.reserveRateE6 (by
      rw [hAc0, hCfgSz]
      decide), hAc0]
    exact hRMax
  obtain ⟨hActPosP, hAccEqP, hCfgKeepP, hEpMagP, hEpSetP, hEpCfgP, hEpQpP, hEpTbP, hEpCbP, hEpCqP⟩ :=
    startEpochTail_ledger_writes (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled
      hAfterSp (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      hSpC.2 hSpE.2 hDisj01 hDisjKC hDisjKE hDisjCKE hMinPre hRMaxPre hTailRun
  have hNatSum := startEpochTail_nat_sum (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled
    hSpC.2 hTailRun
  have hRollNoWrap : (sAfter.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote)).toNat +
      pulled.toNat < 2 ^ 64 := by
    unfold startEpochTail at hTailRun
    rcases (bind_ok_iff ..).mp hTailRun with ⟨_, _, hL1, hT⟩
    cases hL1
    rcases (bind_ok_iff ..).mp hT with ⟨_, _, hAdd, _⟩
    exact ((checkedAdd64_ok_iff ..).mp hAdd).1
  have hTailFr := startEpochTail_memStackOr (S.slots.slotPtr 0) (S.slots.slotPtr 1) mktTerminal pulled
    hAfterSp hSpC.2 hSpE.2 hTailRun
  have hFullFr : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots [0, 1, 2, 3, 6, 7]) := by
    intro x hx
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    have hNotD : ¬ S.slots.inDirtySlots [0, 1, 2, 3, 6, 7] x := fun h => hx (Or.inr h)
    have hNot01 : ¬ (inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨
        inSpan (dataPtr (S.slots.slotPtr 1)) 112 x) := by
      rintro (h0 | h1)
      · exact hNotD ⟨⟨0, by omega⟩, by simp, S.nonDup ⟨0, by omega⟩,
          hInFull0 _ 408 (by omega) (by omega) x h0⟩
      · exact hNotD ⟨⟨1, by omega⟩, by simp, S.nonDup ⟨1, by omega⟩,
          hInFull1 _ 112 (by omega) (by omega) x h1⟩
    have hNot2367 : ¬ S.slots.inDirtySlots [2, 3, 6, 7] x := fun ⟨j, hj, hNd, hIn⟩ =>
      hNotD ⟨j, by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
        rcases hj with h | h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))), hNd, hIn⟩
    exact (hTailFr x (hNotStOr hHi hNot01)).trans (hCpiFr x (hNotStOr hHi hNot2367))
  have hTailHdr (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1) :
      ∀ x, inSpanNat (S.slots.slotPtr j.val) 88 x → sPost.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h408 : (408 : UInt64).toNat = 408 := rfl
    have h112 : (112 : UInt64).toNat = 112 := rfl
    have hHi : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpanNat at hx
      rcases hj with h | h
      · rw [h] at hx
        omega
      · rw [h] at hx
        omega
    have hNot01 : ¬ (inSpan (dataPtr (S.slots.slotPtr 0)) 408 x ∨ inSpan (dataPtr (S.slots.slotPtr 1)) 112 x) := by
      unfold inSpanNat at hx
      rintro (h0 | h1)
      · unfold inSpan at h0
        rcases hj with h | h
        · rw [h] at hx
          omega
        · rw [h] at hx
          omega
      · unfold inSpan at h1
        rcases hj with h | h
        · rw [h] at hx
          omega
        · rw [h] at hx
          omega
    have hInFull : inSlotFull (S.slots.slotPtr j.val) (S.slots.acct j).data.size x := by
      unfold inSlotFull inSpanNat
      unfold inSpanNat at hx
      omega
    exact (hTailFr x (hNotStOr hHi hNot01)).trans (hCpiFr x (hNotStOr hHi (hSlot01NotDirty j hj hInFull)))
  have hRbOf (j : Fin ms.length) (hj : j.val = 0 ∨ j.val = 1)
      (hWr : metaIsWritable ms (S.slots.key j) = true) (hSzNz : (S.slots.acct j).data.size ≠ 0) :
      ∃ a', (commitTx c ms [] sPost).accts (S.slots.key j) = some a' ∧
        a' = (commitTx c ms [] sPost).acctOrEmpty (S.slots.key j) ∧
        SlotReadback S.slots sPost j :=
    slot_readback_of_header S hWr (live_of_size_ne_zero hLive hWr hSzNz)
      fun x hx => (hTailHdr j hj x (by
        unfold inSpan at hx
        unfold inSpanNat
        have h88 : (88 : UInt64).toNat = 88 := rfl
        omega)).symm
  obtain ⟨cfg', hCfgLk', hCfgEq', rb0⟩ := hRbOf ⟨0, by omega⟩ (Or.inl rfl) hWr0M (by
    rw [hAc0, hCfgSz]
    decide)
  obtain ⟨ep', hEpLk', hEpEq', rb1⟩ := hRbOf ⟨1, by omega⟩ (Or.inr rfl) hWr1M (by
    rw [hAc1, hSz1]
    decide)
  have hQvSplPost : qv'.splAmount.toNat =
      (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + pulled.toNat := by
    have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
    dsimp only at hI7
    rw [hAc7] at hI7
    have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hDisj07 := S.dataDisjoint (i := ⟨0, by omega⟩) (j := ⟨7, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : Nat) ≠ 7)) (oi := 0) (wi := 408) (oj := 64) (wj := 8)
      (by
        rw [hAc0, hCfgSz]
        decide) (by
        rw [hAc7, h64]
        omega)
    have hDisj17 := S.dataDisjoint (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 7)) (oi := 0) (wi := 112) (oj := 64) (wj := 8)
      (by
        rw [hAc1, hSz1]
        decide) (by
        rw [hAc7, h64]
        omega)
    dsimp only at hDisj07 hDisj17
    have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
      u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
    have hPostEqAfter : sPost.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        sAfter.readU64 (dataPtr (S.slots.slotPtr 7) + 64) := by
      have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      refine readU64_eq_of_memEqRange (by omega) fun x hx =>
        hTailFr x (hNotStOr (by
          unfold inSpan at hx
          omega) (by
          rintro (h0 | h1)
          · unfold spansDisjoint at hDisj07
            rw [UInt64.add_zero] at hDisj07
            unfold inSpan at h0 hx
            have h408 : (408 : UInt64).toNat = 408 := rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl
            omega
          · unfold spansDisjoint at hDisj17
            rw [UInt64.add_zero] at hDisj17
            unfold inSpan at h1 hx
            have h112 : (112 : UInt64).toNat = 112 := rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl
            omega))
    have hData7 : qv'.data = readByteArray sPost (dataPtr (S.slots.slotPtr 7)) 165 := by
      have hW7 : metaIsWritable ms (rewQuoteVault cfg0.data) = true := by
        rw [← hQVKey, ← hK7]
        exact S.metaWritable ⟨7, by omega⟩ hWr7
      have hK7' : (ms[7]'(by omega)).key = rewQuoteVault cfg0.data := by
        simp only [hMs, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hQVKey
      have hC := commitTx_writable_at_slot_some c ms [] sPost hW7 (j := 7) (by omega) hK7'
        (S.slots.hNonDup ⟨7, by omega⟩ (S.nonDup ⟨7, by omega⟩)) hQvLk'
      have hEqD : qv'.data =
          readByteArray sPost (dataPtr (S.slots.slotPtr 7))
            (sPost.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset)).toNat := by
        rw [hC.2]
        rfl
      have hLen165 : (sPost.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset)).toNat = 165 := by
        have hSzEq := congrArg ByteArray.size hEqD
        rw [hQvSz', readByteArray_size] at hSzEq
        exact hSzEq.symm
      rw [hEqD, hLen165]
    have hQvSplEq : qv'.splAmount = sPost.readU64 (dataPtr (S.slots.slotPtr 7) + 64) := by
      unfold ChainAcct.splAmount
      rw [hData7]
      have hRd := byteArrayReadU64_readByteArray sPost (dataPtr (S.slots.slotPtr 7)) 165 64 (by decide)
        (by omega)
      simpa [UInt64.ofNat_toNat] using hRd
    have hPre7 : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount := by
      have h := f7.readU64 64 (by
        rw [hAc7]
        omega)
      rw [hAc7, hQVKey] at h
      exact h
    rw [hQvSplEq, hPostEqAfter, ← hQvAdd, hPre7]
  have hFitC (o : UInt64) (w : Nat) (ho : o.toNat + w ≤ 408) :
      o.toNat + w ≤ (S.slots.acct ⟨0, by omega⟩).data.size := hAc0.symm ▸ hCfgSz.symm ▸ ho
  have hFitE (o : UInt64) (w : Nat) (ho : o.toNat + w ≤ 112) :
      o.toNat + w ≤ (S.slots.acct ⟨1, by omega⟩).data.size := hAc1.symm ▸ hSz1.symm ▸ ho
  have hRbC64 (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      byteArrayReadU64 cfg'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + o) :=
    hCfgEq' ▸ slot_readU64_of_readback rb0 (hFitC o 8 ho)
  have hRbE64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      byteArrayReadU64 ep'.data o.toNat = sPost.readU64 (dataPtr (S.slots.slotPtr 1) + o) :=
    hEpEq' ▸ slot_readU64_of_readback rb1 (hFitE o 8 ho)
  have hCfgKeepByte (k : Nat) (hk : k < 408) (hNotA : k < 296 ∨ 328 ≤ k) (hNotI : k < 352 ∨ 376 ≤ k) :
      sPost.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k) := by
    have hAcc296 : RewOff.activeEpochAcc.toNat = 296 := rfl
    have hId352 : RewOff.activeEpochId.toNat = 352 := rfl
    have hO := u64_add_ofNat_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (k := k) (by omega)
    have hA := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochAcc) (by omega)
    have hI := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := RewOff.activeEpochId) (by omega)
    have hIn : inSpan (dataPtr (S.slots.slotPtr 0)) 408 (dataPtr (S.slots.slotPtr 0) + UInt64.ofNat k) := by
      unfold inSpan
      have : (408 : UInt64).toNat = 408 := rfl
      omega
    have h1 := hCfgKeepP _ hIn
      (fun hi => by
        unfold inSpan at hi
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
      (fun hi => by
        unfold inSpan at hi
        have : (24 : UInt64).toNat = 24 := rfl
        omega)
    exact h1.trans (hAfterEq0 _ (hInFull0 _ 408 (by omega) (by omega) _ hIn))
  have hCfgKeepSpan (o : UInt64) (w : Nat) (ho : o.toNat + w ≤ 408)
      (hNotA : o.toNat + w ≤ 296 ∨ 328 ≤ o.toNat) (hNotI : o.toNat + w ≤ 352 ∨ 376 ≤ o.toNat) :
      ∀ x, inSpan (dataPtr (S.slots.slotPtr 0) + o) (UInt64.ofNat w) x → sPost.mem x = S.slots.sPre.mem x := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hW : (UInt64.ofNat w).toNat = w := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    intro x hx
    unfold inSpan at hx
    have hD : x = dataPtr (S.slots.slotPtr 0) + UInt64.ofNat (x.toNat - (dataPtr (S.slots.slotPtr 0)).toNat) := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hD]
    exact hCfgKeepByte _ (by omega) (by omega) (by omega)
  have hCfgKeepU64 (o : UInt64) (ho : o.toNat + 8 ≤ 408)
      (hNotA : o.toNat + 8 ≤ 296 ∨ 328 ≤ o.toNat) (hNotI : o.toNat + 8 ≤ 352 ∨ 376 ≤ o.toNat) :
      byteArrayReadU64 cfg'.data o.toNat = byteArrayReadU64 cfg0.data o.toNat := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hPre : S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat :=
      hAc0 ▸ f0.readU64 o (hFitC o 8 ho)
    exact (hRbC64 o ho).trans ((readU64_eq_of_memEqRange (by omega) (hCfgKeepSpan o 8 ho hNotA hNotI)).trans hPre)
  have hCfgKeepPk (o : UInt64) (ho : o.toNat + 32 ≤ 296) :
      byteArrayReadPubkey cfg'.data o.toNat = byteArrayReadPubkey cfg0.data o.toNat := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 0)) (b := o) (by omega)
    have hRb : byteArrayReadPubkey cfg'.data o.toNat = readPubkey sPost (dataPtr (S.slots.slotPtr 0) + o) :=
      hCfgEq' ▸ funded_slot_readPubkey_of_rb rb0 (hFitC o 32 (by omega))
    have hPre : readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadPubkey cfg0.data o.toNat :=
      hAc0 ▸ f0.readPubkey o (hFitC o 32 (by omega))
    exact hRb.trans ((readPubkey_eq_of_memEqRange (by omega)
      (hCfgKeepSpan o 32 (by omega) (Or.inl ho) (Or.inl (by omega)))).trans hPre)
  have hFrame6 : ∀ k, k ≠ m0.key → k ≠ m1.key → k ≠ m2.key → k ≠ m3.key →
      k ≠ m6.key → k ≠ rewQuoteVault cfg0.data → (commitTx c ms [] sPost).accts k = c.accts k := by
    intro k hk0 hk1 hk2 hk3 hk6 hk7
    exact accts_unchanged_of_memStackOr_dirty S hLive hFullFr fun d hd hLt => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hK0 ▸ hk0.symm
      · exact hK1 ▸ hk1.symm
      · exact hK2 ▸ hk2.symm
      · exact hK3 ▸ hk3.symm
      · exact hK6 ▸ hk6.symm
      · rw [hK7, hQVKey]
        exact hk7.symm
  have hRbAq : rewActiveQuote cfg'.data = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote) :=
    hRbC64 RewOff.activeQuote (by decide)
  have hRbRq : rewRolloverQuote cfg'.data = sPost.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.rolloverQuote) :=
    hRbC64 RewOff.rolloverQuote (by decide)
  simp only [← hMs]
  refine ⟨cfg', ep', hK0 ▸ hCfgLk', hK1 ▸ hEpLk',
    by rw [hCfgEq', rb0.owner_eq, hAc0, hCfgOwn],
    by rw [hCfgEq', rb0.data_size_eq, hAc0, hCfgSz, hRew408],
    ?_, ?_,
    hCfgKeepU64 RewOff.minBatchQuote (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hCfgKeepU64 RewOff.reserveRateE6 (by decide) (Or.inr (by decide)) (Or.inl (by decide)),
    hCfgKeepPk RewOff.quoteVault (by decide),
    hCfgKeepPk RewOff.targetEscrow (by decide),
    hCfgKeepU64 RewOff.pendingClaims (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    ?_, hRbAq.symm ▸ hActPosP, ?_, hQvSplPost,
    by rw [hEpEq', rb1.owner_eq, hAc1, hEpOwnPre],
    by rw [hEpEq', rb1.data_size_eq, hAc1, hSz1, show EpochOff.size.toNat = 112 from rfl],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hRb : rewMagic cfg'.data = sPost.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) :=
      hCfgEq' ▸ funded_slot_readU32_of_rb rb0 (hFitC RewOff.magic 4 (by decide))
    have hPre : S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr 0) + RewOff.magic) = rewMagic cfg0.data :=
      hAc0 ▸ f0.readU32 RewOff.magic (hFitC RewOff.magic 4 (by decide))
    have hEq := readU32_eq_of_memEqRange (by
      rw [show RewOff.magic = 0 from rfl, UInt64.add_zero]
      omega) (hCfgKeepSpan RewOff.magic 4 (by decide) (Or.inl (by decide)) (Or.inl (by decide)))
    exact hRb.trans (hEq.trans hPre)
  · have hRb : rewBurnMode cfg'.data = sPost.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) :=
      hCfgEq' ▸ slot_readU8_of_readback rb0 (hFitC RewOff.burnMode 1 (by decide))
    have hPre : S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) = rewBurnMode cfg0.data :=
      hAc0 ▸ f0.readU8 RewOff.burnMode (hFitC RewOff.burnMode 1 (by decide))
    exact hRb.trans ((hCfgKeepByte 5 (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans hPre)
  · exact (hCfgEq' ▸ funded_slot_readPubkey_of_rb rb0 (hFitC RewOff.activeEpochAcc 32 (by decide))).trans
      (hAccEqP.trans (hAfterKey1.trans (f1.key.trans hK1)))
  · rw [hRbAq, hRbRq, hNatSum, u64_add_toNat_noWrap hRollNoWrap,
      hAfterRd0 RewOff.rolloverQuote (by decide),
      f0.readU64 RewOff.rolloverQuote (hFitC RewOff.rolloverQuote 8 (by decide)), hAc0]
  · exact (hEpEq' ▸ funded_slot_readU32_of_rb rb1 (hFitE EpochOff.magic 4 (by decide))).trans hEpMagP
  · exact (hEpEq' ▸ funded_slot_readPubkey_of_rb rb1 (hFitE EpochOff.cfg 32 (by decide))).trans
      (hEpCfgP.trans (hAfterKey0.trans (f0.key.trans hK0)))
  · exact (hEpEq' ▸ slot_readU8_of_readback rb1 (hFitE EpochOff.settled 1 (by decide))).trans hEpSetP
  · exact (hRbE64 EpochOff.quotePot (by decide)).trans (hEpQpP.trans hRbAq.symm)
  · exact (hRbE64 EpochOff.totalBids (by decide)).trans hEpTbP
  · exact (hRbE64 EpochOff.claimedBids (by decide)).trans hEpCbP
  · exact (hRbE64 EpochOff.claimedQuote (by decide)).trans hEpCqP
  · exact hFrame6

/-- Universal ledger-step contract for a passing fee-funded Op 1 (`StartEpoch`) under ANY
    `VerifyCpiHandler`. Proves exact `cfg'`, `ep'`, `quoteVault'` post-state & 6-account frame. -/
theorem startEpoch_funded_ledger_step {c : Chain} {pid cfgKey : Pubkey} {ms : List TxAccMeta}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {cfg0 : ChainAcct}
    (S : LocalTxSetup c ms [] ix pid) (hLive : RewardLive c ms) (hLen : 10 ≤ ms.length)
    (hPos : 0 < ix.size) (hOp : ix.get! 0 = 1)
    (hHead : ms.head?.map TxAccMeta.key = some cfgKey)
    (hWr7 : (ms[7]'(by omega)).isWritable = true)
    (hQvPost : ∃ qv', (runRewardWithCpi c pid ms [] ix cpi linked).accts (ms[7]'(by omega)).key = some qv' ∧
      qv'.data.size = 165)
    (hOk : rewardWithCpiOk c pid ms [] ix cpi linked = true)
    (hCfg0 : c.accts cfgKey = some cfg0)
    (hCfgOwn : cfg0.owner = pid) (hCfgSz : cfg0.data.size = RewOff.size.toNat)
    (hMin1 : 1 ≤ rewMinBatch cfg0.data) (hRMax : rewReserveRate cfg0.data ≤ MAX_RATE_E6) :
    let c' := runRewardWithCpi c pid ms [] ix cpi linked
    ∃ (epKey : Pubkey) (cfg' ep' qv' : ChainAcct) (pulled : UInt64),
      epKey ≠ cfgKey ∧ epKey ≠ rewQuoteVault cfg0.data ∧
      (ms[7]'(by omega)).key = rewQuoteVault cfg0.data ∧
      epMagic (c.acctOrEmpty epKey).data = 0 ∧
      rewActiveQuote cfg0.data = 0 ∧
      c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
      c'.accts (rewQuoteVault cfg0.data) = some qv' ∧
      cfg'.owner = pid ∧ cfg'.data.size = RewOff.size.toNat ∧
      rewMagic cfg'.data = rewMagic cfg0.data ∧
      rewBurnMode cfg'.data = rewBurnMode cfg0.data ∧
      rewMinBatch cfg'.data = rewMinBatch cfg0.data ∧
      rewReserveRate cfg'.data = rewReserveRate cfg0.data ∧
      rewQuoteVault cfg'.data = rewQuoteVault cfg0.data ∧
      rewTargetEscrow cfg'.data = rewTargetEscrow cfg0.data ∧
      rewPendingClaims cfg'.data = rewPendingClaims cfg0.data ∧
      rewActiveEpochAcc cfg'.data = epKey ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + pulled.toNat ∧
      qv'.splAmount.toNat = (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat + pulled.toNat ∧
      qv'.data.size = 165 ∧
      ep'.owner = pid ∧ ep'.data.size = EpochOff.size.toNat ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epCfg ep'.data = cfgKey ∧
      epSettled ep'.data = 0 ∧ epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
      (∀ k, k ≠ cfgKey → k ≠ epKey →
        k ≠ (ms[2]'(by omega)).key → k ≠ (ms[3]'(by omega)).key →
        k ≠ (ms[6]'(by omega)).key → k ≠ rewQuoteVault cfg0.data →
        c'.accts k = c.accts k) := by
  let s0 : SvmState := { serializeTxWithCpi c ms [] ix pid cpi with linkedCalleeProgs := linked }
  have hS0Mem : s0.mem = S.slots.sPre.mem := serializeTxWithCpi_mem c ms [] ix pid cpi
  have hS0Sp : s0.stackSp = S.slots.sPre.stackSp := rfl
  obtain ⟨sPost, hDisp, hC'Eq⟩ : ∃ sPost, dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      runRewardWithCpi c pid ms [] ix cpi linked = commitTx c ms [] sPost := by
    unfold rewardWithCpiOk Contract.succeeded at hOk
    unfold runRewardWithCpi
    change (match dispatch ACC_MEM_LO s0 with | .ok _ _ => true | .err _ _ => false) = true at hOk
    cases hD : dispatch ACC_MEM_LO s0 with
    | err e _ => simp [hD] at hOk
    | ok u sPost =>
      cases u
      exact ⟨sPost, rfl, by simp⟩
  have hRun : handleStartEpoch ACC_MEM_LO s0 = .ok () sPost :=
    (dispatch_eq_start_funded S hPos hOp).symm.trans hDisp
  obtain ⟨hPull, hWr0M, hWr1M, hEpOwnPre, hSz1, hMag1, hAct0, hQVKey, hSz7Ge⟩ :=
    startEpoch_peel_prefix S hLen hHead hCfg0 hCfgSz hS0Mem hRun
  obtain ⟨sAfter, pulled, mktT, hTailRun, hCpiFr, hAfterSp, hQvAdd⟩ :=
    startEpoch_funded_pull_tail S hLen hS0Mem hS0Sp hPull
  obtain ⟨qv', hQvLk', hQvSz'⟩ := hQvPost
  have hQvLkC : (commitTx c ms [] sPost).accts (rewQuoteVault cfg0.data) = some qv' :=
    hQVKey ▸ (hC'Eq ▸ hQvLk')
  obtain ⟨cfg', ep', hCfg', hEp', hCfgOwn', hCfgSz', hMag', hBm', hMin', hRate', hQV', hTE', hPend',
      hActEp', hActPos', hSumEq, hQvSpl', hEpOwn', hEpSz', hEpMag', hEpCfg', hEpSet', hEpQp',
      hEpTb', hEpCb', hEpCq', hFrame6⟩ :=
    startEpoch_funded_tail_readback S hLive hLen hHead hWr0M hWr1M hWr7 hCfg0 hCfgOwn hCfgSz
      hMin1 hRMax hEpOwnPre hSz1 hSz7Ge hQVKey hQvLkC hQvSz' hTailRun hCpiFr hAfterSp hQvAdd
  have hK0Eq : S.slots.key ⟨0, by omega⟩ = cfgKey := by
    obtain ⟨m0, rest, hMs⟩ : ∃ m0 rest, ms = m0 :: rest := by
      cases ms with
      | nil => exact absurd hLen (by decide)
      | cons m0 rest => exact ⟨m0, rest, rfl⟩
    simp only [hMs, List.head?_cons, Option.map_some, Option.some.injEq] at hHead
    simp [TxSlotBundle.key, TxSlotBundle.accMeta, hMs, hHead]
  have hNeCfgEp : (ms[1]'(by omega)).key ≠ cfgKey := by
    rw [← hK0Eq]
    exact S.key_ne (i := ⟨1, by omega⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 0))
  have hNeEpQV : (ms[1]'(by omega)).key ≠ rewQuoteVault cfg0.data := by
    rw [← hQVKey]
    exact S.key_ne (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (Fin.ne_of_val_ne (by decide : (1 : Nat) ≠ 7))
  exact ⟨(ms[1]'(by omega)).key, cfg', ep', qv', pulled, hNeCfgEp, hNeEpQV, hQVKey, hMag1, hAct0,
    hC'Eq.symm ▸ hCfg', hC'Eq.symm ▸ hEp', hC'Eq.symm ▸ hQvLkC, hCfgOwn', hCfgSz', hMag', hBm', hMin',
    hRate', hQV', hTE', hPend', hActEp', hActPos', hSumEq, hQvSpl', hQvSz', hEpOwn', hEpSz', hEpMag',
    hEpCfg', hEpSet', hEpQp', hEpTb', hEpCb', hEpCq',
    fun k hk0 hk1 hk2 hk3 hk6 hk7 => hC'Eq.symm ▸ hFrame6 k hk0 hk1 hk2 hk3 hk6 hk7⟩

end Percolator.Reward.Proofs
