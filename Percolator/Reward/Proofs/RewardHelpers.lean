import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

/-! ### 0. Shared Dispatch, Commit & Readback Helpers -/

theorem rewardOk_iff_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    rewardOk c pid ms sg ix = true ↔
      ∃ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
  unfold rewardOk Contract.succeeded
  cases h : Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ sPost => exact ⟨fun _ => ⟨sPost, rfl⟩, fun _ => rfl⟩
  | err _ _ =>
    constructor
    · intro hEq
      cases hEq
    · rintro ⟨_, h'⟩
      cases h'

theorem reward_fail_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (h : ∀ sPost, Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () sPost) :
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts := by
  unfold rewardOk runReward executeChainTxn Contract.succeeded
  cases hd : Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ sPost => exact absurd hd (h sPost)
  | err _ _ => simp [hd]

theorem runReward_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (h : Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost) :
    runReward c pid ms sg ix = commitTx c ms sg sPost := by
  unfold runReward executeChainTxn
  simp [h]

theorem dispatch_eq_handler {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) :
    Percolator.RewardModule.dispatch ACC_MEM_LO S.slots.sPre =
      (let op := byteArrayRead ix 0
       if op == 0 then handleInitReward ACC_MEM_LO
       else if op == 1 then handleStartEpoch ACC_MEM_LO
       else if op == 2 then handleSubmitBid ACC_MEM_LO
       else if op == 3 then handleSettleEpoch ACC_MEM_LO
       else if op == 4 then handleClaimQuote ACC_MEM_LO
       else SolanaM.fail PErr.invalidInstruction) S.slots.sPre := by
  have hp := (TxForward.fwd_parseIxOnly S.slots).run
  have hLen : (TxBuilderAuto.ixSlice S.slots).len ≥ 1 :=
    UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ hPos)
  have hOp : S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = byteArrayRead ix 0 :=
    S.ixByte 0 hPos
  unfold Percolator.RewardModule.dispatch
  rw [bind_ok hp]
  dsimp only
  rw [bind_ok (require_succeeds _ _ _ (decide_eq_true hLen))]
  have hLd : loadU8 (TxBuilderAuto.ixSlice S.slots).ptr 0 S.slots.sPre =
      .ok (byteArrayRead ix 0) S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0)) S.slots.sPre = _
    rw [hOp]
  rw [bind_ok hLd]

theorem slotPtr_of_nextCursor {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {k : Nat} (hk : k < ms.length) {p : AccountView}
    (h : nextCursor (S.slots.slotPtr k) S.slots.sPre = .ok p S.slots.sPre) :
    p = S.slots.slotPtr (k + 1) := by
  have hNc := (TxForward.fwd_nextCursor S.slots hk).run
  rw [hNc] at h
  exact (Option.some.inj (by simpa using h)).symm

theorem slot_readU64_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU64 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU64_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

theorem slot_readU8_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat < (b.acct i).data.size) :
    byteArrayRead ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU8 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  rw [byteArrayRead_readByteArray _ _ _ _ hFit]
  simp only [SvmState.readU8]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)]

theorem live_of_size_ne_zero {c : Chain} {ms : List TxAccMeta} (hLive : RewardLive c ms)
    {k : Pubkey} (hWr : metaIsWritable ms k = true) (hSz : (c.acctOrEmpty k).data.size ≠ 0) :
    (c.acctOrEmpty k).lamports ≠ 0 := by
  cases hAc : c.accts k with
  | none => simp [Chain.acctOrEmpty, hAc] at hSz
  | some a => simpa [Chain.acctOrEmpty, hAc] using hLive k hWr a hAc


theorem mulDiv64_memStackOr {a b d r : UInt64} {u v : SvmState} {k : Nat}
    (hSp : StackRoom u (k + 8)) (h : Math.mulDiv64 a b d u = .ok r v) :
    MemStackOr u v (fun _ => False) ∧ StackRoom v k := by
  have h8 : (8 : UInt64).toNat ≤ u.stackSp.toNat := by
    have := hSp.1
    change 8 ≤ u.stackSp.toNat
    omega
  have hSpec := Math.mulDiv64_ok_spec a b d r u v h8 h
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
    exact hSpec.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp.2 hGe)))
  · rcases hSpec.2.2.1 with hEq | hSub
    · rw [hEq]
      have := hSp.1
      omega
    · rw [hSub, u64_sub_toNat_noWrap h8]
      have := hSp.1
      change k ≤ u.stackSp.toNat - 8
      omega
  · rcases hSpec.2.2.1 with hEq | hSub
    · rw [hEq]
      exact hSp.2
    · rw [hSub, u64_sub_toNat_noWrap h8]
      have := hSp.2
      omega

theorem mulDiv64Ceil_memStackOr {a b d r : UInt64} {u v : SvmState} {k : Nat}
    (hSp : StackRoom u (k + 16)) (h : Math.mulDiv64Ceil a b d u = .ok r v) :
    MemStackOr u v (fun _ => False) ∧ StackRoom v k := by
  have h8 : (8 : UInt64).toNat ≤ u.stackSp.toNat := by
    have := hSp.1
    change 8 ≤ u.stackSp.toNat
    omega
  have hSpec := Math.mulDiv64Ceil_ok_spec a b d r u v h8 h
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
    exact hSpec.2.2.2 x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hSp.2 hGe)))
  · rcases hSpec.2.2.1 with hEq | hSub
    · rw [hEq]
      have := hSp.1
      omega
    · rw [hSub, u64_sub_toNat_noWrap h8]
      have := hSp.1
      change k ≤ u.stackSp.toNat - 8
      omega
  · rcases hSpec.2.2.1 with hEq | hSub
    · rw [hEq]
      exact hSp.2
    · rw [hSub, u64_sub_toNat_noWrap h8]
      have := hSp.2
      omega

theorem getSlot_memStackOr {sl : UInt64} {u v : SvmState}
    (hSp : StackRoom u 40) (h : getSlot u = .ok sl v) : MemStackOr u v (fun _ => False) := by
  unfold getSlot at h
  obtain ⟨buf, s1, hAlloc, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hSys, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hReq, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp hReq
  cases h3
  unfold stackAlloc rawStackAlloc at hAlloc
  cases hAlloc
  have h40 : (40 : UInt64).toNat ≤ u.stackSp.toNat := hSp.1
  have h40n : 40 ≤ u.stackSp.toNat := hSp.1
  have hBufHi : (u.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [u64_sub_toNat_noWrap h40]
    have := hSp.2
    change u.stackSp.toNat - 40 + 40 ≤ STACK_MEM_HI.toNat
    omega
  have hStackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  change sysGetClock (u.stackSp - 40) { u with stackSp := u.stackSp - 40 } = .ok rc v at hSys
  unfold sysGetClock at hSys
  split at hSys
  · cases hSys
    exact MemStackOr.refl _ _
  · split at hSys
    · cases hSys
    · cases hSys
      intro x hx
      have hNotLt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => hx (Or.inl hlt)
      have hAdd (k : Nat) (hk : k + 8 ≤ 40) :
          (u.stackSp - 40 + UInt64.ofNat k).toNat + 8 ≤ STACK_MEM_HI.toNat := by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega
      have h32 : (u.stackSp - 40 + 32).toNat + 8 ≤ STACK_MEM_HI.toNat := hAdd 32 (by decide)
      have h24 : (u.stackSp - 40 + 24).toNat + 8 ≤ STACK_MEM_HI.toNat := hAdd 24 (by decide)
      have h16 : (u.stackSp - 40 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := hAdd 16 (by decide)
      have h8 : (u.stackSp - 40 + 8).toNat + 8 ≤ STACK_MEM_HI.toNat := hAdd 8 (by decide)
      have hW (st : SvmState) (p val : UInt64) (hp : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
          (st.writeU64 p val).mem x = st.mem x :=
        mem_writeU64_outside_span st p x val (by omega) (by
          unfold inSpan
          change ¬(p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8)
          omega)
      rw [hW _ _ _ h32, hW _ _ _ h24, hW _ _ _ h16, hW _ _ _ h8, hW _ _ _ (by omega)]

theorem getSlot_full_spec {sl : UInt64} {u v : SvmState}
    (hSp : StackRoom u 40) (h : getSlot u = .ok sl v) :
    MemStackOr u v (fun _ => False) ∧ sl = u.slot ∧
    v.stackSp = u.stackSp - 40 ∧ v.cpiHandler = u.cpiHandler := by
  have hFr := getSlot_memStackOr hSp h
  unfold getSlot at h
  obtain ⟨buf, s1, hAlloc, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, hSys, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨_, s3, hReq, h3⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRc : rc = 0 := beq_iff_eq.mp hRc0
  subst hRc
  cases h3
  unfold stackAlloc rawStackAlloc at hAlloc
  cases hAlloc
  have h40 : (40 : UInt64).toNat ≤ u.stackSp.toNat := hSp.1
  have h40n : 40 ≤ u.stackSp.toNat := hSp.1
  have hBufHi : (u.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [u64_sub_toNat_noWrap h40]
    have := hSp.2
    change u.stackSp.toNat - 40 + 40 ≤ STACK_MEM_HI.toNat
    omega
  have hStackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  change sysGetClock (u.stackSp - 40) { u with stackSp := u.stackSp - 40 } = .ok 0 v at hSys
  unfold sysGetClock at hSys
  split at hSys
  · cases hSys
  · split at hSys
    · cases hSys
    · cases hSys
      refine ⟨hFr, ?_, rfl, rfl⟩
      rw [UInt64.add_zero]
      have hOut (st : SvmState) (k : UInt64) (val : UInt64) (hk1 : 8 ≤ k.toNat) (hk2 : k.toNat + 8 ≤ 40) :
          (st.writeU64 (u.stackSp - 40 + k) val).readU64 (u.stackSp - 40) =
            st.readU64 (u.stackSp - 40) := by
        have hAdd : (u.stackSp - 40 + k).toNat = (u.stackSp - 40).toNat + k.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact readU64_eq_of_memEqRange (by omega) (fun x hx =>
          mem_writeU64_outside_span st (u.stackSp - 40 + k) x val (by omega) (by
            unfold inSpan at hx ⊢
            change ¬ ((u.stackSp - 40 + k).toNat ≤ x.toNat ∧
              x.toNat < (u.stackSp - 40 + k).toNat + 8)
            change (u.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (u.stackSp - 40).toNat + 8 at hx
            omega))
      exact (hOut _ 32 _ (by decide) (by decide)).trans
        ((hOut _ 24 _ (by decide) (by decide)).trans
          ((hOut _ 16 _ (by decide) (by decide)).trans
            ((hOut _ 8 _ (by decide) (by decide)).trans
              (readU64_writeU64_same' _ _ _))))


theorem rewardLive_of_mkChain {sl : UInt64} {accts : List ChainAcct} {ms : List TxAccMeta}
    (hLam : ∀ a ∈ accts, a.lamports ≠ 0) :
    RewardLive (WitnessAuto.mkChain sl accts) ms := by
  intro _ _ a ha
  change List.find? _ accts = some a at ha
  exact hLam a (List.mem_of_find?_eq_some ha)

theorem rewardSplLive_of_mkChain {sl : UInt64} {accts : List ChainAcct} {ms : List TxAccMeta}
    (hLam : ∀ a ∈ accts, a.lamports ≠ 0)
    (hSpl : ∀ a ∈ accts, a.owner = splTokenProgId → a.data.size = 165 →
      a.splIsNative ≠ 0 → a.splAmount < a.lamports) :
    RewardSplLive (WitnessAuto.mkChain sl accts) ms :=
  ⟨rewardLive_of_mkChain hLam, fun _ _ a ha => by
    change List.find? _ accts = some a at ha
    exact hSpl a (List.mem_of_find?_eq_some ha)⟩


theorem nextCursor_state_eq {a p : AccountView} {s s' : SvmState}
    (h : nextCursor a s = .ok p s') : s' = s := by
  unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  · cases h
    rfl
  · cases h
    rfl


theorem commitAcctsGo_none_of_zero {allMetas : List TxAccMeta}
    {allSpecs : List SerializedAccSpec} {sPost : SvmState} {k : Pubkey} :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      acc k = none →
      (∀ (off : Nat) (m : TxAccMeta) (sp : SerializedAccSpec),
        ms[off]? = some m → ss[off]? = some sp → m.key = k →
        metaIsWritable allMetas k = true → sp.isDup = false →
        sPost.readU64 (accPtr ACC_MEM_LO allSpecs (idx + off) + ABI.accLamportsOffset) = 0) →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = none := by
  intro idx ms
  induction ms generalizing idx with
  | nil =>
    intro ss acc hNone _
    cases ss
    · exact hNone
    · exact hNone
  | cons m ms' ih =>
    intro ss acc hNone hZero
    cases ss with
    | nil => exact hNone
    | cons sp ss' =>
      unfold commitAcctsGo
      apply ih (idx + 1) ss'
      · by_cases hCond : (metaIsWritable allMetas m.key && !sp.isDup) = true
        · rw [ite_eq_left hCond]
          by_cases hEq : (k == m.key) = true
          · rw [ite_eq_left hEq]
            have hk : m.key = k := (beq_iff_eq.mp hEq).symm
            have hW : metaIsWritable allMetas k = true := by
              rw [← hk]
              exact (Bool.and_eq_true _ _).mp hCond |>.1
            have hNd : sp.isDup = false := by
              have hB := ((Bool.and_eq_true _ _).mp hCond).2
              cases hd : sp.isDup
              · rfl
              · rw [hd] at hB
                cases hB
            have hLam0 : sPost.readU64 (accPtr ACC_MEM_LO allSpecs idx + ABI.accLamportsOffset) = 0 :=
              hZero 0 m sp rfl rfl hk hW hNd
            have hPost0 : (readChainAcctFromSlot sPost m.key (accPtr ACC_MEM_LO allSpecs idx)
                (sp.isExecutable != 0)).lamports = 0 := by
              unfold readChainAcctFromSlot
              exact hLam0
            rw [hPost0]
            rfl
          · rw [ite_eq_right hEq]
            exact hNone
        · rw [ite_eq_right hCond]
          exact hNone
      · intro off m' sp' hm' hsp' hk hW hNd
        have hIdx : idx + 1 + off = idx + (off + 1) := by omega
        rw [hIdx]
        exact hZero (off + 1) m' sp' hm' hsp' hk hW hNd

theorem accts_unchanged_of_accMem_dirty {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardLive c ms)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots dirty x →
      sPost.mem x = S.slots.sPre.mem x)
    {k : Pubkey} (hClean : ∀ d ∈ dirty, ∀ hd : d < ms.length, S.slots.key ⟨d, hd⟩ ≠ k) :
    (commitTx c ms sg sPost).accts k = c.accts k := by
  have hMemOut : ∀ (j : Nat) (hj : j < ms.length), (ms[j]'hj).key = k →
      ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false →
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (c.acctOrEmpty (ms[j]'hj).key).data.size x →
      sPost.mem x = S.slots.sPre.mem x := by
    intro j hj hKey hnd x hxFull
    have hInfo := serializeTx_slot_info c ms sg ix pid S.bounds hj hnd
    have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat := hInfo.1
    apply hMem x (by
          unfold inSlotFull inSpanNat at hxFull
          omega)
    rintro ⟨slot, hMemD, hSlotNd, hInSlot⟩
    have hNe : slot.val ≠ j := by
      intro he
      have hk : S.slots.key slot = k := by
        unfold TxSlotBundle.key TxSlotBundle.accMeta
        simp only [he, hKey]
      exact hClean slot.val hMemD slot.isLt hk
    exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds
      slot.isLt hj hNe (S.slots.hNonDup slot hSlotNd) hnd hxFull hInSlot
  cases hC : c.accts k with
  | some a =>
    rw [commitTx_acct_unchanged_of_mem_agree c ms sg ix pid sPost k a S.bounds hC
      (fun hW => hLive k hW a hC)]
    intro j hj hKey hnd
    dsimp only
    intro x hx
    have hInfo := serializeTx_slot_info c ms sg ix pid S.bounds hj hnd
    have hOld : c.acctOrEmpty (ms[j]'hj).key = a := by
      unfold Chain.acctOrEmpty
      rw [hKey, hC]
    have hp : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      rw [← hOld]
      exact hInfo.2.1
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 :=
      u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
    have hxFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (c.acctOrEmpty (ms[j]'hj).key).data.size x := by
      rw [hOld]
      change inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + 40) (48 + a.data.size) x at hx
      simp only [inSlotFull, inSpanNat] at hx ⊢
      rw [h40] at hx
      omega
    exact hMemOut j hj hKey hnd x hxFull
  | none =>
    unfold commitTx
    dsimp only
    apply commitAcctsGo_none_of_zero 0 ms (txAccSpecs c ms sg) c.accts hC
    intro off m sp hm hsp hk _ hNd
    have hOff : off < ms.length := by
      cases Nat.lt_or_ge off ms.length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hm
        cases hm
    have hKeyOff : (ms[off]'hOff).key = k := by
      rw [List.getElem?_eq_getElem hOff] at hm
      cases hm
      exact hk
    have hNdOff : ((txAccSpecs c ms sg)[off]'(txAccSpecs_length c ms sg ▸ hOff)).isDup = false := by
      rw [List.getElem?_eq_getElem (txAccSpecs_length c ms sg ▸ hOff)] at hsp
      cases hsp
      exact hNd
    have hLamEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) off + ABI.accLamportsOffset) =
        (c.acctOrEmpty (ms[off]'hOff).key).lamports := by
      apply commitTx_slot_lamports_of_mem_agree c ms sg ix pid sPost S.bounds hOff hNdOff
      intro x hx1 hx2
      have hInfo := serializeTx_slot_info c ms sg ix pid S.bounds hOff hNdOff
      have hxFull : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) off)
          (c.acctOrEmpty (ms[off]'hOff).key).data.size x := by
        simp only [inSlotFull, inSpanNat]
        omega
      exact hMemOut off hOff hKeyOff hNdOff x hxFull
    rw [Nat.zero_add, hLamEq, hKeyOff, Chain.acctOrEmpty, hC]

theorem accts_unchanged_of_memStackOr_dirty {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : RewardLive c ms)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : MemStackOr S.slots.sPre sPost (S.slots.inDirtySlots dirty))
    {k : Pubkey} (hClean : ∀ d ∈ dirty, ∀ hd : d < ms.length, S.slots.key ⟨d, hd⟩ ≠ k) :
    (commitTx c ms sg sPost).accts k = c.accts k := by
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact accts_unchanged_of_accMem_dirty S hLive
    (fun x hLo hNd => hMem x (fun h => h.elim (fun hLt => by omega) hNd)) hClean

theorem slot_inSlotFull_disjoint {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) {i j : Nat} (hi : i < ms.length) (hj : j < ms.length)
    (hNe : i ≠ j) {x : Ptr}
    (hInI : inSlotFull (S.slots.slotPtr i) (S.slots.acct ⟨i, hi⟩).data.size x)
    (hInJ : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x) : False :=
  inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hi hj hNe
    (S.slots.hNonDup ⟨i, hi⟩ (S.nonDup ⟨i, hi⟩)) (S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)) hInJ hInI


theorem fwd_getSlot_ok {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ sSlot, getSlot s = .ok s.slot sSlot ∧ MemStackOr s sSlot (fun _ => False) := by
  let sAlloc : SvmState := { s with stackSp := s.stackSp - 40 }
  let sClk : SvmState :=
    (((sAlloc.writeU64 (s.stackSp - 40) s.slot).writeU64
      (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
      (s.stackSp - 40 + 16) s.epoch).writeU64
      (s.stackSp - 40 + 24) s.leaderScheduleEpoch |>.writeU64
      (s.stackSp - 40 + 32) s.unixTimestamp
  have hBufNe : ((s.stackSp - 40) == 0) = false := by
    rw [hSp]
    decide
  have hBufOk : (decide (UInt64.toNat (s.stackSp - 40) ≥ ACC_MEM_LO.toNat) ||
      UInt64.toNat (s.stackSp - 40) % 8 != 0) = false := by
    rw [hSp]
    decide
  have hGsEq : getSlot s = .ok (sClk.readU64 (s.stackSp - 40)) sClk := by
    unfold getSlot stackAlloc rawStackAlloc sysGetClock loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, SolanaM.require,
      show (40 + 7 &&& (18446744073709551608 : UInt64)) = 40 by decide,
      hBufNe, hBufOk, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, sAlloc, sClk]
    rfl
  have hSpec := getSlot_full_spec (by
    rw [StackRoom, hSp]
    exact ⟨by decide, Nat.le_refl _⟩) hGsEq
  refine ⟨sClk, ?_, hSpec.1⟩
  rw [hSpec.2.1] at hGsEq
  exact hGsEq


theorem u64_sub_add_cancel (a b : UInt64) : a - b + b = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.sub_add_cancel]

theorem u64_cancel_pend_roll (p r pay dust : UInt64) :
    (p - pay - dust) + (r + dust) + pay = p + r := by
  have h1 : (p - pay - dust) + (r + dust) = (p - pay) + r := by
    rw [UInt64.add_comm r dust, ← UInt64.add_assoc, u64_sub_add_cancel]
  rw [h1, UInt64.add_comm (p - pay) r, UInt64.add_assoc, u64_sub_add_cancel, UInt64.add_comm]

theorem zeroWords_preservesMeta {base off n : UInt64} {s s' : SvmState}
    (h : CPI.zeroWords base off n s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    s'.slot = s.slot ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
    s'.stackSp = s.stackSp := by
  have hRec : ∀ (k : Nat) (hLt : k < 2 ^ 64) (o : UInt64) (u v : SvmState),
      CPI.zeroWords base o (UInt64.ofNat k) u = .ok () v →
      v.cpiHandler = u.cpiHandler ∧ v.callerProgramId = u.callerProgramId ∧
      v.slot = u.slot ∧ v.callerSlotPrivileges = u.callerSlotPrivileges ∧
      v.stackSp = u.stackSp := by
    intro k
    induction k with
    | zero =>
      intro _ o u v h0
      unfold CPI.zeroWords at h0
      cases h0
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      intro hLt o u v hs
      unfold CPI.zeroWords at hs
      have hNe0 : ((UInt64.ofNat (k + 1)) == 0) = false := by
        apply beq_false_of_ne
        intro he
        have hN := congrArg UInt64.toNat he
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
        change k + 1 = 0 at hN
        omega
      rw [hNe0] at hs
      rw [dite_eq_right (by decide : ¬ (false = true))] at hs
      rcases (bind_ok_iff _ _ _ _ _).mp hs with ⟨_, u1, hSt, hTail⟩
      have hs1 := storeU64_ok_elim hSt
      have hSub : UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k := by
        apply UInt64.toNat_inj.mp
        have hGe : (1 : UInt64).toNat ≤ (UInt64.ofNat (k + 1)).toNat := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
          change 1 ≤ k + 1
          omega
        rw [u64_sub_toNat_noWrap hGe, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hSub] at hTail
      have hIh := ih (by omega) (o + 8) u1 v hTail
      rw [hs1] at hIh
      exact hIh
  have hEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat
  exact hRec n.toNat n.toNat_lt off s s' (by simpa [hEq] using h)

theorem mem_writeU32_outside_span (st : SvmState) (p x : UInt64) (val : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hOut : ¬ inSpan p 4 x) :
    (st.writeU32 p val).mem x = st.mem x := by
  have hNe (k : UInt64) (hk : k.toNat < 4) : x ≠ p + k := fun he => hOut (by
    subst he
    unfold inSpan
    have hA : (p + k).toNat = p.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
    change p.toNat ≤ (p + k).toNat ∧ (p + k).toNat < p.toNat + 4
    omega)
  have h21 : p + 2 + 1 = p + 3 := by
    rw [u64_add_assoc]
    rfl
  unfold SvmState.writeU32 SvmState.writeU16
  dsimp only
  rw [h21, mem_writeU8_ne _ _ _ _ (hNe 3 (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe 2 (by decide)),
    mem_writeU8_ne _ _ _ _ (hNe 1 (by decide)),
    mem_writeU8_ne _ _ _ _ (by simpa [UInt64.add_zero] using hNe 0 (by decide))]

theorem memReadU32_toUInt8 (mem : UInt64 → UInt8) (p : UInt64) :
    (memReadU32 mem p).toUInt8 = mem p := by
  unfold memReadU32
  have hMod : ∀ a b c d : UInt8,
      (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toUInt8 = a := by
    intro a b c d
    apply UInt8.eq_of_toBitVec_eq
    change (BitVec.setWidth 8
      (BitVec.setWidth 32 a.toBitVec ||| (BitVec.setWidth 32 b.toBitVec <<< 8) |||
       (BitVec.setWidth 32 c.toBitVec <<< 16) ||| (BitVec.setWidth 32 d.toBitVec <<< 24))) = a.toBitVec
    ext i hi
    simp
  exact hMod (mem p) (mem (p + 1)) (mem (p + 2)) (mem (p + 3))

theorem writeRewPdaSeeds_preserves (sbuf cfgKeyPtr : Ptr) (bump : UInt8) {s s' : SvmState}
    {r : Ptr} (h : writeRewPdaSeeds sbuf cfgKeyPtr bump s = .ok r s')
    (hBuf : sbuf.toNat + 72 < 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x := by
  unfold writeRewPdaSeeds at h
  svm_symexec h
  have h1 : s'.cpiHandler = s.cpiHandler := by
    subst_vars
    rfl
  refine ⟨h1, fun x hGeSp hx => ?_⟩
  apply hframe.mem x
  intro hw
  rcases hw with hLtSp | hw
  · omega
  apply hx
  have hAdd (k : Nat) (hk : k ≤ 72) : (sbuf + UInt64.ofNat k).toNat = sbuf.toNat + k :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have hSub (a b : Nat) (hab : a + b ≤ 72) :
      (sbuf + UInt64.ofNat a + UInt64.ofNat b).toNat = sbuf.toNat + a + b := by
    rw [u64_add_ofNat_toNat_noWrap (by
          rw [hAdd a (by omega)]
          omega), hAdd a (by omega)]
  have hIn {p : Ptr} {w : Nat} (hLo : sbuf.toNat ≤ p.toNat) (hHi : p.toNat + w ≤ sbuf.toNat + 72)
      (hW : SymExec.WSpan p w x) : inSpanNat sbuf 72 x := by
    have hN := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hW
    unfold inSpanNat at hN ⊢
    omega
  have h4 : (sbuf + 4).toNat = sbuf.toNat + 4 := hAdd 4 (by decide)
  have h80 : (sbuf + 8 + 0).toNat = sbuf.toNat + 8 := hSub 8 0 (by decide)
  have h88 : (sbuf + 8 + 8).toNat = sbuf.toNat + 16 := hSub 8 8 (by decide)
  have h816 : (sbuf + 8 + 16).toNat = sbuf.toNat + 24 := hSub 8 16 (by decide)
  have h824 : (sbuf + 8 + 24).toNat = sbuf.toNat + 32 := hSub 8 24 (by decide)
  have h832 : (sbuf + 8 + 32).toNat = sbuf.toNat + 40 := hSub 8 32 (by decide)
  have h840 : (sbuf + 8 + 40).toNat = sbuf.toNat + 48 := hSub 8 40 (by decide)
  have h560 : (sbuf + 56 + 0).toNat = sbuf.toNat + 56 := hSub 56 0 (by decide)
  have h568 : (sbuf + 56 + 8).toNat = sbuf.toNat + 64 := hSub 56 8 (by decide)
  have h0 : (sbuf + 0).toNat = sbuf.toNat := by rw [u64_add_0]
  repeat' rcases hw with hw | hw
  all_goals exact hIn (by omega) (by omega) hw

end Percolator.Reward.Proofs
