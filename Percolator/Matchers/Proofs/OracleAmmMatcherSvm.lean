import Percolator.Matchers.Audit.OracleAmmMatcher
import Percolator.Matchers.Proofs.SvmKit

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherSvm

Abstract `SvmState` handler lemmas and join-point-linear `ActFrame` footprints for
`Percolator.OracleAmmMatcher` (Ops 0, 2, 3, 4 + `dispatch`), with zero `Percolator.Core`
imports.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Dispatch Reduction & Low-Level Helpers -/

theorem oracleAmm_dispatch_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray}
    (hB : AgaveTxBounds c ms sg ixData) (hPos : 0 < ixData.size) :
    Percolator.OracleAmmMatcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) =
      let op := byteArrayRead ixData 0
      (if op == 0 then handleInitOracleAmm ACC_MEM_LO
       else if op == 2 then handleOracleAmmQuote ACC_MEM_LO
       else if op == 3 then handleRequestAmmExit ACC_MEM_LO
       else if op == 4 then handleCancelAmmExit ACC_MEM_LO
       else SolanaM.fail PErr.invalidInstruction)
        (serializeTx c ms sg ixData pid) := by
  unfold Percolator.OracleAmmMatcher.dispatch
  have hParse := parseIxOnly_of_bounds hB (pid := pid)
  have hLe : (1 : UInt64) ≤ UInt64.ofNat ixData.size := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [ixLen_toNat_of_bounds hB]
    exact hPos
  have hOp : (serializeTx c ms sg ixData pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ixData 0 := by
    simpa [UInt64.add_zero] using ixByte_of_bounds hB (pid := pid) (off := 0) hPos
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le,
    decide_eq_true hLe, ↓reduceIte, SolanaM.pure, loadU8, rawLoadU8, hOp]

theorem writeU16_mem_outside' {s : SvmState} {p x : Ptr} {v : UInt16}
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 2 ≤ x.toNat) :
    (s.writeU16 p v).mem x = s.mem x := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by
    have : (1 : UInt64).toNat = 1 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  unfold SvmState.writeU16 SvmState.writeU8
  simp only
  have hNe0 : x ≠ p := fun h => by
    subst h
    omega
  have hNe1 : x ≠ p + 1 := fun h => by
    have := congrArg UInt64.toNat h
    omega
  simp only [beq_eq_false_iff_ne.mpr hNe0, beq_eq_false_iff_ne.mpr hNe1,
    Bool.false_eq_true, ↓reduceIte]

theorem ammSatAdd64_le_left (a b : UInt64) : a ≤ ammSatAdd64 a b := by
  unfold ammSatAdd64
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  split
  · rename_i hLe
    have hSub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
      rw [UInt64.toNat_sub_of_le]
      · omega
      · exact UInt64.le_iff_toNat_le.mpr (by
          have hb : b.toNat < 2 ^ 64 := b.toNat_lt
          omega)
    have hALe := UInt64.le_iff_toNat_le.mp hLe
    have hb : b.toNat < 2 ^ 64 := b.toNat_lt
    exact UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  · exact UInt64.le_iff_toNat_le.mpr (by
      have ha : a.toNat < 2 ^ 64 := a.toNat_lt
      omega)

theorem findPflLegSlotLoop_readOnly (fData mid idx : UInt64) :
    ReadOnly (findPflLegSlotLoop fData mid idx) := by
  induction idx using findPflLegSlotLoop.induct fData with
  | case1 idx hi ih =>
    intro s r t h
    rw [findPflLegSlotLoop] at h
    simp only [hi, ↓reduceDIte] at h
    obtain ⟨_, _, h1, h⟩ := step_bind h
    cases h1
    obtain ⟨_, _, h2, h⟩ := step_bind h
    cases h2
    split at h
    · exact ((pure_ok_iff ..).mp h).2
    · exact ih h
  | case2 idx hi =>
    intro s r t h
    rw [findPflLegSlotLoop] at h
    simp only [hi, ↓reduceDIte] at h
    exact ((pure_ok_iff ..).mp h).2

theorem findAmmMarketSlotLoop_spec {d mid count : UInt64} (hCnt : count.toNat ≤ 8) :
    ∀ {idx : UInt64} {s post : SvmState} {res : UInt64},
    findAmmMarketSlotLoop d mid idx count s = .ok res post →
    post = s ∧
    (res < count → idx ≤ res ∧ s.readU64 (d + (AmmOff.allowedMarkets + res * 8)) = mid) := by
  intro idx
  induction idx using findAmmMarketSlotLoop.induct count with
  | case1 idx hi ih =>
    intro s post res hRun
    rw [findAmmMarketSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨v, s1, hLd, hRun⟩ := step_bind hRun
    cases hLd
    split at hRun
    · rename_i hEq
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRun
      refine ⟨rfl, fun _ => ⟨UInt64.le_refl _, beq_iff_eq.mp hEq⟩⟩
    · obtain ⟨hPost, hFound⟩ := ih hRun
      refine ⟨hPost, fun hLt => ?_⟩
      obtain ⟨hLe, hRd⟩ := hFound hLt
      have hiLt : idx.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hi
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hI1 : (idx + 1).toNat = idx.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by
          rw [h1]
          omega), h1]
      exact ⟨UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp hLe
        omega), hRd⟩
  | case2 idx hi =>
    intro s post res hRun
    rw [findAmmMarketSlotLoop] at hRun
    simp only [hi, ↓reduceDIte] at hRun
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRun
    refine ⟨rfl, fun hLt => ?_⟩
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have := UInt64.lt_iff_toNat_lt.mp hLt
    omega

theorem ammPubkeyIsZero_spec {p : Ptr} {s post : SvmState} {b : Bool}
    (hRun : ammPubkeyIsZero p s = .ok b post) :
    post = s ∧ (b = false → readPubkey s p ≠ Pubkey.zero) := by
  unfold ammPubkeyIsZero at hRun
  simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, Pure.pure, SolanaM.pure] at hRun
  cases hRun
  refine ⟨rfl, fun hF hEq => ?_⟩
  have h0 : s.readU64 p = 0 := by
    have := congrArg Pubkey.w0 hEq
    simpa [readPubkey, Pubkey.zero] using this
  have h1 : s.readU64 (p + 8) = 0 := by
    have := congrArg Pubkey.w1 hEq
    simpa [readPubkey, Pubkey.zero] using this
  have h2 : s.readU64 (p + 16) = 0 := by
    have := congrArg Pubkey.w2 hEq
    simpa [readPubkey, Pubkey.zero] using this
  have h3 : s.readU64 (p + 24) = 0 := by
    have := congrArg Pubkey.w3 hEq
    simpa [readPubkey, Pubkey.zero] using this
  simp [h0, h1, h2, h3] at hF

/-! ### 2. Join-Point-Linear `ActFrame` Footprints for `OracleAmmMatcher` -/

private theorem feed_Foot {W : Ptr → Prop} {a : AccountView} {k o f : Ptr} {ft : UInt8}
    {pin st : Bool} {age sl ts : UInt64} :
    ActFrame W 0 (parseOracleFeed a k o f ft pin st age sl ts) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  apply ActFrame.start
  case h => foot_go
  case hk => decide

theorem parseOracleFeed_spec {feed : AccountView} {ek eo ef : Ptr} {ft : UInt8}
    {pin st : Bool} {age sl ts : UInt64} {s post : SvmState} {res : UInt64 × UInt64}
    (hRun : parseOracleFeed feed ek eo ef ft pin st age sl ts s = .ok res post) :
    SymFrame (fun _ => False) s post ∧
    StackStep s post 0 ∧
    readPubkey s (keyPtr feed) = readPubkey s ek ∧
    readPubkey s (ownerPtr feed) = readPubkey s eo := by
  have ⟨hFr, hSt⟩ := of_act (feed_Foot (W := fun _ => False)) (Nat.zero_le _) hRun
  unfold parseOracleFeed at hRun
  obtain ⟨b1, s1, h1, hRun1⟩ := step_bind hRun
  have hS1 := ReadOnly.pubkeyEq' _ _ h1
  rw [hS1] at h1 hRun1
  obtain ⟨_, s2, h2, hRun2⟩ := step_bind hRun1
  have hS2 := ReadOnly.require _ _ h2
  rw [hS2] at h2 hRun2
  unfold SolanaM.require at h2
  split at h2
  · rename_i hb1
    obtain ⟨b2, s3, h3, hRun3⟩ := step_bind hRun2
    have hS3 := ReadOnly.pubkeyEq' _ _ h3
    rw [hS3] at h3 hRun3
    obtain ⟨_, _, h4, _⟩ := step_bind hRun3
    unfold SolanaM.require at h4
    split at h4
    · rename_i hb2
      subst hb1
      subst hb2
      exact ⟨hFr, hSt,
             decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h1).1.symm,
             decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h3).1.symm⟩
    · cases h4
  · cases h2

private theorem sha_frame {v n o rc : UInt64} {s t : SvmState} (nw : o.toNat + 32 ≤ 2 ^ 64)
    (e : sysSha256 v n o s = .ok rc t) : SymFrame (WSpan o 32) s t ∧ StackStep s t 0 ∧ CfgEq s t := by
  unfold sysSha256 at e
  split at e
  · cases e
  · cases e
    refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, CfgEq.writeBytes _ _ _⟩
    have hLen := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine SvmState.writeBytes_mem_outside s o _ x (hLen ▸ nw) ?_
    simp only [WSpan, not_or, hLen] at hx ⊢
    omega

private theorem verifyAdapter_Act {W : Ptr → Prop} {a : AccountView} {m : Ptr} :
    ActFrame W 144 (verifyOracleAdapterPda a m) := by
  intro s r t hr h
  unfold verifyOracleAdapterPda at h
  svm_symexec +split h
  obtain ⟨rc, s', e₁, e₂⟩ := step_bind h
  have := s.stackSp.toNat_lt
  have ⟨f, st, cfgSha⟩ := sha_frame (o := buf + 112) (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega) e₁
  have hCfg : CfgEq s s' := by
    have h17 : CfgEq s s₁₇ := by
      subst hs₁₇ hs₁₆ hs₁₅ hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      exact CfgEq.refl _
    exact h17.trans cfgSha
  svm_symexec e₂
  subst hpost
  have st' := hstack.trans st
  have hFr : SymFrame (fun _ => False) s t :=
    (hframe.trans f).weaken_below fun x hx => Or.inl (by
      have := x.toNat_lt
      revert hx
      repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
      all_goals
        intro hx
        simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
        omega)
  exact ⟨AccountFrameAuto.StepFrame.of_symexec (hFr.weaken fun _ => False.elim) st', hCfg⟩

theorem clockTs_Foot {W : Ptr → Prop} : ActFrame W 40 getClockSlotAndTs := by
  intro s r t hr e
  unfold getClockSlotAndTs at e
  obtain ⟨buf, s1, hAlloc, e⟩ := step_bind e
  unfold stackAlloc rawStackAlloc at hAlloc
  cases hAlloc
  obtain ⟨rc, s2, hClk, e⟩ := step_bind e
  unfold sysGetClock at hClk
  split at hClk
  · cases hClk
    obtain ⟨_, _, hReq, _⟩ := step_bind e
    cases hReq
  · split at hClk
    · cases hClk
    · cases hClk
      obtain ⟨_, s3, hReq, e⟩ := step_bind e
      have hS3 := ReadOnly.require _ _ hReq
      rw [hS3] at e
      simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, Pure.pure, SolanaM.pure] at e
      cases e
      have hAlign : ((40 + 7) &&& (18446744073709551608 : UInt64)) = 40 := by decide
      let buf := s.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64))
      have hSub : buf.toNat = s.stackSp.toNat - 40 := by
        show (s.stackSp - ((40 + 7) &&& (18446744073709551608 : UInt64))).toNat = s.stackSp.toNat - 40
        rw [hAlign]
        have h40 : (40 : UInt64).toNat = 40 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [h40]
          omega)), h40]
      let sBase : SvmState := { s with stackSp := buf }
      let tPost : SvmState :=
        ((((sBase.writeU64 buf s.slot).writeU64 (buf + 8) s.epochStartTimestamp).writeU64
          (buf + 16) s.epoch).writeU64 (buf + 24) s.leaderScheduleEpoch).writeU64
          (buf + 32) s.unixTimestamp
      have hSp : StackStep s tPost 40 := ⟨by
        change s.stackSp.toNat - 40 ≤ buf.toNat
        omega, by
        change buf.toNat ≤ s.stackSp.toNat
        omega⟩
      have hFr : SymFrame W s tPost := ⟨fun x hx => by
        have hNotSt : ¬ x.toNat < s.stackSp.toNat := fun h => hx (Or.inl h)
        have hOut : ∀ (off : UInt64), off.toNat + 8 ≤ 40 →
            x.toNat < (buf + off).toNat ∨ (buf + off).toNat + 8 ≤ x.toNat := by
          intro off hoff
          have hA : (buf + off).toNat = buf.toNat + off.toNat :=
            u64_add_toNat_noWrap (by
              have := s.stackSp.toNat_lt
              omega)
          omega
        have hNW : ∀ (off : UInt64), off.toNat + 8 ≤ 40 → (buf + off).toNat + 8 ≤ 2 ^ 64 := by
          intro off hoff
          have := s.stackSp.toNat_lt
          rw [u64_add_toNat_noWrap (by omega)]
          omega
        have hNW0 : buf.toNat + 8 ≤ 2 ^ 64 := by
          have := s.stackSp.toNat_lt
          omega
        have hOut0 : x.toNat < buf.toNat ∨ buf.toNat + 8 ≤ x.toNat := Or.inr (by omega)
        rw [writeU64_mem_outside (hNW 32 (by decide)) (hOut 32 (by decide)),
            writeU64_mem_outside (hNW 24 (by decide)) (hOut 24 (by decide)),
            writeU64_mem_outside (hNW 16 (by decide)) (hOut 16 (by decide)),
            writeU64_mem_outside (hNW 8 (by decide)) (hOut 8 (by decide)),
            writeU64_mem_outside hNW0 hOut0], by
        change buf.toNat ≤ s.stackSp.toNat
        omega, rfl⟩
      exact ⟨AccountFrameAuto.StepFrame.of_symexec hFr hSp, CfgEq.refl _⟩

theorem slot_rec_amm {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8) (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) :
    Rec (d + AmmOff.slotsBase) 1472 x := by
  have e : d + AmmOff.slotsBase + i * AmmOff.slotStride + c =
      (d + AmmOff.slotsBase) + (i * AmmOff.slotStride + c) := by
    simp only [UInt64.add_assoc]
  have n : (i * AmmOff.slotStride + c).toNat = 184 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)

private theorem mkt_rec_amm {d i x : Ptr} (hi : i.toNat < 8)
    (h : WSpan (d + (AmmOff.allowedMarkets + i * 8)) 8 x) :
    Rec (d + AmmOff.allowedMarkets) 64 x := by
  have e : d + (AmmOff.allowedMarkets + i * 8) = (d + AmmOff.allowedMarkets) + i * 8 := by
    simp only [UInt64.add_assoc]
  have n : (i * 8).toNat = i.toNat * 8 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)

private theorem dex_rec_amm {d x : Ptr} (h : WSpan (d + AmmOff.dex) 32 x) :
    Rec (d + AmmOff.dex) 32 x := by
  have h0 : d + AmmOff.dex = (d + AmmOff.dex) + 0 := by simp
  exact off_rec (by decide) (h0 ▸ h)

private theorem rewards_rec_amm {d c x : Ptr} {k : Nat}
    (hLo : 336 ≤ c.toNat) (hHi : c.toNat + k ≤ 384) (h : WSpan (d + c) k x) :
    Rec (d + 336) 48 x := by
  have hSub : d + c = (d + 336) + (c - 336) := by
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    have h336 : (336 : UInt64).toNat = 336 := rfl
    have hSubN : (c - 336).toNat = c.toNat - 336 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h336]
    rw [u64_add_toNat_noWrap (by
      rw [h336, hSubN]
      omega), h336, hSubN]
    omega
  have hBound : (c - 336).toNat + k ≤ 48 := by
    have h336 : (336 : UInt64).toNat = 336 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h336]
    omega
  exact off_rec hBound (hSub ▸ h)

private theorem initMarkets_slot_rec {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8)
    (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) :
    Rec (d + AmmOff.dex) 32 x ∨ Rec (d + AmmOff.allowedMarkets) 64 x ∨
      Rec (d + AmmOff.slotsBase) 1472 x :=
  Or.inr (Or.inr (slot_rec_amm hi le h))

private theorem initMarkets_mkt_rec {d i x : Ptr} (hi : i.toNat < 8)
    (h : WSpan (d + (AmmOff.allowedMarkets + i * 8)) 8 x) :
    Rec (d + AmmOff.dex) 32 x ∨ Rec (d + AmmOff.allowedMarkets) 64 x ∨
      Rec (d + AmmOff.slotsBase) 1472 x :=
  Or.inr (Or.inl (mkt_rec_amm hi h))

private theorem initMarkets_dex_rec {d x : Ptr} (h : WSpan (d + AmmOff.dex) 32 x) :
    Rec (d + AmmOff.dex) 32 x ∨ Rec (d + AmmOff.allowedMarkets) 64 x ∨
      Rec (d + AmmOff.slotsBase) 1472 x :=
  Or.inl (dex_rec_amm h)

local macro_rules | `(tactic| rec_span) => `(tactic| first
  | (with_reducible refine slot_rec_amm (by assumption) ?_
     decide)
  | (with_reducible refine initMarkets_slot_rec (by assumption) ?_
     decide)
  | with_reducible exact mkt_rec_amm (by assumption)
  | with_reducible exact initMarkets_mkt_rec (by assumption)
  | with_reducible exact dex_rec_amm
  | with_reducible exact initMarkets_dex_rec
  | (with_reducible refine rewards_rec_amm ?_ ?_
     · decide
     · decide))

theorem rewards_Foot {d : Ptr} {a f e c : UInt64} :
    ActFrame (Rec (d + 336) 48) 8 (updateAmmRewardCounters d a f e c) := by
  unfold updateAmmRewardCounters
  apply ActFrame.start
  case h => foot_go [act_mulDiv]
  case hk => decide

theorem persist_Foot {d : Ptr} {i dc a v : UInt64} {sd : UInt8} (hi : i.toNat < 8) :
    ActFrame (Rec (d + AmmOff.slotsBase) 1472) 0
      (persistAmmInvLegacy (d + AmmOff.slotsBase + i * AmmOff.slotStride) dc a v sd) := by
  unfold persistAmmInvLegacy
  apply ActFrame.start
  case h => foot_go
  case hk => decide

theorem imCap_Foot {W : Ptr → Prop} {a b c e f g : UInt64} :
    ActFrame W 16 (requireAmmImEntryCap a b c e f g) := by
  unfold requireAmmImEntryCap
  apply ActFrame.start
  case h => foot_go [act_mulDivCeil]
  case hk => decide

theorem exitOpen_Foot {W : Ptr → Prop} {d curSlot : UInt64} :
    ActFrame W 0 (requireAmmExitOpen d curSlot) := by
  unfold requireAmmExitOpen
  apply ActFrame.start
  case h => foot_go
  case hk => decide

theorem pflLoop_Foot {W : Ptr → Prop} {fData mid : UInt64} (idx : UInt64) :
    ActFrame W 0 (findPflLegSlotLoop fData mid idx) := by
  intro s r t _ h
  have hEq := findPflLegSlotLoop_readOnly fData mid idx h
  subst hEq
  exact ⟨AccountFrameAuto.StepFrame.of_symexec (SymFrame.refl W t) (StackStep.refl t 0), CfgEq.refl _⟩

theorem sumCorr_Foot {W : Ptr → Prop} {d f : Ptr} {m n : UInt64} {g sd : UInt8}
    (i acc : UInt64) : ActFrame W 0 (sumCorrGroupMmSideLoop d f m n g sd i acc) := by
  induction i, acc using sumCorrGroupMmSideLoop.induct d f m n g sd
  case case3 i acc hi =>
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    exact ActFrame.pureOp _
  all_goals
    rename_i hi _ ih
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [pflLoop_Foot 0, ih _]
    case hk => decide

theorem noDup_Foot {W : Ptr → Prop} {d m n : UInt64} (j : UInt64) :
    ActFrame W 0 (checkNoDupMarketLoop d m j n) := by
  induction j using checkNoDupMarketLoop.induct n with
  | case1 j hj ih =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [ih]
    case hk => decide
  | case2 j hj =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    exact ActFrame.pureOp _

theorem seedMinEq_Foot {d : Ptr} {lp perc : AccountView} :
    ActFrame (Rec (d + 336) 48) 0 (seedAmmMinEquity d lp perc) := by
  unfold seedAmmMinEquity
  apply ActFrame.start
  case h => foot_go
  case hk => decide

theorem initMarketsLoop_Foot {d ixPtr pKey : Ptr} {nMkts : UInt64} (hn : nMkts ≤ 8)
    (curAcc : AccountView) (idx : UInt64) :
    ActFrame (fun x => Rec (d + AmmOff.dex) 32 x ∨ Rec (d + AmmOff.allowedMarkets) 64 x ∨
        Rec (d + AmmOff.slotsBase) 1472 x)
      (144 * (nMkts.toNat - idx.toNat))
      (initAmmMarketsLoop d ixPtr pKey curAcc idx nMkts) := by
  induction curAcc, idx using initAmmMarketsLoop.induct nMkts with
  | case1 curAcc idx hi ih =>
    have hiLt : idx.toNat < nMkts.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have h8 : nMkts.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hn
    have hi8 : idx.toNat < 8 := Nat.lt_of_lt_of_le hiLt h8
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hI1 : (idx + 1).toNat = idx.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by
        rw [h1]
        omega), h1]
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [verifyAdapter_Act, noDup_Foot 0, ih _]
    case hk =>
      simp only [Nat.zero_add, hI1]
      omega
  | case2 curAcc idx hi =>
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    intro s r t _ h
    cases h
    exact ⟨AccountFrameAuto.StepFrame.of_symexec (SymFrame.refl _ _) (StackStep.refl _ _), CfgEq.refl _⟩

/-! ### 3. Abstract `SvmState` Handler Lemmas (`initOracleAmm`, `quoteOracleAmm`, `requestExit`, `cancelExit`) -/

private theorem checkAmmExitAuth_spec {ctx lpPfl lpOwner : AccountView} {progId d : Ptr}
    {s post : SvmState}
    (hRun : checkAmmExitAuth ctx lpPfl lpOwner progId s = .ok d post) :
    post = s ∧ d = dataPtr ctx ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
    s.readU32 (dataPtr ctx + AmmOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.lpPfl) ∧
    readPubkey s (ownerPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.percolatorProg) ∧
    s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
    s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr lpOwner) = readPubkey s (dataPtr lpPfl + PflOff.owner) := by
  unfold checkAmmExitAuth at hRun
  svm_symexec hRun
  exact ⟨hpost, ‹d = dataPtr ctx›, hreq, hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9⟩

theorem requestExit_svm
    {input : Ptr} {s post : SvmState} {ctx lpPfl lpOwner : Ptr}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s =
      .ok (ctx, lpPfl, lpOwner, ix, progId) s)
    (hOk : handleRequestAmmExit input s = .ok () post)
    (hCtx : ctx.toNat + 88 + 1856 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hLo : 41 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
    s.readU32 (dataPtr ctx + AmmOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.lpPfl) ∧
    readPubkey s (ownerPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.percolatorProg) ∧
    s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
    s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr lpOwner) = readPubkey s (dataPtr lpPfl + PflOff.owner) ∧
    s.readU8 (dataPtr ctx + AmmOff.paused) = 0 ∧
    s.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
    s.slot.toNat + (s.readU64 (dataPtr ctx + AmmOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    post.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = s.slot ∧
    post.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot) =
      s.slot + s.readU64 (dataPtr ctx + AmmOff.cooldownSlots) ∧
    post.readU64 (dataPtr ctx + AmmOff.lastRewardSlot) = s.slot ∧
    s.readU64 (dataPtr ctx + AmmOff.cumActiveSlots) ≤
      post.readU64 (dataPtr ctx + AmmOff.cumActiveSlots) ∧
    (∀ x : Ptr, (dataPtr ctx).toNat ≤ x.toNat → x.toNat < (dataPtr ctx).toNat + 320 →
      post.mem x = s.mem x) ∧
    MemStackOr s post (inSpanNat (dataPtr ctx) 1856) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hD88' : (dataPtr ctx).toNat = ctx.toNat + 88 := hD88
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold handleRequestAmmExit at hOk
  obtain ⟨⟨ctx', lpPfl', lpOwner', ix', progId'⟩, s0, hP, hOk⟩ := step_bind hOk
  cases hParse.symm.trans hP
  obtain ⟨d', sA, hAuth, hOk⟩ := step_bind hOk
  obtain ⟨hSA, hD', hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner⟩ :=
    checkAmmExitAuth_spec hAuth
  rw [hSA, hD'] at hOk
  obtain ⟨vP, sP1, hLdP, hOk⟩ := step_bind hOk
  cases hLdP
  obtain ⟨_, sP2, hReqP, hOk⟩ := step_bind hOk
  have hSP2 := ReadOnly.require _ _ hReqP
  rw [hSP2] at hReqP hOk
  have hPaused : s.readU8 (d + AmmOff.paused) = 0 := by
    unfold SolanaM.require at hReqP
    split at hReqP
    · rename_i hEq
      exact beq_iff_eq.mp hEq
    · cases hReqP
  obtain ⟨vE, sE1, hLdE, hOk⟩ := step_bind hOk
  cases hLdE
  obtain ⟨_, sE2, hReqE, hOk⟩ := step_bind hOk
  have hSE2 := ReadOnly.require _ _ hReqE
  rw [hSE2] at hReqE hOk
  have hExit0 : s.readU64 (d + AmmOff.exitRequestSlot) = 0 := by
    unfold SolanaM.require at hReqE
    split at hReqE
    · rename_i hEq
      exact beq_iff_eq.mp hEq
    · cases hReqE
  obtain ⟨curSlot, s₁, hClk, hOk⟩ := step_bind hOk
  have hClkRes := getClockSlot_ok_spec _ s s₁ (by omega) hSpNe hClk
  have hCurSlot : curSlot = s.slot := hClkRes.1
  subst hCurSlot
  have hClkMem := hClkRes.2.2
  have hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₁.mem x = s.mem x := by
    intro x hx
    apply hClkMem x
    intro hIn
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h40]
        omega)), h40]
    have ⟨_, hHiIn⟩ : (s.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 40).toNat + 40 := hIn
    omega
  have hD64Eq : ∀ off : UInt64, off.toNat + 8 ≤ 1856 → s₁.readU64 (d + off) = s.readU64 (d + off) := by
    intro off hoff
    apply readU64_eq_of_mem_eq
    intro k hk
    apply hClkAbove
    have hA : (d + off).toNat = d.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega), hA]
    omega
  have hCdEq := hD64Eq AmmOff.cooldownSlots (by decide)
  have hCumEq := hD64Eq AmmOff.cumActiveSlots (by decide)
  obtain ⟨cd, sC1, hLdCd, hOk⟩ := step_bind hOk
  cases hLdCd
  obtain ⟨unl, sU1, hAdd, hOk⟩ := step_bind hOk
  have ⟨hSU1, hUnlEq0, hAddNW0⟩ :
      sU1 = s₁ ∧ unl = s.slot + s₁.readU64 (d + AmmOff.cooldownSlots) ∧
      s.slot.toNat + (s₁.readU64 (d + AmmOff.cooldownSlots)).toNat < 2 ^ 64 := by
    unfold checkedAdd64 at hAdd
    obtain ⟨_, sA, hReqA, hPurA⟩ := step_bind hAdd
    have hSA := ReadOnly.require _ _ hReqA
    rw [hSA] at hReqA hPurA
    obtain ⟨hUnl', hSU1'⟩ := (pure_ok_iff ..).mp hPurA
    have hGe : s.slot + s₁.readU64 (d + AmmOff.cooldownSlots) ≥ s.slot := by
      unfold SolanaM.require at hReqA
      split at hReqA
      · rename_i hD
        exact decide_eq_true_iff.mp hD
      · cases hReqA
    have hAddN : s.slot.toNat + (s₁.readU64 (d + AmmOff.cooldownSlots)).toNat < 2 ^ 64 :=
      Classical.byContradiction fun hWrap => by
        have hSlt := s.slot.toNat_lt
        have hClt := (s₁.readU64 (d + AmmOff.cooldownSlots)).toNat_lt
        have hSum : (s.slot + s₁.readU64 (d + AmmOff.cooldownSlots)).toNat =
            s.slot.toNat + (s₁.readU64 (d + AmmOff.cooldownSlots)).toNat - 2 ^ 64 := by
          rw [UInt64.toNat_add]
          omega
        have hGeN : s.slot.toNat ≤ (s.slot + s₁.readU64 (d + AmmOff.cooldownSlots)).toNat :=
          UInt64.le_iff_toNat_le.mp hGe
        omega
    exact ⟨hSU1', hUnl', hAddN⟩
  rw [hSU1] at hOk
  obtain ⟨lastRew, sL1, hLdL, hOk⟩ := step_bind hOk
  cases hLdL
  obtain ⟨oldSlots, sO1, hLdO, hOk⟩ := step_bind hOk
  cases hLdO
  obtain ⟨_, s₂, hSt1, hOk⟩ := step_bind hOk
  cases hSt1
  obtain ⟨_, s₃, hSt2, hOk⟩ := step_bind hOk
  cases hSt2
  obtain ⟨_, s₄, hSt3, hOk⟩ := step_bind hOk
  cases hSt3
  cases hOk
  have hOff320 : (d + AmmOff.exitRequestSlot).toNat = d.toNat + 320 := by
    have : AmmOff.exitRequestSlot.toNat = 320 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff328 : (d + AmmOff.exitUnlockSlot).toNat = d.toNat + 328 := by
    have : AmmOff.exitUnlockSlot.toNat = 328 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff360 : (d + AmmOff.cumActiveSlots).toNat = d.toNat + 360 := by
    have : AmmOff.cumActiveSlots.toNat = 360 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff368 : (d + AmmOff.lastRewardSlot).toNat = d.toNat + 368 := by
    have : AmmOff.lastRewardSlot.toNat = 368 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hAddNW : s.slot.toNat + (s.readU64 (d + AmmOff.cooldownSlots)).toNat < 2 ^ 64 := by
    rw [← hCdEq]
    exact hAddNW0
  have hUnlEq : unl = s.slot + s.readU64 (d + AmmOff.cooldownSlots) := by
    rw [hUnlEq0, hCdEq]
  let dtRew := if s.slot > s₁.readU64 (d + AmmOff.lastRewardSlot)
               then s.slot - s₁.readU64 (d + AmmOff.lastRewardSlot) else 0
  let t1 := s₁.writeU64 (d + AmmOff.cumActiveSlots)
              (ammSatAdd64 (s₁.readU64 (d + AmmOff.cumActiveSlots)) dtRew)
  let t2 := t1.writeU64 (d + AmmOff.exitRequestSlot) s.slot
  let t3 := t2.writeU64 (d + AmmOff.exitUnlockSlot) unl
  let t4 := t3.writeU64 (d + AmmOff.lastRewardSlot) s.slot
  have hPostMem : ∀ x : Ptr,
      (x.toNat < d.toNat + 320 ∨ d.toNat + 336 ≤ x.toNat) →
      (x.toNat < d.toNat + 360 ∨ d.toNat + 376 ≤ x.toNat) →
      t4.mem x = s₁.mem x := by
    intro x h1 h2
    change ((((s₁.writeU64 (d + AmmOff.cumActiveSlots) _).writeU64 (d + AmmOff.exitRequestSlot) _).writeU64
      (d + AmmOff.exitUnlockSlot) _).writeU64 (d + AmmOff.lastRewardSlot) _).mem x = s₁.mem x
    rw [writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega)]
  refine ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
    hPaused, hExit0, hAddNW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : t4.readU64 (d + AmmOff.exitRequestSlot) = t2.readU64 (d + AmmOff.exitRequestSlot) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitRequestSlot) (k := m) (by omega)
      change ((t2.writeU64 (d + AmmOff.exitUnlockSlot) _).writeU64
        (d + AmmOff.lastRewardSlot) _).mem _ = t2.mem _
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same t1 (d + AmmOff.exitRequestSlot) s.slot)
  · have hEq : t4.readU64 (d + AmmOff.exitUnlockSlot) = t3.readU64 (d + AmmOff.exitUnlockSlot) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitUnlockSlot) (k := m) (by omega)
      change (t3.writeU64 (d + AmmOff.lastRewardSlot) _).mem _ = t3.mem _
      rw [writeU64_mem_outside (by omega) (by omega)]
    rw [hEq, SvmState.readU64_writeU64_same, hUnlEq]
  · exact SvmState.readU64_writeU64_same t3 (d + AmmOff.lastRewardSlot) s.slot
  · have hEq : t4.readU64 (d + AmmOff.cumActiveSlots) = t1.readU64 (d + AmmOff.cumActiveSlots) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.cumActiveSlots) (k := m) (by omega)
      change (((t1.writeU64 (d + AmmOff.exitRequestSlot) _).writeU64 (d + AmmOff.exitUnlockSlot) _).writeU64
        (d + AmmOff.lastRewardSlot) _).mem _ = t1.mem _
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    rw [hEq, SvmState.readU64_writeU64_same, hCumEq]
    exact ammSatAdd64_le_left _ _
  · intro x hxLo hxHi
    exact (hPostMem x (Or.inl (by omega)) (Or.inl (by omega))).trans (hClkAbove x (by omega))
  · intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat d 1856 x := fun h => hx (Or.inr h)
    have hOut1 : x.toNat < d.toNat + 320 ∨ d.toNat + 336 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    have hOut2 : x.toNat < d.toNat + 360 ∨ d.toNat + 376 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    exact (hPostMem x hOut1 hOut2).trans (hClkAbove x (by omega))

theorem cancelExit_svm
    {input : Ptr} {s post : SvmState} {ctx lpPfl lpOwner : Ptr}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict3 input PErr.aliasedAccounts s =
      .ok (ctx, lpPfl, lpOwner, ix, progId) s)
    (hOk : handleCancelAmmExit input s = .ok () post)
    (hCtx : ctx.toNat + 88 + 1856 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hLo : 41 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
    s.readU32 (dataPtr ctx + AmmOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.lpPfl) ∧
    readPubkey s (ownerPtr lpPfl) = readPubkey s (dataPtr ctx + AmmOff.percolatorProg) ∧
    s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
    s.readU32 (dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
    s.readU8 (lpOwner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr lpOwner) = readPubkey s (dataPtr lpPfl + PflOff.owner) ∧
    s.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) ≠ 0 ∧
    post.readU64 (dataPtr ctx + AmmOff.exitRequestSlot) = 0 ∧
    post.readU64 (dataPtr ctx + AmmOff.exitUnlockSlot) = 0 ∧
    post.readU64 (dataPtr ctx + AmmOff.startSlot) = s.slot ∧
    post.readU64 (dataPtr ctx + AmmOff.lastRewardSlot) = s.slot ∧
    (∀ x : Ptr, (dataPtr ctx).toNat ≤ x.toNat → x.toNat < (dataPtr ctx).toNat + 312 →
      post.mem x = s.mem x) ∧
    MemStackOr s post (inSpanNat (dataPtr ctx) 1856) := by
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hD88' : (dataPtr ctx).toNat = ctx.toNat + 88 := hD88
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold handleCancelAmmExit at hOk
  obtain ⟨⟨ctx', lpPfl', lpOwner', ix', progId'⟩, s0, hP, hOk⟩ := step_bind hOk
  cases hParse.symm.trans hP
  obtain ⟨d', sA, hAuth, hOk⟩ := step_bind hOk
  obtain ⟨hSA, hD', hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner⟩ :=
    checkAmmExitAuth_spec hAuth
  rw [hSA, hD'] at hOk
  obtain ⟨vE, sE1, hLdE, hOk⟩ := step_bind hOk
  cases hLdE
  obtain ⟨_, sE2, hReqE, hOk⟩ := step_bind hOk
  have hSE2 := ReadOnly.require _ _ hReqE
  rw [hSE2] at hReqE hOk
  have hExitNe : s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 := by
    unfold SolanaM.require at hReqE
    split at hReqE
    · rename_i hNe
      intro hc
      rw [hc] at hNe
      exact absurd hNe (by decide)
    · cases hReqE
  obtain ⟨curSlot, s₁, hClk, hOk⟩ := step_bind hOk
  have hClkRes := getClockSlot_ok_spec _ s s₁ (by omega) hSpNe hClk
  have hCurSlot : curSlot = s.slot := hClkRes.1
  subst hCurSlot
  have hClkMem := hClkRes.2.2
  have hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₁.mem x = s.mem x := by
    intro x hx
    apply hClkMem x
    intro hIn
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        rw [h40]
        omega)), h40]
    have ⟨_, hHiIn⟩ : (s.stackSp - 40).toNat ≤ x.toNat ∧ x.toNat < (s.stackSp - 40).toNat + 40 := hIn
    omega
  obtain ⟨_, s₂, hSt1, hOk⟩ := step_bind hOk
  cases hSt1
  obtain ⟨_, s₃, hSt2, hOk⟩ := step_bind hOk
  cases hSt2
  obtain ⟨_, s₄, hSt3, hOk⟩ := step_bind hOk
  cases hSt3
  cases hOk
  have hOff312 : (d + AmmOff.startSlot).toNat = d.toNat + 312 := by
    have : AmmOff.startSlot.toNat = 312 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff320 : (d + AmmOff.exitRequestSlot).toNat = d.toNat + 320 := by
    have : AmmOff.exitRequestSlot.toNat = 320 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff328 : (d + AmmOff.exitUnlockSlot).toNat = d.toNat + 328 := by
    have : AmmOff.exitUnlockSlot.toNat = 328 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  have hOff368 : (d + AmmOff.lastRewardSlot).toNat = d.toNat + 368 := by
    have : AmmOff.lastRewardSlot.toNat = 368 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [this]
      omega), this]
  let t1 := s₁.writeU64 (d + AmmOff.exitRequestSlot) 0
  let t2 := t1.writeU64 (d + AmmOff.exitUnlockSlot) 0
  let t3 := t2.writeU64 (d + AmmOff.startSlot) s.slot
  let t4 := t3.writeU64 (d + AmmOff.lastRewardSlot) s.slot
  have hPostMem : ∀ x : Ptr,
      (x.toNat < d.toNat + 312 ∨ d.toNat + 336 ≤ x.toNat) →
      (x.toNat < d.toNat + 368 ∨ d.toNat + 376 ≤ x.toNat) →
      t4.mem x = s₁.mem x := by
    intro x h1 h2
    change ((((s₁.writeU64 (d + AmmOff.exitRequestSlot) _).writeU64 (d + AmmOff.exitUnlockSlot) _).writeU64
      (d + AmmOff.startSlot) _).writeU64 (d + AmmOff.lastRewardSlot) _).mem x = s₁.mem x
    rw [writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega)]
  refine ⟨hWr, hOwn, hLen, hMag, hLpKey, hLpOwn, hLpLen, hLpMag, hSig, hOwner,
    hExitNe, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : t4.readU64 (d + AmmOff.exitRequestSlot) = t1.readU64 (d + AmmOff.exitRequestSlot) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitRequestSlot) (k := m) (by omega)
      change (((t1.writeU64 (d + AmmOff.exitUnlockSlot) _).writeU64 (d + AmmOff.startSlot) _).writeU64
        (d + AmmOff.lastRewardSlot) _).mem _ = t1.mem _
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same s₁ (d + AmmOff.exitRequestSlot) 0)
  · have hEq : t4.readU64 (d + AmmOff.exitUnlockSlot) = t2.readU64 (d + AmmOff.exitUnlockSlot) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitUnlockSlot) (k := m) (by omega)
      change ((t2.writeU64 (d + AmmOff.startSlot) _).writeU64
        (d + AmmOff.lastRewardSlot) _).mem _ = t2.mem _
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same t1 (d + AmmOff.exitUnlockSlot) 0)
  · have hEq : t4.readU64 (d + AmmOff.startSlot) = t3.readU64 (d + AmmOff.startSlot) := by
      apply readU64_eq_of_mem_eq
      intro m hm
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.startSlot) (k := m) (by omega)
      change (t3.writeU64 (d + AmmOff.lastRewardSlot) _).mem _ = t3.mem _
      rw [writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same t2 (d + AmmOff.startSlot) s.slot)
  · exact SvmState.readU64_writeU64_same t3 (d + AmmOff.lastRewardSlot) s.slot
  · intro x hxLo hxHi
    exact (hPostMem x (Or.inl (by omega)) (Or.inl (by omega))).trans (hClkAbove x (by omega))
  · intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat d 1856 x := fun h => hx (Or.inr h)
    have hOut1 : x.toNat < d.toNat + 312 ∨ d.toNat + 336 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    have hOut2 : x.toNat < d.toNat + 368 ∨ d.toNat + 376 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    exact (hPostMem x hOut1 hOut2).trans (hClkAbove x (by omega))

end Percolator.Matchers.Proofs
