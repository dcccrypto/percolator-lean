import Percolator.Reward.Audit.Reward
import Percolator.Reward.Proofs.RewardBurnPrep
import Percolator.Reward.Proofs.RewardFwdUtil
import Percolator.Reward.Proofs.RewardStart
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.ConstructiveCpiFwd

/-!
# Percolator.Reward.Proofs.RewardCrossPrep

Reusable forward-execution building blocks for Core-fee-funded `StartEpoch` (Op 1):
1. `cpiClaimReward_fwd`: builds the 632-byte CPI stack frame of `RewardModule.cpiClaimReward`
   (7 accounts `[dex, mkt, rewAuth, qMint, dexVault, qVault, qTokProg]`, ix `[21, claimAmt:u64]`,
   and PDA signer seeds `[TAG_REW_AUTH, cfgKey, bump]`), discharges all Agave CPI privilege/info/
   resolution guards, and executes `sysInvokeSignedC` under `CoreClaimRewardCpi` in `.committed`
   linked mode.
2. `startEpochTail_active_fwd`: steps `RewardModule.startEpochTail` on an active market
   (`mktTerminal = false`, `0 < pulled`, `minBatch ≤ roll + pulled`) to `.ok () sEnd`, proving
   exact post-state `cfg`/`epochAcc` fields and `MemStackOr` frame.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Verify.TypedRewardModuleSpecs

/-! ### 1. Generic Stack-Buffer Helpers for `cpiClaimReward` (632B Frame) -/

private theorem plain_trans {a b d : SvmState} (h1 : PlainStep a b) (h2 : PlainStep b d) :
    PlainStep a d := by
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, rfl⟩ := h2
  exact ⟨_, _, rfl⟩

private theorem add_lt632 {p : Ptr} (a : UInt64) (h : p.toNat + 632 < 2 ^ 64) (ha : a.toNat ≤ 632) :
    (p + a).toNat = p.toNat + a.toNat :=
  u64_add_toNat_noWrap (by omega)

private theorem add2_lt632 {p : Ptr} (a b : UInt64) (h : p.toNat + 632 < 2 ^ 64)
    (hab : a.toNat + b.toNat ≤ 632) :
    (p + a + b).toNat = p.toNat + a.toNat + b.toNat := by
  have ha := add_lt632 a h (by omega)
  exact (u64_add_toNat_noWrap (by omega)).trans (by omega)

private theorem writeMeta_step (p : Ptr) (acc : AccountView) (w sg : UInt8) (a : SvmState)
    (hFit : p.toNat + 16 < 2 ^ 64) :
    ∃ b, CPI.writeMeta p acc w sg a = .ok () b ∧ PlainStep a b ∧ b.stackSp = a.stackSp ∧
      (∀ x, ¬ inSpanNat p 16 x → b.mem x = a.mem x) ∧
      b.readU64 p = keyPtr acc ∧ b.mem (p + 8) = w ∧ b.mem (p + 9) = sg := by
  have hb : ∃ b, CPI.writeMeta p acc w sg a = .ok () b ∧ PlainStep a b := ⟨_, rfl, _, _, rfl⟩
  obtain ⟨b, hb, hPl⟩ := hb
  obtain ⟨hSp, _, _, _, hK, hW, hG, hOut⟩ := writeMeta_ok_spec p acc w sg a b (by omega) hb
  exact ⟨b, hb, hPl, hSp, fun x hx => hOut x (fun h10 => hx (by
    unfold inSpanNat at h10 ⊢
    omega)), hK, hW, hG⟩

private theorem writeInfo_step (p : Ptr) (acc : AccountView) (a : SvmState)
    (hFit : p.toNat + 56 < 2 ^ 64) :
    ∃ b, CPI.writeAccountInfo p acc a = .ok () b ∧ PlainStep a b ∧ b.stackSp = a.stackSp ∧
      (∀ x, ¬ inSpanNat p 56 x → b.mem x = a.mem x) ∧
      b.readU64 p = keyPtr acc ∧
      b.readU64 (p + 8) = acc + ABI.accLamportsOffset ∧
      b.readU64 (p + 16) = a.readU64 (acc + ABI.accDataLenOffset) ∧
      b.readU64 (p + 24) = dataPtr acc ∧
      b.readU64 (p + 32) = ownerPtr acc ∧
      b.mem (p + 48) = a.mem (acc + ABI.accIsSignerOffset) ∧
      b.mem (p + 49) = a.mem (acc + ABI.accIsWritableOffset) := by
  have hb : ∃ b, CPI.writeAccountInfo p acc a = .ok () b ∧ PlainStep a b := ⟨_, rfl, _, _, rfl⟩
  obtain ⟨b, hb, hPl⟩ := hb
  obtain ⟨hSp, _, _, _, hK, hL, hDL, hDP, hOP, hSg, hWr, hOut⟩ :=
    writeAccountInfo_ok_spec p acc a b (by omega) hb
  exact ⟨b, hb, hPl, hSp, fun x hx => hOut x (fun h51 => hx (by
    unfold inSpanNat at h51 ⊢
    omega)), hK, hL, hDL, hDP, hOP, hSg, hWr⟩

private theorem read64_agree {m1 m2 : UInt64 → UInt8} {p : Ptr}
    (hFit : p.toNat + 8 < 2 ^ 64)
    (hEq : ∀ x, inSpanNat p 8 x → m1 x = m2 x) :
    memReadU64 m1 p = memReadU64 m2 p := by
  have h1 : ({ mem := m1 } : SvmState).readU64 p = ({ mem := m2 } : SvmState).readU64 p :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by
      unfold inSpan at hx
      unfold inSpanNat
      exact hx)
  exact h1

private theorem accHdr_eq_of_above {m1 m2 : UInt64 → UInt8} {acc : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hHi : acc.toNat + 88 < 2 ^ 64)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → m1 x = m2 x) :
    memReadU64 m1 (acc + ABI.accDataLenOffset) = memReadU64 m2 (acc + ABI.accDataLenOffset) ∧
    m1 (acc + ABI.accIsSignerOffset) = m2 (acc + ABI.accIsSignerOffset) ∧
    m1 (acc + ABI.accIsWritableOffset) = m2 (acc + ABI.accIsWritableOffset) := by
  have hStAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hAt (o : UInt64) (ho : o.toNat + 8 ≤ 88) :
      memReadU64 m1 (acc + o) = memReadU64 m2 (acc + o) := by
    have hAdd := u64_add_toNat_noWrap (a := acc) (b := o) (by omega)
    apply read64_agree (by omega)
    intro x hx
    unfold inSpanNat at hx
    exact hAbove x (by omega)
  have hByte (o : UInt64) (ho : o.toNat < 88) : m1 (acc + o) = m2 (acc + o) := by
    have hAdd := u64_add_toNat_noWrap (a := acc) (b := o) (by omega)
    exact hAbove (acc + o) (by omega)
  exact ⟨hAt ABI.accDataLenOffset (by decide),
    hByte ABI.accIsSignerOffset (by decide), hByte ABI.accIsWritableOffset (by decide)⟩

/-- Build the 632-byte CPI stack frame for `cpiClaimReward` up to `sysInvokeSignedC`, returning
    the post-build state `sBuf` and exact decoded `CpiInvocation` facts. -/
theorem cpiClaimReward_build_prefix
    {percProg dex mkt rewAuth qMint dexVault qVault qTokProg cfg : AccountView}
    {accs7Ptr claimAmt : UInt64} {bump : UInt8} {s : SvmState}
    (hA0 : s.readU64 accs7Ptr = dex) (hA1 : s.readU64 (accs7Ptr + 8) = mkt)
    (hA2 : s.readU64 (accs7Ptr + 16) = rewAuth) (hA3 : s.readU64 (accs7Ptr + 24) = qMint)
    (hA4 : s.readU64 (accs7Ptr + 32) = dexVault) (hA5 : s.readU64 (accs7Ptr + 40) = qVault)
    (hA6 : s.readU64 (accs7Ptr + 48) = qTokProg)
    (hLo : ACC_MEM_LO.toNat ≤ dex.toNat ∧ ACC_MEM_LO.toNat ≤ mkt.toNat ∧
      ACC_MEM_LO.toNat ≤ rewAuth.toNat ∧ ACC_MEM_LO.toNat ≤ qMint.toNat ∧
      ACC_MEM_LO.toNat ≤ dexVault.toNat ∧ ACC_MEM_LO.toNat ≤ qVault.toNat ∧
      ACC_MEM_LO.toNat ≤ qTokProg.toNat)
    (hHi : dex.toNat + 88 < 2 ^ 64 ∧ mkt.toNat + 88 < 2 ^ 64 ∧
      rewAuth.toNat + 88 < 2 ^ 64 ∧ qMint.toNat + 88 < 2 ^ 64 ∧
      dexVault.toNat + 88 < 2 ^ 64 ∧ qVault.toNat + 88 < 2 ^ 64 ∧
      qTokProg.toNat + 88 < 2 ^ 64)
    (hRoom : StackRoom s 633) :
    let buf := s.stackSp - 632
    ∃ sBuf,
      (∀ k : SvmState → SvmStep Unit,
        k sBuf = (do
          let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 56) 1
          SolanaM.require (rc == 0) rc) sBuf →
        cpiClaimReward percProg accs7Ptr claimAmt (keyPtr cfg) bump s = k sBuf) ∧
      PlainStep s sBuf ∧ sBuf.stackSp = buf ∧
      (∀ x, ¬ inSpanNat buf 632 x → sBuf.mem x = s.mem x) ∧
      sBuf.readU64 buf = keyPtr percProg ∧
      sBuf.readU64 (buf + 8) = buf + 40 ∧ sBuf.readU64 (buf + 16) = 7 ∧
      sBuf.readU64 (buf + 24) = buf + 544 ∧ sBuf.readU64 (buf + 32) = 9 ∧
      sBuf.mem (buf + 544) = IxOp.claimReward ∧ sBuf.readU64 (buf + 544 + 1) = claimAmt ∧
      (sBuf.readU64 (buf + 40) = keyPtr dex ∧ sBuf.mem (buf + 40 + 8) = 1 ∧ sBuf.mem (buf + 40 + 9) = 0) ∧
      (sBuf.readU64 (buf + 40 + 16) = keyPtr mkt ∧ sBuf.mem (buf + 40 + 24) = 1 ∧ sBuf.mem (buf + 40 + 25) = 0) ∧
      (sBuf.readU64 (buf + 40 + 32) = keyPtr rewAuth ∧ sBuf.mem (buf + 40 + 40) = 0 ∧ sBuf.mem (buf + 40 + 41) = 1) ∧
      (sBuf.readU64 (buf + 40 + 48) = keyPtr qMint ∧ sBuf.mem (buf + 40 + 56) = 0 ∧ sBuf.mem (buf + 40 + 57) = 0) ∧
      (sBuf.readU64 (buf + 40 + 64) = keyPtr dexVault ∧ sBuf.mem (buf + 40 + 72) = 1 ∧ sBuf.mem (buf + 40 + 73) = 0) ∧
      (sBuf.readU64 (buf + 40 + 80) = keyPtr qVault ∧ sBuf.mem (buf + 40 + 88) = 1 ∧ sBuf.mem (buf + 40 + 89) = 0) ∧
      (sBuf.readU64 (buf + 40 + 96) = keyPtr qTokProg ∧ sBuf.mem (buf + 40 + 104) = 0 ∧ sBuf.mem (buf + 40 + 105) = 0) ∧
      decodeCpiInfos sBuf.mem (buf + 152) 7 =
        [ { infoPtr := buf + 152, keyPtr := keyPtr dex, lamportsPtr := dex + ABI.accLamportsOffset,
            dataLen := s.readU64 (dex + ABI.accDataLenOffset), dataPtr := dataPtr dex,
            ownerPtr := ownerPtr dex,
            isSigner := s.mem (dex + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (dex + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 56, keyPtr := keyPtr mkt, lamportsPtr := mkt + ABI.accLamportsOffset,
            dataLen := s.readU64 (mkt + ABI.accDataLenOffset), dataPtr := dataPtr mkt,
            ownerPtr := ownerPtr mkt,
            isSigner := s.mem (mkt + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (mkt + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 112, keyPtr := keyPtr rewAuth, lamportsPtr := rewAuth + ABI.accLamportsOffset,
            dataLen := s.readU64 (rewAuth + ABI.accDataLenOffset), dataPtr := dataPtr rewAuth,
            ownerPtr := ownerPtr rewAuth,
            isSigner := s.mem (rewAuth + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (rewAuth + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 168, keyPtr := keyPtr qMint, lamportsPtr := qMint + ABI.accLamportsOffset,
            dataLen := s.readU64 (qMint + ABI.accDataLenOffset), dataPtr := dataPtr qMint,
            ownerPtr := ownerPtr qMint,
            isSigner := s.mem (qMint + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (qMint + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 224, keyPtr := keyPtr dexVault, lamportsPtr := dexVault + ABI.accLamportsOffset,
            dataLen := s.readU64 (dexVault + ABI.accDataLenOffset), dataPtr := dataPtr dexVault,
            ownerPtr := ownerPtr dexVault,
            isSigner := s.mem (dexVault + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (dexVault + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 280, keyPtr := keyPtr qVault, lamportsPtr := qVault + ABI.accLamportsOffset,
            dataLen := s.readU64 (qVault + ABI.accDataLenOffset), dataPtr := dataPtr qVault,
            ownerPtr := ownerPtr qVault,
            isSigner := s.mem (qVault + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (qVault + ABI.accIsWritableOffset) != 0 },
          { infoPtr := buf + 152 + 336, keyPtr := keyPtr qTokProg, lamportsPtr := qTokProg + ABI.accLamportsOffset,
            dataLen := s.readU64 (qTokProg + ABI.accDataLenOffset), dataPtr := dataPtr qTokProg,
            ownerPtr := ownerPtr qTokProg,
            isSigner := s.mem (qTokProg + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (qTokProg + ABI.accIsWritableOffset) != 0 } ] ∧
      sBuf.readU32 (buf + 560) = TAG_REW_AUTH ∧ sBuf.mem (buf + 560 + 4) = bump ∧
      sBuf.readU64 (buf + 560 + 8 + 0) = buf + 560 ∧ sBuf.readU64 (buf + 560 + 8 + 8) = 4 ∧
      sBuf.readU64 (buf + 560 + 8 + 16) = keyPtr cfg ∧ sBuf.readU64 (buf + 560 + 8 + 24) = 32 ∧
      sBuf.readU64 (buf + 560 + 8 + 32) = buf + 560 + 4 ∧ sBuf.readU64 (buf + 560 + 8 + 40) = 1 ∧
      sBuf.readU64 (buf + 560 + 56 + 0) = buf + 560 + 8 ∧ sBuf.readU64 (buf + 560 + 56 + 8) = 3 := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  have hBufN : (s.stackSp - 632).toNat = s.stackSp.toNat - 632 :=
    u64_sub_toNat_noWrap (by
      change 632 ≤ s.stackSp.toNat
      omega)
  generalize hBufDef : s.stackSp - 632 = buf at hBufN ⊢
  have hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat := by omega
  have hBufLim : buf.toNat + 632 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hAlloc : stackAlloc 632 s = .ok buf { s with stackSp := buf } := by
    unfold stackAlloc rawStackAlloc
    simp [hBufDef]
  let s0 : SvmState := { s with stackSp := buf }
  let s1 : SvmState := s0.writeU8 (buf + 544) IxOp.claimReward
  let s2 : SvmState := s1.writeU64 (buf + 544 + 1) claimAmt
  have hOff (a b : UInt64) (aN bN : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN) (h : aN + bN ≤ 632) :
      (buf + a + b).toNat = buf.toNat + aN + bN := by
    have h1 := add2_lt632 a b hBufLim (by omega)
    omega
  have hOff1 (a : UInt64) (aN : Nat) (hA : a.toNat = aN) (h : aN ≤ 632) :
      (buf + a).toNat = buf.toNat + aN := by
    have h1 := add_lt632 a hBufLim (by omega)
    omega
  have hData544 : (buf + 544).toNat = buf.toNat + 544 := hOff1 544 544 rfl (by decide)
  have hData545 : (buf + 544 + 1).toNat = buf.toNat + 545 := hOff 544 1 544 1 rfl rfl (by decide)
  have hS2Out : ∀ x, ¬ inSpanNat (buf + 544) 9 x → s2.mem x = s.mem x := by
    intro x hx
    unfold inSpanNat at hx
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have hOut64 : ¬ inSpan (buf + 544 + 1) 8 x := fun hs => hx (by
      unfold inSpan at hs
      omega)
    have hNe0 : x ≠ buf + 544 := fun he => hx (by
      subst he
      omega)
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) hOut64).trans
      (mem_writeU8_ne _ _ _ _ hNe0)
  have hS2D0 : s2.mem (buf + 544) = IxOp.claimReward := by
    have hOut64 : ¬ inSpan (buf + 544 + 1) 8 (buf + 544) := by
      unfold inSpan
      omega
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) hOut64]
    simp [s1, SvmState.writeU8]
  have hS2D1 : s2.readU64 (buf + 544 + 1) = claimAmt := SvmState.readU64_writeU64_same _ _ _
  have hPl02 : PlainStep s s2 := ⟨_, _, rfl⟩
  have hNotSpan2 (a b : UInt64) (aN bN w : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN)
      (hab : aN + bN + w ≤ 632) (x : Ptr)
      (hOut : x.toNat < buf.toNat + aN + bN ∨ buf.toNat + aN + bN + w ≤ x.toNat) :
      ¬ inSpanNat (buf + a + b) w x := by
    intro hIn
    unfold inSpanNat at hIn
    have hAB := hOff a b aN bN hA hB (by omega)
    omega
  have hAddAssoc (a b d c : UInt64) (hbd : b + d = c)
      (hab : a.toNat + b.toNat + d.toNat ≤ 632) :
      buf + a + b + d = buf + a + c := by
    rw [← hbd]
    apply UInt64.toNat_inj.mp
    have hAB := add2_lt632 a b hBufLim (by omega)
    have hBD : (b + d).toNat = b.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    rw [u64_add_toNat_noWrap (by omega), hAB, add2_lt632 a (b + d) hBufLim (by omega), hBD]
    omega
  obtain ⟨m0, hm0, hPm0, hSm0, hOm0, hK0, hW0, hG0⟩ :=
    writeMeta_step (buf + 40) dex 1 0 s2 (by
      rw [hOff1 40 40 rfl (by decide)]
      omega)
  obtain ⟨m1, hm1, hPm1, hSm1, hOm1, hK1, hW1, hG1⟩ :=
    writeMeta_step (buf + 40 + 16) mkt 1 0 m0 (by
      rw [hOff 40 16 40 16 rfl rfl (by decide)]
      omega)
  obtain ⟨m2, hm2, hPm2, hSm2, hOm2, hK2, hW2, hG2⟩ :=
    writeMeta_step (buf + 40 + 32) rewAuth 0 1 m1 (by
      rw [hOff 40 32 40 32 rfl rfl (by decide)]
      omega)
  obtain ⟨m3, hm3, hPm3, hSm3, hOm3, hK3, hW3, hG3⟩ :=
    writeMeta_step (buf + 40 + 48) qMint 0 0 m2 (by
      rw [hOff 40 48 40 48 rfl rfl (by decide)]
      omega)
  obtain ⟨m4, hm4, hPm4, hSm4, hOm4, hK4, hW4, hG4⟩ :=
    writeMeta_step (buf + 40 + 64) dexVault 1 0 m3 (by
      rw [hOff 40 64 40 64 rfl rfl (by decide)]
      omega)
  obtain ⟨m5, hm5, hPm5, hSm5, hOm5, hK5, hW5, hG5⟩ :=
    writeMeta_step (buf + 40 + 80) qVault 1 0 m4 (by
      rw [hOff 40 80 40 80 rfl rfl (by decide)]
      omega)
  obtain ⟨m6, hm6, hPm6, hSm6, hOm6, hK6, hW6, hG6⟩ :=
    writeMeta_step (buf + 40 + 96) qTokProg 0 0 m5 (by
      rw [hOff 40 96 40 96 rfl rfl (by decide)]
      omega)
  obtain ⟨f0, hf0, hPf0, hSf0, hOf0, hFK0, hFL0, hFDL0, hFDP0, hFO0, hFS0, hFW0⟩ :=
    writeInfo_step (buf + 152) dex m6 (by
      rw [hOff1 152 152 rfl (by decide)]
      omega)
  obtain ⟨f1, hf1, hPf1, hSf1, hOf1, hFK1, hFL1, hFDL1, hFDP1, hFO1, hFS1, hFW1⟩ :=
    writeInfo_step (buf + 152 + 56) mkt f0 (by
      rw [hOff 152 56 152 56 rfl rfl (by decide)]
      omega)
  obtain ⟨f2, hf2, hPf2, hSf2, hOf2, hFK2, hFL2, hFDL2, hFDP2, hFO2, hFS2, hFW2⟩ :=
    writeInfo_step (buf + 152 + 112) rewAuth f1 (by
      rw [hOff 152 112 152 112 rfl rfl (by decide)]
      omega)
  obtain ⟨f3, hf3, hPf3, hSf3, hOf3, hFK3, hFL3, hFDL3, hFDP3, hFO3, hFS3, hFW3⟩ :=
    writeInfo_step (buf + 152 + 168) qMint f2 (by
      rw [hOff 152 168 152 168 rfl rfl (by decide)]
      omega)
  obtain ⟨f4, hf4, hPf4, hSf4, hOf4, hFK4, hFL4, hFDL4, hFDP4, hFO4, hFS4, hFW4⟩ :=
    writeInfo_step (buf + 152 + 224) dexVault f3 (by
      rw [hOff 152 224 152 224 rfl rfl (by decide)]
      omega)
  obtain ⟨f5, hf5, hPf5, hSf5, hOf5, hFK5, hFL5, hFDL5, hFDP5, hFO5, hFS5, hFW5⟩ :=
    writeInfo_step (buf + 152 + 280) qVault f4 (by
      rw [hOff 152 280 152 280 rfl rfl (by decide)]
      omega)
  obtain ⟨f6, hf6, hPf6, hSf6, hOf6, hFK6, hFL6, hFDL6, hFDP6, hFO6, hFS6, hFW6⟩ :=
    writeInfo_step (buf + 152 + 336) qTokProg f5 (by
      rw [hOff 152 336 152 336 rfl rfl (by decide)]
      omega)
  have hsi0 : ∃ si, CPI.writeInstruction buf (keyPtr percProg) (buf + 40) 7 (buf + 544) 9 f6 = .ok () si ∧
      PlainStep f6 si := ⟨_, rfl, _, _, rfl⟩
  obtain ⟨si, hsi, hPsi⟩ := hsi0
  obtain ⟨hSpI, _, _, _, hI0, hI1, hI2, hI3, hI4, hOutI⟩ :=
    writeInstruction_ok_spec buf (keyPtr percProg) (buf + 40) 7 (buf + 544) 9 f6 si (by omega) hsi
  obtain ⟨sBuf, hSeeds, hPSeeds, hSpBuf, hOutSeeds, hTag, hBump,
    hSe0, hSe1, hSe2, hSe3, hSe4, hSe5, hSg0, hSg1⟩ :=
    writeRewPdaSeeds_fwd (buf + 560) (keyPtr cfg) bump si (by
      rw [hOff1 560 560 rfl (by decide)]
      omega)
  have hBufOff (a : UInt64) (w : Nat) (h : a.toNat + w ≤ 632) (x : Ptr) (hx : ¬ inSpanNat buf 632 x) :
      ¬ inSpanNat (buf + a) w x := by
    intro hIn
    unfold inSpanNat at hx hIn
    have hA := add_lt632 a hBufLim (by omega)
    omega
  have hBufOff2 (a b : UInt64) (w : Nat) (h : a.toNat + b.toNat + w ≤ 632) (x : Ptr) (hx : ¬ inSpanNat buf 632 x) :
      ¬ inSpanNat (buf + a + b) w x := by
    intro hIn
    unfold inSpanNat at hx hIn
    have hAB := add2_lt632 a b hBufLim (by omega)
    omega
  have hOutM6 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : m6.mem x = s.mem x := by
    rw [hOm6 x (hBufOff2 40 96 16 (by decide) x hx),
        hOm5 x (hBufOff2 40 80 16 (by decide) x hx),
        hOm4 x (hBufOff2 40 64 16 (by decide) x hx),
        hOm3 x (hBufOff2 40 48 16 (by decide) x hx),
        hOm2 x (hBufOff2 40 32 16 (by decide) x hx),
        hOm1 x (hBufOff2 40 16 16 (by decide) x hx),
        hOm0 x (hBufOff 40 16 (by decide) x hx),
        hS2Out x (hBufOff 544 9 (by decide) x hx)]
  have hOutF0 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f0.mem x = s.mem x :=
    (hOf0 x (hBufOff 152 56 (by decide) x hx)).trans (hOutM6 x hx)
  have hOutF1 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f1.mem x = s.mem x :=
    (hOf1 x (hBufOff2 152 56 56 (by decide) x hx)).trans (hOutF0 x hx)
  have hOutF2 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f2.mem x = s.mem x :=
    (hOf2 x (hBufOff2 152 112 56 (by decide) x hx)).trans (hOutF1 x hx)
  have hOutF3 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f3.mem x = s.mem x :=
    (hOf3 x (hBufOff2 152 168 56 (by decide) x hx)).trans (hOutF2 x hx)
  have hOutF4 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f4.mem x = s.mem x :=
    (hOf4 x (hBufOff2 152 224 56 (by decide) x hx)).trans (hOutF3 x hx)
  have hOutF5 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f5.mem x = s.mem x :=
    (hOf5 x (hBufOff2 152 280 56 (by decide) x hx)).trans (hOutF4 x hx)
  have hOutF6 (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : f6.mem x = s.mem x :=
    (hOf6 x (hBufOff2 152 336 56 (by decide) x hx)).trans (hOutF5 x hx)
  have hOutAll (x : Ptr) (hx : ¬ inSpanNat buf 632 x) : sBuf.mem x = s.mem x :=
    (hOutSeeds x (hBufOff 560 72 (by decide) x hx)).trans
      ((hOutI x (by
        intro hIn
        unfold inSpanNat at hx hIn
        omega)).trans (hOutF6 x hx))
  -- Disjointness preservation helper: bytes in `[buf + a, buf + a + w)` survive subsequent writes
  have hPres (a w : Nat) (hLoA : 40 ≤ a) (hHiA : a + w ≤ 553) (x : Ptr)
      (hx : buf.toNat + a ≤ x.toNat ∧ x.toNat < buf.toNat + a + w) :
      sBuf.mem x = f6.mem x := by
    have hN1 : ¬ inSpanNat (buf + 560) 72 x := by
      unfold inSpanNat
      rw [hOff1 560 560 rfl (by decide)]
      omega
    have hN2 : ¬ inSpanNat buf 40 x := by
      unfold inSpanNat
      omega
    exact (hOutSeeds x hN1).trans (hOutI x hN2)
  have hPresF (a w : Nat) (hLoA : 40 ≤ a) (hHiA : a + w ≤ 152) (x : Ptr)
      (hx : buf.toNat + a ≤ x.toNat ∧ x.toNat < buf.toNat + a + w) :
      f6.mem x = m6.mem x := by
    have hAt (b : UInt64) (hb : b.toNat + 56 ≤ 632) (hb1 : 152 ≤ b.toNat) : ¬ inSpanNat (buf + b) 56 x := by
      unfold inSpanNat
      have hB := add_lt632 b hBufLim (by omega)
      omega
    have hAt2 (b : UInt64) (hb : 152 + b.toNat + 56 ≤ 632) : ¬ inSpanNat (buf + 152 + b) 56 x := by
      unfold inSpanNat
      have hB := add2_lt632 152 b hBufLim (by
        change 152 + b.toNat ≤ 632
        omega)
      change (buf + 152 + b).toNat = buf.toNat + 152 + b.toNat at hB
      omega
    rw [hOf6 x (hAt2 336 (by decide)), hOf5 x (hAt2 280 (by decide)),
        hOf4 x (hAt2 224 (by decide)), hOf3 x (hAt2 168 (by decide)),
        hOf2 x (hAt2 112 (by decide)), hOf1 x (hAt2 56 (by decide)),
        hOf0 x (hAt 152 (by decide) (by decide))]
  have hPresData (x : Ptr) (hx : buf.toNat + 544 ≤ x.toNat ∧ x.toNat < buf.toNat + 553) :
      sBuf.mem x = s2.mem x := by
    rw [hPres 544 9 (by decide) (by decide) x hx]
    have hAt2 (a b : UInt64) (w : Nat) (hab : a.toNat + b.toNat + w ≤ 544) :
        ¬ inSpanNat (buf + a + b) w x := by
      unfold inSpanNat
      have hAB := add2_lt632 a b hBufLim (by omega)
      omega
    have hAt1 (a : UInt64) (w : Nat) (ha : a.toNat + w ≤ 544) : ¬ inSpanNat (buf + a) w x := by
      unfold inSpanNat
      have hA := add_lt632 a hBufLim (by omega)
      omega
    rw [hOf6 x (hAt2 152 336 56 (by decide)), hOf5 x (hAt2 152 280 56 (by decide)),
        hOf4 x (hAt2 152 224 56 (by decide)), hOf3 x (hAt2 152 168 56 (by decide)),
        hOf2 x (hAt2 152 112 56 (by decide)), hOf1 x (hAt2 152 56 56 (by decide)),
        hOf0 x (hAt1 152 56 (by decide)),
        hOm6 x (hAt2 40 96 16 (by decide)), hOm5 x (hAt2 40 80 16 (by decide)),
        hOm4 x (hAt2 40 64 16 (by decide)), hOm3 x (hAt2 40 48 16 (by decide)),
        hOm2 x (hAt2 40 32 16 (by decide)), hOm1 x (hAt2 40 16 16 (by decide)),
        hOm0 x (hAt1 40 16 (by decide))]
  have hMetaEq (j : Nat) (hj : j < 7) (x : Ptr)
      (hx : buf.toNat + 40 + j * 16 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + j * 16 + 16) :
      sBuf.mem x = m6.mem x :=
    (hPres (40 + j * 16) 16 (by omega) (by omega) x (by omega)).trans
      (hPresF (40 + j * 16) 16 (by omega) (by omega) x (by omega))
  have hInfoKeep (p : Ptr) (a : Nat) (ha1 : 152 ≤ a) (ha2 : a + 56 ≤ 544) (hp : p.toNat = buf.toNat + a)
      {mMid : SvmState} (hEqMid : ∀ x, buf.toNat + a ≤ x.toNat ∧ x.toNat < buf.toNat + a + 56 →
        f6.mem x = mMid.mem x)
      {acc : AccountView} {stPre : SvmState}
      (hPreAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → stPre.mem x = s.mem x)
      (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccHi : acc.toNat + 88 < 2 ^ 64)
      (h0 : mMid.readU64 p = keyPtr acc)
      (h1 : mMid.readU64 (p + 8) = acc + ABI.accLamportsOffset)
      (h2 : mMid.readU64 (p + 16) = stPre.readU64 (acc + ABI.accDataLenOffset))
      (h3 : mMid.readU64 (p + 24) = dataPtr acc)
      (h4 : mMid.readU64 (p + 32) = ownerPtr acc)
      (h6 : mMid.mem (p + 48) = stPre.mem (acc + ABI.accIsSignerOffset))
      (h7 : mMid.mem (p + 49) = stPre.mem (acc + ABI.accIsWritableOffset)) :
      ({ infoPtr := p, keyPtr := memReadU64 sBuf.mem p, lamportsPtr := memReadU64 sBuf.mem (p + 8),
         dataLen := memReadU64 sBuf.mem (p + 16), dataPtr := memReadU64 sBuf.mem (p + 24),
         ownerPtr := memReadU64 sBuf.mem (p + 32),
         isSigner := sBuf.mem (p + 48) != 0, isWritable := sBuf.mem (p + 49) != 0 } : CpiAccountInfo) =
        { infoPtr := p, keyPtr := keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
          dataLen := s.readU64 (acc + ABI.accDataLenOffset), dataPtr := dataPtr acc,
          ownerPtr := ownerPtr acc,
          isSigner := s.mem (acc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (acc + ABI.accIsWritableOffset) != 0 } := by
    have hEq (x : Ptr) (hx : inSpanNat p 56 x) : sBuf.mem x = mMid.mem x := by
      unfold inSpanNat at hx
      exact (hPres a 56 (by omega) (by omega) x (by omega)).trans (hEqMid x (by omega))
    have hR64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) :
        memReadU64 sBuf.mem (p + o) = mMid.readU64 (p + o) := by
      have hAdd := u64_add_toNat_noWrap (a := p) (b := o) (by omega)
      apply read64_agree (by omega)
      intro x hx
      apply hEq
      unfold inSpanNat at hx ⊢
      omega
    have hR8 (o : UInt64) (ho : o.toNat < 56) : sBuf.mem (p + o) = mMid.mem (p + o) := by
      have hAdd := u64_add_toNat_noWrap (a := p) (b := o) (by omega)
      apply hEq
      unfold inSpanNat
      omega
    have hHdr := accHdr_eq_of_above hAccLo hAccHi hPreAbove
    have hR0 := hR64 0 (by decide)
    rw [UInt64.add_zero] at hR0
    rw [hR0, h0, hR64 8 (by decide), h1, hR64 16 (by decide), h2,
        ← memReadU64_eq_readU64, hHdr.1, memReadU64_eq_readU64,
        hR64 24 (by decide), h3, hR64 32 (by decide), h4,
        hR8 48 (by decide), h6, hHdr.2.1, hR8 49 (by decide), h7, hHdr.2.2]
  have hAbove (st : SvmState) (h : ∀ x, ¬ inSpanNat buf 632 x → st.mem x = s.mem x) :
      ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → st.mem x = s.mem x := fun x hx =>
    h x (fun hIn => by
      unfold inSpanNat at hIn
      omega)
  have hMetaSurv (j : Nat) (hj : j < 7) {mJ : SvmState}
      (hEqJ : ∀ x, buf.toNat + 40 + j * 16 ≤ x.toNat ∧ x.toNat < buf.toNat + 40 + j * 16 + 16 →
        m6.mem x = mJ.mem x)
      {p : Ptr} (hp : p.toNat = buf.toNat + 40 + j * 16) {acc : AccountView} {w sg : UInt8}
      (hK : mJ.readU64 p = keyPtr acc) (hW : mJ.mem (p + 8) = w) (hG : mJ.mem (p + 9) = sg) :
      sBuf.readU64 p = keyPtr acc ∧ sBuf.mem (p + 8) = w ∧ sBuf.mem (p + 9) = sg := by
    have hEq (x : Ptr) (hx : inSpanNat p 16 x) : sBuf.mem x = mJ.mem x := by
      unfold inSpanNat at hx
      exact (hMetaEq j hj x (by omega)).trans (hEqJ x (by omega))
    have h8N : (8 : UInt64).toNat = 8 := rfl
    have h9N : (9 : UInt64).toNat = 9 := rfl
    refine ⟨?_, ?_, ?_⟩
    · exact (read64_agree (by omega) fun x hx => hEq x (by
        unfold inSpanNat at hx ⊢
        omega)).trans hK
    · have hA8 := u64_add_toNat_noWrap (a := p) (b := 8) (by omega)
      exact (hEq (p + 8) (by
        unfold inSpanNat
        omega)).trans hW
    · have hA9 := u64_add_toNat_noWrap (a := p) (b := 9) (by omega)
      exact (hEq (p + 9) (by
        unfold inSpanNat
        omega)).trans hG
  have hInstRead (o : UInt64) (ho : o.toNat + 8 ≤ 40) : sBuf.readU64 (buf + o) = si.readU64 (buf + o) := by
    have hAdd := u64_add_toNat_noWrap (a := buf) (b := o) (by omega)
    apply read64_agree (by omega)
    intro x hx
    apply hOutSeeds
    unfold inSpanNat at hx ⊢
    rw [hOff1 560 560 rfl (by decide)]
    omega
  have hStoreD0 : storeU8 (buf + 544) 0 IxOp.claimReward s0 = .ok () s1 := by
    unfold storeU8 rawStoreU8
    rw [UInt64.add_zero]
  have hStoreD1 : storeU64 (buf + 544) 1 claimAmt s1 = .ok () s2 := rfl
  have hPlAll : PlainStep s sBuf :=
    plain_trans hPl02 (plain_trans hPm0 (plain_trans hPm1 (plain_trans hPm2 (plain_trans hPm3
      (plain_trans hPm4 (plain_trans hPm5 (plain_trans hPm6 (plain_trans hPf0 (plain_trans hPf1
        (plain_trans hPf2 (plain_trans hPf3 (plain_trans hPf4 (plain_trans hPf5
          (plain_trans hPf6 (plain_trans hPsi hPSeeds)))))))))))))))
  have hSpAll : sBuf.stackSp = buf :=
    hSpBuf.trans (hSpI.trans (hSf6.trans (hSf5.trans (hSf4.trans (hSf3.trans (hSf2.trans
      (hSf1.trans (hSf0.trans (hSm6.trans (hSm5.trans (hSm4.trans (hSm3.trans (hSm2.trans
        (hSm1.trans hSm0))))))))))))))
  refine ⟨sBuf, ?_, hPlAll, hSpAll, hOutAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTag, hBump, hSe0, hSe1, hSe2, hSe3, hSe4, hSe5, hSg0, hSg1⟩
  · intro k hk
    unfold cpiClaimReward
    rw [bind_ok (fwd_loadU64 accs7Ptr 0 s).run, UInt64.add_zero, hA0,
        bind_ok (fwd_loadU64 accs7Ptr 8 s).run, hA1,
        bind_ok (fwd_loadU64 accs7Ptr 16 s).run, hA2,
        bind_ok (fwd_loadU64 accs7Ptr 24 s).run, hA3,
        bind_ok (fwd_loadU64 accs7Ptr 32 s).run, hA4,
        bind_ok (fwd_loadU64 accs7Ptr 40 s).run, hA5,
        bind_ok (fwd_loadU64 accs7Ptr 48 s).run, hA6,
        bind_ok hAlloc,
        bind_ok hStoreD0,
        bind_ok hStoreD1,
        bind_ok hm0, bind_ok hm1, bind_ok hm2, bind_ok hm3, bind_ok hm4, bind_ok hm5, bind_ok hm6,
        bind_ok hf0, bind_ok hf1, bind_ok hf2, bind_ok hf3, bind_ok hf4, bind_ok hf5, bind_ok hf6,
        bind_ok hsi, bind_ok hSeeds]
    exact hk.symm
  · have h := hInstRead 0 (by decide)
    rw [UInt64.add_zero] at h
    exact h.trans hI0
  · exact (hInstRead 8 (by decide)).trans hI1
  · exact (hInstRead 16 (by decide)).trans hI2
  · exact (hInstRead 24 (by decide)).trans hI3
  · exact (hInstRead 32 (by decide)).trans hI4
  · exact (hPresData (buf + 544) (by omega)).trans hS2D0
  · exact (read64_agree (by omega) fun x hx => hPresData x (by
      unfold inSpanNat at hx
      omega)).trans hS2D1
  · exact hMetaSurv 0 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm5 x (hNotSpan2 40 80 40 80 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm4 x (hNotSpan2 40 64 40 64 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm3 x (hNotSpan2 40 48 40 48 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm2 x (hNotSpan2 40 32 40 32 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm1 x (hNotSpan2 40 16 40 16 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff1 40 40 rfl (by decide)) hK0 hW0 hG0
  · have h := hMetaSurv 1 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm5 x (hNotSpan2 40 80 40 80 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm4 x (hNotSpan2 40 64 40 64 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm3 x (hNotSpan2 40 48 40 48 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm2 x (hNotSpan2 40 32 40 32 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff 40 16 40 16 rfl rfl (by decide)) hK1 hW1 hG1
    rw [hAddAssoc 40 16 8 24 rfl (by decide), hAddAssoc 40 16 9 25 rfl (by decide)] at h
    exact h
  · have h := hMetaSurv 2 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm5 x (hNotSpan2 40 80 40 80 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm4 x (hNotSpan2 40 64 40 64 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm3 x (hNotSpan2 40 48 40 48 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff 40 32 40 32 rfl rfl (by decide)) hK2 hW2 hG2
    rw [hAddAssoc 40 32 8 40 rfl (by decide), hAddAssoc 40 32 9 41 rfl (by decide)] at h
    exact h
  · have h := hMetaSurv 3 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm5 x (hNotSpan2 40 80 40 80 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm4 x (hNotSpan2 40 64 40 64 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff 40 48 40 48 rfl rfl (by decide)) hK3 hW3 hG3
    rw [hAddAssoc 40 48 8 56 rfl (by decide), hAddAssoc 40 48 9 57 rfl (by decide)] at h
    exact h
  · have h := hMetaSurv 4 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega))),
          hOm5 x (hNotSpan2 40 80 40 80 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff 40 64 40 64 rfl rfl (by decide)) hK4 hW4 hG4
    rw [hAddAssoc 40 64 8 72 rfl (by decide), hAddAssoc 40 64 9 73 rfl (by decide)] at h
    exact h
  · have h := hMetaSurv 5 (by decide) (fun x hx => by
      rw [hOm6 x (hNotSpan2 40 96 40 96 16 rfl rfl (by decide) x (Or.inl (by omega)))])
      (hOff 40 80 40 80 rfl rfl (by decide)) hK5 hW5 hG5
    rw [hAddAssoc 40 80 8 88 rfl (by decide), hAddAssoc 40 80 9 89 rfl (by decide)] at h
    exact h
  · have h := hMetaSurv 6 (by decide) (fun _ _ => rfl) (hOff 40 96 40 96 rfl rfl (by decide)) hK6 hW6 hG6
    rw [hAddAssoc 40 96 8 104 rfl (by decide), hAddAssoc 40 96 9 105 rfl (by decide)] at h
    exact h
  · simp only [decodeCpiInfos, List.cons.injEq, and_true]
    rw [hAddAssoc 152 56 56 112 rfl (by decide), hAddAssoc 152 112 56 168 rfl (by decide),
        hAddAssoc 152 168 56 224 rfl (by decide), hAddAssoc 152 224 56 280 rfl (by decide),
        hAddAssoc 152 280 56 336 rfl (by decide)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hInfoKeep (buf + 152) 152 (by decide) (by decide) (hOff1 152 152 rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf5 x (hNotSpan2 152 280 152 280 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf4 x (hNotSpan2 152 224 152 224 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf3 x (hNotSpan2 152 168 152 168 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf2 x (hNotSpan2 152 112 152 112 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf1 x (hNotSpan2 152 56 152 56 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove m6 hOutM6) hLo.1 hHi.1 hFK0 hFL0 hFDL0 hFDP0 hFO0 hFS0 hFW0
    · exact hInfoKeep (buf + 152 + 56) 208 (by decide) (by decide) (hOff 152 56 152 56 rfl rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf5 x (hNotSpan2 152 280 152 280 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf4 x (hNotSpan2 152 224 152 224 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf3 x (hNotSpan2 152 168 152 168 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf2 x (hNotSpan2 152 112 152 112 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove f0 hOutF0) hLo.2.1 hHi.2.1 hFK1 hFL1 hFDL1 hFDP1 hFO1 hFS1 hFW1
    · exact hInfoKeep (buf + 152 + 112) 264 (by decide) (by decide) (hOff 152 112 152 112 rfl rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf5 x (hNotSpan2 152 280 152 280 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf4 x (hNotSpan2 152 224 152 224 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf3 x (hNotSpan2 152 168 152 168 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove f1 hOutF1) hLo.2.2.1 hHi.2.2.1 hFK2 hFL2 hFDL2 hFDP2 hFO2 hFS2 hFW2
    · exact hInfoKeep (buf + 152 + 168) 320 (by decide) (by decide) (hOff 152 168 152 168 rfl rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf5 x (hNotSpan2 152 280 152 280 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf4 x (hNotSpan2 152 224 152 224 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove f2 hOutF2) hLo.2.2.2.1 hHi.2.2.2.1 hFK3 hFL3 hFDL3 hFDP3 hFO3 hFS3 hFW3
    · exact hInfoKeep (buf + 152 + 224) 376 (by decide) (by decide) (hOff 152 224 152 224 rfl rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega))),
              hOf5 x (hNotSpan2 152 280 152 280 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove f3 hOutF3) hLo.2.2.2.2.1 hHi.2.2.2.2.1 hFK4 hFL4 hFDL4 hFDP4 hFO4 hFS4 hFW4
    · exact hInfoKeep (buf + 152 + 280) 432 (by decide) (by decide) (hOff 152 280 152 280 rfl rfl (by decide))
        (fun x hx => by
          rw [hOf6 x (hNotSpan2 152 336 152 336 56 rfl rfl (by decide) x (Or.inl (by omega)))])
        (hAbove f4 hOutF4) hLo.2.2.2.2.2.1 hHi.2.2.2.2.2.1 hFK5 hFL5 hFDL5 hFDP5 hFO5 hFS5 hFW5
    · exact hInfoKeep (buf + 152 + 336) 488 (by decide) (by decide) (hOff 152 336 152 336 rfl rfl (by decide))
        (fun _ _ => rfl) (hAbove f5 hOutF5) hLo.2.2.2.2.2.2 hHi.2.2.2.2.2.2
        hFK6 hFL6 hFDL6 hFDP6 hFO6 hFS6 hFW6

end Percolator.Reward.Proofs
