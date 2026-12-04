/-
  Percolator.DispatchOps0to11
  Direct Pure-Kernel Compiled Handler Specifications for Opcodes 0..11 of `Percolator.Program.dispatch`:
    - Op  0 (`handleInitDex`)           : fresh `dex` (`magic = 0`) + fresh `vaultPda` (`dataLen = 0, state = 0`),
                                          leaves all existing accounts untouched via `InitDexCpiRuntimeLaw`
    - Op  1 (`handleUpdateCreateFee`)   : unconditionally fails (`PErr.unauthorized`)
    - Op  2 (`handleCreateMarket`)      : fresh `mkt` (`magic = 0`), `rewardBps' ≤ BPS_DEN`, `status' = STATUS_ACTIVE`,
                                          `insurance' = realizedPool' = rewardAccrued' = 0`, optional `createFee` transfer
                                          with `feeVaultTok.key ≠ dData.vaultPda`
    - Op  3 (`handleUpdateMarketAuth`)  : unconditionally fails (`PErr.unauthorized`)
    - Op  4 (`handleUpdateOracle`)      : **PRICES / kLong / kShort / fundingCfg / premiumEwma COMPLETELY FREE!**
                                          Preserves `MktMetaEq` (`magic, status, dex, rewardBps`) and ALL accounting buckets
    - Op  5 (`handleInitPortfolio`)     : fresh `pfl` (`magic = 0`), `capital' = totalLockedMm' = 0`, `dex' = dex.key`,
                                          `owner' = owner.key`
    - Op  6 (`handleDepositCollateral`) : exact `ΔV = ΔC = Δ(pflCap) = Δ(splBalance vaultPda) = +amt`
    - Op  7 (`handleWithdrawCollateral`): exact `ΔV = ΔC = Δ(pflCap) = Δ(splBalance vaultPda) = -amt`
    - Op  8 (`handleDepositInsurance`)  : exact `ΔV = ΔI = Δ(mktIns) = Δ(splBalance vaultPda) = +amt`
    - Op  9 (`handleWithdrawInsurance`) : exact `ΔV = ΔI = Δ(mktIns) = Δ(splBalance vaultPda) = -payout`
    - Op 10 (`handleRefreshLeg`)        : `KernelRel1 d m p s s'` (`status ∈ {ACTIVE, WINDDOWN}`)
    - Op 11 (`handleTrade`)             : `KernelRel2 d m fL fS s s'` (all 5 modes `0..4`)

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO custom axioms, ZERO `bv_decide`, ZERO `ofReduceBool`, ZERO warnings!
-/
import Percolator.DispatchCore
import Percolator.DispatchKernels

namespace Percolator.UserSecurity

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

theorem readU16_eq_of_memEqRange (s' s : SvmState) {base p sz off : UInt64}
    (hp : p = base + off) (hp' : p = base + off)
    (hEq : memEqRange s'.mem s.mem base sz)
    (hNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 2 ≤ sz.toNat) :
    s'.readU16 p = s.readU16 p := by
  subst hp
  have h0 := u64_add_toNat_noWrap base off (by omega)
  have h1 := u64_add_toNat_noWrap (base + off) 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h1n : (1 : UInt64).toNat = 1 := rfl
  unfold SvmState.readU16
  rw [hEq (base + off) ⟨by omega, by omega⟩, hEq (base + off + 1) ⟨by omega, by omega⟩]
open Percolator.Program

/-! ===========================================================================
    SECTION 1: SHARED ACCOUNT-BUFFER & MEMORY-FRAME HELPERS
    =========================================================================== -/

/-- Well-formed account memory span `[acc, acc + 88 + dataLen)` above `ACC_MEM_LO`. -/
def ValidAccBuf (acc : AccountView) (dataLen : UInt64) : Prop :=
  ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 + dataLen.toNat < 2 ^ 64

theorem validAccBuf_dataPtr {acc dataLen : UInt64} (h : ValidAccBuf acc dataLen) :
    (AccountView.dataPtr acc).toNat = acc.toNat + 88 ∧
    ACC_MEM_LO.toNat ≤ (AccountView.dataPtr acc).toNat ∧
    (AccountView.dataPtr acc).toNat + dataLen.toNat < 2 ^ 64 := by
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hAdd := u64_add_toNat_noWrap acc ABI.accDataOffset (by have := h.2; omega)
  exact ⟨by unfold AccountView.dataPtr; rw [hAdd, h88],
    by unfold AccountView.dataPtr; rw [hAdd, h88]; have := h.1; omega,
    by unfold AccountView.dataPtr; rw [hAdd, h88]; have := h.2; omega⟩

theorem validAccBuf_keyPtr {acc dataLen : UInt64} (h : ValidAccBuf acc dataLen) :
    (AccountView.keyPtr acc).toNat = acc.toNat + 8 := by
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  unfold AccountView.keyPtr; rw [u64_add_toNat_noWrap acc ABI.accKeyOffset (by have := h.2; omega), h8]

theorem validAccBuf_ownerPtr {acc dataLen : UInt64} (h : ValidAccBuf acc dataLen) :
    (AccountView.ownerPtr acc).toNat = acc.toNat + 40 := by
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  unfold AccountView.ownerPtr; rw [u64_add_toNat_noWrap acc ABI.accOwnerOffset (by have := h.2; omega), h40]

theorem validAccBuf_lamPtr {acc dataLen : UInt64} (h : ValidAccBuf acc dataLen) :
    (acc + ABI.accLamportsOffset).toNat = acc.toNat + 72 := by
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  rw [u64_add_toNat_noWrap acc ABI.accLamportsOffset (by have := h.2; omega), h72]

theorem keyPtr_eq_of_hdr_eq {acc : AccountView} {s₁ s₂ : SvmState}
    (hBuf : ValidAccBuf acc 0)
    (hEq : ∀ a : UInt64, inSpan acc 88 a → s₁.mem a = s₂.mem a) :
    readPubkey s₁ (AccountView.keyPtr acc) = readPubkey s₂ (AccountView.keyPtr acc) := by
  have hk := validAccBuf_keyPtr hBuf
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
  exact readPubkey_eq_of_mem_span_pure s₁ s₂ _ (by have := hBuf.2; omega) (fun a h1 h2 => hEq a ⟨by omega, by omega⟩)

theorem splTokAcc_of_hdr_eq {acc : AccountView} {s₁ s₂ : SvmState}
    (hBuf : ValidAccBuf acc 0)
    (hEq : ∀ a : UInt64, inSpan acc 88 a → s₁.mem a = s₂.mem a)
    (hTok : SplTokAcc s₁ acc) : SplTokAcc s₂ acc := by
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl; have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have ho := u64_add_toNat_noWrap acc ABI.accOwnerOffset (by have := hBuf.2; omega)
  have hl := u64_add_toNat_noWrap acc ABI.accDataLenOffset (by have := hBuf.2; omega)
  refine ⟨?_, ?_⟩
  · rw [← hTok.1]; unfold AccountView.ownerPtr
    exact (readPubkey_eq_of_mem_span_pure s₁ s₂ _ (by have := hBuf.2; omega)
      (fun a h1 h2 => hEq a ⟨by omega, by omega⟩)).symm
  · rw [← hTok.2]
    exact (readU64_eq_of_mem_span_pure s₁ s₂ _ (by have := hBuf.2; omega)
      (fun a h1 h2 => hEq a ⟨by omega, by omega⟩)).symm

theorem validAccBuf_dataSpan_sub {acc dataLen a : UInt64} (h : ValidAccBuf acc dataLen)
    (hin : inSpan (AccountView.dataPtr acc) dataLen a) : inSpan acc (88 + dataLen) a := by
  have ⟨hd, _, _⟩ := validAccBuf_dataPtr h
  have h88 : (88 + dataLen).toNat = 88 + dataLen.toNat := by
    have : (88 : UInt64).toNat = 88 := rfl
    exact u64_add_toNat_noWrap 88 dataLen (by have := h.2; omega)
  unfold inSpan at *; rw [h88]; omega

theorem validAccBuf_ownerSpan_sub {acc dataLen a : UInt64} (h : ValidAccBuf acc dataLen)
    (hin : inSpan (AccountView.ownerPtr acc) 32 a) : inSpan acc (88 + dataLen) a := by
  have ho := validAccBuf_ownerPtr h
  have h88 : (88 + dataLen).toNat = 88 + dataLen.toNat := by
    have : (88 : UInt64).toNat = 88 := rfl
    exact u64_add_toNat_noWrap 88 dataLen (by have := h.2; omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  unfold inSpan at *; rw [h88]; omega

theorem validAccBuf_lamSpan_sub {acc dataLen a : UInt64} (h : ValidAccBuf acc dataLen)
    (hin : inSpan (acc + ABI.accLamportsOffset) 8 a) : inSpan acc (88 + dataLen) a := by
  have hl := validAccBuf_lamPtr h
  have h88 : (88 + dataLen).toNat = 88 + dataLen.toNat := by
    have : (88 : UInt64).toNat = 88 := rfl
    exact u64_add_toNat_noWrap 88 dataLen (by have := h.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at *; rw [h88]; omega

theorem inSpan_sub_offset {base sz off len a : UInt64}
    (hb : base.toNat + sz.toNat < 2 ^ 64) (hfit : off.toNat + len.toNat ≤ sz.toNat)
    (hin : inSpan (base + off) len a) : inSpan base sz a := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  unfold inSpan at *; omega

theorem mem_writeU64_of_not_inSpan_base {s : SvmState} {base sz off v a : UInt64}
    (hb : base.toNat + sz.toNat < 2 ^ 64) (hfit : off.toNat + 8 ≤ sz.toNat)
    (hout : ¬ inSpan base sz a) :
    (s.writeU64 (base + off) v).mem a = s.mem a := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  exact mem_writeU64_outside_pure s (base + off) a v (by omega)
    (fun hin => hout (inSpan_sub_offset (off := off) (len := 8) hb hfit (by unfold inSpan; exact hin)))

theorem mem_writeU32_of_not_inSpan_base {s : SvmState} {base sz off : UInt64} {v : UInt32} {a : UInt64}
    (hb : base.toNat + sz.toNat < 2 ^ 64) (hfit : off.toNat + 4 ≤ sz.toNat)
    (hout : ¬ inSpan base sz a) :
    (s.writeU32 (base + off) v).mem a = s.mem a := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  exact mem_writeU32_outside_pure s (base + off) a v (by omega)
    (fun hin => hout (inSpan_sub_offset (off := off) (len := 4) hb hfit (by unfold inSpan; exact hin)))

theorem mem_writeU16_of_not_inSpan_base {s : SvmState} {base sz off : UInt64} {v : UInt16} {a : UInt64}
    (hb : base.toNat + sz.toNat < 2 ^ 64) (hfit : off.toNat + 2 ≤ sz.toNat)
    (hout : ¬ inSpan base sz a) :
    (s.writeU16 (base + off) v).mem a = s.mem a := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  exact mem_writeU16_outside_pure s (base + off) a v (by omega)
    (fun hin => hout (inSpan_sub_offset (off := off) (len := 2) hb hfit (by unfold inSpan; exact hin)))

theorem mem_writeU8_of_not_inSpan_base {s : SvmState} {base sz off : UInt64} {v : UInt8} {a : UInt64}
    (hb : base.toNat + sz.toNat < 2 ^ 64) (hfit : off.toNat < sz.toNat)
    (hout : ¬ inSpan base sz a) :
    (s.writeU8 (base + off) v).mem a = s.mem a := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  exact mem_writeU8_other s (base + off) a v (fun heq => hout (by rw [heq]; unfold inSpan; omega))

theorem stack_drop_getClockSlot {s s' : SvmState} {sl : UInt64}
    (hLo : 40 ≤ s.stackSp.toNat) (h : getClockSlot s = .ok sl s') :
    s.stackSp.toNat - 40 ≤ s'.stackSp.toNat := by
  unfold getClockSlot at h
  obtain ⟨buf, sa, ha, ka⟩ := bind_ok_elim h
  unfold stackAlloc rawStackAlloc at ha; dsimp only at ha; cases ha
  obtain ⟨rc, sb, hb, kb⟩ := bind_ok_elim ka
  obtain ⟨_, sc, hc, kc⟩ := bind_ok_elim kb; have ⟨hrc, hsc⟩ := require_ok_elim hc; subst sc
  have ⟨_, hs'⟩ := loadU64_ok_pure kc; subst s'
  have h40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hsub := u64_sub_toNat_noWrap' s.stackSp ((40 + 7) &&& 18446744073709551608) (by omega)
  unfold sysGetClock at hb
  by_cases hb0 : (s.stackSp - ((40 + 7) &&& 18446744073709551608) == 0) = true
  · simp only [hb0, ↓reduceIte] at hb; cases hb; simp at hrc
  · have hb0f := Bool.eq_false_iff.mpr hb0
    simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
    change s.stackSp.toNat - 40 ≤ (s.stackSp - _).toNat; rw [hsub, h40]; omega

theorem readU32_writeU32_const_same (s : SvmState) (p : UInt64) (v : UInt32) (hp : p.toNat + 4 < 2 ^ 64)
    (hrec : (v.toUInt16.toUInt8.toUInt32 ||| ((v.toUInt16 >>> 8).toUInt8.toUInt32 <<< 8) |||
             ((v >>> 16).toUInt16.toUInt8.toUInt32 <<< 16) |||
             (((v >>> 16).toUInt16 >>> 8).toUInt8.toUInt32 <<< 24)) = v := by decide) :
    (s.writeU32 p v).readU32 p = v := by
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h2n : (2 : UInt64).toNat = 2 := rfl
  have h3n : (3 : UInt64).toNat = 3 := rfl
  have h1 := u64_add_toNat_noWrap p 1 (by omega)
  have h2 := u64_add_toNat_noWrap p 2 (by omega)
  have h3 := u64_add_toNat_noWrap p 3 (by omega)
  have h21 : p + 2 + 1 = p + 3 := u64_eq_of_toNat (by
    rw [u64_add_toNat_noWrap (p + 2) 1 (by omega), h2, h3]; omega)
  unfold SvmState.readU32 SvmState.writeU32 SvmState.writeU16
  dsimp only
  rw [h21,
      mem_writeU8_other _ (p + 3) p _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_other _ (p + 2) p _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_other _ (p + 1) p _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_same,
      mem_writeU8_other _ (p + 3) (p + 1) _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_other _ (p + 2) (p + 1) _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_same,
      mem_writeU8_other _ (p + 3) (p + 2) _ (fun h => by have := congrArg UInt64.toNat h; omega),
      mem_writeU8_same,
      mem_writeU8_same]
  exact hrec

theorem spansDisjoint_not_inSpan {b1 l1 b2 l2 a : UInt64}
    (hd : spansDisjoint b1 l1 b2 l2) (h1 : inSpan b1 l1 a) : ¬ inSpan b2 l2 a := by
  intro h2; unfold inSpan at h1 h2; rcases hd with h | h <;> omega

private theorem ops_ite_true {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : p) (h : (if p then a else b) s = r) : a s = r := by
  rw [ite_eq_left_iff.mpr (fun hn => absurd hp hn)] at h; exact h

private theorem ops_ite_false {p : Prop} [Decidable p] {α : Type} {a b : SvmState → α}
    {s : SvmState} {r : α} (hp : ¬ p) (h : (if p then a else b) s = r) : b s = r := by
  rw [ite_eq_right_iff.mpr (fun ht => absurd ht hp)] at h; exact h

/-! ===========================================================================
    SECTION 2: OP 0 (`handleInitDex`) & OP 1 (`handleUpdateCreateFee`)
    =========================================================================== -/

/-- **Op 0 (`handleInitDex`)**:
    Requires `dex` fresh (`magic == 0`) AND `vaultPda` fresh (`dataLen == 0`, SPL state `== 0`),
    and leaves EVERY byte above `ACC_MEM_LO` outside `dex.data[0..208]`, `admin.lamports`, and
    `vaultPda[0..253]` (`88 + 165`) completely untouched! -/
theorem compiled_op0_initDex_spec {input : Ptr} {s s' : SvmState}
    (hInitLaw : InitDexCpiRuntimeLaw ACC_MEM_LO s.cpiHandler)
    (h : Program.handleInitDex input s = .ok () s') :
    ∃ (dex admin mint vaultPda feeVault tokProg sysProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix, progId) s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = 0 ∧
      (ValidAccBuf vaultPda 0 →
       spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 →
       s.readU64 (vaultPda + ABI.accDataLenOffset) = 0) ∧
      (ValidAccBuf dex DexOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (vaultPda + ABI.accDataLenOffset) 8 →
       s'.readU64 (vaultPda + ABI.accDataLenOffset) = SPL_TOKEN_SIZE) ∧
      (ValidAccBuf dex DexOff.size →
       ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
        ¬ inSpan (admin + ABI.accLamportsOffset) 8 a →
        ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 a →
        ¬ inSpan vaultPda (88 + 165) a →
        ¬ inSpan (AccountView.ownerPtr vaultPda) 32 a →
        ¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a →
        s'.mem a = s.mem a) := by
  unfold Program.handleInitDex at h
  obtain ⟨⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hs4, hDexOwn, hDexLen, hDexFresh⟩ := checkFreshAccount_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hs5, _⟩ := percCheckTokenProg_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have hs6 := checkSysProg_ok_pure h6; subst s6
  obtain ⟨vB, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, hs7⟩ := loadU8_ok_pure h7; subst s7
  obtain ⟨dec, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨_, hs8⟩ := loadU8_ok_pure h8; subst s8
  obtain ⟨af, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU8_ok_pure h9; subst s9
  obtain ⟨cf, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  obtain ⟨rl, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := require_ok_elim h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨hs13, _⟩ := requireKeyEq_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := loadU64_ok_pure h14; subst s14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := require_ok_elim h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU8_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, hs17⟩ := require_ok_elim h17; subst s17
  obtain ⟨_, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := loadU8_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, hs19⟩ := require_ok_elim h19; subst s19
  -- Optional freeze_authority check (read-only):
  have hAfterAf : ∀ (s20 : SvmState), s20 = s →
      (do
        requireKeyEq (AccountView.ownerPtr feeVault) (AccountView.keyPtr tokProg) Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen feeVault) == 165) PErr.invalidVaultState
        let fvData := AccountView.dataPtr feeVault
        SolanaM.require ((← loadU8 fvData 108) == 1) PErr.invalidVaultState
        requireKeyEq fvData (AccountView.keyPtr mint) PErr.mintMismatch
        let curLam ← AccountView.lamports vaultPda
        if curLam < rl then
          systemTransfer sysProg admin vaultPda (rl - curLam)
        systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vB
        systemAssignSigned   sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vB
        tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
        let dData := AccountView.dataPtr dex
        zeroWordsLoop dData 0 (DexOff.size >>> 3)
        storeU32 dData DexOff.magic MAGIC_DEX
        storeU8  dData DexOff.version 2
        storeU8  dData DexOff.vaultBump vB
        storeU8  dData DexOff.decimals dec
        storeU8  dData DexOff.allowFreeze af
        pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr mint)
        pubkeyCopy (dData + DexOff.vaultPda)  (AccountView.keyPtr vaultPda)
        pubkeyCopy (dData + DexOff.feeVault)  (AccountView.keyPtr feeVault)
        storeU64 dData DexOff.nextMarketId 1
        storeU64 dData DexOff.nextPortfolioId 1
        storeU64 dData DexOff.createFee cf) s20 = .ok () s' →
      (ValidAccBuf vaultPda 0 →
       spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 →
       s.readU64 (vaultPda + ABI.accDataLenOffset) = 0) ∧
      (ValidAccBuf dex DexOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (vaultPda + ABI.accDataLenOffset) 8 →
       s'.readU64 (vaultPda + ABI.accDataLenOffset) = SPL_TOKEN_SIZE) ∧
      (ValidAccBuf dex DexOff.size →
       ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
        ¬ inSpan (admin + ABI.accLamportsOffset) 8 a →
        ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 a →
        ¬ inSpan vaultPda (88 + 165) a →
        ¬ inSpan (AccountView.ownerPtr vaultPda) 32 a →
        ¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a →
        s'.mem a = s.mem a) := by
    intro s20 hs20 h20; subst s20
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim h20; have ⟨hsa1, _⟩ := requireKeyEq_ok_pure ha1; subst a1
    obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU64_ok_pure ha2; subst a2
    obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have ⟨_, hsa3⟩ := require_ok_elim ha3; subst a3
    obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨_, hsa4⟩ := loadU8_ok_pure ha4; subst a4
    obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨_, hsa5⟩ := require_ok_elim ha5; subst a5
    obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, _⟩ := requireKeyEq_ok_pure ha6; subst a6
    obtain ⟨cL, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := loadU64_ok_pure ha7; subst a7
    -- After optional `systemTransfer`:
    have hAfterXfer : ∀ (b0 : SvmState), b0.cpiHandler = s.cpiHandler →
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 a →
          ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 a → b0.mem a = s.mem a) →
        (do
          systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vB
          systemAssignSigned   sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vB
          tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
          let dData := AccountView.dataPtr dex
          zeroWordsLoop dData 0 (DexOff.size >>> 3)
          storeU32 dData DexOff.magic MAGIC_DEX
          storeU8  dData DexOff.version 2
          storeU8  dData DexOff.vaultBump vB
          storeU8  dData DexOff.decimals dec
          storeU8  dData DexOff.allowFreeze af
          pubkeyCopy (dData + DexOff.quoteMint) (AccountView.keyPtr mint)
          pubkeyCopy (dData + DexOff.vaultPda)  (AccountView.keyPtr vaultPda)
          pubkeyCopy (dData + DexOff.feeVault)  (AccountView.keyPtr feeVault)
          storeU64 dData DexOff.nextMarketId 1
          storeU64 dData DexOff.nextPortfolioId 1
          storeU64 dData DexOff.createFee cf) b0 = .ok () s' →
        (ValidAccBuf vaultPda 0 →
         spansDisjoint (admin + ABI.accLamportsOffset) 8 (vaultPda + ABI.accDataLenOffset) 8 →
         s.readU64 (vaultPda + ABI.accDataLenOffset) = 0) ∧
        (ValidAccBuf dex DexOff.size →
         ValidAccBuf vaultPda SPL_TOKEN_SIZE →
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (vaultPda + ABI.accDataLenOffset) 8 →
         s'.readU64 (vaultPda + ABI.accDataLenOffset) = SPL_TOKEN_SIZE) ∧
        (ValidAccBuf dex DexOff.size →
         ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (admin + ABI.accLamportsOffset) 8 a →
          ¬ inSpan (vaultPda + ABI.accLamportsOffset) 8 a →
          ¬ inSpan vaultPda (88 + 165) a →
          ¬ inSpan (AccountView.ownerPtr vaultPda) 32 a →
          ¬ inSpan (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE a →
          s'.mem a = s.mem a) := by
      intro b0 hCpi0 hb0 hb
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim hb
      have ⟨hCpi1, hVLen, hVLen', _, hFb1⟩ := hInitLaw.2.1 sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vB b0 b1 hCpi0 hb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1
      have ⟨hCpi2, _, hFb2⟩ := hInitLaw.2.2.1 sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vB b1 b2 hCpi1 hb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2
      have ⟨_, _, _, hFb3⟩ := hInitLaw.2.2.2 tokProg vaultPda mint (AccountView.keyPtr vaultPda) b2 b3 hCpi2 hb3
      have hDexTail : ValidAccBuf dex DexOff.size →
          ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr dex) DexOff.size a → s'.mem a = b3.mem a := by
        intro hDBuf a hNDex
        have hDD := validAccBuf_dataPtr hDBuf
        obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3
        have hWords : (DexOff.size >>> 3).toNat = 26 := by decide
        have h208 : DexOff.size.toNat = 208 := rfl; have h0n : (0 : UInt64).toNat = 0 := rfl
        have hZ := zeroWordsLoop_ok_pure (by have := hDD.2.2; omega) hb4
        obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have hsb5 := storeU32_ok_pure hb5
        obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have hsb6 := storeU8_ok_pure hb6
        obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; have hsb7 := storeU8_ok_pure hb7
        obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have hsb8 := storeU8_ok_pure hb8
        obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; have hsb9 := storeU8_ok_pure hb9
        obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9
        have hPk1 := pubkeyCopy_frame_ok_pure (by
          have hq : DexOff.quoteMint.toNat = 40 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.quoteMint (by have := hDD.2.2; omega)
          have := hDD.2.2; omega) hb10
        obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10
        have hPk2 := pubkeyCopy_frame_ok_pure (by
          have hv : DexOff.vaultPda.toNat = 72 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have := hDD.2.2; omega)
          have := hDD.2.2; omega) hb11
        obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11
        have hPk3 := pubkeyCopy_frame_ok_pure (by
          have hf : DexOff.feeVault.toNat = 104 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.feeVault (by have := hDD.2.2; omega)
          have := hDD.2.2; omega) hb12
        obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have hsb13 := storeU64_ok_pure hb13
        obtain ⟨_, b14, hb14, kb14⟩ := bind_ok_elim kb13; have hsb14 := storeU64_ok_pure hb14
        have hsb15 := storeU64_ok_pure kb14
        rw [hsb15, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.createFee) (by decide) hNDex,
            hsb14, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.nextPortfolioId) (by decide) hNDex,
            hsb13, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.nextMarketId) (by decide) hNDex,
            (hPk3.2.2.2 a (fun hin => hNDex (inSpan_sub_offset hDD.2.2 (by decide) hin))).symm,
            (hPk2.2.2.2 a (fun hin => hNDex (inSpan_sub_offset hDD.2.2 (by decide) hin))).symm,
            (hPk1.2.2.2 a (fun hin => hNDex (inSpan_sub_offset hDD.2.2 (by decide) hin))).symm,
            hsb9, mem_writeU8_of_not_inSpan_base hDD.2.2 (off := DexOff.allowFreeze) (by decide) hNDex,
            hsb8, mem_writeU8_of_not_inSpan_base hDD.2.2 (off := DexOff.decimals) (by decide) hNDex,
            hsb7, mem_writeU8_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBump) (by decide) hNDex,
            hsb6, mem_writeU8_of_not_inSpan_base hDD.2.2 (off := DexOff.version) (by decide) hNDex,
            hsb5, mem_writeU32_of_not_inSpan_base hDD.2.2 (off := DexOff.magic) (by decide) hNDex,
            hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hNDex ⟨by omega, by omega⟩)]
      refine ⟨fun hVBuf hDisj => ?_, fun hDBuf hVBuf hDisj => ?_, fun hDBuf a haLo hNDex hNAdm hNVLam hNVAll hNVOwn hNVData => ?_⟩
      · have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have hv80 := u64_add_toNat_noWrap vaultPda ABI.accDataLenOffset (by have := hVBuf.2; omega)
        have hv72 := validAccBuf_lamPtr hVBuf
        have hEq : b0.readU64 (vaultPda + ABI.accDataLenOffset) = s.readU64 (vaultPda + ABI.accDataLenOffset) :=
          readU64_eq_of_mem_span_pure b0 s (vaultPda + ABI.accDataLenOffset) (by have := hVBuf.2; omega) (fun a ha1 ha2 =>
            hb0 a (by have := hVBuf.1; omega)
              (fun hin => by unfold inSpan at hin; rcases hDisj with hd | hd <;> omega)
              (fun hin => by unfold inSpan at hin; omega))
        rw [← hEq]; exact hVLen
      · have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
        have hv80 := u64_add_toNat_noWrap vaultPda ABI.accDataLenOffset (by have := hVBuf.2; omega)
        have hvO := validAccBuf_ownerPtr hVBuf; have hvD := validAccBuf_dataPtr hVBuf
        have hEq : s'.readU64 (vaultPda + ABI.accDataLenOffset) = b1.readU64 (vaultPda + ABI.accDataLenOffset) :=
          readU64_eq_of_mem_span_pure s' b1 (vaultPda + ABI.accDataLenOffset) (by have := hVBuf.2; omega) (fun a ha1 ha2 => by
            rw [hDexTail hDBuf a (fun hin => by unfold inSpan at hin; rcases hDisj with hd | hd <;> omega),
                hFb3 a (by have := hVBuf.1; omega) (fun hin => by unfold inSpan at hin; omega),
                hFb2 a (by have := hVBuf.1; omega) (fun hin => by unfold inSpan at hin; omega)])
        rw [hEq]; exact hVLen'
      · rw [hDexTail hDBuf a hNDex, hFb3 a haLo hNVData, hFb2 a haLo hNVOwn, hFb1 a haLo hNVAll, hb0 a haLo hNAdm hNVLam]
    by_cases hLam : cL < rl
    · replace ka7 := ops_ite_true hLam ka7
      obtain ⟨_, b0, hb0, kb0⟩ := bind_ok_elim ka7
      have ⟨hCpi0, _, hFb0⟩ := hInitLaw.1 sysProg admin vaultPda (rl - cL) s b0 rfl hb0
      exact hAfterXfer b0 hCpi0 hFb0 kb0
    · replace ka7 := ops_ite_false hLam ka7
      exact hAfterXfer s rfl (fun _ _ _ _ => rfl) ka7
  by_cases hAf : (af == 0) = true
  · replace k19 := ops_ite_true hAf k19
    obtain ⟨_, a0, ha0, ka0⟩ := bind_ok_elim k19; have ⟨_, hsa0⟩ := loadU32_ok_pure ha0; subst a0
    obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim ka0; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
    exact ⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix, progId, h0, hDexOwn, hDexLen, hDexFresh, hAfterAf s rfl ka1⟩
  · replace k19 := ops_ite_false hAf k19
    exact ⟨dex, admin, mint, vaultPda, feeVault, tokProg, sysProg, ix, progId, h0, hDexOwn, hDexLen, hDexFresh, hAfterAf s rfl k19⟩

/-- **Op 1 (`handleUpdateCreateFee`)**: unconditionally fails (`PErr.unauthorized`)! -/
theorem compiled_op1_updateCreateFee_fails (input : Ptr) (s s' : SvmState) :
    Program.handleUpdateCreateFee input s ≠ .ok () s' := by
  unfold Program.handleUpdateCreateFee SolanaM.fail; intro h; cases h

/-! ===========================================================================
    SECTION 3: OP 2 (`handleCreateMarket`) & OP 3 (`handleUpdateMarketAuth`)
    =========================================================================== -/

theorem zeroWords_readU64_zero {s : SvmState} {base off : UInt64}
    (hb : base.toNat + off.toNat + 8 < 2 ^ 64)
    (hZero : ∀ a : UInt64, (base + off).toNat ≤ a.toNat → a.toNat < (base + off).toNat + 8 → s.mem a = 0) :
    s.readU64 (base + off) = 0 := by
  have hbo := u64_add_toNat_noWrap base off (by omega)
  have hEq : s.readU64 (base + off) = SvmState.empty.readU64 (base + off) :=
    readU64_eq_of_mem_span_pure s SvmState.empty (base + off) (by omega) (fun a h1 h2 => by
      rw [hZero a h1 h2]; rfl)
  rw [hEq]; unfold SvmState.readU64 SvmState.readU32 SvmState.empty; dsimp only; decide

theorem pubkeyCopy_readPubkey_eq {dst src : Ptr} {s s' : SvmState}
    (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hDisj : spansDisjoint dst 32 src 32)
    (h : pubkeyCopy dst src s = .ok () s') :
    readPubkey s' dst = readPubkey s src := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hw0, hs1⟩ := rawLoadU64_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; unfold rawStoreU64 at h2; injection h2 with _ hs2; replace hs2 := hs2.symm
  obtain ⟨w1, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hw1, hs3⟩ := rawLoadU64_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; unfold rawStoreU64 at h4; injection h4 with _ hs4; replace hs4 := hs4.symm
  obtain ⟨w2, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hw2, hs5⟩ := rawLoadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; unfold rawStoreU64 at h6; injection h6 with _ hs6; replace hs6 := hs6.symm
  obtain ⟨w3, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hw3, hs7⟩ := rawLoadU64_ok_pure h7; subst s7
  unfold rawStoreU64 at k7; injection k7 with _ hs'; replace hs' := hs'.symm
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8 := u64_add_toNat_noWrap dst 8 (by omega)
  have hd16 := u64_add_toNat_noWrap dst 16 (by omega)
  have hd24 := u64_add_toNat_noWrap dst 24 (by omega)
  have hs8 := u64_add_toNat_noWrap src 8 (by omega)
  have hs16 := u64_add_toNat_noWrap src 16 (by omega)
  have hs24 := u64_add_toNat_noWrap src 24 (by omega)
  have hDisjOff : ∀ (o1 o2 : UInt64), o1.toNat + 8 ≤ 32 → o2.toNat + 8 ≤ 32 →
      spansDisjoint (dst + o1) 8 (src + o2) 8 := fun o1 o2 ho1 ho2 => by
    have a1 := u64_add_toNat_noWrap dst o1 (by omega)
    have a2 := u64_add_toNat_noWrap src o2 (by omega)
    rcases hDisj with hL | hR
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hD0 : ∀ (o2 : UInt64), o2.toNat + 8 ≤ 32 → spansDisjoint dst 8 (src + o2) 8 := fun o2 ho2 => by
    have := hDisjOff 0 o2 (by decide) ho2; rwa [UInt64.add_zero] at this
  have hw1' : w1 = s.readU64 (src + 8) := by
    rw [hw1, hs2, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hD0 8 (by decide))]
  have hw2' : w2 = s.readU64 (src + 16) := by
    rw [hw2, hs4,
      readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hDisjOff 8 16 (by decide) (by decide)),
      hs2, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hD0 16 (by decide))]
  have hw3' : w3 = s.readU64 (src + 24) := by
    rw [hw3, hs6,
      readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hDisjOff 16 24 (by decide) (by decide)),
      hs4, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hDisjOff 8 24 (by decide) (by decide)),
      hs2, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (hD0 24 (by decide))]
  unfold readPubkey
  congr 1
  · rw [hs', readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs6, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs4, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs2, readU64_writeU64_same_pure, hw0]
  · rw [hs', readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs6, readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs4, readU64_writeU64_same_pure, hw1']
  · rw [hs', readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
        hs6, readU64_writeU64_same_pure, hw2']
  · rw [hs', readU64_writeU64_same_pure, hw3']

set_option maxHeartbeats 400000 in
/-- **Op 2 (`handleCreateMarket`)**:
    1. `dex` has `MAGIC_DEX`, `mkt` was fresh (`magic == 0`, `owner == progId`, `dataLen == 416`),
       `creator` is a signer.
    2. Optional `createFee > 0` calls `tokenTransferChecked` from `creatorTok` to `feeVaultTok`
       with `feeVaultTok.key ≠ dData.vaultPda` (NEVER touches `vaultPda` unless `creatorTok = vaultPda`,
       which is blocked whenever `vaultPda.owner = vaultPdaKey ≠ creator.key` & `delegate = 0`!).
    3. Leaves `dex` completely unchanged EXCEPT `DexOff.nextMarketId` (`@ 136..144`) — preserves
       `DexMetaEq`, `vaultBalance`, `totalCapital`, `totalInsurance`, `totalResidual`, `totalSurplus`, `totalRewards`!
    4. Initializes `mkt` with `magic = MAGIC_MARKET`, `status = STATUS_ACTIVE`, `dex = dex.key`,
       `rewardBps ≤ BPS_DEN`, `insurance = realizedPool = rewardAccrued = 0`, `oiLong = oiShort = 0`! -/
theorem compiled_op2_createMarket_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleCreateMarket input s = .ok () s') :
    ∃ (dex mkt mint oracleAuth creatorRaw creator creatorTok feeVaultTokRaw feeVaultTok tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (createFee : UInt64),
      parse8 input s = .ok (dex, mkt, mint, oracleAuth, creatorRaw, creatorTok, feeVaultTokRaw, tokProg, ix, progId) s ∧
      AccountView.resolveDup creatorRaw 3 oracleAuth PErr.aliasedAccounts s = .ok creator s ∧
      AccountView.resolveDup feeVaultTokRaw 5 creatorTok PErr.aliasedAccounts s = .ok feeVaultTok s ∧
      s.mem (creator + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = 0 ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      (createFee > 0 → ValidAccBuf tokProg 0 → ValidAccBuf creatorTok 0 → ValidAccBuf feeVaultTok 0 →
        SplTokAcc s creatorTok ∧ SplTokAcc s feeVaultTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf creator 0 →
       spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) →
       (createFee > 0 →
         ValidAccBuf creatorTok SPL_TOKEN_SIZE ∧ ValidAccBuf feeVaultTok SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
         spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
         (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
           spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
         spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
         spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
         (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
           spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.keyPtr dex) 32)) →
       -- 0. CreateFee authority & anti-aliasing check:
       (createFee > 0 →
         readPubkey s (AccountView.keyPtr feeVaultTok) ≠ readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
         (readPubkey s (AccountView.dataPtr creatorTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr creator) ∨
           s.readU32 (AccountView.dataPtr creatorTok + 72) = 1) ∧
         (spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr mkt) MktOff.size →
           splBalance s feeVaultTok ≤ splBalance s' feeVaultTok)) ∧
       -- 1. Newly initialized `mkt` satisfies all `WorldInv` market invariants with 0 balances!
       s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
       readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
       (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
       -- 2. Exact memory frame outside `dex.nextMarketId`, `mkt.data`, and optional `createFee` token accounts!
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
         (createFee = 0 ∨
           (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
            ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
            (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
              ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
         s'.mem a = s.mem a)) := by
  unfold Program.handleCreateMarket at h
  obtain ⟨⟨dex, mkt, mint, oracleAuth, creatorRaw, creatorTok, feeVaultTokRaw, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parse8_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have hs1 := accRequireNonDup_ok_pure ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have hs2 := accRequireNonDup_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; have hs3 := accRequireNonDup_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have hs4 := accRequireNonDup_ok_pure ha4; subst a4
  obtain ⟨creator, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hs5, _⟩ := resolveDup_ok_pure ha5; subst a5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hs6 := accRequireNonDup_ok_pure ha6; subst a6
  obtain ⟨feeVaultTok, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hs7, _⟩ := resolveDup_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have hs8 := accRequireNonDup_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨_, hs9⟩ := require_ok_elim ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hs10, hCrSig⟩ := requireSigner_ok_pure ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have hs11 := requireWritable_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11
  have ⟨hs12, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha12; subst a12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12
  have ⟨hs13, hMktOwn, hMktLen, hMktFresh⟩ := checkFreshAccount_ok_pure ha13; subst a13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13
  have ⟨hs14, hTokId⟩ := percCheckTokenProg_ok_pure ha14; subst a14
  obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14; have ⟨hs15, _⟩ := requireKeyEq_ok_pure ha15; subst a15
  obtain ⟨mfb, b1, hb1, kb1⟩ := bind_ok_elim ka15; have ⟨_, hsb1⟩ := loadU16_ok_pure hb1; subst b1
  obtain ⟨ip, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  obtain ⟨ew, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
  obtain ⟨ms, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
  obtain ⟨fc, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
  obtain ⟨im, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
  obtain ⟨mm, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
  obtain ⟨lf, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
  obtain ⟨tf, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
  obtain ⟨mmv, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, hsb10⟩ := loadU64_ok_pure hb10; subst b10
  obtain ⟨midr, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨_, hsb11⟩ := loadU64_ok_pure hb11; subst b11
  obtain ⟨moi, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨_, hsb12⟩ := loadU64_ok_pure hb12; subst b12
  obtain ⟨minMm, b13, hb13, kb13⟩ := bind_ok_elim kb12; rw [loadOptU64_ok_pure hb13] at kb13
  obtain ⟨rewBps, b14, hb14, kb14⟩ := bind_ok_elim kb13; rw [loadOptRewardBps_ok_pure hb14] at kb14
  obtain ⟨_, b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨_, hsb15⟩ := require_ok_elim hb15; subst b15
  obtain ⟨_, b16, hb16, kb16⟩ := bind_ok_elim kb15; have ⟨hRbB, hsb16⟩ := require_ok_elim hb16; subst b16
  have hRbLe : rewBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRbB)
  -- Helper after optional `rewBps > 0` check:
  have hAfterRewCheck : ∀ (c0 : SvmState), c0 = s →
      (do
        SolanaM.require (ip > 0 && ip <= MAX_PRICE) PErr.invalidParams
        SolanaM.require (ew >= MIN_EXIT_WINDOW && ew <= MAX_EXIT_WINDOW && ms >= 1 && ms <= MAX_STALENESS) PErr.invalidParams
        SolanaM.require (mm > 0 && mm < im && im <= BPS_DEN) PErr.invalidParams
        SolanaM.require (lf <= mm && mmv <= 1500) PErr.invalidParams
        let k5MoveBps := 5 * mmv + (mmv * mmv * 12 + 9999) / 10000
        let liqAtP5   := lf + (lf * k5MoveBps + 9999) / 10000
        SolanaM.require ((← checkedAdd64 k5MoveBps liqAtP5) <= mm && (← checkedAdd64 mm mmv) <= im) PErr.invalidParams
        SolanaM.require (tf <= 1000 && moi > 0 && moi <= MAX_OI) PErr.invalidParams
        Program.checkFundingCfg fc tf mmv rewBps
        let initNot ← mulDiv64Ceil moi ip POS_SCALE
        SolanaM.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
        let createFee ← loadU64 (AccountView.dataPtr dex) DexOff.createFee
        if createFee > 0 then
          requireKeyEq (AccountView.keyPtr feeVaultTok) (AccountView.dataPtr dex + DexOff.feeVault) PErr.vaultMismatch
          requireKeyNe (AccountView.keyPtr feeVaultTok) (AccountView.dataPtr dex + DexOff.vaultPda) PErr.aliasedAccounts
          let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          tokenTransferChecked tokProg creatorTok mint feeVaultTok creator createFee dec
        let mid ← loadU64 (AccountView.dataPtr dex) DexOff.nextMarketId
        storeU64 (AccountView.dataPtr dex) DexOff.nextMarketId (← checkedAdd64 mid 1)
        let mData := AccountView.dataPtr mkt
        zeroWordsLoop mData 0 (MktOff.size >>> 3)
        storeU32 mData MktOff.magic MAGIC_MARKET
        storeU8  mData MktOff.status STATUS_ACTIVE
        storeU16 mData MktOff.maxFrontBps mfb
        storeU64 mData MktOff.marketId mid
        pubkeyCopy (mData + MktOff.dex)        (AccountView.keyPtr dex)
        pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
        storeU64 mData MktOff.markPrice ip
        storeU64 mData MktOff.lastOracleSlot (← getClockSlot)
        storeU64 mData MktOff.exitWindow ew
        storeU64 mData MktOff.maxStaleness ms
        storeU64 mData MktOff.imBps im
        storeU64 mData MktOff.mmBps mm
        storeU64 mData MktOff.liqFeeBps lf
        storeU64 mData MktOff.tradeFeeBps tf
        storeU64 mData MktOff.maxMoveBps mmv
        storeU64 mData MktOff.maxInsDrawBps midr
        storeU64 mData MktOff.maxOi moi
        storeU64 mData MktOff.adlLong ADL_ONE
        storeU64 mData MktOff.adlShort ADL_ONE
        storeU64 mData MktOff.kLong K_ZERO
        storeU64 mData MktOff.kShort K_ZERO
        storeU64 mData MktOff.minMm minMm
        storeU64 mData MktOff.rewardBps rewBps
        if rewBps > 0 then
          pubkeyCopy (mData + MktOff.rewardRecipient) (ix.ptr + 108)
        storeU64 mData MktOff.fundingCfg fc
        storeU64 mData MktOff.premiumEwma PREM_ZERO) c0 = .ok () s' →
      ∃ createFee : UInt64,
        (createFee > 0 → ValidAccBuf tokProg 0 → ValidAccBuf creatorTok 0 → ValidAccBuf feeVaultTok 0 →
          SplTokAcc s creatorTok ∧ SplTokAcc s feeVaultTok) ∧
        (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
         ValidAccBuf tokProg 0 → ValidAccBuf creator 0 →
         spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) →
         (createFee > 0 →
           ValidAccBuf creatorTok SPL_TOKEN_SIZE ∧ ValidAccBuf feeVaultTok SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
           spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
           (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
             spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
           spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
           spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
           (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
             spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.keyPtr dex) 32)) →
         (createFee > 0 →
           readPubkey s (AccountView.keyPtr feeVaultTok) ≠ readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
           (readPubkey s (AccountView.dataPtr creatorTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr creator) ∨
             s.readU32 (AccountView.dataPtr creatorTok + 72) = 1) ∧
           (spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr mkt) MktOff.size →
             splBalance s feeVaultTok ≤ splBalance s' feeVaultTok)) ∧
         s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
         s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
         readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
         (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
           ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
           ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
           (createFee = 0 ∨
             (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
              ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
              (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
                ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
           s'.mem a = s.mem a)) := by
    intro c0 hc0 hRc; subst c0
    obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim hRc; have ⟨_, hsc1⟩ := require_ok_elim hc1; subst c1
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨_, hsc2⟩ := require_ok_elim hc2; subst c2
    obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨_, hsc3⟩ := require_ok_elim hc3; subst c3
    obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨_, hsc4⟩ := require_ok_elim hc4; subst c4
    obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, _, _, hsc5⟩ := checkedAdd64_ok_pure hc5; subst c5
    obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have ⟨_, _, _, hsc6⟩ := checkedAdd64_ok_pure hc6; subst c6
    obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have ⟨_, hsc7⟩ := require_ok_elim hc7; subst c7
    obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨_, hsc8⟩ := require_ok_elim hc8; subst c8
    obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc8; rw [checkFundingCfg_ok_pure hc9] at kc9
    obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9
    have ⟨hUc10, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHi hc10
    have hsp10 := mulDiv64Ceil_stack_drop (by omega) hc10
    obtain ⟨_, c11, hc11, kc11⟩ := bind_ok_elim kc10; have ⟨_, hsc11⟩ := require_ok_elim hc11; subst c11
    obtain ⟨cf, c12, hc12, kc12⟩ := bind_ok_elim kc11; have ⟨_, hsc12⟩ := loadU64_ok_pure hc12; subst c12
    -- Helper after optional `createFee > 0` transfer:
    have hAfterFee : ∀ (d0 : SvmState),
        40 ≤ d0.stackSp.toNat → d0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          (cf = 0 ∨
            (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
             ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
             (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
               ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
          d0.mem a = s.mem a) →
        (do
          let mid ← loadU64 (AccountView.dataPtr dex) DexOff.nextMarketId
          storeU64 (AccountView.dataPtr dex) DexOff.nextMarketId (← checkedAdd64 mid 1)
          let mData := AccountView.dataPtr mkt
          zeroWordsLoop mData 0 (MktOff.size >>> 3)
          storeU32 mData MktOff.magic MAGIC_MARKET
          storeU8  mData MktOff.status STATUS_ACTIVE
          storeU16 mData MktOff.maxFrontBps mfb
          storeU64 mData MktOff.marketId mid
          pubkeyCopy (mData + MktOff.dex)        (AccountView.keyPtr dex)
          pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
          storeU64 mData MktOff.markPrice ip
          storeU64 mData MktOff.lastOracleSlot (← getClockSlot)
          storeU64 mData MktOff.exitWindow ew
          storeU64 mData MktOff.maxStaleness ms
          storeU64 mData MktOff.imBps im
          storeU64 mData MktOff.mmBps mm
          storeU64 mData MktOff.liqFeeBps lf
          storeU64 mData MktOff.tradeFeeBps tf
          storeU64 mData MktOff.maxMoveBps mmv
          storeU64 mData MktOff.maxInsDrawBps midr
          storeU64 mData MktOff.maxOi moi
          storeU64 mData MktOff.adlLong ADL_ONE
          storeU64 mData MktOff.adlShort ADL_ONE
          storeU64 mData MktOff.kLong K_ZERO
          storeU64 mData MktOff.kShort K_ZERO
          storeU64 mData MktOff.minMm minMm
          storeU64 mData MktOff.rewardBps rewBps
          if rewBps > 0 then
            pubkeyCopy (mData + MktOff.rewardRecipient) (ix.ptr + 108)
          storeU64 mData MktOff.fundingCfg fc
          storeU64 mData MktOff.premiumEwma PREM_ZERO) d0 = .ok () s' →
        (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
         spansDisjoint dex (88 + DexOff.size) mkt (88 + MktOff.size) →
         (cf > 0 →
           spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
           spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr dex) DexOff.size ∧
           (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
             spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.dataPtr dex) DexOff.size) ∧
           spansDisjoint (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
           spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.keyPtr dex) 32 ∧
           (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
             spansDisjoint (AccountView.dataPtr creatorTok + 72) 57 (AccountView.keyPtr dex) 32)) →
         s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
         s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
         readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
         (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
         (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
           ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
           ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
           s'.mem a = d0.mem a) ∧
         (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
           ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
           ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
           (cf = 0 ∨
             (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
              ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
              (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
                ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
           s'.mem a = s.mem a)) := by
      intro d0 hSpD0Lo hSpD0Hi hFd0 hd0 hDBuf hMBuf hDisjDM hDisjFee
      have hDD := validAccBuf_dataPtr hDBuf
      have hMD := validAccBuf_dataPtr hMBuf
      have hDK := validAccBuf_keyPtr hDBuf
      have h416 : MktOff.size.toNat = 416 := rfl; have h208 : DexOff.size.toNat = 208 := rfl
      have hWords : (MktOff.size >>> 3).toNat = 52 := by decide
      have h0n : (0 : UInt64).toNat = 0 := rfl
      obtain ⟨mid, d1, hd1, kd1⟩ := bind_ok_elim hd0; have ⟨_, hsd1⟩ := loadU64_ok_pure hd1; subst d1
      obtain ⟨mid1, d2, hd2, kd2⟩ := bind_ok_elim kd1; have ⟨_, _, _, hsd2⟩ := checkedAdd64_ok_pure hd2; subst d2
      obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2; have hsd3 := storeU64_ok_pure hd3
      obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3
      have hZ := zeroWordsLoop_ok_pure (by have := hMD.2.2; omega) hd4
      obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4; have hsd5 := storeU32_ok_pure hd5
      obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim kd5; have hsd6 := storeU8_ok_pure hd6
      obtain ⟨_, d7, hd7, kd7⟩ := bind_ok_elim kd6; have hsd7 := storeU16_ok_pure hd7
      obtain ⟨_, d8, hd8, kd8⟩ := bind_ok_elim kd7; have hsd8 := storeU64_ok_pure hd8
      obtain ⟨_, d9, hd9, kd9⟩ := bind_ok_elim kd8
      have hmDex : MktOff.dex.toNat = 16 := rfl
      have hmDexAdd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega)
      have hPkDex := pubkeyCopy_frame_ok_pure (by have := hMD.2.2; omega) hd9
      obtain ⟨_, d10, hd10, kd10⟩ := bind_ok_elim kd9
      have hmOrac : MktOff.oracleAuth.toNat = 48 := rfl
      have hmOracAdd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.oracleAuth (by have := hMD.2.2; omega)
      have hPkOrac := pubkeyCopy_frame_ok_pure (by have := hMD.2.2; omega) hd10
      obtain ⟨_, d11, hd11, kd11⟩ := bind_ok_elim kd10; have hsd11 := storeU64_ok_pure hd11
      obtain ⟨sl, d12, hd12, kd12⟩ := bind_ok_elim kd11
      have hSpD11Eq : d11.stackSp = d0.stackSp := by
        rw [hsd11]; dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
        rw [hPkOrac.1, hPkDex.1, hsd8, hsd7, hsd6, hsd5]
        dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
        rw [hZ.1, hsd3]; rfl
      have ⟨hUd12, _⟩ := getClockSlot_ok_accUnchanged (by rw [hSpD11Eq]; omega) (by rw [hSpD11Eq]; exact hSpD0Hi) hd12
      obtain ⟨_, d13, hd13, kd13⟩ := bind_ok_elim kd12; have hsd13 := storeU64_ok_pure hd13
      obtain ⟨_, d14, hd14, kd14⟩ := bind_ok_elim kd13; have hsd14 := storeU64_ok_pure hd14
      obtain ⟨_, d15, hd15, kd15⟩ := bind_ok_elim kd14; have hsd15 := storeU64_ok_pure hd15
      obtain ⟨_, d16, hd16, kd16⟩ := bind_ok_elim kd15; have hsd16 := storeU64_ok_pure hd16
      obtain ⟨_, d17, hd17, kd17⟩ := bind_ok_elim kd16; have hsd17 := storeU64_ok_pure hd17
      obtain ⟨_, d18, hd18, kd18⟩ := bind_ok_elim kd17; have hsd18 := storeU64_ok_pure hd18
      obtain ⟨_, d19, hd19, kd19⟩ := bind_ok_elim kd18; have hsd19 := storeU64_ok_pure hd19
      obtain ⟨_, d20, hd20, kd20⟩ := bind_ok_elim kd19; have hsd20 := storeU64_ok_pure hd20
      obtain ⟨_, d21, hd21, kd21⟩ := bind_ok_elim kd20; have hsd21 := storeU64_ok_pure hd21
      obtain ⟨_, d22, hd22, kd22⟩ := bind_ok_elim kd21; have hsd22 := storeU64_ok_pure hd22
      obtain ⟨_, d23, hd23, kd23⟩ := bind_ok_elim kd22; have hsd23 := storeU64_ok_pure hd23
      obtain ⟨_, d24, hd24, kd24⟩ := bind_ok_elim kd23; have hsd24 := storeU64_ok_pure hd24
      obtain ⟨_, d25, hd25, kd25⟩ := bind_ok_elim kd24; have hsd25 := storeU64_ok_pure hd25
      obtain ⟨_, d26, hd26, kd26⟩ := bind_ok_elim kd25; have hsd26 := storeU64_ok_pure hd26
      obtain ⟨_, d27, hd27, kd27⟩ := bind_ok_elim kd26; have hsd27 := storeU64_ok_pure hd27
      obtain ⟨_, d28, hd28, kd28⟩ := bind_ok_elim kd27; have hsd28 := storeU64_ok_pure hd28
      -- Compress `d10 → d28` frame: every write lies in `[mData + 112, mData + 360)` and skips `184..248` (`oiLong, oiShort, rawBasis, ins, res`)!
      have hTailFrame : ∀ (d29 : SvmState),
          (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardRecipient) 32 a → d29.mem a = d28.mem a) →
          (do storeU64 (AccountView.dataPtr mkt) MktOff.fundingCfg fc
              storeU64 (AccountView.dataPtr mkt) MktOff.premiumEwma PREM_ZERO) d29 = .ok () s' →
          s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
          s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
          readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
          (s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.insurance) = 0 ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.realizedPool) = 0 ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = 0 ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = 0 ∧
          (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
            ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
            s'.mem a = d0.mem a) ∧
          (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
            ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
            (cf = 0 ∨
              (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
               ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
               (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
                 ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
            s'.mem a = s.mem a) := by
        intro d29 hFd29 hd29
        obtain ⟨_, d30, hd30, kd30⟩ := bind_ok_elim hd29; have hsd30 := storeU64_ok_pure hd30
        have hsd31 := storeU64_ok_pure kd30
        -- Helper: any address `a ≥ ACC_MEM_LO` outside `[mData + 112, mData + 216) ∪ [mData + 288, mData + 360) ∪ [mData + 368, mData + 416)` is preserved from `d10` to `s'`!
        have hEqFrom10 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            (a.toNat < (AccountView.dataPtr mkt).toNat + 112 ∨
             ((AccountView.dataPtr mkt).toNat + 216 ≤ a.toNat ∧ a.toNat < (AccountView.dataPtr mkt).toNat + 288) ∨
             ((AccountView.dataPtr mkt).toNat + 360 ≤ a.toNat ∧ a.toNat < (AccountView.dataPtr mkt).toNat + 368) ∨
             (AccountView.dataPtr mkt).toNat + 416 ≤ a.toNat) →
            s'.mem a = d10.mem a := by
          intro a haLo hSafe
          have hWr64 : ∀ (st : SvmState) (off v : UInt64),
              ((112 ≤ off.toNat ∧ off.toNat + 8 ≤ 216) ∨ (288 ≤ off.toNat ∧ off.toNat + 8 ≤ 360) ∨
               (368 ≤ off.toNat ∧ off.toNat + 8 ≤ 416)) →
              (st.writeU64 (AccountView.dataPtr mkt + off) v).mem a = st.mem a := fun st off v ho => by
            have hadd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hMD.2.2; omega)
            exact mem_writeU64_outside_pure st _ a v (by have := hMD.2.2; omega) (fun ⟨h1, h2⟩ => by
              have h8 : (8 : UInt64).toNat = 8 := rfl; rcases ho with h | h | h <;> rcases hSafe with s1 | s2 | s3 | s4 <;> omega)
          have hRecOut : ¬ inSpan (AccountView.dataPtr mkt + MktOff.rewardRecipient) 32 a := by
            have hr : MktOff.rewardRecipient.toNat = 368 := rfl
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have hadd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardRecipient (by have := hMD.2.2; omega)
            unfold inSpan; rcases hSafe with s1 | s2 | s3 | s4 <;> omega
          rw [hsd31, hWr64 d30 MktOff.premiumEwma PREM_ZERO (by decide),
              hsd30, hWr64 d29 MktOff.fundingCfg fc (by decide),
              hFd29 a haLo hRecOut,
              hsd28, hWr64 d27 MktOff.rewardBps rewBps (by decide),
              hsd27, hWr64 d26 MktOff.minMm minMm (by decide),
              hsd26, hWr64 d25 MktOff.kShort K_ZERO (by decide),
              hsd25, hWr64 d24 MktOff.kLong K_ZERO (by decide),
              hsd24, hWr64 d23 MktOff.adlShort ADL_ONE (by decide),
              hsd23, hWr64 d22 MktOff.adlLong ADL_ONE (by decide),
              hsd22, hWr64 d21 MktOff.maxOi moi (by decide),
              hsd21, hWr64 d20 MktOff.maxInsDrawBps midr (by decide),
              hsd20, hWr64 d19 MktOff.maxMoveBps mmv (by decide),
              hsd19, hWr64 d18 MktOff.tradeFeeBps tf (by decide),
              hsd18, hWr64 d17 MktOff.liqFeeBps lf (by decide),
              hsd17, hWr64 d16 MktOff.mmBps mm (by decide),
              hsd16, hWr64 d15 MktOff.imBps im (by decide),
              hsd15, hWr64 d14 MktOff.maxStaleness ms (by decide),
              hsd14, hWr64 d13 MktOff.exitWindow ew (by decide),
              hsd13, hWr64 d12 MktOff.lastOracleSlot sl (by decide),
              hUd12.memAbove a haLo,
              hsd11, hWr64 d10 MktOff.markPrice ip (by decide)]
        -- Also any address in `[mData + 216, mData + 288) ∪ [mData + 360, mData + 368)` is 0 in `d10` (and hence in `s'`!):
        have hZeroIn10 : ∀ a : UInt64,
            (((AccountView.dataPtr mkt).toNat + 216 ≤ a.toNat ∧ a.toNat < (AccountView.dataPtr mkt).toNat + 288) ∨
             ((AccountView.dataPtr mkt).toNat + 360 ≤ a.toNat ∧ a.toNat < (AccountView.dataPtr mkt).toNat + 368)) →
            d10.mem a = 0 := by
          intro a ha
          have hOutOrac : ¬ inSpan (AccountView.dataPtr mkt + MktOff.oracleAuth) 32 a := by
            have h32 : (32 : UInt64).toNat = 32 := rfl; unfold inSpan; rcases ha with h | h <;> omega
          have hOutDex : ¬ inSpan (AccountView.dataPtr mkt + MktOff.dex) 32 a := by
            have h32 : (32 : UInt64).toNat = 32 := rfl; unfold inSpan; rcases ha with h | h <;> omega
          have h8 : (8 : UInt64).toNat = 8 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl; have h2 : (2 : UInt64).toNat = 2 := rfl
          have hm0 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.magic (by have := hMD.2.2; have : MktOff.magic.toNat = 0 := rfl; omega)
          have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; have : MktOff.status.toNat = 4 := rfl; omega)
          have hm6 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.maxFrontBps (by have := hMD.2.2; have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)
          have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.marketId (by have := hMD.2.2; have : MktOff.marketId.toNat = 8 := rfl; omega)
          have h0v : MktOff.magic.toNat = 0 := rfl; have h4v : MktOff.status.toNat = 4 := rfl
          have h6v : MktOff.maxFrontBps.toNat = 6 := rfl; have h8v : MktOff.marketId.toNat = 8 := rfl
          rw [(hPkOrac.2.2.2 a hOutOrac).symm, (hPkDex.2.2.2 a hOutDex).symm,
              hsd8, mem_writeU64_outside_pure d7 _ a mid (by have := hMD.2.2; omega) (fun ⟨h1, h2⟩ => by rcases ha with h | h <;> omega),
              hsd7, mem_writeU16_outside_pure d6 _ a mfb (by have := hMD.2.2; omega) (fun ⟨h1, h2⟩ => by rcases ha with h | h <;> omega),
              hsd6, mem_writeU8_other d5 _ a STATUS_ACTIVE (fun heq => by rw [heq] at ha; rcases ha with h | h <;> omega),
              hsd5, mem_writeU32_outside_pure d4 _ a MAGIC_MARKET (by have := hMD.2.2; omega) (fun ⟨h1, h2⟩ => by rcases ha with h | h <;> omega)]
          have h0n' : (0 : UInt64).toNat = 0 := rfl
          exact hZ.2.2.2.2 a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
        have hReadZero : ∀ off : UInt64,
            ((216 ≤ off.toNat ∧ off.toNat + 8 ≤ 288) ∨ (360 ≤ off.toNat ∧ off.toNat + 8 ≤ 368)) →
            s'.readU64 (AccountView.dataPtr mkt + off) = 0 := fun off ho => by
          have hadd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) off (by have := hMD.2.2; omega)
          apply zeroWords_readU64_zero (by have := hMD.2.2; omega)
          intro a ha1 ha2
          have haLo : ACC_MEM_LO.toNat ≤ a.toNat := by have := hMD.2.1; omega
          rcases ho with h | h
          · rw [hEqFrom10 a haLo (Or.inr (Or.inl ⟨by omega, by omega⟩))]
            exact hZeroIn10 a (Or.inl ⟨by omega, by omega⟩)
          · rw [hEqFrom10 a haLo (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
            exact hZeroIn10 a (Or.inr ⟨by omega, by omega⟩)
        -- 1. `magic` (`@ 0..4`):
        have hMagEq : s'.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET := by
          have h0v : MktOff.magic.toNat = 0 := rfl; have h4v : MktOff.status.toNat = 4 := rfl
          have h6v : MktOff.maxFrontBps.toNat = 6 := rfl; have h8v : MktOff.marketId.toNat = 8 := rfl
          have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
          have hm6 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.maxFrontBps (by have := hMD.2.2; omega)
          have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.marketId (by have := hMD.2.2; omega)
          have hEq5 : memEqRange s'.mem d5.mem (AccountView.dataPtr mkt) 4 := fun a ha => by
            have h4 : (4 : UInt64).toNat = 4 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
            unfold inSpan at ha
            rw [hEqFrom10 a (by have := hMD.2.1; omega) (Or.inl (by omega)),
                (hPkOrac.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm,
                (hPkDex.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm,
                hsd8, mem_writeU64_outside_pure d7 _ a mid (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
                hsd7, mem_writeU16_outside_pure d6 _ a mfb (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
                hsd6, mem_writeU8_other d5 _ a STATUS_ACTIVE (fun heq => by rw [heq] at ha; omega)]
          have h4 : (4 : UInt64).toNat = 4 := rfl
          rw [readU32_eq_of_memEqRange s' d5 rfl rfl hEq5 (by have := hMD.2.2; omega) (by decide), hsd5]
          have hAdd0 : AccountView.dataPtr mkt + MktOff.magic = AccountView.dataPtr mkt := UInt64.add_zero _
          rw [hAdd0]
          exact readU32_writeU32_const_same d4 (AccountView.dataPtr mkt) MAGIC_MARKET (by have := hMD.2.2; omega)
        -- 2. `status` (`@ 4`):
        have hStEq : s'.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
          have h4v : MktOff.status.toNat = 4 := rfl; have h6v : MktOff.maxFrontBps.toNat = 6 := rfl
          have h8v : MktOff.marketId.toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
          have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega)
          have hm6 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.maxFrontBps (by have := hMD.2.2; omega)
          have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.marketId (by have := hMD.2.2; omega)
          rw [hEqFrom10 _ (by have := hMD.2.1; omega) (Or.inl (by omega)),
              (hPkOrac.2.2.2 _ (fun hin => by unfold inSpan at hin; omega)).symm,
              (hPkDex.2.2.2 _ (fun hin => by unfold inSpan at hin; omega)).symm,
              hsd8, mem_writeU64_outside_pure d7 _ _ mid (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
              hsd7, mem_writeU16_outside_pure d6 _ _ mfb (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
              hsd6, mem_writeU8_same]
        -- 3. `dex` pubkey (`@ 16..48`):
        have hDexPkEq : readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey s (AccountView.keyPtr dex) := by
          have hEq9 : readPubkey s' (AccountView.dataPtr mkt + MktOff.dex) = readPubkey d9 (AccountView.dataPtr mkt + MktOff.dex) := by
            apply readPubkey_eq_of_mem_span_pure s' d9 _ (by have := hMD.2.2; omega)
            intro a ha1 ha2
            have h32 : (32 : UInt64).toNat = 32 := rfl
            rw [hEqFrom10 a (by have := hMD.2.1; omega) (Or.inl (by omega)),
                (hPkOrac.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm]
          have hDisjKeyMkt : spansDisjoint (AccountView.dataPtr mkt + MktOff.dex) 32 (AccountView.keyPtr dex) 32 := by
            have h32 : (32 : UInt64).toNat = 32 := rfl
            have h88D : (88 + DexOff.size).toNat = 88 + DexOff.size.toNat := by
              have : (88 : UInt64).toNat = 88 := rfl; exact u64_add_toNat_noWrap 88 DexOff.size (by have := hDBuf.2; omega)
            have h88M : (88 + MktOff.size).toNat = 88 + MktOff.size.toNat := by
              have : (88 : UInt64).toNat = 88 := rfl; exact u64_add_toNat_noWrap 88 MktOff.size (by have := hMBuf.2; omega)
            rcases hDisjDM with hL | hR
            · exact Or.inr (by omega)
            · exact Or.inl (by omega)
          have hPk9 := pubkeyCopy_readPubkey_eq (by have := hMD.2.2; omega) (by have := hDBuf.2; omega) hDisjKeyMkt hd9
          have hKeyD8 : readPubkey d8 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
            apply readPubkey_eq_of_mem_span_pure d8 s _ (by have := hDBuf.2; omega)
            intro a ha1 ha2
            have h88D : (88 + DexOff.size).toNat = 88 + DexOff.size.toNat := by
              have : (88 : UInt64).toNat = 88 := rfl; exact u64_add_toNat_noWrap 88 DexOff.size (by have := hDBuf.2; omega)
            have h88M : (88 + MktOff.size).toNat = 88 + MktOff.size.toNat := by
              have : (88 : UInt64).toNat = 88 := rfl; exact u64_add_toNat_noWrap 88 MktOff.size (by have := hMBuf.2; omega)
            have hOutM : ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a := by
              unfold inSpan; rcases hDisjDM with hL | hR <;> omega
            have hNm : DexOff.nextMarketId.toNat = 136 := rfl
            have hNmAdd := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.nextMarketId (by have := hDD.2.2; omega)
            have h8 : (8 : UInt64).toNat = 8 := rfl
            have h0n' : (0 : UInt64).toNat = 0 := rfl
            rw [hsd8, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.marketId) (by decide) hOutM,
                hsd7, mem_writeU16_of_not_inSpan_base hMD.2.2 (off := MktOff.maxFrontBps) (by decide) hOutM,
                hsd6, mem_writeU8_of_not_inSpan_base hMD.2.2 (off := MktOff.status) (by decide) hOutM,
                hsd5, mem_writeU32_of_not_inSpan_base hMD.2.2 (off := MktOff.magic) (by decide) hOutM,
                hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hOutM ⟨by omega, by omega⟩),
                hsd3, mem_writeU64_outside_pure d0 _ a mid1 (by have := hDD.2.2; omega) (fun ⟨h1, _⟩ => by omega)]
            apply hFd0 a (by have := hDBuf.1; omega)
            by_cases hcf0 : cf = 0
            · exact Or.inl hcf0
            · right
              have hcfPos : cf > 0 := UInt64.lt_iff_toNat_lt.mpr (by
                have : cf.toNat ≠ 0 := fun h0 => hcf0 (u64_eq_of_toNat h0); omega)
              have ⟨_, _, _, hD1, hD2, hD3⟩ := hDisjFee hcfPos
              have h32 : (32 : UInt64).toNat = 32 := rfl
              refine ⟨fun hin => by unfold inSpan at hin; rcases hD1 with h | h <;> omega,
                fun hin => by unfold inSpan at hin; rcases hD2 with h | h <;> omega, ?_⟩
              rcases hD3 with h0 | hd3
              · exact Or.inl h0
              · right; intro hin; unfold inSpan at hin; rcases hd3 with h | h <;> omega
          rw [hEq9, hPk9, hKeyD8]
        -- 4. `rewardBps` (`@ 352..360`):
        have hRewEq : s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = rewBps := by
          have hr352 : MktOff.rewardBps.toNat = 352 := rfl
          have hadd := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardBps (by have := hMD.2.2; omega)
          have hEq28 : s'.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) = d28.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps) := by
            apply readU64_eq_of_mem_span_pure s' d28 _ (by have := hMD.2.2; omega)
            intro a ha1 ha2
            have h32 : (32 : UInt64).toNat = 32 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
            have hrf := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardRecipient (by have := hMD.2.2; have : MktOff.rewardRecipient.toNat = 368 := rfl; omega)
            have hfc := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.fundingCfg (by have := hMD.2.2; have : MktOff.fundingCfg.toNat = 400 := rfl; omega)
            have hpe := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.premiumEwma (by have := hMD.2.2; have : MktOff.premiumEwma.toNat = 408 := rfl; omega)
            have : MktOff.rewardRecipient.toNat = 368 := rfl; have : MktOff.fundingCfg.toNat = 400 := rfl; have : MktOff.premiumEwma.toNat = 408 := rfl
            rw [hsd31, mem_writeU64_outside_pure d30 _ a PREM_ZERO (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
                hsd30, mem_writeU64_outside_pure d29 _ a fc (by have := hMD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
                hFd29 a (by have := hMD.2.1; omega) (fun hin => by unfold inSpan at hin; omega)]
          rw [hEq28, hsd28, readU64_writeU64_same_pure]
        have hFromD0 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
            ¬ inSpan (AccountView.dataPtr dex + DexOff.nextMarketId) 8 a →
            ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → s'.mem a = d0.mem a := by
          intro a haLo hNNm hNMkt
          have hOut10 : a.toNat < (AccountView.dataPtr mkt).toNat + 112 ∨ (AccountView.dataPtr mkt).toNat + 416 ≤ a.toNat := by
            unfold inSpan at hNMkt; omega
          have hEq10 : s'.mem a = d10.mem a := hEqFrom10 a haLo (by rcases hOut10 with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)))
          have h0n' : (0 : UInt64).toNat = 0 := rfl
          rw [hEq10,
              (hPkOrac.2.2.2 a (fun hin => hNMkt (inSpan_sub_offset hMD.2.2 (by decide) hin))).symm,
              (hPkDex.2.2.2 a (fun hin => hNMkt (inSpan_sub_offset hMD.2.2 (by decide) hin))).symm,
              hsd8, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.marketId) (by decide) hNMkt,
              hsd7, mem_writeU16_of_not_inSpan_base hMD.2.2 (off := MktOff.maxFrontBps) (by decide) hNMkt,
              hsd6, mem_writeU8_of_not_inSpan_base hMD.2.2 (off := MktOff.status) (by decide) hNMkt,
              hsd5, mem_writeU32_of_not_inSpan_base hMD.2.2 (off := MktOff.magic) (by decide) hNMkt,
              hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hNMkt ⟨by omega, by omega⟩),
              hsd3, mem_writeU64_outside_pure d0 _ a mid1 (by
                have : DexOff.nextMarketId.toNat = 136 := rfl
                have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.nextMarketId (by have := hDD.2.2; omega)
                have := hDD.2.2; omega) hNNm]
        refine ⟨hMagEq, hStEq, hDexPkEq, by rw [hRewEq]; exact hRbLe,
          hReadZero MktOff.insurance (by decide),
          hReadZero MktOff.realizedPool (by decide),
          hReadZero MktOff.rewardAccrued (by decide),
          hReadZero MktOff.oiLong (by decide),
          hReadZero MktOff.oiShort (by decide), hFromD0,
          fun a haLo hNNm hNMkt hNFee => (hFromD0 a haLo hNNm hNMkt).trans (hFd0 a haLo hNFee)⟩
      by_cases hRp : rewBps > 0
      · simp only [hRp, ↓reduceIte] at kd28
        obtain ⟨_, d29, hd29, kd29⟩ := bind_ok_elim kd28
        have hPkRec := pubkeyCopy_frame_ok_pure (by
          have : MktOff.rewardRecipient.toNat = 368 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.rewardRecipient (by have := hMD.2.2; omega)
          have := hMD.2.2; omega) hd29
        exact hTailFrame d29 (fun a _ hout => (hPkRec.2.2.2 a hout).symm) kd29
      · simp only [hRp, ↓reduceIte] at kd28
        exact hTailFrame d28 (fun _ _ _ => rfl) kd28
    -- Now case split on `cf > 0`:
    by_cases hCf : cf > 0
    · simp only [hCf, ↓reduceIte] at kc12
      obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim kc12; have ⟨hse1, _⟩ := requireKeyEq_ok_pure he1; subst e1
      obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim ke1; have ⟨hse2, hFvNeVp⟩ := requireKeyNe_ok_pure he2; subst e2
      obtain ⟨dec, e3, he3, ke3⟩ := bind_ok_elim ke2; have ⟨_, hse3⟩ := loadU8_ok_pure he3; subst e3
      obtain ⟨_, e4, he4, ke4⟩ := bind_ok_elim ke3
      refine ⟨cf, fun _ hTpBuf hCt0 hFv0 => ?_, fun hDBuf hMBuf hTpBuf hCrBuf hDisjDM hDisjFee => ?_⟩
      · have hTokC10 : readPubkey c10 (AccountView.keyPtr tokProg) = splTokenProgId := by
          rw [← hTokId]; exact keyPtr_eq_of_hdr_eq hTpBuf (fun a ha => hUc10.memAbove a (by unfold inSpan at ha; have := hTpBuf.1; omega))
        have ⟨_, hCtC10, hFvC10, _, _, _, _, _⟩ := hSplLaw.1 tokProg creatorTok mint feeVaultTok creator cf dec c10 e4 hUc10.cpiEq hTokC10 he4
        exact ⟨splTokAcc_of_hdr_eq hCt0 (fun a ha => hUc10.memAbove a (by unfold inSpan at ha; have := hCt0.1; omega)) hCtC10,
               splTokAcc_of_hdr_eq hFv0 (fun a ha => hUc10.memAbove a (by unfold inSpan at ha; have := hFv0.1; omega)) hFvC10⟩
      have ⟨hCtBuf, hFvBuf, hDisjFee'⟩ := hDisjFee hCf
      have hTpK := validAccBuf_keyPtr hTpBuf
      have hTokC10 : readPubkey c10 (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [← hTokId]; apply readPubkey_eq_of_mem_span_pure c10 s _ (by have := hTpBuf.2; omega)
        intro a ha1 _; exact hUc10.memAbove a (by have := hTpBuf.1; omega)
      have ⟨_, _, _, hAuthC10, hSpE4, hSpE4Lo, hNeE4, hEqE4⟩ :=
        hSplLaw.1 tokProg creatorTok mint feeVaultTok creator cf dec c10 e4 hUc10.cpiEq hTokC10 he4
      have hFvK := validAccBuf_keyPtr hFvBuf
      have hDD := validAccBuf_dataPtr hDBuf
      have hCrK := validAccBuf_keyPtr hCrBuf
      have hCtD := validAccBuf_dataPtr hCtBuf
      have hFvD := validAccBuf_dataPtr hFvBuf
      have hFvNeVpS : readPubkey s (AccountView.keyPtr feeVaultTok) ≠ readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) := by
        have h1 : readPubkey c10 (AccountView.keyPtr feeVaultTok) = readPubkey s (AccountView.keyPtr feeVaultTok) :=
          readPubkey_eq_of_mem_span_pure c10 s _ (by have := hFvBuf.2; omega)
            (fun a ha1 _ => hUc10.memAbove a (by have := hFvBuf.1; omega))
        have h2 : readPubkey c10 (AccountView.dataPtr dex + DexOff.vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) := by
          have hv : DexOff.vaultPda.toNat = 72 := rfl; have h208 : DexOff.size.toNat = 208 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultPda (by have := hDD.2.2; omega)
          exact readPubkey_eq_of_mem_span_pure c10 s _ (by have := hDD.2.2; omega)
            (fun a ha1 _ => hUc10.memAbove a (by have := hDD.2.1; omega))
        rw [← h1, ← h2]; exact hFvNeVp
      have hAuthS : readPubkey s (AccountView.dataPtr creatorTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr creator) ∨
          s.readU32 (AccountView.dataPtr creatorTok + 72) = 1 := by
        have h1 : readPubkey c10 (AccountView.dataPtr creatorTok + SPL_TOKEN_OWNER_OFF) =
            readPubkey s (AccountView.dataPtr creatorTok + SPL_TOKEN_OWNER_OFF) := by
          have ho : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
          have := u64_add_toNat_noWrap (AccountView.dataPtr creatorTok) SPL_TOKEN_OWNER_OFF (by have := hCtD.2.2; omega)
          exact readPubkey_eq_of_mem_span_pure c10 s _ (by have := hCtD.2.2; omega)
            (fun a ha1 _ => hUc10.memAbove a (by have := hCtD.2.1; omega))
        have h2 : readPubkey c10 (AccountView.keyPtr creator) = readPubkey s (AccountView.keyPtr creator) :=
          readPubkey_eq_of_mem_span_pure c10 s _ (by have := hCrBuf.2; omega)
            (fun a ha1 _ => hUc10.memAbove a (by have := hCrBuf.1; omega))
        have h3 : c10.readU32 (AccountView.dataPtr creatorTok + 72) = s.readU32 (AccountView.dataPtr creatorTok + 72) := by
          have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
          exact readU32_eq_of_memEqRange c10 s rfl rfl (base := AccountView.dataPtr creatorTok) (sz := SPL_TOKEN_SIZE)
            (fun a ha => hUc10.memAbove a (by unfold inSpan at ha; have := hCtD.2.1; omega)) hCtD.2.2 (by decide)
        rw [← h1, ← h2, ← h3]; exact hAuthC10
      have hDelEq : c10.readU32 (AccountView.dataPtr creatorTok + 72) = s.readU32 (AccountView.dataPtr creatorTok + 72) :=
        readU32_eq_of_memEqRange c10 s rfl rfl (base := AccountView.dataPtr creatorTok) (sz := SPL_TOKEN_SIZE)
          (fun a ha => hUc10.memAbove a (by unfold inSpan at ha; have := hCtD.2.1; omega)) hCtD.2.2 (by decide)
      have hFe4 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          (cf = 0 ∨
            (¬ inSpan (AccountView.dataPtr creatorTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
             ¬ inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
             (s.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
               ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a))) →
          e4.mem a = s.mem a := by
        intro a haLo hcnd
        rcases hcnd with h0 | ⟨h1, h2, h3⟩
        · exfalso; rw [h0] at hCf; exact absurd hCf (by decide)
        · have h3' : c10.readU32 (AccountView.dataPtr creatorTok + 72) = 0 ∨
              ¬ inSpan (AccountView.dataPtr creatorTok + 72) 57 a := by rw [hDelEq]; exact h3
          by_cases hEqTok : creatorTok = feeVaultTok
          · rw [(hEqE4 hEqTok).2 a haLo h3', hUc10.memAbove a haLo]
          · rw [(hNeE4 hEqTok).2.2 a haLo h1 h2 h3', hUc10.memAbove a haLo]
      have hE4SpLo : 40 ≤ e4.stackSp.toNat := by
        have := hUc10.stackLe; omega
      have hAF := hAfterFee e4 hE4SpLo (Nat.le_trans hSpE4 (Nat.le_trans hUc10.stackLe hSpHi))
        hFe4 ke4 hDBuf hMBuf hDisjDM (fun _ => hDisjFee')
      have hFvGe : spansDisjoint (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 (AccountView.dataPtr mkt) MktOff.size →
          splBalance s feeVaultTok ≤ splBalance s' feeVaultTok := by
        intro hDisjFvM
        have hFvAmt : (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF).toNat = (AccountView.dataPtr feeVaultTok).toNat + 64 :=
          u64_add_toNat_noWrap _ _ (by have := hFvD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
        have hBalC10 : splBalance c10 feeVaultTok = splBalance s feeVaultTok := by
          unfold splBalance; apply congrArg UInt64.toNat
          exact readU64_eq_of_mem_span_pure c10 s _ (by have := hFvD.2.2; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
            (fun a ha1 _ => hUc10.memAbove a (by have := hFvD.2.1; omega))
        have hBalS' : splBalance s' feeVaultTok = splBalance e4 feeVaultTok := by
          unfold splBalance; apply congrArg UInt64.toNat
          have hDisjFvD := hDisjFee'.2.1
          apply readU64_eq_of_mem_span_pure s' e4 _ (by have := hFvD.2.2; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
          intro a ha1 ha2
          have hInFv : inSpan (AccountView.dataPtr feeVaultTok + SPL_TOKEN_AMOUNT_OFF) 8 a :=
            ⟨ha1, by have : (8 : UInt64).toNat = 8 := rfl; omega⟩
          exact hAF.2.2.2.2.2.2.2.2.2.1 a (by have := hFvD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDisjFvD hInFv (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (spansDisjoint_not_inSpan hDisjFvM hInFv)
        rw [hBalS', ← hBalC10]
        by_cases hEqTok : creatorTok = feeVaultTok
        · subst hEqTok; rw [(hEqE4 rfl).1]; exact Nat.le_refl _
        · rw [(hNeE4 hEqTok).2.1]; exact Nat.le_add_right _ _
      exact ⟨fun _ => ⟨hFvNeVpS, hAuthS, hFvGe⟩,
        hAF.1, hAF.2.1, hAF.2.2.1, hAF.2.2.2.1, hAF.2.2.2.2.1, hAF.2.2.2.2.2.1, hAF.2.2.2.2.2.2.1,
        hAF.2.2.2.2.2.2.2.1, hAF.2.2.2.2.2.2.2.2.1, hAF.2.2.2.2.2.2.2.2.2.2⟩
    · simp only [hCf, ↓reduceIte] at kc12
      have h0n' : (0 : UInt64).toNat = 0 := rfl
      have hCf0 : cf = 0 := u64_eq_of_toNat (by
        have : ¬ (0 < cf.toNat) := fun h1 => hCf (UInt64.lt_iff_toNat_lt.mpr (by omega)); omega)
      refine ⟨cf, fun hgt _ _ _ => absurd hgt hCf, fun hDBuf hMBuf _ _ hDisjDM hDisjFee => ?_⟩
      have hAF := hAfterFee c10 (by omega) (Nat.le_trans hUc10.stackLe hSpHi)
        (fun a haLo _ => hUc10.memAbove a haLo) kc12 hDBuf hMBuf hDisjDM (fun hgt => absurd hgt hCf)
      exact ⟨fun hgt => absurd hgt hCf,
        hAF.1, hAF.2.1, hAF.2.2.1, hAF.2.2.2.1, hAF.2.2.2.2.1, hAF.2.2.2.2.2.1, hAF.2.2.2.2.2.2.1,
        hAF.2.2.2.2.2.2.2.1, hAF.2.2.2.2.2.2.2.2.1, hAF.2.2.2.2.2.2.2.2.2.2⟩
  by_cases hRp : rewBps > 0
  · replace kb16 := ops_ite_true hRp kb16
    obtain ⟨_, b17, hb17, kb17⟩ := bind_ok_elim kb16; have ⟨_, hsb17⟩ := require_ok_elim hb17; subst b17
    obtain ⟨_, b18, hb18, kb18⟩ := bind_ok_elim kb17; have hsb18 := pubkeyIsZero_ok_pure hb18; subst b18
    obtain ⟨_, b19, hb19, kb19⟩ := bind_ok_elim kb18; have ⟨_, hsb19⟩ := require_ok_elim hb19; subst b19
    obtain ⟨cf, hRest⟩ := hAfterRewCheck s rfl kb19
    exact ⟨dex, mkt, mint, oracleAuth, creatorRaw, creator, creatorTok, feeVaultTokRaw, feeVaultTok, tokProg,
      ix, progId, cf, h0, ha5, ha7, hCrSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktFresh, hTokId, hRest⟩
  · replace kb16 := ops_ite_false hRp kb16
    obtain ⟨cf, hRest⟩ := hAfterRewCheck s rfl kb16
    exact ⟨dex, mkt, mint, oracleAuth, creatorRaw, creator, creatorTok, feeVaultTokRaw, feeVaultTok, tokProg,
      ix, progId, cf, h0, ha5, ha7, hCrSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktFresh, hTokId, hRest⟩

/-- **Op 3 (`handleUpdateMarketAuth`)**: unconditionally fails (`PErr.unauthorized`)! -/
theorem compiled_op3_updateMarketAuth_fails (input : Ptr) (s s' : SvmState) :
    Program.handleUpdateMarketAuth input s ≠ .ok () s' := by
  unfold Program.handleUpdateMarketAuth SolanaM.fail; intro h; cases h

/-! ===========================================================================
    SECTION 4: OP 4 (`handleUpdateOracle`) — PRICES / k / FUNDING / EWMA FREE!
    =========================================================================== -/

private structure OracleMktPres (mData : Ptr) (s s' : SvmState) : Prop where
  memOutside : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
    ¬ inSpan mData MktOff.size a → s'.mem a = s.mem a
  mktMeta : MktMetaEq mData s s'
  insEq   : mktIns s' mData = mktIns s mData
  resEq   : mktRes s' mData = mktRes s mData
  rewEq   : mktRew s' mData = mktRew s mData
  oiLEq   : s'.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.oiLong)
  oiSEq   : s'.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.oiShort)
  mfbEq   : s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps)
  shEq    : s'.readU64 (mData + MktOff.totalInsShares) = s.readU64 (mData + MktOff.totalInsShares)
  stackLe : s'.stackSp.toNat ≤ s.stackSp.toNat

private theorem OracleMktPres.refl (m : Ptr) (s : SvmState) : OracleMktPres m s s :=
  ⟨fun _ _ _ => rfl, .refl m s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

private theorem OracleMktPres.trans {m : Ptr} {s₁ s₂ s₃ : SvmState}
    (h1 : OracleMktPres m s₁ s₂) (h2 : OracleMktPres m s₂ s₃) : OracleMktPres m s₁ s₃ :=
  ⟨fun a ha ho => (h2.memOutside a ha ho).trans (h1.memOutside a ha ho),
   h1.mktMeta.trans h2.mktMeta, h2.insEq.trans h1.insEq, h2.resEq.trans h1.resEq,
   h2.rewEq.trans h1.rewEq, h2.oiLEq.trans h1.oiLEq, h2.oiSEq.trans h1.oiSEq,
   h2.mfbEq.trans h1.mfbEq, h2.shEq.trans h1.shEq,
   Nat.le_trans h2.stackLe h1.stackLe⟩

private theorem OracleMktPres.toMktInsPres {m : Ptr} {s s' : SvmState}
    (h : OracleMktPres m s s') : MktInsPres m s s' :=
  ⟨h.mfbEq, h.shEq, fun _ _ => by rw [h.insEq]; exact Nat.le_refl _⟩

private theorem OracleMktPres.of_accUnchanged {m : Ptr} {s s' : SvmState}
    (hmLo : ACC_MEM_LO.toNat ≤ m.toNat) (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hU : AccMemUnchanged s s') : OracleMktPres m s s' := by
  have h416 : MktOff.size.toNat = 416 := rfl
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ 416 → s'.readU64 (m + off) = s.readU64 (m + off) := fun off ho => by
    have := u64_add_toNat_noWrap m off (by omega)
    exact hU.readU64_eq (m + off) (by omega) (by omega)
  refine ⟨fun a ha _ => hU.memAbove a ha, ⟨?_, ?_, ?_, hR64 MktOff.rewardBps (by decide)⟩,
    congrArg UInt64.toNat (hR64 MktOff.insurance (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.realizedPool (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.rewardAccrued (by decide)),
    hR64 MktOff.oiLong (by decide), hR64 MktOff.oiShort (by decide), ?_,
    hR64 MktOff.totalInsShares (by decide), hU.stackLe⟩
  · exact readU32_eq_of_memEqRange s' s rfl rfl (base := m) (sz := MktOff.size)
      (fun a ha => hU.memAbove a (by unfold inSpan at ha; omega)) hmHi (by decide)
  · have h4 : MktOff.status.toNat = 4 := rfl
    have := u64_add_toNat_noWrap m MktOff.status (by omega)
    exact hU.readU8_eq (m + MktOff.status) (by omega)
  · have h16 : MktOff.dex.toNat = 16 := rfl
    have := u64_add_toNat_noWrap m MktOff.dex (by omega)
    exact hU.readPubkey_eq (m + MktOff.dex) (by omega) (by omega)
  · exact readU16_eq_of_memEqRange s' s rfl rfl (base := m) (sz := MktOff.size)
      (fun a ha => hU.memAbove a (by unfold inSpan at ha; omega)) hmHi (by decide)

private theorem OracleMktPres.of_writeU8_deficit {m : Ptr} {s : SvmState} {v : UInt8}
    (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64) :
    OracleMktPres m s (s.writeU8 (m + MktOff.deficitMode) v) := by
  have h416 : MktOff.size.toNat = 416 := rfl
  have h5 : MktOff.deficitMode.toNat = 5 := rfl
  have hm5 := u64_add_toNat_noWrap m MktOff.deficitMode (by omega)
  have hR64 : ∀ off : UInt64, 8 ≤ off.toNat → off.toNat + 8 ≤ 416 →
      (s.writeU8 (m + MktOff.deficitMode) v).readU64 (m + off) = s.readU64 (m + off) := fun off ho1 ho2 => by
    have := u64_add_toNat_noWrap m off (by omega)
    exact readU64_eq_of_mem_span_pure _ s (m + off) (by omega) (fun a ha1 _ =>
      mem_writeU8_other s _ a v (fun heq => by rw [heq] at ha1; omega))
  refine ⟨fun a _ ho => mem_writeU8_of_not_inSpan_base hmHi (off := MktOff.deficitMode) (by decide) ho,
    ⟨?_, ?_, ?_, hR64 MktOff.rewardBps (by decide) (by decide)⟩,
    congrArg UInt64.toNat (hR64 MktOff.insurance (by decide) (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.realizedPool (by decide) (by decide)),
    congrArg UInt64.toNat (hR64 MktOff.rewardAccrued (by decide) (by decide)),
    hR64 MktOff.oiLong (by decide) (by decide), hR64 MktOff.oiShort (by decide) (by decide), ?_,
    hR64 MktOff.totalInsShares (by decide) (by decide), Nat.le_refl _⟩
  · have h4 : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange _ s rfl rfl (base := m) (sz := 4) (fun a ha => by
      unfold inSpan at ha
      exact mem_writeU8_other s _ a v (fun heq => by rw [heq] at ha; omega)) (by omega) (by decide)
  · have h4 : MktOff.status.toNat = 4 := rfl
    have := u64_add_toNat_noWrap m MktOff.status (by omega)
    exact mem_writeU8_other s _ _ v (fun heq => by have := congrArg UInt64.toNat heq; omega)
  · have h16 : MktOff.dex.toNat = 16 := rfl
    have := u64_add_toNat_noWrap m MktOff.dex (by omega)
    exact readPubkey_eq_of_mem_span_pure _ s _ (by omega) (fun a ha1 _ =>
      mem_writeU8_other s _ a v (fun heq => by rw [heq] at ha1; omega))
  · have h6 : MktOff.maxFrontBps.toNat = 6 := rfl
    have := u64_add_toNat_noWrap m MktOff.maxFrontBps (by omega)
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hEq2 : memEqRange (s.writeU8 (m + MktOff.deficitMode) v).mem s.mem (m + MktOff.maxFrontBps) 2 := fun a ha => by
      unfold inSpan at ha
      exact mem_writeU8_other s _ a v (fun heq => by rw [heq] at ha; omega)
    have hR := readU16_eq_of_memEqRange _ s rfl rfl (base := m + MktOff.maxFrontBps) (sz := 2) (off := 0) hEq2 (by omega) (by decide)
    rwa [UInt64.add_zero] at hR

private theorem OracleMktPres.of_writeU64_safe {m off v : UInt64} {s : SvmState}
    (hmHi : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hSafe : (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 216) ∨
             (232 ≤ off.toNat ∧ off.toNat + 8 ≤ 248) ∨
             (272 ≤ off.toNat ∧ off.toNat + 8 ≤ 352) ∨
             (368 ≤ off.toNat ∧ off.toNat + 8 ≤ 416)) :
    OracleMktPres m s (s.writeU64 (m + off) v) := by
  have h416 : MktOff.size.toNat = 416 := rfl
  have hfit : off.toNat + 8 ≤ 416 := by rcases hSafe with h | h | h | h <;> omega
  have hmo := u64_add_toNat_noWrap m off (by omega)
  have hR64 : ∀ q : UInt64, q.toNat + 8 ≤ 416 → (off.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ off.toNat) →
      (s.writeU64 (m + off) v).readU64 (m + q) = s.readU64 (m + q) := fun q hq hd =>
    readU64_writeU64_sameAcc_disj s m off q v MktOff.size hmHi hfit hq hd
  refine ⟨fun a _ ho => mem_writeU64_of_not_inSpan_base hmHi hfit ho,
    ⟨?_, ?_, ?_, hR64 MktOff.rewardBps (by decide) (by have : MktOff.rewardBps.toNat = 352 := rfl; rcases hSafe with h | h | h | h <;> omega)⟩,
    congrArg UInt64.toNat (hR64 MktOff.insurance (by decide) (by have : MktOff.insurance.toNat = 224 := rfl; rcases hSafe with h | h | h | h <;> omega)),
    congrArg UInt64.toNat (hR64 MktOff.realizedPool (by decide) (by have : MktOff.realizedPool.toNat = 216 := rfl; rcases hSafe with h | h | h | h <;> omega)),
    congrArg UInt64.toNat (hR64 MktOff.rewardAccrued (by decide) (by have : MktOff.rewardAccrued.toNat = 360 := rfl; rcases hSafe with h | h | h | h <;> omega)),
    hR64 MktOff.oiLong (by decide) (by have : MktOff.oiLong.toNat = 256 := rfl; rcases hSafe with h | h | h | h <;> omega),
    hR64 MktOff.oiShort (by decide) (by have : MktOff.oiShort.toNat = 264 := rfl; rcases hSafe with h | h | h | h <;> omega),
    ?_,
    hR64 MktOff.totalInsShares (by decide) (by have : MktOff.totalInsShares.toNat = 248 := rfl; rcases hSafe with h | h | h | h <;> omega),
    Nat.le_refl _⟩
  · have h4 : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange _ s rfl rfl (base := m) (sz := 4) (fun a ha => by
      unfold inSpan at ha
      exact mem_writeU64_outside_pure s (m + off) a v (by omega) (fun ⟨h1, _⟩ => by rcases hSafe with h | h | h | h <;> omega)) (by omega) (by decide)
  · have h4 : MktOff.status.toNat = 4 := rfl
    have := u64_add_toNat_noWrap m MktOff.status (by omega)
    exact mem_writeU64_outside_pure s (m + off) (m + MktOff.status) v (by omega) (fun ⟨h1, _⟩ => by rcases hSafe with h | h | h | h <;> omega)
  · have h16 : MktOff.dex.toNat = 16 := rfl
    have := u64_add_toNat_noWrap m MktOff.dex (by omega)
    exact readPubkey_eq_of_mem_span_pure _ s _ (by omega) (fun a ha1 ha2 =>
      mem_writeU64_outside_pure s (m + off) a v (by omega) (fun ⟨h1, _⟩ => by rcases hSafe with h | h | h | h <;> omega))
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    exact readU16_eq_of_memEqRange _ s rfl rfl (base := m) (sz := 8) (fun a ha => by
      unfold inSpan at ha
      exact mem_writeU64_outside_pure s (m + off) a v (by omega) (fun ⟨h1, _⟩ => by rcases hSafe with h | h | h | h <;> omega)) (by omega) (by decide)

/-- **Op 4 (`handleUpdateOracle`) extended**:
    Additionally exposes `MktInsPres (AccountView.dataPtr mkt) s s'` (preserving `maxFrontBps`,
    `totalInsShares`, and `mktIns`). -/
theorem compiled_op4_updateOracle_spec_ext {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.mem (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      readPubkey s (AccountView.keyPtr oracleAuth) = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (ValidAccBuf mkt MktOff.size →
        MktMetaEq (AccountView.dataPtr mkt) s s' ∧
        mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) ∧
        mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
        mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → s'.mem a = s.mem a) ∧
        MktInsPres (AccountView.dataPtr mkt) s s') := by
  unfold Program.handleUpdateOracle at h
  obtain ⟨⟨mkt, oracleAuth, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict2_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, hOrSig⟩ := requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
  have ⟨hs4, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨st, s5, h5, k5⟩ := bind_ok_elim k4; have ⟨hst, hs5⟩ := loadU8_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; have ⟨hStB, hs6⟩ := require_ok_elim h6; subst s6
  have hMktAct : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE := by
    have := beq_iff_eq.mp hStB; rw [hst] at this; exact this
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, hOrKey⟩ := requireKeyEq_ok_pure h7; subst s7
  refine ⟨mkt, oracleAuth, ix, progId, h0, hOrSig, hMktOwn, hMktLen, hMktMag, hMktAct, hOrKey, fun hMBuf => ?_⟩
  let mData := AccountView.dataPtr mkt
  have hMD : mData.toNat = mkt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ mData.toNat ∧ mData.toNat + MktOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hMBuf
  obtain ⟨curSlot, s8, h8, k8⟩ := bind_ok_elim k7
  have ⟨hU8, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi h8
  have hsp8 := stack_drop_getClockSlot (by omega) h8
  obtain ⟨lastSlot, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨_, hs9⟩ := loadU64_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := require_ok_elim h10; subst s10
  obtain ⟨newPrice, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
  obtain ⟨fundSign, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := loadU8_ok_pure h12; subst s12
  obtain ⟨fundE6, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨_, hs13⟩ := loadU64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨_, hs14⟩ := require_ok_elim h14; subst s14
  obtain ⟨oldPrice, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := loadU64_ok_pure h15; subst s15
  obtain ⟨oiL, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := loadU64_ok_pure h16; subst s16
  obtain ⟨oiS, s17, h17, k17⟩ := bind_ok_elim k16; have ⟨_, hs17⟩ := loadU64_ok_pure h17; subst s17
  obtain ⟨rL, s18, h18, k18⟩ := bind_ok_elim k17; have ⟨_, hs18⟩ := loadU64_ok_pure h18; subst s18
  obtain ⟨rS, s19, h19, k19⟩ := bind_ok_elim k18; have ⟨_, hs19⟩ := loadU64_ok_pure h19; subst s19
  have hP0 : OracleMktPres mData s s8 := OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU8
  -- Helper for `addU64At` / `subU64At` on safe offsets `kLong` / `kShort`:
  have hAddSafe : ∀ (off d : UInt64) (st1 st2 : SvmState),
      ((272 ≤ off.toNat ∧ off.toNat + 8 ≤ 352) ∨ (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 216)) →
      addU64At mData off d st1 = .ok () st2 → OracleMktPres mData st1 st2 ∧ st2.stackSp = st1.stackSp := fun off d st1 st2 ho ha => by
    have ⟨_, hst⟩ := addU64At_ok_pure ha
    refine ⟨by rw [hst]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by rcases ho with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h),
      by rw [hst]; rfl⟩
  have hSubSafe : ∀ (off d : UInt64) (st1 st2 : SvmState),
      ((272 ≤ off.toNat ∧ off.toNat + 8 ≤ 352) ∨ (48 ≤ off.toNat ∧ off.toNat + 8 ≤ 216)) →
      subU64At mData off d st1 = .ok () st2 → OracleMktPres mData st1 st2 ∧ st2.stackSp = st1.stackSp := fun off d st1 st2 ho ha => by
    have ⟨_, hst⟩ := subU64At_ok_pure ha
    refine ⟨by rw [hst]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by rcases ho with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h),
      by rw [hst]; rfl⟩
  -- Tail helper after `if isEmpty then ... else ...`:
  let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  have hAfterEmpty : ∀ (eFS : UInt8) (eFE : UInt64) (t0 : SvmState),
      OracleMktPres mData s t0 → 128 ≤ t0.stackSp.toNat → t0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        let maxOiCur := if oiL > oiS then oiL else oiS
        if maxOiCur > 0 then
          let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
          SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        let adlL ← loadU64 mData MktOff.adlLong
        let adlS ← loadU64 mData MktOff.adlShort
        if newPrice > oldPrice then
          addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
          let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
          subU64At mData MktOff.kShort dkS
        else if oldPrice > newPrice then
          let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
          subU64At mData MktOff.kLong dkL
          addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
        if eFE > 0 then
          if eFS == 0 then
            let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
          else
            let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
            subU64At mData MktOff.kShort dkS
            addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) t0 = .ok () s' →
      OracleMktPres mData s s' := by
    intro eFS eFE t0 hPt0 hSpLo0 hSpHi0 ht0
    -- Step A: optional `maxOiCur > 0`
    have hStepB : ∀ (t1 : SvmState), OracleMktPres mData s t1 → 100 ≤ t1.stackSp.toNat → t1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (do
          let adlL ← loadU64 mData MktOff.adlLong
          let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then
            addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
            subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then
            let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
            subU64At mData MktOff.kLong dkL
            addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
          if eFE > 0 then
            if eFS == 0 then
              let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
              subU64At mData MktOff.kLong dkL
              addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
            else
              let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
              subU64At mData MktOff.kShort dkS
              addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice
          storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) t1 = .ok () s' →
        OracleMktPres mData s s' := by
      intro t1 hPt1 hSpLo1 hSpHi1 ht1
      obtain ⟨adlL, t2, ht2, kt2⟩ := bind_ok_elim ht1; have ⟨_, hst2⟩ := loadU64_ok_pure ht2; subst t2
      obtain ⟨adlS, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨_, hst3⟩ := loadU64_ok_pure ht3; subst t3
      -- Final tail after funding:
      have hFinal : ∀ (tF : SvmState), OracleMktPres mData s tF →
          (do
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) tF = .ok () s' →
          OracleMktPres mData s s' := by
        intro tF hPtF htF
        obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim htF; have hsf1 := storeU64_ok_pure hf1
        obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have hsf2 := storeU64_ok_pure hf2
        obtain ⟨_, f3, hf3, kf3⟩ := bind_ok_elim kf2; have ⟨_, hsf3⟩ := loadU64_ok_pure hf3; subst f3
        have ⟨hLogM, hLogSp, _, hLogCpi⟩ := log64_ok_pure kf3
        have hPf1 : OracleMktPres mData tF f1 := by rw [hsf1]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide)
        have hPf2 : OracleMktPres mData f1 f2 := by rw [hsf2]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide)
        have hPf3 : OracleMktPres mData f2 s' :=
          OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 ⟨fun a _ => by rw [hLogM], by rw [hLogSp]; exact Nat.le_refl _, hLogCpi⟩
        exact ((hPtF.trans hPf1).trans hPf2).trans hPf3
      -- Funding step:
      have hFund : ∀ (tM : SvmState), OracleMktPres mData s tM → 40 ≤ tM.stackSp.toNat → tM.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (do
            if eFE > 0 then
              if eFS == 0 then
                let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
                subU64At mData MktOff.kLong dkL
                addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
              else
                let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
                subU64At mData MktOff.kShort dkS
                addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) tM = .ok () s' →
          OracleMktPres mData s s' := by
        intro tM hPtM hSpLoM hSpHiM htM
        by_cases hFe : eFE > 0
        · replace htM := ops_ite_true hFe htM
          by_cases hFs : (eFS == 0) = true
          · replace htM := ops_ite_true hFs htM
            have hSubAdd : ∀ (dkL : UInt64) (m1 : SvmState),
                OracleMktPres mData s m1 → 24 ≤ m1.stackSp.toNat → m1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
                (do subU64At mData MktOff.kLong dkL; addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
                    storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
                    log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) m1 = .ok () s' →
                OracleMktPres mData s s' := fun dkL m1 hPm1 hSpM1Lo hSpM1Hi km1 => by
              obtain ⟨_, m2, hm2, km2⟩ := bind_ok_elim km1
              have ⟨hPm2, hSpM2⟩ := hSubSafe MktOff.kLong dkL m1 m2 (by decide) hm2
              obtain ⟨dkS, m3, hm3, km3⟩ := bind_ok_elim km2
              have ⟨hU3, _, _⟩ := mulDiv64_ok_accUnchanged (by rw [hSpM2]; omega) (by rw [hSpM2]; exact hSpM1Hi) hm3
              obtain ⟨_, m4, hm4, km4⟩ := bind_ok_elim km3
              have ⟨hPm4, _⟩ := hAddSafe MktOff.kShort dkS m3 m4 (by decide) hm4
              exact hFinal m4 (((hPm1.trans hPm2).trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU3)).trans hPm4) km4
            by_cases hr0 : (rL == 0) = true
            · replace htM := ops_ite_true hr0 htM; exact hSubAdd eFE tM hPtM (by omega) hSpHiM htM
            · replace htM := ops_ite_false hr0 htM
              obtain ⟨dkL, m1, hm1, km1⟩ := bind_ok_elim htM
              have ⟨hU, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHiM hm1
              have hsp := mulDiv64Ceil_stack_drop (by omega) hm1
              exact hSubAdd dkL m1 (hPtM.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU)) (by omega) (Nat.le_trans hU.stackLe hSpHiM) km1
          · replace htM := ops_ite_false hFs htM
            have hSubAdd : ∀ (dkS : UInt64) (m1 : SvmState),
                OracleMktPres mData s m1 → 24 ≤ m1.stackSp.toNat → m1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
                (do subU64At mData MktOff.kShort dkS; addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
                    storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
                    log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) m1 = .ok () s' →
                OracleMktPres mData s s' := fun dkS m1 hPm1 hSpM1Lo hSpM1Hi km1 => by
              obtain ⟨_, m2, hm2, km2⟩ := bind_ok_elim km1
              have ⟨hPm2, hSpM2⟩ := hSubSafe MktOff.kShort dkS m1 m2 (by decide) hm2
              obtain ⟨dkL, m3, hm3, km3⟩ := bind_ok_elim km2
              have ⟨hU3, _, _⟩ := mulDiv64_ok_accUnchanged (by rw [hSpM2]; omega) (by rw [hSpM2]; exact hSpM1Hi) hm3
              obtain ⟨_, m4, hm4, km4⟩ := bind_ok_elim km3
              have ⟨hPm4, _⟩ := hAddSafe MktOff.kLong dkL m3 m4 (by decide) hm4
              exact hFinal m4 (((hPm1.trans hPm2).trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU3)).trans hPm4) km4
            by_cases hr0 : (rS == 0) = true
            · replace htM := ops_ite_true hr0 htM; exact hSubAdd eFE tM hPtM (by omega) hSpHiM htM
            · replace htM := ops_ite_false hr0 htM
              obtain ⟨dkS, m1, hm1, km1⟩ := bind_ok_elim htM
              have ⟨hU, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHiM hm1
              have hsp := mulDiv64Ceil_stack_drop (by omega) hm1
              exact hSubAdd dkS m1 (hPtM.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU)) (by omega) (Nat.le_trans hU.stackLe hSpHiM) km1
        · replace htM := ops_ite_false hFe htM
          exact hFinal tM hPtM htM
      -- Price move step:
      by_cases hGt : newPrice > oldPrice
      · replace kt3 := ops_ite_true hGt kt3
        obtain ⟨dkL, p1, hp1, kp1⟩ := bind_ok_elim kt3
        have ⟨hU1, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) hSpHi1 hp1
        have hsp1 := mulDiv64_stack_drop (by omega) hp1
        obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kp1
        have ⟨hPp2, hSpP2⟩ := hAddSafe MktOff.kLong dkL p1 p2 (by decide) hp2
        have hP2 := (hPt1.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU1)).trans hPp2
        have hHi2 : p2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpP2]; exact Nat.le_trans hU1.stackLe hSpHi1
        have hAfterDkS : ∀ (dkS : UInt64) (p3 : SvmState),
            OracleMktPres mData s p3 → 40 ≤ p3.stackSp.toNat → p3.stackSp.toNat ≤ STACK_MEM_HI.toNat →
            (do subU64At mData MktOff.kShort dkS
                if eFE > 0 then
                  if eFS == 0 then
                    let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
                    subU64At mData MktOff.kLong dkL
                    addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
                  else
                    let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
                    subU64At mData MktOff.kShort dkS
                    addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
                storeU64 mData MktOff.markPrice newPrice
                storeU64 mData MktOff.lastOracleSlot curSlot
                log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) p3 = .ok () s' →
            OracleMktPres mData s s' := fun dkS p3 hPp3 hSpP3Lo hSpP3Hi kp3 => by
          obtain ⟨_, p4, hp4, kp4⟩ := bind_ok_elim kp3
          have ⟨hPp4, hSpP4⟩ := hSubSafe MktOff.kShort dkS p3 p4 (by decide) hp4
          exact hFund p4 (hPp3.trans hPp4) (by rw [hSpP4]; exact hSpP3Lo) (by rw [hSpP4]; exact hSpP3Hi) kp4
        by_cases hr0 : (rS == 0) = true
        · replace kp2 := ops_ite_true hr0 kp2; exact hAfterDkS diff p2 hP2 (by rw [hSpP2]; omega) hHi2 kp2
        · replace kp2 := ops_ite_false hr0 kp2
          obtain ⟨dkS, p3, hp3, kp3⟩ := bind_ok_elim kp2
          have ⟨hU3, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by rw [hSpP2]; omega) hHi2 hp3
          have hsp3 := mulDiv64Ceil_stack_drop (by rw [hSpP2]; omega) hp3
          exact hAfterDkS dkS p3 (hP2.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU3)) (by rw [hSpP2] at hsp3; omega) (Nat.le_trans hU3.stackLe hHi2) kp3
      · replace kt3 := ops_ite_false hGt kt3
        by_cases hLt : oldPrice > newPrice
        · replace kt3 := ops_ite_true hLt kt3
          have hAfterDkL : ∀ (dkL : UInt64) (p1 : SvmState),
              OracleMktPres mData s p1 → 60 ≤ p1.stackSp.toNat → p1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
              (do subU64At mData MktOff.kLong dkL
                  addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
                  if eFE > 0 then
                    if eFS == 0 then
                      let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
                      subU64At mData MktOff.kLong dkL
                      addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
                    else
                      let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
                      subU64At mData MktOff.kShort dkS
                      addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
                  storeU64 mData MktOff.markPrice newPrice
                  storeU64 mData MktOff.lastOracleSlot curSlot
                  log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) p1 = .ok () s' →
              OracleMktPres mData s s' := fun dkL p1 hPp1 hSpP1Lo hSpP1Hi kp1 => by
            obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kp1
            have ⟨hPp2, hSpP2⟩ := hSubSafe MktOff.kLong dkL p1 p2 (by decide) hp2
            obtain ⟨dkS, p3, hp3, kp3⟩ := bind_ok_elim kp2
            have ⟨hU3, _, _⟩ := mulDiv64_ok_accUnchanged (by rw [hSpP2]; omega) (by rw [hSpP2]; exact hSpP1Hi) hp3
            have hsp3 := mulDiv64_stack_drop (by rw [hSpP2]; omega) hp3
            obtain ⟨_, p4, hp4, kp4⟩ := bind_ok_elim kp3
            have ⟨hPp4, hSpP4⟩ := hAddSafe MktOff.kShort dkS p3 p4 (by decide) hp4
            exact hFund p4 (((hPp1.trans hPp2).trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU3)).trans hPp4)
              (by rw [hSpP4]; rw [hSpP2] at hsp3; omega) (by rw [hSpP4]; exact Nat.le_trans hU3.stackLe (by rw [hSpP2]; exact hSpP1Hi)) kp4
          by_cases hr0 : (rL == 0) = true
          · replace kt3 := ops_ite_true hr0 kt3; exact hAfterDkL diff t1 hPt1 (by omega) hSpHi1 kt3
          · replace kt3 := ops_ite_false hr0 kt3
            obtain ⟨dkL, p1, hp1, kp1⟩ := bind_ok_elim kt3
            have ⟨hU1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHi1 hp1
            have hsp1 := mulDiv64Ceil_stack_drop (by omega) hp1
            exact hAfterDkL dkL p1 (hPt1.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hU1)) (by omega) (Nat.le_trans hU1.stackLe hSpHi1) kp1
        · replace kt3 := ops_ite_false hLt kt3
          exact hFund t1 hPt1 (by omega) hSpHi1 kt3
    -- Optional `maxOiCur > 0` check:
    by_cases hOiPos : (if oiL > oiS then oiL else oiS) > 0
    · replace ht0 := ops_ite_true hOiPos ht0
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim ht0
      have ⟨hUa1, _, _⟩ := mulDiv64Ceil_ok_accUnchanged (by omega) hSpHi0 ha1
      have hspa1 := mulDiv64Ceil_stack_drop (by omega) ha1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := require_ok_elim ha2; subst a2
      exact hStepB a1 (hPt0.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hUa1))
        (by omega) (Nat.le_trans hUa1.stackLe hSpHi0) ka2
    · replace ht0 := ops_ite_false hOiPos ht0
      exact hStepB t0 hPt0 (by omega) hSpHi0 ht0
  -- Now branch on `isEmpty`:
  have hRes : OracleMktPres mData s s' := by
    by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
    · replace k19 := ops_ite_true hEmp k19
      obtain ⟨_, e1, he1, ke1⟩ := bind_ok_elim k19; have ⟨_, hse1⟩ := require_ok_elim he1; subst e1
      obtain ⟨_, e2, he2, ke2⟩ := bind_ok_elim ke1; have hse2 := storeU64_ok_pure he2
      obtain ⟨_, e3, he3, ke3⟩ := bind_ok_elim ke2; have hse3 := storeU64_ok_pure he3
      obtain ⟨tp, e4, he4, ke4⟩ := bind_ok_elim ke3; have ⟨_, hse4⟩ := loadU64_ok_pure he4; subst e4
      have hPe2 : OracleMktPres mData s e2 :=
        hP0.trans (by rw [hse2]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide))
      have hPe3 : OracleMktPres mData s e3 :=
        hPe2.trans (by rw [hse3]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide))
      have hSpE3 : e3.stackSp = s8.stackSp := by rw [hse3, hse2]; rfl
      have hAfterDef : ∀ (e5 : SvmState), OracleMktPres mData s e5 → e5.stackSp = s8.stackSp →
          (do
            storeU64 mData MktOff.premiumEwma PREM_ZERO
            let maxOiCur := if oiL > oiS then oiL else oiS
            if maxOiCur > 0 then
              let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
              SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
            let adlL ← loadU64 mData MktOff.adlLong
            let adlS ← loadU64 mData MktOff.adlShort
            if newPrice > oldPrice then
              addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
              let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
              subU64At mData MktOff.kShort dkS
            else if oldPrice > newPrice then
              let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
              subU64At mData MktOff.kLong dkL
              addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
            if (0 : UInt64) > 0 then
              if (0 : UInt8) == 0 then
                let dkL ← if rL == 0 then pure 0 else mulDiv64Ceil oiL 0 rL
                subU64At mData MktOff.kLong dkL
                addU64At mData MktOff.kShort (← mulDiv64 adlS 0 ADL_ONE)
              else
                let dkS ← if rS == 0 then pure 0 else mulDiv64Ceil oiS 0 rS
                subU64At mData MktOff.kShort dkS
                addU64At mData MktOff.kLong (← mulDiv64 adlL 0 ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice (0 : UInt8).toUInt64 0) e5 = .ok () s' →
          OracleMktPres mData s s' := fun e5 hPe5 hSpE5 he5 => by
        obtain ⟨_, e6, he6, ke6⟩ := bind_ok_elim he5; have hse6 := storeU64_ok_pure he6
        have hPe6 : OracleMktPres mData s e6 := hPe5.trans (by rw [hse6]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide))
        have hSpE6 : e6.stackSp = s8.stackSp := by rw [hse6]; exact hSpE5
        exact hAfterEmpty 0 0 e6 hPe6 (by rw [hSpE6]; omega) (by rw [hSpE6]; exact Nat.le_trans hU8.stackLe hSpHi) ke6
      by_cases hTp0 : (tp == 0) = true
      · replace ke4 := ops_ite_true hTp0 ke4
        obtain ⟨_, e5, he5, ke5⟩ := bind_ok_elim ke4; have hse5 := storeU8_ok_pure he5
        exact hAfterDef e5 (hPe3.trans (by rw [hse5]; exact OracleMktPres.of_writeU8_deficit hMD.2.2)) (by rw [hse5]; exact hSpE3) ke5
      · replace ke4 := ops_ite_false hTp0 ke4
        exact hAfterDef e3 hPe3 hSpE3 ke4
    · replace k19 := ops_ite_false hEmp k19
      obtain ⟨rawMM, b1, hb1, kb1⟩ := bind_ok_elim k19; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
      obtain ⟨maxAll, b2, hb2, kb2⟩ := bind_ok_elim kb1
      have ⟨hUb2, _, _⟩ := mulDiv64_ok_accUnchanged (by omega) (Nat.le_trans hU8.stackLe hSpHi) hb2
      have hspb2 := mulDiv64_stack_drop (by omega) hb2
      obtain ⟨fcfg, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
      have hPb2 : OracleMktPres mData s b2 := hP0.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hUb2)
      have hSpB2Hi : b2.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUb2.stackLe (Nat.le_trans hU8.stackLe hSpHi)
      have hAfterFcfg : ∀ (eFS : UInt8) (eFE : UInt64) (r0 : SvmState),
          OracleMktPres mData s r0 → 160 ≤ r0.stackSp.toNat → r0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (do
            let rampThresh := maxAll >>> 1
            if maxAll > 0 && diff >= rampThresh then
              storeU64 mData MktOff.lastRampSlot curSlot
            let maxOiCur := if oiL > oiS then oiL else oiS
            if maxOiCur > 0 then
              let curNot ← mulDiv64Ceil maxOiCur newPrice POS_SCALE
              SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
            let adlL ← loadU64 mData MktOff.adlLong
            let adlS ← loadU64 mData MktOff.adlShort
            if newPrice > oldPrice then
              addU64At mData MktOff.kLong (← mulDiv64 adlL diff ADL_ONE)
              let dkS ← if rS == 0 then pure diff else mulDiv64Ceil oiS diff rS
              subU64At mData MktOff.kShort dkS
            else if oldPrice > newPrice then
              let dkL ← if rL == 0 then pure diff else mulDiv64Ceil oiL diff rL
              subU64At mData MktOff.kLong dkL
              addU64At mData MktOff.kShort (← mulDiv64 adlS diff ADL_ONE)
            if eFE > 0 then
              if eFS == 0 then
                let dkL ← if rL == 0 then pure eFE else mulDiv64Ceil oiL eFE rL
                subU64At mData MktOff.kLong dkL
                addU64At mData MktOff.kShort (← mulDiv64 adlS eFE ADL_ONE)
              else
                let dkS ← if rS == 0 then pure eFE else mulDiv64Ceil oiS eFE rS
                subU64At mData MktOff.kShort dkS
                addU64At mData MktOff.kLong (← mulDiv64 adlL eFE ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eFS.toUInt64 eFE) r0 = .ok () s' →
          OracleMktPres mData s s' := fun eFS eFE r0 hPr0 hSpLoR hSpHiR hr0 => by
        by_cases hRm : (decide (maxAll > 0) && decide (diff ≥ maxAll >>> 1)) = true
        · replace hr0 := ops_ite_true hRm hr0
          obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim hr0; have hsr1 := storeU64_ok_pure hr1
          have hPr1 : OracleMktPres mData s r1 := hPr0.trans (by rw [hsr1]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide))
          have hSpR1 : r1.stackSp = r0.stackSp := by rw [hsr1]; rfl
          exact hAfterEmpty eFS eFE r1 hPr1 (by rw [hSpR1]; omega) (by rw [hSpR1]; exact hSpHiR) kr1
        · replace hr0 := ops_ite_false hRm hr0
          exact hAfterEmpty eFS eFE r0 hPr0 (by omega) hSpHiR hr0
      by_cases hFc : (fcfg != 0) = true
      · replace kb3 := ops_ite_true hFc kb3
        obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim kb3; have ⟨_, hsf1⟩ := require_ok_elim hf1; subst f1
        obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨_, hsf2⟩ := require_ok_elim hf2; subst f2
        obtain ⟨ms, f3, hf3, kf3⟩ := bind_ok_elim kf2; have ⟨_, hsf3⟩ := loadU64_ok_pure hf3; subst f3
        obtain ⟨cp, f4, hf4, kf4⟩ := bind_ok_elim kf3; have ⟨_, hsf4⟩ := loadU64_ok_pure hf4; subst f4
        obtain ⟨⟨fs, fe, np⟩, f5, hf5, kf5⟩ := bind_ok_elim kf4
        have ⟨hUf5, hspf5⟩ := computeBuiltInFunding_ok_accUnchanged (by omega) hSpB2Hi hf5
        obtain ⟨_, f6, hf6, kf6⟩ := bind_ok_elim kf5; have hsf6 := storeU64_ok_pure hf6
        have hPf6 : OracleMktPres mData s f6 :=
          (hPb2.trans (OracleMktPres.of_accUnchanged hMD.2.1 hMD.2.2 hUf5)).trans
            (by rw [hsf6]; exact OracleMktPres.of_writeU64_safe hMD.2.2 (by decide))
        have hSpF6 : f6.stackSp = f5.stackSp := by rw [hsf6]; rfl
        exact hAfterFcfg fs fe f6 hPf6 (by rw [hSpF6]; omega) (by rw [hSpF6]; exact Nat.le_trans hUf5.stackLe hSpB2Hi) kf6
      · replace kb3 := ops_ite_false hFc kb3
        obtain ⟨_, f1, hf1, kf1⟩ := bind_ok_elim kb3; have ⟨_, _, _, hsf1⟩ := checkedAdd64_ok_pure hf1; subst f1
        obtain ⟨_, f2, hf2, kf2⟩ := bind_ok_elim kf1; have ⟨_, hsf2⟩ := require_ok_elim hf2; subst f2
        exact hAfterFcfg fundSign fundE6 b2 hPb2 (by omega) hSpB2Hi kf2
  exact ⟨hRes.mktMeta, hRes.insEq, hRes.resEq, hRes.rewEq, hRes.oiLEq, hRes.oiSEq, hRes.memOutside, hRes.toMktInsPres⟩

/-- **Op 4 (`handleUpdateOracle`)**:
    PRICES, `kLong`, `kShort`, `fundingCfg`, `premiumEwma`, `insFronted`, `deficitMode` ALL FREE!
    Modifies ONLY non-stock market fields inside `mkt.data`, preserving `MktMetaEq`,
    `insurance`, `realizedPool`, `rewardAccrued`, `oiLong`, `oiShort`, and EVERY byte outside `mkt.data`! -/
theorem compiled_op4_updateOracle_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.mem (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      readPubkey s (AccountView.keyPtr oracleAuth) = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (ValidAccBuf mkt MktOff.size →
        MktMetaEq (AccountView.dataPtr mkt) s s' ∧
        mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) ∧
        mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
        mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a → s'.mem a = s.mem a)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, h0, h1, h2, h3, h4, h5, h6, hPost⟩ :=
    compiled_op4_updateOracle_spec_ext hSpLo hSpHi h
  exact ⟨mkt, oracleAuth, ix, progId, h0, h1, h2, h3, h4, h5, h6, fun hB =>
    let ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := hPost hB
    ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩

/-! ===========================================================================
    SECTION 5: OP 5 (`handleInitPortfolio`), OP 6 (`handleDepositCollateral`),
               OP 7 (`handleWithdrawCollateral`)
    =========================================================================== -/

/-- **Op 5 (`handleInitPortfolio`)**:
    Initializes a fresh `Portfolio` (`magic = 0 → MAGIC_PORTFOLIO`, `dex = dex.key`, `owner = owner.key`,
    `capital = totalLockedMm = 0`, `legCount = 0`), mutating ONLY `dex.nextPortfolioId` and `pfl.data`! -/
theorem compiled_op5_initPortfolio_spec {input : Ptr} {s s' : SvmState}
    (h : Program.handleInitPortfolio input s = .ok () s') :
    ∃ (dex pfl owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, ix, progId) s ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = 0 ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size → ValidAccBuf owner 0 →
       spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size) →
       spansDisjoint owner 88 pfl (88 + PflOff.size) →
       spansDisjoint (AccountView.keyPtr owner) 32 (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 →
       s'.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
       readPubkey s' (AccountView.dataPtr pfl + PflOff.dex) = readPubkey s (AccountView.keyPtr dex) ∧
       readPubkey s' (AccountView.dataPtr pfl + PflOff.owner) = readPubkey s (AccountView.keyPtr owner) ∧
       s'.mem (AccountView.dataPtr pfl + PflOff.legCount) = 0 ∧
       s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = 0 ∧
       s'.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) = 0 ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.nextPortfolioId) 8 a →
         ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleInitPortfolio at h
  obtain ⟨⟨dex, pfl, owner, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseStrict3_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hs1, hOwnSig⟩ := requireSigner_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2
  have ⟨hs3, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3
  have ⟨hs4, hPflOwn, hPflLen, hPflFresh⟩ := checkFreshAccount_ok_pure h4; subst s4
  refine ⟨dex, pfl, owner, ix, progId, h0, hOwnSig, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflFresh,
    fun hDBuf hPBuf hOBuf hDisjDP hDisjOP hDisjOD => ?_⟩
  have hDD := validAccBuf_dataPtr hDBuf; have hDK := validAccBuf_keyPtr hDBuf
  have hPD := validAccBuf_dataPtr hPBuf; have hOK := validAccBuf_keyPtr hOBuf
  have h208 : DexOff.size.toNat = 208 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have hWords : (PflOff.size >>> 3).toNat = 122 := by decide
  have h0n : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
  have h88D : (88 + DexOff.size).toNat = 88 + 208 := by decide
  have h88P : (88 + PflOff.size).toNat = 88 + 976 := by decide
  obtain ⟨pid, d1, hd1, kd1⟩ := bind_ok_elim k4; have ⟨_, hsd1⟩ := loadU64_ok_pure hd1; subst d1
  obtain ⟨pid1, d2, hd2, kd2⟩ := bind_ok_elim kd1; have ⟨_, _, _, hsd2⟩ := checkedAdd64_ok_pure hd2; subst d2
  obtain ⟨_, d3, hd3, kd3⟩ := bind_ok_elim kd2; have hsd3 := storeU64_ok_pure hd3
  obtain ⟨_, d4, hd4, kd4⟩ := bind_ok_elim kd3
  have hZ := zeroWordsLoop_ok_pure (by have := hPD.2.2; omega) hd4
  obtain ⟨_, d5, hd5, kd5⟩ := bind_ok_elim kd4; have hsd5 := storeU32_ok_pure hd5
  obtain ⟨_, d6, hd6, kd6⟩ := bind_ok_elim kd5; have hsd6 := storeU8_ok_pure hd6
  obtain ⟨_, d7, hd7, kd7⟩ := bind_ok_elim kd6; have hsd7 := storeU64_ok_pure hd7
  obtain ⟨_, d8, hd8, kd8⟩ := bind_ok_elim kd7
  have hpDex : PflOff.dex.toNat = 24 := rfl; have hpOwn : PflOff.owner.toNat = 56 := rfl
  have hpDexAdd := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hPD.2.2; omega)
  have hpOwnAdd := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hPD.2.2; omega)
  have hPkDex := pubkeyCopy_frame_ok_pure (by have := hPD.2.2; omega) hd8
  have hPkOwn := pubkeyCopy_frame_ok_pure (by have := hPD.2.2; omega) kd8
  have hNp : DexOff.nextPortfolioId.toNat = 144 := rfl
  have hNpAdd := u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.nextPortfolioId (by have := hDD.2.2; omega)
  have hZeroOff : ∀ off : UInt64,
      ((16 ≤ off.toNat ∧ off.toNat + 8 ≤ 24) ∨ (88 ≤ off.toNat ∧ off.toNat + 8 ≤ 976)) →
      s'.readU64 (AccountView.dataPtr pfl + off) = 0 := fun off ho => by
    have hadd := u64_add_toNat_noWrap (AccountView.dataPtr pfl) off (by have := hPD.2.2; rcases ho with h | h <;> omega)
    apply zeroWords_readU64_zero (by have := hPD.2.2; rcases ho with h | h <;> omega)
    intro a ha1 ha2
    have hm0 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.magic (by have := hPD.2.2; have : PflOff.magic.toNat = 0 := rfl; omega)
    have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.legCount (by have := hPD.2.2; have : PflOff.legCount.toNat = 4 := rfl; omega)
    have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.portfolioId (by have := hPD.2.2; have : PflOff.portfolioId.toNat = 8 := rfl; omega)
    have : PflOff.magic.toNat = 0 := rfl; have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.portfolioId.toNat = 8 := rfl
    rw [(hPkOwn.2.2.2 a (fun hin => by unfold inSpan at hin; rcases ho with h | h <;> omega)).symm,
        (hPkDex.2.2.2 a (fun hin => by unfold inSpan at hin; rcases ho with h | h <;> omega)).symm,
        hsd7, mem_writeU64_outside_pure d6 _ a pid (by have := hPD.2.2; omega) (fun ⟨h1, h2⟩ => by rcases ho with h | h <;> omega),
        hsd6, mem_writeU8_other d5 _ a 0 (fun heq => by rw [heq] at ha1; rcases ho with h | h <;> omega),
        hsd5, mem_writeU32_outside_pure d4 _ a MAGIC_PORTFOLIO (by have := hPD.2.2; omega) (fun ⟨h1, h2⟩ => by rcases ho with h | h <;> omega)]
    exact hZ.2.2.2.2 a (by rcases ho with h | h <;> omega) (by rcases ho with h | h <;> omega)
  have hMag : s'.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO := by
    have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.legCount (by have := hPD.2.2; have : PflOff.legCount.toNat = 4 := rfl; omega)
    have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.portfolioId (by have := hPD.2.2; have : PflOff.portfolioId.toNat = 8 := rfl; omega)
    have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.portfolioId.toNat = 8 := rfl; have h4 : (4 : UInt64).toNat = 4 := rfl
    have hEq5 : memEqRange s'.mem d5.mem (AccountView.dataPtr pfl) 4 := fun a ha => by
      unfold inSpan at ha
      rw [(hPkOwn.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm,
          (hPkDex.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm,
          hsd7, mem_writeU64_outside_pure d6 _ a pid (by have := hPD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
          hsd6, mem_writeU8_other d5 _ a 0 (fun heq => by rw [heq] at ha; omega)]
    have hEqR := readU32_eq_of_memEqRange s' d5 rfl rfl (off := 0) hEq5 (by have := hPD.2.2; omega) (by decide)
    rw [UInt64.add_zero] at hEqR; rw [hEqR, hsd5]
    have hAdd0 : AccountView.dataPtr pfl + PflOff.magic = AccountView.dataPtr pfl := UInt64.add_zero _
    rw [hAdd0]; exact readU32_writeU32_const_same d4 (AccountView.dataPtr pfl) MAGIC_PORTFOLIO (by have := hPD.2.2; omega)
  have hLeg0 : s'.mem (AccountView.dataPtr pfl + PflOff.legCount) = 0 := by
    have hm4 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.legCount (by have := hPD.2.2; have : PflOff.legCount.toNat = 4 := rfl; omega)
    have hm8 := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.portfolioId (by have := hPD.2.2; have : PflOff.portfolioId.toNat = 8 := rfl; omega)
    have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.portfolioId.toNat = 8 := rfl
    rw [(hPkOwn.2.2.2 _ (fun hin => by unfold inSpan at hin; omega)).symm,
        (hPkDex.2.2.2 _ (fun hin => by unfold inSpan at hin; omega)).symm,
        hsd7, mem_writeU64_outside_pure d6 _ _ pid (by have := hPD.2.2; omega) (fun ⟨h1, _⟩ => by omega),
        hsd6, mem_writeU8_same]
  have hDexPk : readPubkey s' (AccountView.dataPtr pfl + PflOff.dex) = readPubkey s (AccountView.keyPtr dex) := by
    have hEq8 : readPubkey s' (AccountView.dataPtr pfl + PflOff.dex) = readPubkey d8 (AccountView.dataPtr pfl + PflOff.dex) :=
      readPubkey_eq_of_mem_span_pure s' d8 _ (by have := hPD.2.2; omega) (fun a ha1 ha2 =>
        (hPkOwn.2.2.2 a (fun hin => by unfold inSpan at hin; omega)).symm)
    have hDisj1 : spansDisjoint (AccountView.dataPtr pfl + PflOff.dex) 32 (AccountView.keyPtr dex) 32 := by
      rcases hDisjDP with hL | hR; exact Or.inr (by omega); exact Or.inl (by omega)
    have hPk8 := pubkeyCopy_readPubkey_eq (by have := hPD.2.2; omega) (by have := hDBuf.2; omega) hDisj1 hd8
    have hKd7 : readPubkey d7 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
      apply readPubkey_eq_of_mem_span_pure d7 s _ (by have := hDBuf.2; omega)
      intro a ha1 ha2
      have hOutP : ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a := by
        unfold inSpan; rcases hDisjDP with hL | hR <;> omega
      rw [hsd7, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.portfolioId) (by decide) hOutP,
          hsd6, mem_writeU8_of_not_inSpan_base hPD.2.2 (off := PflOff.legCount) (by decide) hOutP,
          hsd5, mem_writeU32_of_not_inSpan_base hPD.2.2 (off := PflOff.magic) (by decide) hOutP,
          hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hOutP ⟨by omega, by omega⟩),
          hsd3, mem_writeU64_outside_pure s _ a pid1 (by have := hDD.2.2; omega) (fun ⟨h1, _⟩ => by omega)]
    rw [hEq8, hPk8, hKd7]
  have hOwnPk : readPubkey s' (AccountView.dataPtr pfl + PflOff.owner) = readPubkey s (AccountView.keyPtr owner) := by
    have hDisj2 : spansDisjoint (AccountView.dataPtr pfl + PflOff.owner) 32 (AccountView.keyPtr owner) 32 := by
      rcases hDisjOP with hL | hR; exact Or.inr (by omega); exact Or.inl (by omega)
    have hPk9 := pubkeyCopy_readPubkey_eq (by have := hPD.2.2; omega) (by have := hOBuf.2; omega) hDisj2 kd8
    have hKo8 : readPubkey d8 (AccountView.keyPtr owner) = readPubkey s (AccountView.keyPtr owner) := by
      apply readPubkey_eq_of_mem_span_pure d8 s _ (by have := hOBuf.2; omega)
      intro a ha1 ha2
      have hOutP : ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a := by
        unfold inSpan; rcases hDisjOP with hL | hR <;> omega
      rw [(hPkDex.2.2.2 a (fun hin => hOutP (inSpan_sub_offset hPD.2.2 (by decide) hin))).symm,
          hsd7, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.portfolioId) (by decide) hOutP,
          hsd6, mem_writeU8_of_not_inSpan_base hPD.2.2 (off := PflOff.legCount) (by decide) hOutP,
          hsd5, mem_writeU32_of_not_inSpan_base hPD.2.2 (off := PflOff.magic) (by decide) hOutP,
          hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hOutP ⟨by omega, by omega⟩), hsd3]
      exact mem_writeU64_outside_pure s _ a pid1 (by have := hDD.2.2; omega)
        (fun ⟨h1, h2⟩ => by rcases hDisjOD with hL | hR <;> omega)
    rw [hPk9, hKo8]
  refine ⟨hMag, hDexPk, hOwnPk, hLeg0, hZeroOff PflOff.capital (by decide), hZeroOff PflOff.totalLockedMm (by decide), ?_⟩
  intro a _ hNNp hNPfl
  rw [(hPkOwn.2.2.2 a (fun hin => hNPfl (inSpan_sub_offset hPD.2.2 (by decide) hin))).symm,
      (hPkDex.2.2.2 a (fun hin => hNPfl (inSpan_sub_offset hPD.2.2 (by decide) hin))).symm,
      hsd7, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.portfolioId) (by decide) hNPfl,
      hsd6, mem_writeU8_of_not_inSpan_base hPD.2.2 (off := PflOff.legCount) (by decide) hNPfl,
      hsd5, mem_writeU32_of_not_inSpan_base hPD.2.2 (off := PflOff.magic) (by decide) hNPfl,
      hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hNPfl ⟨by omega, by omega⟩),
      hsd3, mem_writeU64_outside_pure s _ a pid1 (by have := hDD.2.2; omega) hNNp]

/-- **Op 6 (`handleDepositCollateral`)**:
    `V, C, pfl.capital, splBalance(vaultPda)` ALL increase by exact `amount > 0` (no-wrap),
    preserving all other DEX buckets (`I, R, S, F`), `DexMeta` (`magic, quoteMint, vaultPda, feeVault`),
    `PflMeta`, `pfl.totalLockedMm`, and EVERY byte outside `{dex.V, dex.C, pfl.cap, vaultPda.amt, ownerTok.amt/delegate}`! -/
theorem compiled_op6_depositCollateral_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (h : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (dex pfl owner ownerTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr ownerTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      (readPubkey s (AccountView.dataPtr ownerTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr owner) ∨
        s.readU32 (AccountView.dataPtr ownerTok + 72) = 1) ∧
      SplTokAcc s ownerTok ∧ SplTokAcc s vaultPda ∧
      0 < amount.toNat ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf ownerTok SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr ownerTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr ownerTok) SPL_TOKEN_SIZE →
       splBalance s' vaultPda = splBalance s vaultPda + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat + amount.toNat ∧
       pflCap s' (AccountView.dataPtr pfl) = pflCap s (AccountView.dataPtr pfl) + amount.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amount.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 a →
         ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr ownerTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         (s.readU32 (AccountView.dataPtr ownerTok + 72) = 0 ∨
           ¬ inSpan (AccountView.dataPtr ownerTok + 72) 57 a) →
         s'.mem a = s.mem a)) := by
  unfold Program.handleDepositCollateral at h
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, hOwnSig⟩ := requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4
  have ⟨hs5, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5
  have ⟨hs6, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, hPflDex⟩ := requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7
  have ⟨hs8, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; have ⟨hs9, hOtNeVp⟩ := requireKeyNe_ok_pure h9; subst s9
  obtain ⟨amt, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨_, hs10⟩ := loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨hAmtPosB, hs11⟩ := require_ok_elim h11; subst s11
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  obtain ⟨dec, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨_, hs12⟩ := loadU8_ok_pure h12; subst s12
  obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim k12
  obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hnwV, hst2⟩ := addU64At_ok_pure ht2
  obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hnwC, hst3⟩ := addU64At_ok_pure ht3
  obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨hnwP, hst4⟩ := addU64At_ok_pure ht4
  obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨_, hst5⟩ := loadU64_ok_pure ht5; subst t5
  obtain ⟨_, t6, ht6, kt6⟩ := bind_ok_elim kt5; have ⟨_, hst6⟩ := loadU64_ok_pure ht6; subst t6
  have ⟨hLogM, _, _, _⟩ := log64_ok_pure kt6
  have hOtNeVpPtr : ownerTok ≠ vaultPda := fun heq => hOtNeVp (by rw [heq])
  have ⟨_, hOtTok, hVpTok, hAuthOwn, _, _, hNeSpl, _⟩ := hSplLaw.1 tokProg ownerTok mint vaultPda owner amt dec s t1 rfl hTokId ht1
  have ⟨_, hVpBal1, hSplMem⟩ := hNeSpl hOtNeVpPtr
  refine ⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId, amt,
    h0, hOwnSig, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, hPflDex, hTokId, hVaultKey, hOtNeVp, hAuthOwn, hOtTok, hVpTok, hAmtPos,
    fun hDBuf hPBuf hVBuf hOBuf hDP hDV hDO hPV hPO => ?_⟩
  let d := AccountView.dataPtr dex; let p := AccountView.dataPtr pfl
  let vd := AccountView.dataPtr vaultPda; let od := AccountView.dataPtr ownerTok
  have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
  have hPD : p.toNat = pfl.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + PflOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hPBuf
  have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
  have hOD : od.toNat = ownerTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ od.toNat ∧ od.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hOBuf
  have h208 : DexOff.size.toNat = 208 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
  have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
      ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalCapital) 8 a →
      ¬ inSpan (p + PflOff.capital) 8 a → ¬ inSpan (vd + SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ inSpan (od + SPL_TOKEN_AMOUNT_OFF) 8 a →
      (s.readU32 (od + 72) = 0 ∨ ¬ inSpan (od + 72) 57 a) → s'.mem a = s.mem a := by
    intro a haLo hNV hNC hNP hNVA hNOA hNOD
    have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
    have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
    have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl; have : PflOff.capital.toNat = 88 := rfl
    rw [hLogM, hst4, mem_writeU64_outside_pure t3 _ a _ (by have := hPD.2.2; omega) hNP,
        hst3, mem_writeU64_outside_pure t2 _ a _ (by have := hDD.2.2; omega) hNC,
        hst2, mem_writeU64_outside_pure t1 _ a _ (by have := hDD.2.2; omega) hNV]
    exact hSplMem a haLo hNOA hNVA hNOD
  have hT1D : memEqRange t1.mem s.mem d DexOff.size := fun a ha => by
    unfold inSpan at ha
    apply hSplMem a (by have := hDD.2.1; omega)
    · intro hin; exact spansDisjoint_not_inSpan hDO ha (inSpan_sub_offset hOD.2.2 (by decide) hin)
    · intro hin; exact spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin)
    · right; intro hin; exact spansDisjoint_not_inSpan hDO ha (inSpan_sub_offset hOD.2.2 (by decide) hin)
  have hT1P : memEqRange t1.mem s.mem p PflOff.size := fun a ha => by
    unfold inSpan at ha
    apply hSplMem a (by have := hPD.2.1; omega)
    · intro hin; exact spansDisjoint_not_inSpan hPO ha (inSpan_sub_offset hOD.2.2 (by decide) hin)
    · intro hin; exact spansDisjoint_not_inSpan hPV ha (inSpan_sub_offset hVD.2.2 (by decide) hin)
    · right; intro hin; exact spansDisjoint_not_inSpan hPO ha (inSpan_sub_offset hOD.2.2 (by decide) hin)
  have hSplFin : splBalance s' vaultPda = splBalance s vaultPda + amt.toNat := by
    unfold splBalance at hVpBal1 ⊢
    have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
    have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
    have hEqV : s'.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) = t1.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) := by
      apply readU64_eq_of_mem_span_pure s' t1 _ (by have := hVD.2.2; omega)
      intro a ha1 ha2
      have hInV : inSpan vd SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
      have hOutD := spansDisjoint_not_inSpan hDV.symm hInV
      have hOutP := spansDisjoint_not_inSpan hPV.symm hInV
      rw [hLogM, hst4, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide) hOutP,
          hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalCapital) (by decide) hOutD,
          hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD]
    rw [hEqV]; exact hVpBal1
  have hVEq : (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat + amt.toNat := by
    have h1 := readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.vaultBalance) hT1D hDD.2.2 (by decide)
    have hOutP : ∀ a, inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan p PflOff.size a := fun a ha =>
      spansDisjoint_not_inSpan hDP (inSpan_sub_offset hDD.2.2 (by decide) ha)
    have hVadd := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    have : DexOff.vaultBalance.toNat = 160 := rfl
    have hEq2 : s'.readU64 (d + DexOff.vaultBalance) = t2.readU64 (d + DexOff.vaultBalance) := by
      apply readU64_eq_of_mem_span_pure s' t2 _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      have hCadd := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have : DexOff.totalCapital.toNat = 168 := rfl
      rw [hLogM, hst4, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide) (hOutP a ⟨ha1, by rw [h8]; exact ha2⟩),
          hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) (fun ⟨h1, _⟩ => by dsimp only [d] at *; omega)]
    rw [hEq2, hst2, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwV, h1]
  have hCEq : (s'.readU64 (d + DexOff.totalCapital)).toNat = (s.readU64 (d + DexOff.totalCapital)).toNat + amt.toNat := by
    have h1 : t2.readU64 (d + DexOff.totalCapital) = s.readU64 (d + DexOff.totalCapital) := by
      rw [hst2, readU64_writeU64_sameAcc_disj t1 d DexOff.vaultBalance DexOff.totalCapital _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide)]
      exact readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.totalCapital) hT1D hDD.2.2 (by decide)
    have hCadd := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
    have : DexOff.totalCapital.toNat = 168 := rfl
    have hEq3 : s'.readU64 (d + DexOff.totalCapital) = t3.readU64 (d + DexOff.totalCapital) := by
      apply readU64_eq_of_mem_span_pure s' t3 _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      rw [hLogM, hst4, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide)
        (spansDisjoint_not_inSpan hDP (inSpan_sub_offset (off := DexOff.totalCapital) (len := 8) hDD.2.2 (by decide) ⟨ha1, by rw [h8]; exact ha2⟩))]
    rw [hEq3, hst3, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwC, h1]
  have hPCEq : (s'.readU64 (p + PflOff.capital)).toNat = (s.readU64 (p + PflOff.capital)).toNat + amt.toNat := by
    have h1 : t3.readU64 (p + PflOff.capital) = s.readU64 (p + PflOff.capital) := by
      have hPadd := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
      have : PflOff.capital.toNat = 88 := rfl
      apply readU64_eq_of_mem_span_pure t3 s _ (by have := hPD.2.2; omega)
      intro a ha1 ha2
      have hInP : inSpan p PflOff.size a := inSpan_sub_offset (off := PflOff.capital) (len := 8) hPD.2.2 (by decide) ⟨ha1, by rw [h8]; exact ha2⟩
      have hOutD := spansDisjoint_not_inSpan hDP.symm hInP
      rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalCapital) (by decide) hOutD,
          hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD]
      exact hT1P a hInP
    have hEq4 : s'.readU64 (p + PflOff.capital) = t4.readU64 (p + PflOff.capital) := by
      have hPadd := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
      have : PflOff.capital.toNat = 88 := rfl
      exact readU64_eq_of_mem_span_pure s' t4 _ (by have := hPD.2.2; omega) (fun a _ _ => by rw [hLogM])
    rw [hEq4, hst4, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwP, h1]
  have hSafeD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 160 ∨ 176 ≤ off.toNat) →
      s'.readU64 (d + off) = s.readU64 (d + off) := fun off hfit hd => by
    have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
    apply readU64_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega)
    intro a ha1 ha2
    have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨ha1, by rw [h8]; exact ha2⟩
    have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
    have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
    apply hFrame a (by have := hDD.2.1; omega)
      (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
      (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
      (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin))
      (Or.inr (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin)))
  have hSafeDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 → readPubkey s' (d + off) = readPubkey s (d + off) := fun off hfit => by
    have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
    apply readPubkey_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega)
    intro a ha1 ha2
    have hInD : inSpan d DexOff.size a := ⟨by omega, by omega⟩
    have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
    have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
    apply hFrame a (by have := hDD.2.1; omega)
      (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin))
      (Or.inr (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin)))
  have hSafePLo : memEqRange s'.mem s.mem p 88 := fun a ha => by
    have h88 : (88 : UInt64).toNat = 88 := rfl; unfold inSpan at ha
    have hInP : inSpan p PflOff.size a := ⟨by omega, by omega⟩
    have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
    have : PflOff.capital.toNat = 88 := rfl
    apply hFrame a (by have := hPD.2.1; omega)
      (fun hin => spansDisjoint_not_inSpan hDP.symm hInP (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDP.symm hInP (inSpan_sub_offset hDD.2.2 (by decide) hin))
      (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan hPV hInP (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hPO hInP (inSpan_sub_offset hOD.2.2 (by decide) hin))
      (Or.inr (fun hin => spansDisjoint_not_inSpan hPO hInP (inSpan_sub_offset hOD.2.2 (by decide) hin)))
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hLockEq : s'.readU64 (p + PflOff.totalLockedMm) = s.readU64 (p + PflOff.totalLockedMm) :=
    readU64_eq_of_memEqRange s' s rfl rfl (sz := 88) hSafePLo (by have := hPD.2.2; omega) (by decide)
  have hI := hSafeD64 DexOff.totalInsurance (by decide) (by decide)
  have hR := hSafeD64 DexOff.totalResidual  (by decide) (by decide)
  have hS := hSafeD64 DexOff.totalSurplus   (by decide) (by decide)
  have hF := hSafeD64 DexOff.totalRewards   (by decide) (by decide)
  refine ⟨hSplFin, hVEq, hCEq, by unfold pflCap; dsimp only [p] at *; rw [hLockEq]; omega,
    by unfold dexFiveSum; dsimp only [d] at *; rw [hI, hR, hS, hF]; omega, hI, hR, hS, hF, ?_,
    hSafeDPk DexOff.quoteMint (by decide), hSafeDPk DexOff.vaultPda (by decide), hSafeDPk DexOff.feeVault (by decide),
    ⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 88) hSafePLo (by dsimp only [p] at *; have := hPD.2.2; omega) (by decide),
     readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [p] at *; have := hPD.2.2; have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by omega); omega) (fun a h1 h2 => hSafePLo a (by dsimp only [p] at *; have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hPD.2.2; omega); exact ⟨by omega, by omega⟩)),
     readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [p] at *; have := hPD.2.2; have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by omega); omega) (fun a h1 h2 => hSafePLo a (by dsimp only [p] at *; have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hPD.2.2; omega); exact ⟨by omega, by omega⟩))⟩,
    hFrame⟩
  have h4 : (4 : UInt64).toNat = 4 := rfl
  exact readU32_eq_of_memEqRange s' s rfl rfl (base := d) (sz := 4) (fun a ha => by
    unfold inSpan at ha
    have hInD : inSpan d DexOff.size a := ⟨by omega, by omega⟩
    have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
    have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
    have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
    exact hFrame a (by have := hDD.2.1; omega)
      (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
      (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin))
      (Or.inr (fun hin => spansDisjoint_not_inSpan hDO hInD (inSpan_sub_offset hOD.2.2 (by decide) hin))))
    (by have := hDD.2.2; omega) (by decide)

set_option maxHeartbeats 400000 in
/-- **Op 7 (`handleWithdrawCollateral`)**:
    Requires `owner` to be a signer AND `owner.key = pfl.owner`!
    `V, C, pfl.capital, splBalance(vaultPda)` ALL decrease by exact `amount > 0`,
    preserving all other DEX buckets (`I, R, S, F`), `DexMeta`, `PflMeta`, `pfl.totalLockedMm`,
    and EVERY byte outside `{dex.V, dex.C, pfl.cap, vaultPda.amt, destTok.amt}`! -/
theorem compiled_op7_withdrawCollateral_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (dex pfl owner destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64),
      parseStrict7 input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr owner) = readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr destTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      0 < amount.toNat ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj tokProg (AccountView.dataPtr pfl) PflOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr pfl) PflOff.size →
       HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
       HdrDisj destTok (AccountView.dataPtr pfl) PflOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf destTok SPL_TOKEN_SIZE →
       ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       amount.toNat ≤ splBalance s vaultPda ∧
       amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat ∧
       amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat ∧
       splBalance s' vaultPda = splBalance s vaultPda - amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amount.toNat ∧
       pflCap s' (AccountView.dataPtr pfl) = pflCap s (AccountView.dataPtr pfl) - amount.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - amount.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       splBalance s destTok ≤ splBalance s' destTok ∧
       (spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr pfl) PflOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 a →
         ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         s'.mem a = s.mem a)) := by
  unfold Program.handleWithdrawCollateral at h
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict7_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, hs1⟩ := require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hs2, hOwnSig⟩ := requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; have hs4 := requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4
  have ⟨hs5, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5
  have ⟨hs6, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have ⟨hs7, hPflDex⟩ := requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; have ⟨hs8, hPflOwnKey⟩ := requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8
  have ⟨hs9, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9; have ⟨hs10, hDtNeVp⟩ := requireKeyNe_ok_pure h10; subst s10
  obtain ⟨amt, s11, h11, k11⟩ := bind_ok_elim k10; have ⟨_, hs11⟩ := loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11; have ⟨hAmtPosB, hs12⟩ := require_ok_elim h12; subst s12
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtPosB)
  obtain ⟨curSlot, a1, ha1, ka1⟩ := bind_ok_elim k12
  have ⟨hUa1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi ha1
  have hspa1 := stack_drop_getClockSlot (by omega) ha1
  obtain ⟨nAccs, a2, ha2, ka2⟩ := bind_ok_elim ka1
  unfold numAccounts at ha2; have ⟨_, hsa2⟩ := rawLoadU64_ok_pure ha2; subst a2
  have hAfterTs : ∀ (trailStart : UInt64),
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 0
        storeU64 freshCtx 16 0
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 (if nAccs > 7 then nAccs - 7 else 0)
        Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx curSlot 0 true
        let freeCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
        let remFree ← checkedSub64 freeCap amt PErr.insufficientFunds
        let totCap  ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm)
        SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm)) PErr.insufficientMargin
        storeU64 (AccountView.dataPtr pfl) PflOff.capital remFree
        subU64At (AccountView.dataPtr dex) DexOff.totalCapital amt
        subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec
          TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt remFree 0) a1 = .ok () s' →
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj tokProg (AccountView.dataPtr pfl) PflOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr pfl) PflOff.size →
       HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
       HdrDisj destTok (AccountView.dataPtr pfl) PflOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf pfl PflOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf destTok SPL_TOKEN_SIZE → ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr pfl) PflOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr pfl) PflOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr pfl) PflOff.size →
       amt.toNat ≤ splBalance s vaultPda ∧
       amt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       amt.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat ∧
       amt.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat ∧
       splBalance s' vaultPda = splBalance s vaultPda - amt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - amt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat - amt.toNat ∧
       pflCap s' (AccountView.dataPtr pfl) = pflCap s (AccountView.dataPtr pfl) - amt.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - amt.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) = s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)   = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       PflMetaEq (AccountView.dataPtr pfl) s s' ∧
       splBalance s destTok ≤ splBalance s' destTok ∧
       (spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr pfl) PflOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 a →
         ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         s'.mem a = s.mem a)) := by
    intro trailStart ka3
    obtain ⟨freshCtx, a4, ha4, ka4⟩ := bind_ok_elim ka3
    have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
    have ⟨hUa4, hFcEq⟩ := stackAlloc_ok_accUnchanged (by omega) ha4
    have hSpA4Lo : 256 ≤ a4.stackSp.toNat := by
      unfold stackAlloc rawStackAlloc at ha4; dsimp only at ha4; cases ha4
      change 256 ≤ (a1.stackSp - _).toNat
      rw [u64_sub_toNat_noWrap' a1.stackSp _ (by omega), hAl40]; omega
    have hSpA4Hi : a4.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUa4.stackLe (Nat.le_trans hUa1.stackLe hSpHi)
    obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have hsa5 := storeU64_ok_pure ha5; subst a5
    obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; have hsa6 := storeU64_ok_pure ha6; subst a6
    obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have hsa7 := storeU64_ok_pure ha7; subst a7
    obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have hsa8 := storeU64_ok_pure ha8; subst a8
    obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have hsa9 := storeU64_ok_pure ha9
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hWrFc : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (freshCtx + off) v) :=
      fun st off v ho => by
        rw [hFcEq]
        have := u64_add_toNat_noWrap a4.stackSp off (by omega)
        exact writeU64_below_accMemLo_accUnchanged st (a4.stackSp + off) v (by omega)
    have hUa9 : AccMemUnchanged s a9 := by
      rw [hsa9]
      exact (((((hUa1.trans hUa4).trans (hWrFc a4 0 progId (by decide))).trans
        (hWrFc _ 8 0 (by decide))).trans (hWrFc _ 16 0 (by decide))).trans
        (hWrFc _ 24 trailStart (by decide))).trans (hWrFc _ 32 _ (by decide))
    have hSpA9 : a9.stackSp = a4.stackSp := by rw [hsa9]; rfl
    obtain ⟨_, b0, hb0, kb0⟩ := bind_ok_elim ka9
    have hmax8 : (MAX_LEGS - 0).toNat = 8 := rfl
    have ⟨hUb0, _⟩ := checkAllLegsFreshLoop_ok_accUnchanged _ _ _ 0 true (by rw [hSpA9]; omega) (by rw [hSpA9]; exact hSpA4Hi) hb0
    have hUp := hUa9.trans hUb0
    obtain ⟨freeCap, b1, hb1, kb1⟩ := bind_ok_elim kb0; have ⟨hfc, hsb1⟩ := loadU64_ok_pure hb1; subst b1
    obtain ⟨remFree, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hrem, hAmtLeFc, _, hsb2⟩ := checkedSub64_ok_pure hb2; subst b2
    obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, _, _, hsb4⟩ := checkedAdd64_ok_pure hb4; subst b4
    obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
    obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := require_ok_elim hb6; subst b6
    obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim kb6; have hst1 := storeU64_ok_pure ht1
    obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hleC, hst2⟩ := subU64At_ok_pure ht2
    obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hleV, hst3⟩ := subU64At_ok_pure ht3
    obtain ⟨dec, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨_, hst4⟩ := loadU8_ok_pure ht4; subst t4
    obtain ⟨bump, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨_, hst5⟩ := loadU8_ok_pure ht5; subst t5
    obtain ⟨_, t6, ht6, kt6⟩ := bind_ok_elim kt5
    obtain ⟨_, t7, ht7, kt7⟩ := bind_ok_elim kt6; have ⟨_, hst7⟩ := loadU64_ok_pure ht7; subst t7
    have ⟨hLogM, _, _, _⟩ := log64_ok_pure kt7
    refine ⟨fun hDBuf hPBuf hTp0 hVp0 hDt0 hTD hTP hVD' hVP' hDtD' hDtP' => ?_,
      fun hDBuf hPBuf hVBuf hDtBuf hTpBuf hDP hDV hDDt hPV hPDt hTpD hTpP => ?_⟩
    · have hDD := validAccBuf_dataPtr hDBuf; have hPD := validAccBuf_dataPtr hPBuf
      have hT3Out : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr pfl) PflOff.size a → t3.mem a = s.mem a := fun a haLo hND hNP => by
        rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hND,
            hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalCapital) (by decide) hND,
            hst1, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide) hNP,
            hUp.memAbove a haLo]
      have hTokT3 : readPubkey t3 (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [← hTokId]; exact keyPtr_eq_of_hdr_eq hTp0 (fun a ha => hT3Out a (by unfold inSpan at ha; have := hTp0.1; omega) (spansDisjoint_not_inSpan hTD ha) (spansDisjoint_not_inSpan hTP ha))
      have ⟨_, hVpT3, hDtT3, _, _, _, _, _⟩ :=
        hSplLaw.2 tokProg vaultPda mint destTok vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; exact hUp.cpiEq) hTokT3 ht6
      exact ⟨splTokAcc_of_hdr_eq hVp0 (fun a ha => hT3Out a (by unfold inSpan at ha; have := hVp0.1; omega) (spansDisjoint_not_inSpan hVD' ha) (spansDisjoint_not_inSpan hVP' ha)) hVpT3,
             splTokAcc_of_hdr_eq hDt0 (fun a ha => hT3Out a (by unfold inSpan at ha; have := hDt0.1; omega) (spansDisjoint_not_inSpan hDtD' ha) (spansDisjoint_not_inSpan hDtP' ha)) hDtT3⟩
    let d := AccountView.dataPtr dex; let p := AccountView.dataPtr pfl
    let vd := AccountView.dataPtr vaultPda; let dtd := AccountView.dataPtr destTok
    have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
    have hPD : p.toNat = pfl.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + PflOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hPBuf
    have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
    have hDtD : dtd.toNat = destTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ dtd.toNat ∧ dtd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hDtBuf
    have hTpK := validAccBuf_keyPtr hTpBuf
    have h208 : DexOff.size.toNat = 208 := rfl; have h976 : PflOff.size.toNat = 976 := rfl
    have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl; have h88 : (88 : UInt64).toNat = 88 := rfl
    have hT3Pre : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalCapital) 8 a →
        ¬ inSpan (p + PflOff.capital) 8 a → t3.mem a = s.mem a := by
      intro a haLo hNV hNC hNP
      have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
      have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
      have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl; have : PflOff.capital.toNat = 88 := rfl
      rw [hst3, mem_writeU64_outside_pure t2 _ a _ (by have := hDD.2.2; omega) hNV,
          hst2, mem_writeU64_outside_pure t1 _ a _ (by have := hDD.2.2; omega) hNC,
          hst1, mem_writeU64_outside_pure b0 _ a _ (by have := hPD.2.2; omega) hNP,
          hUp.memAbove a haLo]
    have hTokT3 : readPubkey t3 (AccountView.keyPtr tokProg) = splTokenProgId := by
      rw [← hTokId]
      apply readPubkey_eq_of_mem_span_pure t3 s _ (by have := hTpBuf.2; omega)
      intro a ha1 ha2
      have hInT : inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
      exact hT3Pre a (by have := hTpBuf.1; omega)
        (fun hin => spansDisjoint_not_inSpan hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hTpP hInT (inSpan_sub_offset hPD.2.2 (by decide) hin))
    have hVpNeDtPtr : vaultPda ≠ destTok := fun heq => hDtNeVp (by rw [heq])
    have ⟨hAmtLeVp3, _, _, _, _, _, hNeSpl, _⟩ :=
      hSplLaw.2 tokProg vaultPda mint destTok vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; exact hUp.cpiEq) hTokT3 ht6
    have ⟨hVpBal6, hDtBal6, hSplMem⟩ := hNeSpl hVpNeDtPtr
    have hDtBal3Eq : splBalance t3 destTok = splBalance s destTok := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hda := u64_add_toNat_noWrap dtd SPL_TOKEN_AMOUNT_OFF (by have := hDtD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      apply readU64_eq_of_mem_span_pure t3 s _ (by dsimp only [dtd] at *; have := hDtD.2.2; omega)
      intro a ha1 ha2
      have hInDt : inSpan dtd SPL_TOKEN_SIZE a := by dsimp only [dtd] at *; exact ⟨by omega, by omega⟩
      exact hT3Pre a (by dsimp only [dtd] at *; have := hDtD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hPDt.symm hInDt (inSpan_sub_offset hPD.2.2 (by decide) hin))
    have hDtGe : splBalance s destTok ≤ splBalance s' destTok := by
      have hEq6 : splBalance s' destTok = splBalance t6 destTok := by
        unfold splBalance; apply congrArg UInt64.toNat
        have hda := u64_add_toNat_noWrap dtd SPL_TOKEN_AMOUNT_OFF (by have := hDtD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        exact readU64_eq_of_mem_span_pure s' t6 _ (by dsimp only [dtd] at *; have := hDtD.2.2; omega) (fun _ _ _ => by rw [hLogM])
      rw [hEq6, hDtBal6, hDtBal3Eq]; exact Nat.le_add_right _ _
    have hPdaUniq : spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr pfl) PflOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK := by
      intro hDisjDkP dK vK hPdaLaw hOwnV
      have hDk := validAccBuf_keyPtr hDBuf
      have hVoT3 : readPubkey t3 (vd + SPL_TOKEN_OWNER_OFF) = vK := by
        rw [← hOwnV]
        have hva := u64_add_toNat_noWrap vd SPL_TOKEN_OWNER_OFF (by have := hVD.2.2; have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; omega)
        have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
        apply readPubkey_eq_of_mem_span_pure t3 s _ (by dsimp only [vd] at *; have := hVD.2.2; omega)
        intro a ha1 ha2
        have hInV : inSpan vd SPL_TOKEN_SIZE a := by dsimp only [vd] at *; exact ⟨by omega, by omega⟩
        exact hT3Pre a (by dsimp only [vd] at *; have := hVD.2.1; omega)
          (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hPV.symm hInV (inSpan_sub_offset hPD.2.2 (by decide) hin))
      have hDkT3 : readPubkey t3 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
        apply readPubkey_eq_of_mem_span_pure t3 s _ (by have := hDBuf.2; omega)
        intro a ha1 ha2
        have hInDk : inSpan (AccountView.keyPtr dex) 32 a := ⟨by omega, by omega⟩
        exact hT3Pre a (by have := hDBuf.1; omega)
          (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
          (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
          (fun hin => spansDisjoint_not_inSpan hDisjDkP hInDk (inSpan_sub_offset hPD.2.2 (by decide) hin))
      rw [← hDkT3]
      exact hPdaLaw tokProg vaultPda mint destTok vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t3 t6 (by rw [hst3, hst2, hst1]; exact hUp.cpiEq) hTokT3 ht6 hVoT3
    have hVpBal3Eq : splBalance t3 vaultPda = splBalance s vaultPda := by
      unfold splBalance; apply congrArg UInt64.toNat
      have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
      have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
      apply readU64_eq_of_mem_span_pure t3 s _ (by dsimp only [vd] at *; have := hVD.2.2; omega)
      intro a ha1 ha2
      have hInV : inSpan vd SPL_TOKEN_SIZE a := by dsimp only [vd] at *; exact ⟨by omega, by omega⟩
      exact hT3Pre a (by dsimp only [vd] at *; have := hVD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hPV.symm hInV (inSpan_sub_offset hPD.2.2 (by decide) hin))
    have hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalCapital) 8 a →
        ¬ inSpan (p + PflOff.capital) 8 a → ¬ inSpan (vd + SPL_TOKEN_AMOUNT_OFF) 8 a →
        ¬ inSpan (dtd + SPL_TOKEN_AMOUNT_OFF) 8 a → s'.mem a = s.mem a := fun a haLo hNV hNC hNP hNVA hNDt => by
      rw [hLogM, hSplMem a haLo hNVA hNDt, hT3Pre a haLo hNV hNC hNP]
    have hT6D : memEqRange s'.mem t3.mem d DexOff.size := fun a ha => by
      unfold inSpan at ha; rw [hLogM]
      exact hSplMem a (by have := hDD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
    have hT6P : memEqRange s'.mem t3.mem p PflOff.size := fun a ha => by
      unfold inSpan at ha; rw [hLogM]
      exact hSplMem a (by have := hPD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hPV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hPDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
    have hP0Eq : freeCap = s.readU64 (p + PflOff.capital) := by
      have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
      have : PflOff.capital.toNat = 88 := rfl
      rw [hfc]; exact hUp.readU64_eq _ (by dsimp only [p] at *; have := hPD.2.1; omega) (by dsimp only [p] at *; have := hPD.2.2; omega)
    have hC1Eq : t1.readU64 (d + DexOff.totalCapital) = s.readU64 (d + DexOff.totalCapital) := by
      have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have : DexOff.totalCapital.toNat = 168 := rfl
      apply readU64_eq_of_mem_span_pure t1 s _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.totalCapital) (len := 8) hDD.2.2 (by decide) ⟨ha1, by rw [h8]; exact ha2⟩
      rw [hst1, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide) (spansDisjoint_not_inSpan hDP hInD),
          hUp.memAbove a (by have := hDD.2.1; omega)]
    have hV2Eq : t2.readU64 (d + DexOff.vaultBalance) = s.readU64 (d + DexOff.vaultBalance) := by
      have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
      have : DexOff.vaultBalance.toNat = 160 := rfl
      rw [hst2, readU64_writeU64_sameAcc_disj t1 d DexOff.totalCapital DexOff.vaultBalance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide)]
      apply readU64_eq_of_mem_span_pure t1 s _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨ha1, by rw [h8]; exact ha2⟩
      rw [hst1, mem_writeU64_of_not_inSpan_base hPD.2.2 (off := PflOff.capital) (by decide) (spansDisjoint_not_inSpan hDP hInD),
          hUp.memAbove a (by have := hDD.2.1; omega)]
    have hVEq : (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat - amt.toNat := by
      rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := DexOff.vaultBalance) hT6D hDD.2.2 (by decide),
          hst3, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleV, hV2Eq]
    have hCEq : (s'.readU64 (d + DexOff.totalCapital)).toNat = (s.readU64 (d + DexOff.totalCapital)).toNat - amt.toNat := by
      rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := DexOff.totalCapital) hT6D hDD.2.2 (by decide),
          hst3, readU64_writeU64_sameAcc_disj t2 d DexOff.vaultBalance DexOff.totalCapital _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
          hst2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleC, hC1Eq]
    have hPCEq : (s'.readU64 (p + PflOff.capital)).toNat = (s.readU64 (p + PflOff.capital)).toNat - amt.toNat := by
      have hEq1 : t3.readU64 (p + PflOff.capital) = t1.readU64 (p + PflOff.capital) := by
        have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
        have : PflOff.capital.toNat = 88 := rfl
        apply readU64_eq_of_mem_span_pure t3 t1 _ (by have := hPD.2.2; omega)
        intro a ha1 ha2
        have hOutD := spansDisjoint_not_inSpan hDP.symm (inSpan_sub_offset (off := PflOff.capital) (len := 8) hPD.2.2 (by decide) ⟨ha1, by rw [h8]; exact ha2⟩)
        rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD,
            hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalCapital) (by decide) hOutD]
      rw [readU64_eq_of_memEqRange s' t3 rfl rfl (off := PflOff.capital) hT6P hPD.2.2 (by decide),
          hEq1, hst1, readU64_writeU64_same_pure, hrem, u64_sub_toNat_noWrap' _ _ hAmtLeFc, hP0Eq]
    have hSafeD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 160 ∨ 176 ≤ off.toNat) →
        s'.readU64 (d + off) = s.readU64 (d + off) := fun off hfit hd => by
      have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
      apply readU64_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨ha1, by rw [h8]; exact ha2⟩
      have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
      have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
      exact hFrame a (by have := hDD.2.1; omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
        (fun hin => by unfold inSpan at hin; rcases hd with h | h <;> omega)
        (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin))
    have hSafeDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 → readPubkey s' (d + off) = readPubkey s (d + off) := fun off hfit => by
      have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
      apply readPubkey_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega)
      intro a ha1 ha2
      have hInD : inSpan d DexOff.size a := ⟨by omega, by omega⟩
      have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
      have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
      exact hFrame a (by have := hDD.2.1; omega)
        (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
        (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin))
    have hSafePLo : memEqRange s'.mem s.mem p 88 := fun a ha => by
      unfold inSpan at ha
      have hInP : inSpan p PflOff.size a := ⟨by omega, by omega⟩
      have hp := u64_add_toNat_noWrap p PflOff.capital (by have := hPD.2.2; have : PflOff.capital.toNat = 88 := rfl; omega)
      have : PflOff.capital.toNat = 88 := rfl
      exact hFrame a (by have := hPD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDP.symm hInP (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDP.symm hInP (inSpan_sub_offset hDD.2.2 (by decide) hin))
        (fun hin => by unfold inSpan at hin; omega)
        (fun hin => spansDisjoint_not_inSpan hPV hInP (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hPDt hInP (inSpan_sub_offset hDtD.2.2 (by decide) hin))
    have hLockEq : s'.readU64 (p + PflOff.totalLockedMm) = s.readU64 (p + PflOff.totalLockedMm) :=
      readU64_eq_of_memEqRange s' s rfl rfl (sz := 88) hSafePLo (by have := hPD.2.2; omega) (by decide)
    have hI := hSafeD64 DexOff.totalInsurance (by decide) (by decide)
    have hR := hSafeD64 DexOff.totalResidual  (by decide) (by decide)
    have hS := hSafeD64 DexOff.totalSurplus   (by decide) (by decide)
    have hF := hSafeD64 DexOff.totalRewards   (by decide) (by decide)
    have hSplFin : splBalance s' vaultPda = splBalance s vaultPda - amt.toNat := by
      have hEq6 : splBalance s' vaultPda = splBalance t6 vaultPda := by
        unfold splBalance; apply congrArg UInt64.toNat
        have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        exact readU64_eq_of_mem_span_pure s' t6 _ (by dsimp only [vd] at *; have := hVD.2.2; omega) (fun a _ _ => by rw [hLogM])
      rw [hEq6, hVpBal6, hVpBal3Eq]
    have hAmtLeV : amt.toNat ≤ (s.readU64 (d + DexOff.vaultBalance)).toNat := by rw [← hV2Eq]; exact hleV
    have hAmtLeC : amt.toNat ≤ (s.readU64 (d + DexOff.totalCapital)).toNat := by rw [← hC1Eq]; exact hleC
    have hAmtLeP : amt.toNat ≤ (s.readU64 (p + PflOff.capital)).toNat := by rw [← hP0Eq]; exact hAmtLeFc
    refine ⟨by rw [← hVpBal3Eq]; exact hAmtLeVp3, hAmtLeV, hAmtLeC, hAmtLeP, hSplFin, hVEq, hCEq,
      by unfold pflCap; dsimp only [p] at *; rw [hLockEq]; omega, by unfold dexFiveSum; dsimp only [d] at *; rw [hI, hR, hS, hF]; omega, hI, hR, hS, hF, ?_,
      hSafeDPk DexOff.quoteMint (by decide), hSafeDPk DexOff.vaultPda (by decide), hSafeDPk DexOff.feeVault (by decide),
      ⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 88) hSafePLo (by dsimp only [p] at *; have := hPD.2.2; omega) (by decide),
       readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [p] at *; have := hPD.2.2; have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by omega); omega) (fun a h1 h2 => hSafePLo a (by dsimp only [p] at *; have : PflOff.dex.toNat = 24 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.dex (by have := hPD.2.2; omega); exact ⟨by omega, by omega⟩)),
       readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [p] at *; have := hPD.2.2; have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by omega); omega) (fun a h1 h2 => hSafePLo a (by dsimp only [p] at *; have : PflOff.owner.toNat = 56 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hPD.2.2; omega); exact ⟨by omega, by omega⟩))⟩,
      hDtGe, hPdaUniq, hFrame⟩
    have h4 : (4 : UInt64).toNat = 4 := rfl
    exact readU32_eq_of_memEqRange s' s rfl rfl (base := d) (sz := 4) (fun a ha => by
      unfold inSpan at ha
      have hInD : inSpan d DexOff.size a := ⟨by omega, by omega⟩
      have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
      have hc := u64_add_toNat_noWrap d DexOff.totalCapital (by have := hDD.2.2; have : DexOff.totalCapital.toNat = 168 := rfl; omega)
      have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalCapital.toNat = 168 := rfl
      exact hFrame a (by have := hDD.2.1; omega)
        (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
        (fun hin => spansDisjoint_not_inSpan hDP hInD (inSpan_sub_offset hPD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDV hInD (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt hInD (inSpan_sub_offset hDtD.2.2 (by decide) hin)))
      (by have := hDD.2.2; omega) (by decide)
  by_cases ht : (if nAccs > 7 then nAccs - 7 else 0) > 0
  · replace ka2 := ops_ite_true ht ka2
    obtain ⟨ts, a3, ha3, ka3⟩ := bind_ok_elim ka2; have hsa3 := nextCursor_ok_pure ha3; subst a3
    exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
      h0, hOwnSig, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, hPflDex, hPflOwnKey, hTokId, hVaultKey, hDtNeVp, hAmtPos,
      hAfterTs ts ka3⟩
  · replace ka2 := ops_ite_false ht ka2
    obtain ⟨ts, a3, ha3, ka3⟩ := bind_ok_elim ka2; injection ha3 with hts hsa3; subst ts; subst a3
    exact ⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId, amt,
      h0, hOwnSig, hDexOwn, hDexLen, hDexMag, hPflOwn, hPflLen, hPflMag, hPflDex, hPflOwnKey, hTokId, hVaultKey, hDtNeVp, hAmtPos,
      hAfterTs 0 ka3⟩

/-! ===========================================================================
    SECTION 6: OP 8 (`handleDepositInsurance`) & OP 9 (`handleWithdrawInsurance`)
    =========================================================================== -/

/-- Insurance-pot NAV postcondition for Op 8 (`handleDepositInsurance`). -/
def MktInsOp8Nav (mData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
  (0 < (s.readU64 (mData + MktOff.totalInsShares)).toNat →
    (s.readU64 (mData + MktOff.totalInsShares)).toNat ≤
      (s'.readU64 (mData + MktOff.totalInsShares)).toNat ∧
    mktIns s mData * (s'.readU64 (mData + MktOff.totalInsShares)).toNat ≤
      mktIns s' mData * (s.readU64 (mData + MktOff.totalInsShares)).toNat)

/-- Insurance-pot NAV postcondition for Op 9 (`handleWithdrawInsurance`). -/
def MktInsOp9Nav (mData : Ptr) (s s' : SvmState) : Prop :=
  s'.readU16 (mData + MktOff.maxFrontBps) = s.readU16 (mData + MktOff.maxFrontBps) ∧
  mktIns s mData * (s'.readU64 (mData + MktOff.totalInsShares)).toNat ≤
    mktIns s' mData * (s.readU64 (mData + MktOff.totalInsShares)).toNat

set_option maxHeartbeats 800000 in
/-- **Op 8 (`handleDepositInsurance`) extended**:
    Additionally exposes `MktInsOp8Nav (AccountView.dataPtr mkt) s s'` (birth-immutable
    `maxFrontBps`, non-decreasing `totalInsShares`, and non-decreasing per-share NAV
    `mktIns s m * S' ≤ mktIns s' m * S` whenever `0 < S`). -/
theorem compiled_op8_depositInsurance_spec_ext {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) (donate : UInt8),
      parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      (s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
       s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr lpTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      0 < amount.toNat ∧
      (donate = 0 →
        readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
        s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE)) ∧
      (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
       SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE →
       ValidAccBuf tokProg 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       splBalance s' vaultPda = splBalance s vaultPda + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amount.toNat ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amount.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amount.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       (ValidAccBuf lp 0 →
        (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
        readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
        s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨
           ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
         (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
         s'.mem a = s.mem a) ∧
       MktInsOp8Nav (AccountView.dataPtr mkt) s s') := by
  unfold Program.handleDepositInsurance at h
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parse8_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireNonDup_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireNonDup_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireNonDup_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireNonDup_ok_pure ha5] at ka5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [requireNonDup_ok_pure ha6] at ka6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; rw [requireNonDup_ok_pure ha7] at ka7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨_, hsa8⟩ := require_ok_elim ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hLpSig⟩ := requireSigner_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [requireWritable_ok_pure ha10] at ka10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; rw [requireWritable_ok_pure ha11] at ka11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11
  have ⟨hsa12, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha12; subst a12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12
  have ⟨hsa13, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha13; subst a13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; have ⟨hsa14, hMktDex⟩ := requireKeyEq_ok_pure ha14; subst a14
  obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14
  have ⟨hsa15, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure ha15; subst a15
  obtain ⟨_, a16, ha16, ka16⟩ := bind_ok_elim ka15; have ⟨hsa16, hLpNeVp⟩ := requireKeyNe_ok_pure ha16; subst a16
  obtain ⟨st, a17, ha17, ka17⟩ := bind_ok_elim ka16; have ⟨hst, hsa17⟩ := loadU8_ok_pure ha17; subst a17
  obtain ⟨_, a18, ha18, ka18⟩ := bind_ok_elim ka17; have ⟨hStB, hsa18⟩ := require_ok_elim ha18; subst a18
  have hMktSt : s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
      s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hStB; rw [hst] at hStB; exact hStB
  obtain ⟨amt, a19, ha19, ka19⟩ := bind_ok_elim ka18; have ⟨_, hsa19⟩ := loadU64_ok_pure ha19; subst a19
  obtain ⟨_, a20, ha20, ka20⟩ := bind_ok_elim ka19; have ⟨hAmtB, hsa20⟩ := require_ok_elim ha20; subst a20
  have hAmtPos : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hAmtB)
  have hLpNeVpPtr : lpTok ≠ vaultPda := fun heq => hLpNeVp (by rw [heq])
  -- Helper after `donate` join point:
  have hAfterDonate : ∀ (donate : UInt8),
      (do
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        if donate != 0 then
          tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
          addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
          addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
          addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
        else
          let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
          let ins   ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
          let isEmpty := (← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort) == 0 &&
                         (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0
          let fronted ← if isEmpty then pure 0 else loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
          SolanaM.require (fronted == 0) PErr.nonzeroState
          let nav := ins
          requireNonDup receipt; requireWritable receipt
          requireKeyEq (AccountView.ownerPtr receipt) progId Err.illegalOwner
          SolanaM.require ((← AccountView.dataLen receipt) == InsOff.size) Err.invalidAccountData
          let rData := AccountView.dataPtr receipt
          let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
          if (← loadU32 rData InsOff.magic) == 0 then
            zeroWordsLoop rData 0 (InsOff.size >>> 3)
            storeU32 rData InsOff.magic MAGIC_INSURANCE
            storeU64 rData InsOff.marketId mid
            pubkeyCopy (rData + InsOff.owner)  (AccountView.keyPtr lp)
            pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
          else
            SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
            requireKeyEq (AccountView.keyPtr lp)  (rData + InsOff.owner)  PErr.ownerMismatch
            requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
            SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
          let minted ←
            if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
            else do SolanaM.require (nav > 0) PErr.nonzeroState; mulDiv64 amt totSh nav
          SolanaM.require (minted > 0) PErr.invalidParams
          tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
          addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
          addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
          addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
          if totSh == 0 && nav > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares nav
          addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
          addU64At rData InsOff.shares minted
          let curSlot ← getClockSlot
          let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) s = .ok () s' →
      (donate = 0 →
        readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
        s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE)) ∧
      (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
       SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE → ValidAccBuf tokProg 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       (ValidAccBuf lp 0 →
        (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
        readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
        s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
         (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
         s'.mem a = s.mem a) ∧
       MktInsOp8Nav (AccountView.dataPtr mkt) s s') := by
    intro donate ka21
    obtain ⟨dec, a22, ha22, ka22⟩ := bind_ok_elim ka21; have ⟨_, hsa22⟩ := loadU8_ok_pure ha22; subst a22
    -- Shared post-processing helper given `(hFrame, hSplFin, hVEq, hIEq, hMIEq, hNav)`!
    have hBuildPost : ∀ (hDBuf : ValidAccBuf dex DexOff.size) (hMBuf : ValidAccBuf mkt MktOff.size)
        (hVBuf : ValidAccBuf vaultPda SPL_TOKEN_SIZE) (hLBuf : ValidAccBuf lpTok SPL_TOKEN_SIZE)
        (hRecDisj : donate = 0 →
          spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
          spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size)
        (hDM : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size)
        (hDV : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE)
        (hDL : spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE)
        (hMV : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE)
        (hML : spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE)
        (hSplFin : splBalance s' vaultPda = splBalance s vaultPda + amt.toNat)
        (hVEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat)
        (hIEq : (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat)
        (hMIEq : mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat)
        (hAuthLp : ValidAccBuf lp 0 →
          (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
          readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
          s.readU32 (AccountView.dataPtr lpTok + 72) = 1)
        (hFrame : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
          ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
          (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
          (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
          s'.mem a = s.mem a)
        (hNav : 0 < (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat →
          (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat ≤
            (s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat ∧
          mktIns s (AccountView.dataPtr mkt) *
            (s'.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat ≤
          mktIns s' (AccountView.dataPtr mkt) *
            (s.readU64 (AccountView.dataPtr mkt + MktOff.totalInsShares)).toNat),
        splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat ∧
        mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
        s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
        MktMetaEq (AccountView.dataPtr mkt) s s' ∧
        mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
        mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
        (ValidAccBuf lp 0 →
         (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
         readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
         s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
          ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
          (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
          (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
          s'.mem a = s.mem a) ∧
        MktInsOp8Nav (AccountView.dataPtr mkt) s s' := by
      intro hDBuf hMBuf hVBuf hLBuf hRecDisj hDM hDV hDL hMV hML hSplFin hVEq hIEq hMIEq hAuthLp hFrame hNav
      let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt
      let vd := AccountView.dataPtr vaultPda; let ld := AccountView.dataPtr lpTok
      have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
      have hMD : m.toNat = mkt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + MktOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hMBuf
      have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
      have hLD : ld.toNat = lpTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ ld.toNat ∧ ld.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hLBuf
      have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
      have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSafeD : ∀ a : UInt64, inSpan d DexOff.size a →
          ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalInsurance) 8 a → s'.mem a = s.mem a :=
        fun a ha hNV hNI => hFrame a (by unfold inSpan at ha; have := hDD.2.1; omega) hNV hNI
          (fun hin => spansDisjoint_not_inSpan hDM ha (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDM ha (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
          (Or.inr (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))
          (if hd0 : donate = 0 then Or.inr (spansDisjoint_not_inSpan (hRecDisj hd0).1.symm ha) else Or.inl hd0)
      have hSafeM : ∀ a : UInt64, inSpan m MktOff.size a →
          ¬ inSpan (m + MktOff.insurance) 8 a → ¬ inSpan (m + MktOff.totalInsShares) 8 a → s'.mem a = s.mem a :=
        fun a ha hNI hNS => hFrame a (by unfold inSpan at ha; have := hMD.2.1; omega)
          (fun hin => spansDisjoint_not_inSpan hDM.symm ha (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDM.symm ha (inSpan_sub_offset hDD.2.2 (by decide) hin))
          hNI hNS
          (fun hin => spansDisjoint_not_inSpan hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
          (Or.inr (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))
          (if hd0 : donate = 0 then Or.inr (spansDisjoint_not_inSpan (hRecDisj hd0).2.symm ha) else Or.inl hd0)
      have hD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 160 ∨ (168 ≤ off.toNat ∧ off.toNat + 8 ≤ 176) ∨ 184 ≤ off.toNat) →
          s'.readU64 (d + off) = s.readU64 (d + off) := fun off hfit hd => by
        have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readU64_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega) (fun a h1 h2 =>
          hSafeD a (inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega))
      have hDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 → readPubkey s' (d + off) = readPubkey s (d + off) := fun off hfit => by
        have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readPubkey_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega) (fun a h1 h2 =>
          hSafeD a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega))
      have hM64 : ∀ off : UInt64, off.toNat + 8 ≤ 416 → (off.toNat + 8 ≤ 224 ∨ (232 ≤ off.toNat ∧ off.toNat + 8 ≤ 248) ∨ 256 ≤ off.toNat) →
          s'.readU64 (m + off) = s.readU64 (m + off) := fun off hfit hd => by
        have hadd := u64_add_toNat_noWrap m off (by have := hMD.2.2; omega)
        have hi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hs := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact readU64_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a h1 h2 =>
          hSafeM a (inSpan_sub_offset (off := off) (len := 8) hMD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega))
      have hMLo : memEqRange s'.mem s.mem m 216 := fun a ha => by
        have h216 : (216 : UInt64).toNat = 216 := rfl; unfold inSpan at ha
        have hi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hs := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact hSafeM a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      have hC := hD64 DexOff.totalCapital  (by decide) (by decide)
      have hR := hD64 DexOff.totalResidual (by decide) (by decide)
      have hS := hD64 DexOff.totalSurplus  (by decide) (by decide)
      have hF := hD64 DexOff.totalRewards  (by decide) (by decide)
      have h216 : (216 : UInt64).toNat = 216 := rfl
      refine ⟨hSplFin, hVEq, hIEq, hMIEq, by unfold dexFiveSum; dsimp only [d] at *; rw [hC, hR, hS, hF]; omega, hC, hR, hS, hF, ?_,
        hDPk DexOff.quoteMint (by decide), hDPk DexOff.vaultPda (by decide), hDPk DexOff.feeVault (by decide),
        ⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 216) hMLo (by dsimp only [m] at *; have := hMD.2.2; omega) (by decide),
         hMLo (m + MktOff.status) (by dsimp only [m] at *; have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega); exact ⟨by omega, by omega⟩),
         readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [m] at *; have := hMD.2.2; have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by omega); omega) (fun a h1 h2 => hMLo a (by dsimp only [m] at *; have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega); exact ⟨by omega, by omega⟩)),
         hM64 MktOff.rewardBps (by decide) (by decide)⟩,
        congrArg UInt64.toNat (hM64 MktOff.realizedPool (by decide) (by decide)),
        congrArg UInt64.toNat (hM64 MktOff.rewardAccrued (by decide) (by decide)),
        hM64 MktOff.oiLong (by decide) (by decide), hM64 MktOff.oiShort (by decide) (by decide), hAuthLp, hFrame,
        ⟨readU16_eq_of_memEqRange s' s rfl rfl (sz := 216) hMLo (by dsimp only [m] at *; have := hMD.2.2; omega) (by decide), hNav⟩⟩
      have h4 : (4 : UInt64).toNat = 4 := rfl
      exact readU32_eq_of_memEqRange s' s rfl rfl (base := d) (sz := 4) (fun a ha => by
        unfold inSpan at ha
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact hSafeD a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega))
        (by have := hDD.2.2; omega) (by decide)
    -- Case split on `donate != 0`:
    by_cases hDon : (donate != 0) = true
    · replace ka22 := ops_ite_true hDon ka22
      have hDonNe0 : donate ≠ 0 := bne_iff_ne.mp hDon
      obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim ka22
      obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hnwV, hst2⟩ := addU64At_ok_pure ht2
      obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hnwI, hst3⟩ := addU64At_ok_pure ht3
      have ⟨hnwM, hst4⟩ := addU64At_ok_pure kt3
      have ⟨_, hLpTokA, hVpTokA, hAuthDon, _, _, hNeSpl, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s t1 rfl hTokId ht1
      have ⟨_, hVpBal1, hSplMem⟩ := hNeSpl hLpNeVpPtr
      refine ⟨fun h0' => absurd h0' hDonNe0, fun _ _ _ _ => ⟨hLpTokA, hVpTokA⟩, fun hDBuf hMBuf hVBuf hLBuf _ _ hDM hDV hDL hMV hML => ?_⟩
      let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt
      let vd := AccountView.dataPtr vaultPda; let ld := AccountView.dataPtr lpTok
      have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
      have hMD : m.toNat = mkt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + MktOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hMBuf
      have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
      have hLD : ld.toNat = lpTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ ld.toNat ∧ ld.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hLBuf
      have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
      have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
      have hT1D : memEqRange t1.mem s.mem d DexOff.size := fun a ha => hSplMem a (by unfold inSpan at ha; have := hDD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (Or.inr (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))
      have hT1M : memEqRange t1.mem s.mem m MktOff.size := fun a ha => hSplMem a (by unfold inSpan at ha; have := hMD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (Or.inr (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))
      have hSplFin : splBalance s' vaultPda = splBalance s vaultPda + amt.toNat := by
        unfold splBalance at hVpBal1 ⊢
        have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        have hEqV : s'.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) = t1.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) :=
          readU64_eq_of_mem_span_pure s' t1 _ (by have := hVD.2.2; omega) (fun a h1 h2 => by
            have hInV : inSpan vd SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
            rw [hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hMV.symm hInV),
                hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDV.symm hInV),
                hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDV.symm hInV)])
        rw [hEqV]; exact hVpBal1
      have hVEq : (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat + amt.toNat := by
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl
        have hEq2 : s'.readU64 (d + DexOff.vaultBalance) = t2.readU64 (d + DexOff.vaultBalance) :=
          readU64_eq_of_mem_span_pure s' t2 _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
            have hhi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
            have : DexOff.totalInsurance.toNat = 176 := rfl
            rw [hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM (inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)),
                hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) (fun ⟨h1', _⟩ => by dsimp only [d] at *; omega)])
        rw [hEq2, hst2, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwV,
            readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.vaultBalance) hT1D hDD.2.2 (by decide)]
      have hIEq : (s'.readU64 (d + DexOff.totalInsurance)).toNat = (s.readU64 (d + DexOff.totalInsurance)).toNat + amt.toNat := by
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.totalInsurance.toNat = 176 := rfl
        have hEq3 : s'.readU64 (d + DexOff.totalInsurance) = t3.readU64 (d + DexOff.totalInsurance) :=
          readU64_eq_of_mem_span_pure s' t3 _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
            rw [hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM (inSpan_sub_offset (off := DexOff.totalInsurance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩))])
        rw [hEq3, hst3, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwI,
            hst2, readU64_writeU64_sameAcc_disj t1 d DexOff.vaultBalance DexOff.totalInsurance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
            readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.totalInsurance) hT1D hDD.2.2 (by decide)]
      have hMIEq : mktIns s' m = mktIns s m + amt.toNat := by
        unfold mktIns
        have hm1 : t3.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) := by
          have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
          have : MktOff.insurance.toNat = 224 := rfl
          exact readU64_eq_of_mem_span_pure t3 s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
            have hInM : inSpan m MktOff.size a := inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
            rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                hT1M a hInM])
        rw [hst4, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwM, hm1]
      have hShEqDon : s'.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares) := by
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have : MktOff.totalInsShares.toNat = 248 := rfl; have : MktOff.insurance.toNat = 224 := rfl
        exact readU64_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
          have hInM : inSpan m MktOff.size a := inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
          rw [hst4, mem_writeU64_outside_pure t3 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) (fun ⟨_, h2'⟩ => by dsimp only [m] at *; omega),
              hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
              hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
              hT1M a hInM])
      exact hBuildPost hDBuf hMBuf hVBuf hLBuf (fun h0' => absurd h0' hDonNe0) hDM hDV hDL hMV hML hSplFin hVEq hIEq hMIEq (fun _ _ => hAuthDon)
        (fun a haLo hNV hNI hNMI _ hNVA hNLA hNLD _ => by
          have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
          have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
          have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
          have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl; have : MktOff.insurance.toNat = 224 := rfl
          rw [hst4, mem_writeU64_outside_pure t3 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) hNMI,
              hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) hNI,
              hst2, mem_writeU64_outside_pure t1 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) hNV,
              hSplMem a haLo hNLA hNVA hNLD])
        (fun _ => ⟨by rw [hShEqDon]; exact Nat.le_refl _, by rw [hShEqDon, hMIEq]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)⟩)
    · replace ka22 := ops_ite_false hDon ka22
      have hDon0 : donate = 0 := by
        cases hb : (donate == 0)
        · exfalso; apply hDon; simp [bne, hb]
        · exact beq_iff_eq.mp hb
      obtain ⟨totSh, b1, hb1, kb1⟩ := bind_ok_elim ka22; have ⟨hTotShEq, hsb1⟩ := loadU64_ok_pure hb1; subst b1
      obtain ⟨ins, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨hInsEq, hsb2⟩ := loadU64_ok_pure hb2; subst b2
      obtain ⟨v1, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
      obtain ⟨v2, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
      obtain ⟨v3, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
      obtain ⟨v4, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := loadU64_ok_pure hb6; subst b6
      have hAfterFronted : ∀ (fronted : UInt64),
          (do
            SolanaM.require (fronted == 0) PErr.nonzeroState
            let nav := ins
            requireNonDup receipt; requireWritable receipt
            requireKeyEq (AccountView.ownerPtr receipt) progId Err.illegalOwner
            SolanaM.require ((← AccountView.dataLen receipt) == InsOff.size) Err.invalidAccountData
            let rData := AccountView.dataPtr receipt
            let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
            if (← loadU32 rData InsOff.magic) == 0 then
              zeroWordsLoop rData 0 (InsOff.size >>> 3)
              storeU32 rData InsOff.magic MAGIC_INSURANCE
              storeU64 rData InsOff.marketId mid
              pubkeyCopy (rData + InsOff.owner)  (AccountView.keyPtr lp)
              pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
            else
              SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
              requireKeyEq (AccountView.keyPtr lp)  (rData + InsOff.owner)  PErr.ownerMismatch
              requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
              SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
            let minted ←
              if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
              else do SolanaM.require (nav > 0) PErr.nonzeroState; mulDiv64 amt totSh nav
            SolanaM.require (minted > 0) PErr.invalidParams
            tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
            addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
            addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
            addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
            if totSh == 0 && nav > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares nav
            addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
            addU64At rData InsOff.shares minted
            let curSlot ← getClockSlot
            let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
            storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) s = .ok () s' →
          (donate = 0 →
            readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
            s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
            (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE)) ∧
          (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
           (donate = 0 → ValidAccBuf receipt InsOff.size ∧
             HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
             HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
             HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
           SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
          (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
           ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE → ValidAccBuf tokProg 0 →
           (donate = 0 → ValidAccBuf receipt InsOff.size ∧
             spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
             spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
             spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
             spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
             spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
           spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
           spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
           spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
           spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
           spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
           splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
           (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
           (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat ∧
           mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
           dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
           s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
           s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
           s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
           s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
           s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
           readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
           readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
           readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
           MktMetaEq (AccountView.dataPtr mkt) s s' ∧
           mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
           mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
           s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
           s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
           (ValidAccBuf lp 0 →
            (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
            readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
            s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
           (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
             ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
             ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
             ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
             ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
             ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
             ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
             (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
             (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
             s'.mem a = s.mem a) ∧
           MktInsOp8Nav (AccountView.dataPtr mkt) s s') := by
        intro fronted kb7
        obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := require_ok_elim hb8; subst b8
        obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; rw [requireNonDup_ok_pure hb9] at kb9
        obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; rw [requireWritable_ok_pure hb10] at kb10
        obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨hsb11, hRecOwn⟩ := requireKeyEq_ok_pure hb11; subst b11
        obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11; unfold AccountView.dataLen at hb12
        have ⟨hRdl, hsb12⟩ := rawLoadU64_ok_pure hb12; subst b12
        obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨hRlenB, hsb13⟩ := require_ok_elim hb13; subst b13
        have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by
          have := beq_iff_eq.mp hRlenB; rw [hRdl] at this; exact this
        obtain ⟨mid, b14, hb14, kb14⟩ := bind_ok_elim kb13; have ⟨_, hsb14⟩ := loadU64_ok_pure hb14; subst b14
        obtain ⟨rmag, b15, hb15, kb15⟩ := bind_ok_elim kb14; have ⟨hrmag, hsb15⟩ := loadU32_ok_pure hb15; subst b15
        have hAfterRec : ∀ (c0 : SvmState),
            (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE) →
            c0.stackSp = s.stackSp →
            c0.cpiHandler = s.cpiHandler →
            (ValidAccBuf receipt InsOff.size → ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a → c0.mem a = s.mem a) →
            (do
              let minted ←
                if totSh == 0 then do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amt
                else do SolanaM.require (ins > 0) PErr.nonzeroState; mulDiv64 amt totSh ins
              SolanaM.require (minted > 0) PErr.invalidParams
              tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
              addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
              addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
              addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
              if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
              addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
              addU64At (AccountView.dataPtr receipt) InsOff.shares minted
              let curSlot ← getClockSlot
              let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
              storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) c0 = .ok () s' →
            (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE) ∧
            (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
             (donate = 0 → ValidAccBuf receipt InsOff.size ∧
               HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
               HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
               HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
             SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
            (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
             ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE →
             ValidAccBuf tokProg 0 →
             (donate = 0 → ValidAccBuf receipt InsOff.size ∧
               spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
               spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
               spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
               spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
               spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
             spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
             spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
             spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
             spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
             spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
             splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
             (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
             (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat ∧
             mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
             dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
             s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
             s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
             s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
             s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
             s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
             readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
             readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
             readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
             MktMetaEq (AccountView.dataPtr mkt) s s' ∧
             mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
             mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
             s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
             s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
             (ValidAccBuf lp 0 →
              (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
              readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
              s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
             (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
               ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
               ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
               ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
               ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
               ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
               ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
               (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
               (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
               s'.mem a = s.mem a) ∧
             MktInsOp8Nav (AccountView.dataPtr mkt) s s') := by
          intro c0 hRecMag hSpC0 hCpiC0 hFc0 hc0
          have hAfterMinted : ∀ (minted : UInt64) (c1 : SvmState),
              AccMemUnchanged c0 c1 → 900 ≤ c1.stackSp.toNat →
              (0 < totSh.toNat → 0 < ins.toNat ∧ minted.toNat = (amt.toNat * totSh.toNat) / ins.toNat) →
              (do
                SolanaM.require (minted > 0) PErr.invalidParams
                tokenTransferChecked tokProg lpTok mint vaultPda lp amt dec
                addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
                addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amt
                addU64At (AccountView.dataPtr mkt) MktOff.insurance amt
                if totSh == 0 && ins > 0 then addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
                addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
                addU64At (AccountView.dataPtr receipt) InsOff.shares minted
                let curSlot ← getClockSlot
                let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
                storeU32 (AccountView.dataPtr receipt) InsOff.lastDepositBucket curBucket.toUInt32) c1 = .ok () s' →
              (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
               (donate = 0 → ValidAccBuf receipt InsOff.size ∧
                 HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
                 HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
                 HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
               SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
              (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
               ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE →
               ValidAccBuf tokProg 0 →
               (donate = 0 → ValidAccBuf receipt InsOff.size ∧
                 spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
                 spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
                 spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
                 spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
                 spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
               spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
               spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
               spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
               spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
               spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
               splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
               (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amt.toNat ∧
               (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amt.toNat ∧
               mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amt.toNat ∧
               dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amt.toNat ∧
               s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
               s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
               s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
               s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
               s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
               readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
               readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
               readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
               MktMetaEq (AccountView.dataPtr mkt) s s' ∧
               mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
               mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
               s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
               s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
               (ValidAccBuf lp 0 →
                (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
                readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
                s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
               (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
                 ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
                 ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
                 ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
                 ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
                 ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
                 ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
                 (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨ ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
                 (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
                 s'.mem a = s.mem a) ∧
               MktInsOp8Nav (AccountView.dataPtr mkt) s s') := by
            intro minted c1 hUc1 hSpC1Lo hMintNav kc1
            obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨_, hsc2⟩ := require_ok_elim hc2; subst c2
            obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim kc2
            refine ⟨fun hTp0 hVp0 hLp0 hRecHdr => ?_, fun hDBuf hMBuf hVBuf hLBuf hTpBuf hRecAll hDM hDV hDL hMV hML => ?_⟩
            · have ⟨hRBuf, hTR, hVR, hLR⟩ := hRecHdr hDon0
              have hTokC1 : readPubkey c1 (AccountView.keyPtr tokProg) = splTokenProgId := by
                rw [← hTokId]
                exact keyPtr_eq_of_hdr_eq hTp0 (fun a ha => by
                  rw [hUc1.memAbove a (by unfold inSpan at ha; have := hTp0.1; omega)]
                  exact hFc0 hRBuf a (spansDisjoint_not_inSpan hTR ha))
              have ⟨_, hLpC1, hVpC1, _, _, _, _, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec c1 t1 (hUc1.cpiEq.trans hCpiC0) hTokC1 ht1
              exact ⟨splTokAcc_of_hdr_eq hLp0 (fun a ha => by rw [hUc1.memAbove a (by unfold inSpan at ha; have := hLp0.1; omega)]; exact hFc0 hRBuf a (spansDisjoint_not_inSpan hLR ha)) hLpC1,
                     splTokAcc_of_hdr_eq hVp0 (fun a ha => by rw [hUc1.memAbove a (by unfold inSpan at ha; have := hVp0.1; omega)]; exact hFc0 hRBuf a (spansDisjoint_not_inSpan hVR ha)) hVpC1⟩
            have ⟨hRBuf, hRD, hRM, hRV, hRL, hRTp⟩ := hRecAll hDon0
            let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt
            let vd := AccountView.dataPtr vaultPda; let ld := AccountView.dataPtr lpTok; let rd := AccountView.dataPtr receipt
            have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
            have hMD : m.toNat = mkt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + MktOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hMBuf
            have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
            have hLD : ld.toNat = lpTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ ld.toNat ∧ ld.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hLBuf
            have hRcD : rd.toNat = receipt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ rd.toNat ∧ rd.toNat + InsOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hRBuf
            have hTpK := validAccBuf_keyPtr hTpBuf
            have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
            have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl; have h88 : InsOff.size.toNat = 88 := rfl
            have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
            have hTokC1 : readPubkey c1 (AccountView.keyPtr tokProg) = splTokenProgId := by
              rw [← hTokId]; apply readPubkey_eq_of_mem_span_pure c1 s _ (by have := hTpBuf.2; omega)
              intro a ha1 ha2
              rw [hUc1.memAbove a (by have := hTpBuf.1; omega)]
              exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRTp.symm ⟨by omega, by omega⟩)
            have ⟨_, _, _, hAuthC1, hSpT1Hi, hSpT1Lo, hNeSpl, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec c1 t1 (hUc1.cpiEq.trans hCpiC0) hTokC1 ht1
            have hAuthLpS : ValidAccBuf lp 0 →
                (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
                readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
                s.readU32 (AccountView.dataPtr lpTok + 72) = 1 := by
              intro hLpBuf hDisjRLp
              have hLpK := validAccBuf_keyPtr hLpBuf
              have hDisjRLp' := hDisjRLp hDon0
              have h1 : readPubkey c1 (ld + SPL_TOKEN_OWNER_OFF) = readPubkey s (ld + SPL_TOKEN_OWNER_OFF) := by
                have ho : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
                have := u64_add_toNat_noWrap ld SPL_TOKEN_OWNER_OFF (by have := hLD.2.2; omega)
                apply readPubkey_eq_of_mem_span_pure c1 s _ (by have := hLD.2.2; omega)
                intro a ha1 ha2
                rw [hUc1.memAbove a (by have := hLD.2.1; omega)]
                exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRL.symm (by dsimp only [ld] at *; exact ⟨by omega, by omega⟩))
              have h2 : readPubkey c1 (AccountView.keyPtr lp) = readPubkey s (AccountView.keyPtr lp) := by
                apply readPubkey_eq_of_mem_span_pure c1 s _ (by have := hLpBuf.2; omega)
                intro a ha1 ha2
                rw [hUc1.memAbove a (by have := hLpBuf.1; omega)]
                exact hFc0 hRBuf a (spansDisjoint_not_inSpan hDisjRLp'.symm ⟨by omega, by omega⟩)
              have h3 : c1.readU32 (ld + 72) = s.readU32 (ld + 72) :=
                readU32_eq_of_memEqRange c1 s rfl rfl (base := ld) (sz := SPL_TOKEN_SIZE) (fun a ha => by
                  rw [hUc1.memAbove a (by unfold inSpan at ha; have := hLD.2.1; omega)]
                  exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRL.symm ha)) hLD.2.2 (by decide)
              rw [← h1, ← h2, ← h3]; exact hAuthC1
            have ⟨_, hVpBal1, hSplMem⟩ := hNeSpl hLpNeVpPtr
            obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hnwV, hst2⟩ := addU64At_ok_pure ht2
            obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hnwI, hst3⟩ := addU64At_ok_pure ht3
            obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨hnwM, hst4⟩ := addU64At_ok_pure ht4
            -- Compress optional `if totSh == 0 && ins > 0 then addU64At m totalInsShares ins` + `addU64At m totalInsShares minted` + `addU64At rd shares minted` + `getClockSlot` + `storeU32 rd lastDepositBucket`:
            have hAfterT4 : ∀ (t5 : SvmState),
                t5.stackSp = t1.stackSp →
                (∀ a : UInt64, ¬ inSpan (m + MktOff.totalInsShares) 8 a → t5.mem a = t4.mem a) →
                (do
                  addU64At m MktOff.totalInsShares minted
                  addU64At rd InsOff.shares minted
                  let curSlot ← getClockSlot
                  let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
                  storeU32 rd InsOff.lastDepositBucket curBucket.toUInt32) t5 = .ok () s' →
                splBalance s' vaultPda = splBalance s vaultPda + amt.toNat ∧
                (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat + amt.toNat ∧
                (s'.readU64 (d + DexOff.totalInsurance)).toNat = (s.readU64 (d + DexOff.totalInsurance)).toNat + amt.toNat ∧
                mktIns s' m = mktIns s m + amt.toNat ∧
                (s'.readU64 (m + MktOff.totalInsShares)).toNat = (t5.readU64 (m + MktOff.totalInsShares)).toNat + minted.toNat ∧
                t4.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares) ∧
                (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
                  ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalInsurance) 8 a →
                  ¬ inSpan (m + MktOff.insurance) 8 a → ¬ inSpan (m + MktOff.totalInsShares) 8 a →
                  ¬ inSpan (vd + SPL_TOKEN_AMOUNT_OFF) 8 a → ¬ inSpan (ld + SPL_TOKEN_AMOUNT_OFF) 8 a →
                  (s.readU32 (ld + 72) = 0 ∨ ¬ inSpan (ld + 72) 57 a) →
                  (donate ≠ 0 ∨ ¬ inSpan rd InsOff.size a) → s'.mem a = s.mem a) := by
              intro t5 hSpT5 hFt5 ht5
              obtain ⟨_, t6, ht6, kt6⟩ := bind_ok_elim ht5; have ⟨hnwSh, hst6⟩ := addU64At_ok_pure ht6
              obtain ⟨_, t7, ht7, kt7⟩ := bind_ok_elim kt6; have ⟨_, hst7⟩ := addU64At_ok_pure ht7
              obtain ⟨_, t8, ht8, kt8⟩ := bind_ok_elim kt7
              have hSpT7 : t7.stackSp = t1.stackSp := by rw [hst7, hst6]; exact hSpT5
              have hSpT1Hi' : t1.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSpT1Hi (Nat.le_trans hUc1.stackLe (by rw [hSpC0]; exact hSpHi))
              have ⟨hUt8, _⟩ := getClockSlot_ok_accUnchanged (by rw [hSpT7]; omega) (by rw [hSpT7]; exact hSpT1Hi') ht8
              have hst9 := storeU32_ok_pure kt8
              have hDelEq : c1.readU32 (ld + 72) = s.readU32 (ld + 72) :=
                readU32_eq_of_memEqRange c1 s rfl rfl (base := ld) (sz := SPL_TOKEN_SIZE) (fun a ha => by
                  rw [hUc1.memAbove a (by unfold inSpan at ha; have := hLD.2.1; omega)]
                  exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRL.symm ha)) hLD.2.2 (by decide)
              have hOut4 : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
                  ¬ inSpan (m + MktOff.totalInsShares) 8 a → ¬ inSpan rd InsOff.size a → s'.mem a = t4.mem a := fun a haLo hNS hNR => by
                have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
                have : MktOff.totalInsShares.toNat = 248 := rfl
                rw [hst9, mem_writeU32_of_not_inSpan_base hRcD.2.2 (off := InsOff.lastDepositBucket) (by decide) hNR,
                    hUt8.memAbove a haLo,
                    hst7, mem_writeU64_of_not_inSpan_base hRcD.2.2 (off := InsOff.shares) (by decide) hNR,
                    hst6, mem_writeU64_outside_pure t5 _ a _ (by have := hMD.2.2; omega) hNS,
                    hFt5 a hNS]
              have hC1D : memEqRange c1.mem s.mem d DexOff.size := fun a ha => by
                rw [hUc1.memAbove a (by unfold inSpan at ha; have := hDD.2.1; omega)]
                exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRD.symm ha)
              have hC1M : memEqRange c1.mem s.mem m MktOff.size := fun a ha => by
                rw [hUc1.memAbove a (by unfold inSpan at ha; have := hMD.2.1; omega)]
                exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRM.symm ha)
              have hT1D : memEqRange t1.mem s.mem d DexOff.size := fun a ha => by
                rw [hSplMem a (by unfold inSpan at ha; have := hDD.2.1; omega)
                  (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
                  (fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
                  (Or.inr (fun hin => spansDisjoint_not_inSpan hDL ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))]
                exact hC1D a ha
              have hT1M : memEqRange t1.mem s.mem m MktOff.size := fun a ha => by
                rw [hSplMem a (by unfold inSpan at ha; have := hMD.2.1; omega)
                  (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin))
                  (fun hin => spansDisjoint_not_inSpan hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
                  (Or.inr (fun hin => spansDisjoint_not_inSpan hML ha (inSpan_sub_offset hLD.2.2 (by decide) hin)))]
                exact hC1M a ha
              have hSplFin : splBalance s' vaultPda = splBalance s vaultPda + amt.toNat := by
                unfold splBalance at hVpBal1 ⊢
                have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
                have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
                have hEq1 : s'.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) = t1.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) :=
                  readU64_eq_of_mem_span_pure s' t1 _ (by have := hVD.2.2; omega) (fun a h1 h2 => by
                    have hInV : inSpan vd SPL_TOKEN_SIZE a := ⟨by omega, by omega⟩
                    rw [hOut4 a (by have := hVD.2.1; omega)
                          (fun hin => spansDisjoint_not_inSpan hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
                          (spansDisjoint_not_inSpan hRV.symm hInV),
                        hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hMV.symm hInV),
                        hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDV.symm hInV),
                        hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDV.symm hInV)])
                have hC1V : c1.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) = s.readU64 (vd + SPL_TOKEN_AMOUNT_OFF) :=
                  readU64_eq_of_mem_span_pure c1 s _ (by have := hVD.2.2; omega) (fun a h1 h2 => by
                    rw [hUc1.memAbove a (by have := hVD.2.1; omega)]
                    exact hFc0 hRBuf a (spansDisjoint_not_inSpan hRV.symm (by dsimp only [vd] at *; exact ⟨by omega, by omega⟩)))
                rw [hEq1, hVpBal1, hC1V]
              have hVEq : (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat + amt.toNat := by
                have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
                have : DexOff.vaultBalance.toNat = 160 := rfl
                have hEq2 : s'.readU64 (d + DexOff.vaultBalance) = t2.readU64 (d + DexOff.vaultBalance) :=
                  readU64_eq_of_mem_span_pure s' t2 _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
                    have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
                    have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
                    have : DexOff.totalInsurance.toNat = 176 := rfl
                    rw [hOut4 a (by have := hDD.2.1; omega)
                          (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
                          (spansDisjoint_not_inSpan hRD.symm hInD),
                        hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM hInD),
                        hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) (fun ⟨h1', _⟩ => by dsimp only [d] at *; omega)])
                rw [hEq2, hst2, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwV,
                    readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.vaultBalance) hT1D hDD.2.2 (by decide)]
              have hIEq : (s'.readU64 (d + DexOff.totalInsurance)).toNat = (s.readU64 (d + DexOff.totalInsurance)).toNat + amt.toNat := by
                have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
                have : DexOff.totalInsurance.toNat = 176 := rfl
                have hEq3 : s'.readU64 (d + DexOff.totalInsurance) = t3.readU64 (d + DexOff.totalInsurance) :=
                  readU64_eq_of_mem_span_pure s' t3 _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
                    have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.totalInsurance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
                    rw [hOut4 a (by have := hDD.2.1; omega)
                          (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
                          (spansDisjoint_not_inSpan hRD.symm hInD),
                        hst4, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM hInD)])
                rw [hEq3, hst3, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwI,
                    hst2, readU64_writeU64_sameAcc_disj t1 d DexOff.vaultBalance DexOff.totalInsurance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
                    readU64_eq_of_memEqRange t1 s rfl rfl (off := DexOff.totalInsurance) hT1D hDD.2.2 (by decide)]
              have hMIEq : mktIns s' m = mktIns s m + amt.toNat := by
                unfold mktIns
                have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
                have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
                have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
                have hEq4 : s'.readU64 (m + MktOff.insurance) = t4.readU64 (m + MktOff.insurance) :=
                  readU64_eq_of_mem_span_pure s' t4 _ (by have := hMD.2.2; omega) (fun a h1 h2 =>
                    hOut4 a (by have := hMD.2.1; omega) (fun hin => by unfold inSpan at hin; omega)
                      (spansDisjoint_not_inSpan hRM.symm (inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)))
                have hm1 : t3.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) :=
                  readU64_eq_of_mem_span_pure t3 s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
                    have hInM : inSpan m MktOff.size a := inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
                    rw [hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                        hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                        hT1M a hInM])
                rw [hEq4, hst4, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwM, hm1]
              have hShEq6 : (s'.readU64 (m + MktOff.totalInsShares)).toNat = (t5.readU64 (m + MktOff.totalInsShares)).toNat + minted.toNat := by
                have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
                have : MktOff.totalInsShares.toNat = 248 := rfl
                have hS'T6 : s'.readU64 (m + MktOff.totalInsShares) = t6.readU64 (m + MktOff.totalInsShares) :=
                  readU64_eq_of_mem_span_pure s' t6 _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
                    have hNR : ¬ inSpan rd InsOff.size a :=
                      spansDisjoint_not_inSpan hRM.symm (inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
                    rw [hst9, mem_writeU32_of_not_inSpan_base hRcD.2.2 (off := InsOff.lastDepositBucket) (by decide) hNR,
                        hUt8.memAbove a (by have := hMD.2.1; omega),
                        hst7, mem_writeU64_of_not_inSpan_base hRcD.2.2 (off := InsOff.shares) (by decide) hNR])
                rw [hS'T6, hst6, readU64_writeU64_same_pure, u64_add_toNat_noWrap _ _ hnwSh]
              have hT4Sh : t4.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares) := by
                have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
                have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
                have : MktOff.totalInsShares.toNat = 248 := rfl; have : MktOff.insurance.toNat = 224 := rfl
                exact readU64_eq_of_mem_span_pure t4 s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
                  have hInM : inSpan m MktOff.size a := inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
                  rw [hst4, mem_writeU64_outside_pure t3 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) (fun ⟨_, h2'⟩ => by dsimp only [m] at *; omega),
                      hst3, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                      hst2, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) (spansDisjoint_not_inSpan hDM.symm hInM),
                      hT1M a hInM])
              refine ⟨hSplFin, hVEq, hIEq, hMIEq, hShEq6, hT4Sh, fun a haLo hNV hNI hNMI hNS hNVA hNLA hNLD hNR' => ?_⟩
              have hNR : ¬ inSpan rd InsOff.size a := hNR'.resolve_left (fun hne => hne hDon0)
              have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
              have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
              have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
              have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl; have : MktOff.insurance.toNat = 224 := rfl
              rw [hOut4 a haLo hNS hNR,
                  hst4, mem_writeU64_outside_pure t3 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) hNMI,
                  hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) hNI,
                  hst2, mem_writeU64_outside_pure t1 _ a _ (by dsimp only [d] at *; have := hDD.2.2; omega) hNV,
                  hSplMem a haLo hNLA hNVA (by rw [hDelEq]; exact hNLD),
                  hUc1.memAbove a haLo, hFc0 hRBuf a hNR]
            have hSpT4 : t4.stackSp = t1.stackSp := by rw [hst4, hst3, hst2]; rfl
            by_cases hDead : (totSh == 0 && decide (ins > 0)) = true
            · replace kt4 := ops_ite_true hDead kt4
              obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨_, hst5⟩ := addU64At_ok_pure ht5
              have ⟨hSplFin, hVEq, hIEq, hMIEq, _, _, hFrame⟩ := hAfterT4 t5 (by rw [hst5]; exact hSpT4) (fun a hNS => by
                have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
                have : MktOff.totalInsShares.toNat = 248 := rfl
                rw [hst5]; exact mem_writeU64_outside_pure t4 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) hNS) kt5
              have hTotSh0 : totSh = 0 := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hDead).1
              exact hBuildPost hDBuf hMBuf hVBuf hLBuf (fun _ => ⟨hRD, hRM⟩) hDM hDV hDL hMV hML hSplFin hVEq hIEq hMIEq hAuthLpS hFrame
                (fun hPos => by rw [← hTotShEq, hTotSh0] at hPos; exact absurd hPos (by decide))
            · replace kt4 := ops_ite_false hDead kt4
              have ⟨hSplFin, hVEq, hIEq, hMIEq, hShEq6, hT4Sh, hFrame⟩ := hAfterT4 t4 hSpT4 (fun _ _ => rfl) kt4
              have hNav8 : 0 < (s.readU64 (m + MktOff.totalInsShares)).toNat →
                  (s.readU64 (m + MktOff.totalInsShares)).toNat ≤ (s'.readU64 (m + MktOff.totalInsShares)).toNat ∧
                  mktIns s m * (s'.readU64 (m + MktOff.totalInsShares)).toNat ≤
                    mktIns s' m * (s.readU64 (m + MktOff.totalInsShares)).toNat := by
                intro hPos
                have hPosT : 0 < totSh.toNat := by rw [hTotShEq]; exact hPos
                have ⟨_, hMintEq⟩ := hMintNav hPosT
                have hShS' : (s'.readU64 (m + MktOff.totalInsShares)).toNat = totSh.toNat + minted.toNat := by
                  rw [hShEq6, hT4Sh, hTotShEq]
                have hMulDiv : ins.toNat * ((amt.toNat * totSh.toNat) / ins.toNat) ≤ amt.toNat * totSh.toNat :=
                  Nat.mul_div_le (amt.toNat * totSh.toNat) ins.toNat
                refine ⟨by rw [hShS', hTotShEq]; exact Nat.le_add_right _ _, ?_⟩
                rw [hMIEq, hShS']
                unfold mktIns; dsimp only [m]; rw [← hInsEq, ← hTotShEq, hMintEq, Nat.mul_add, Nat.add_mul]
                exact Nat.add_le_add_left hMulDiv _
              exact hBuildPost hDBuf hMBuf hVBuf hLBuf (fun _ => ⟨hRD, hRM⟩) hDM hDV hDL hMV hML hSplFin hVEq hIEq hMIEq hAuthLpS hFrame hNav8
          by_cases ht0 : (totSh == 0) = true
          · replace hc0 := ops_ite_true ht0 hc0
            obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim hc0; have ⟨_, hsx1⟩ := require_ok_elim hx1; subst x1
            obtain ⟨m0, c1, hc1, kc1⟩ := bind_ok_elim kx1; injection hc1 with hm0 hsc1; subst m0; subst c1
            have hTotSh0 : totSh = 0 := beq_iff_eq.mp ht0
            exact ⟨hRecMag, hAfterMinted amt c0 (AccMemUnchanged.refl _) (by rw [hSpC0]; omega)
              (fun hPos => by rw [hTotSh0] at hPos; exact absurd hPos (by decide)) kc1⟩
          · replace hc0 := ops_ite_false ht0 hc0
            obtain ⟨_, x1, hx1, kx1⟩ := bind_ok_elim hc0; have ⟨_, hsx1⟩ := require_ok_elim hx1; subst x1
            obtain ⟨m0, c1, hc1, kc1⟩ := bind_ok_elim kx1
            have ⟨hU, hInsPos, hM0Eq⟩ := mulDiv64_ok_accUnchanged (by rw [hSpC0]; omega) (by rw [hSpC0]; exact hSpHi) hc1
            have hsp := mulDiv64_stack_drop (by rw [hSpC0]; omega) hc1
            exact ⟨hRecMag, hAfterMinted m0 c1 hU (by rw [hSpC0] at hsp; omega)
              (fun _ => ⟨hInsPos, hM0Eq⟩) kc1⟩
        -- Branch on `rmag == 0` (fresh vs existing `InsReceipt`):
        by_cases hR0 : (rmag == 0) = true
        · replace kb15 := ops_ite_true hR0 kb15
          have hRMag0 : s.readU32 (AccountView.dataPtr receipt) = 0 := by
            have := beq_iff_eq.mp hR0; have h0m : InsOff.magic = 0 := rfl; rw [hrmag, h0m, UInt64.add_zero] at this; exact this
          obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim kb15
          obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; have hsr2 := storeU32_ok_pure hr2
          obtain ⟨_, r3, hr3, kr3⟩ := bind_ok_elim kr2; have hsr3 := storeU64_ok_pure hr3
          obtain ⟨_, r4, hr4, kr4⟩ := bind_ok_elim kr3
          obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4
          have hSpR5 : r5.stackSp = s.stackSp ∧ r5.cpiHandler = s.cpiHandler := by
            have hSpZ : r1.stackSp = s.stackSp ∧ r1.cpiHandler = s.cpiHandler := by
              have hGen : ∀ (k : Nat) (off nw : UInt64) (st1 st2 : SvmState), nw.toNat = k → zeroWordsLoop (AccountView.dataPtr receipt) off nw st1 = .ok () st2 → st2.stackSp = st1.stackSp ∧ st2.cpiHandler = st1.cpiHandler := by
                intro k; induction k with
                | zero => intro off nw st1 st2 hk hz; rw [zeroWordsLoop] at hz; have h0' : nw == 0 := beq_iff_eq.mpr (u64_eq_of_toNat hk); simp only [h0', ↓reduceDIte] at hz; cases hz; exact ⟨rfl, rfl⟩
                | succ k ih =>
                  intro off nw st1 st2 hk hz; rw [zeroWordsLoop] at hz
                  have hne : ¬ (nw == 0) = true := fun h0' => by have := beq_iff_eq.mp h0'; rw [this] at hk; simp at hk
                  simp only [hne] at hz; obtain ⟨_, s1', hs1', kr⟩ := bind_ok_elim hz; have hs1'' := storeU64_ok_pure hs1'; subst s1'
                  have h1 : (1 : UInt64).toNat = 1 := rfl
                  have hRec := ih (off + 8) (nw - 1) (st1.writeU64 (AccountView.dataPtr receipt + off) 0) st2 (by rw [u64_sub_toNat_noWrap' nw 1 (UInt64.le_iff_toNat_le.mpr (by omega)), hk, h1]; omega) kr
                  exact ⟨hRec.1, hRec.2⟩
              exact hGen _ 0 _ s r1 rfl hr1
            have hSpPk : ∀ (dst src : Ptr) (st1 st2 : SvmState), pubkeyCopy dst src st1 = .ok () st2 → st2.stackSp = st1.stackSp ∧ st2.cpiHandler = st1.cpiHandler := fun dst src st1 st2 hp => by
              unfold pubkeyCopy at hp
              obtain ⟨_, a1, h1, k1⟩ := bind_ok_elim hp; have ⟨_, ha1⟩ := rawLoadU64_ok_pure h1; subst a1
              obtain ⟨_, a2, h2, k2⟩ := bind_ok_elim k1; unfold rawStoreU64 at h2; injection h2 with _ ha2; subst a2
              obtain ⟨_, a3, h3, k3⟩ := bind_ok_elim k2; have ⟨_, ha3⟩ := rawLoadU64_ok_pure h3; subst a3
              obtain ⟨_, a4, h4, k4⟩ := bind_ok_elim k3; unfold rawStoreU64 at h4; injection h4 with _ ha4; subst a4
              obtain ⟨_, a5, h5, k5⟩ := bind_ok_elim k4; have ⟨_, ha5⟩ := rawLoadU64_ok_pure h5; subst a5
              obtain ⟨_, a6, h6, k6⟩ := bind_ok_elim k5; unfold rawStoreU64 at h6; injection h6 with _ ha6; subst a6
              obtain ⟨_, a7, h7, k7⟩ := bind_ok_elim k6; have ⟨_, ha7⟩ := rawLoadU64_ok_pure h7; subst a7
              unfold rawStoreU64 at k7; injection k7 with _ ha8; subst st2; exact ⟨rfl, rfl⟩
            have h5 := hSpPk _ _ r4 r5 hr5; have h4 := hSpPk _ _ r3 r4 hr4
            refine ⟨by rw [h5.1, h4.1, hsr3]; dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; rw [hsr2]; exact hSpZ.1,
              by rw [h5.2, h4.2, hsr3]; dsimp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]; rw [hsr2]; exact hSpZ.2⟩
          have hFr5 : ValidAccBuf receipt InsOff.size → ∀ a : UInt64, ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a → r5.mem a = s.mem a := by
            intro hRBuf a hOut
            have hRcD := validAccBuf_dataPtr hRBuf
            have h88 : InsOff.size.toNat = 88 := rfl; have hWords : (InsOff.size >>> 3).toNat = 11 := by decide
            have h0n : (0 : UInt64).toNat = 0 := rfl
            have hZ := zeroWordsLoop_ok_pure (by have := hRcD.2.2; omega) hr1
            have hPk1 := pubkeyCopy_frame_ok_pure (by have : InsOff.owner.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr receipt) InsOff.owner (by have := hRcD.2.2; omega); have := hRcD.2.2; omega) hr4
            have hPk2 := pubkeyCopy_frame_ok_pure (by have : InsOff.market.toNat = 48 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr receipt) InsOff.market (by have := hRcD.2.2; omega); have := hRcD.2.2; omega) hr5
            rw [(hPk2.2.2.2 a (fun hin => hOut (inSpan_sub_offset hRcD.2.2 (by decide) hin))).symm,
                (hPk1.2.2.2 a (fun hin => hOut (inSpan_sub_offset hRcD.2.2 (by decide) hin))).symm,
                hsr3, mem_writeU64_of_not_inSpan_base hRcD.2.2 (off := InsOff.marketId) (by decide) hOut,
                hsr2, mem_writeU32_of_not_inSpan_base hRcD.2.2 (off := InsOff.magic) (by decide) hOut,
                hZ.2.2.2.1 a (fun ⟨h1, h2⟩ => hOut ⟨by omega, by omega⟩)]
          have ⟨hRM, hRest⟩ := hAfterRec r5 (Or.inl hRMag0) hSpR5.1 hSpR5.2 hFr5 kr5
          exact ⟨fun _ => ⟨hRecOwn, hRecLen, hRM⟩, hRest⟩
        · replace kb15 := ops_ite_false hR0 kb15
          obtain ⟨rm2, r1, hr1, kr1⟩ := bind_ok_elim kb15; have ⟨hrm2, hsr1⟩ := loadU32_ok_pure hr1; subst r1
          obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; have ⟨hMgb, hsr2⟩ := require_ok_elim hr2; subst r2
          have hRMagI : s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE := by
            have := beq_iff_eq.mp hMgb; have h0m : InsOff.magic = 0 := rfl; rw [hrm2, h0m, UInt64.add_zero] at this; exact this
          obtain ⟨_, r3, hr3, kr3⟩ := bind_ok_elim kr2; have ⟨hsr3, _⟩ := requireKeyEq_ok_pure hr3; subst r3
          obtain ⟨_, r4, hr4, kr4⟩ := bind_ok_elim kr3; have ⟨hsr4, _⟩ := requireKeyEq_ok_pure hr4; subst r4
          obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4; have ⟨_, hsr5⟩ := loadU64_ok_pure hr5; subst r5
          obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; have ⟨_, hsr6⟩ := require_ok_elim hr6; subst r6
          have ⟨hRM, hRest⟩ := hAfterRec s (Or.inr hRMagI) rfl rfl (fun _ _ _ => rfl) kr6
          exact ⟨fun _ => ⟨hRecOwn, hRecLen, hRM⟩, hRest⟩
      by_cases hEmp : (v1 == 0 && v2 == 0 && v3 == 0 && v4 == 0) = true
      · replace kb6 := ops_ite_true hEmp kb6
        obtain ⟨fr, b7, hb7, kb7⟩ := bind_ok_elim kb6; injection hb7 with hfr hsb7; subst fr; subst b7
        exact hAfterFronted 0 kb7
      · replace kb6 := ops_ite_false hEmp kb6
        obtain ⟨fr, b7, hb7, kb7⟩ := bind_ok_elim kb6; have ⟨_, hsb7⟩ := loadU64_ok_pure hb7; subst b7
        exact hAfterFronted fr kb7
  by_cases h10 : ix.len ≥ 10
  · replace ka20 := ops_ite_true h10 ka20
    obtain ⟨don, a21, ha21, ka21⟩ := bind_ok_elim ka20; have ⟨_, hsa21⟩ := loadU8_ok_pure ha21; subst a21
    have ⟨hRec, hRest⟩ := hAfterDonate don ka21
    exact ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, amt, don,
      h0, hLpSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hMktDex, hMktSt, hTokId, hVaultKey, hLpNeVp, hAmtPos,
      hRec, hRest⟩
  · replace ka20 := ops_ite_false h10 ka20
    obtain ⟨don, a21, ha21, ka21⟩ := bind_ok_elim ka20; injection ha21 with hdon hsa21; subst don; subst a21
    have ⟨hRec, hRest⟩ := hAfterDonate 0 ka21
    exact ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, amt, 0,
      h0, hLpSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hMktDex, hMktSt, hTokId, hVaultKey, hLpNeVp, hAmtPos,
      hRec, hRest⟩

/-- **Op 8 (`handleDepositInsurance`)**:
    Both permanent donation (`donate ≠ 0`) and LP share-minting (`donate = 0`) paths:
    `V, I, mkt.insurance, splBalance(vaultPda)` ALL increase by exact `amount > 0` (no-wrap),
    preserving `MktMetaEq`, `mktRes`, `mktRew`, `oiLong`, `oiShort`, all other DEX buckets (`C, R, S, F`),
    and EVERY byte outside `{dex.V, dex.I, mkt.ins, mkt.totSh, vaultPda.amt, lpTok.amt/delegate, opt receipt}`! -/
theorem compiled_op8_depositInsurance_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) (donate : UInt8),
      parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      (s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∨
       s.mem (AccountView.dataPtr mkt + MktOff.status) = STATUS_WINDDOWN) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr lpTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      0 < amount.toNat ∧
      (donate = 0 →
        readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
        s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
        (s.readU32 (AccountView.dataPtr receipt) = 0 ∨ s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE)) ∧
      (ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf lpTok 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size ∧
         HdrDisj lpTok (AccountView.dataPtr receipt) InsOff.size) →
       SplTokAcc s lpTok ∧ SplTokAcc s vaultPda) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size →
       ValidAccBuf vaultPda SPL_TOKEN_SIZE → ValidAccBuf lpTok SPL_TOKEN_SIZE →
       ValidAccBuf tokProg 0 →
       (donate = 0 → ValidAccBuf receipt InsOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr dex) DexOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr mkt) MktOff.size ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr tokProg) 32) →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr lpTok) SPL_TOKEN_SIZE →
       splBalance s' vaultPda = splBalance s vaultPda + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat + amount.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat + amount.toNat ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) + amount.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) + amount.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       (ValidAccBuf lp 0 →
        (donate = 0 → spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.keyPtr lp) 32) →
        readPubkey s (AccountView.dataPtr lpTok + SPL_TOKEN_OWNER_OFF) = readPubkey s (AccountView.keyPtr lp) ∨
        s.readU32 (AccountView.dataPtr lpTok + 72) = 1) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
         ¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a →
         ¬ inSpan (AccountView.dataPtr lpTok + SPL_TOKEN_AMOUNT_OFF) 8 a →
         (s.readU32 (AccountView.dataPtr lpTok + 72) = 0 ∨
           ¬ inSpan (AccountView.dataPtr lpTok + 72) 57 a) →
         (donate ≠ 0 ∨ ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a) →
         s'.mem a = s.mem a)) := by
  obtain ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, amt, don,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    compiled_op8_depositInsurance_spec_ext hSplLaw hSpLo hSpHi h
  exact ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, amt, don,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
      let ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, _⟩ :=
        h16 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20⟩⟩

/-- **Op 9 (`handleWithdrawInsurance`) extended**:
    Additionally exposes `readPubkey s (AccountView.keyPtr lp) = readPubkey s (AccountView.dataPtr receipt + InsOff.owner)`
    and `MktInsOp9Nav (AccountView.dataPtr mkt) s s'` (birth-immutable `maxFrontBps` and
    non-decreasing per-share NAV `mktIns s m * S' ≤ mktIns s' m * S`). -/
theorem compiled_op9_withdrawInsurance_spec_ext {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 128 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (payout : UInt64),
      parseStrict8 input PErr.aliasedAccounts s = .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr destTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      readPubkey s (AccountView.keyPtr lp) = readPubkey s (AccountView.dataPtr receipt + InsOff.owner) ∧
      (payout > 0 → ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj tokProg (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size →
       HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
       HdrDisj destTok (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj destTok (AccountView.dataPtr receipt) InsOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
       ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr receipt) InsOff.size →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr receipt) InsOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr receipt) InsOff.size →
       (payout > 0 →
         ValidAccBuf vaultPda SPL_TOKEN_SIZE ∧ ValidAccBuf destTok SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE) →
       (payout > 0 → payout.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - payout.toNat ∧ splBalance s destTok ≤ splBalance s' destTok) ∧
       payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat ∧
       payout.toNat ≤ mktIns s (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - payout.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat - payout.toNat ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) - payout.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - payout.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       (payout > 0 →
        spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
        spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
         ¬ inSpan (AccountView.dataPtr receipt + InsOff.shares) 8 a →
         (payout = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                        ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
         s'.mem a = s.mem a) ∧
       MktInsOp9Nav (AccountView.dataPtr mkt) s s') := by
  unfold Program.handleWithdrawInsurance at h
  obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parseStrict8_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; have ⟨_, hsa1⟩ := require_ok_elim ha1; subst a1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hsa2, hLpSig⟩ := requireSigner_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireWritable_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireWritable_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireWritable_ok_pure ha5] at ka5
  obtain ⟨_, a6, ha6, ka6⟩ := bind_ok_elim ka5
  have ⟨hsa6, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6
  have ⟨hsa7, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7
  have ⟨hsa8, hRecOwn, hRecLen, hRecMag⟩ := checkOwnedMagic_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hMktDex⟩ := requireKeyEq_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; have ⟨hsa10, hLpOwn⟩ := requireKeyEq_ok_pure ha10; subst a10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; have ⟨hsa11, _⟩ := requireKeyEq_ok_pure ha11; subst a11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; have ⟨_, hsa12⟩ := loadU64_ok_pure ha12; subst a12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; have ⟨_, hsa13⟩ := loadU64_ok_pure ha13; subst a13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; have ⟨_, hsa14⟩ := require_ok_elim ha14; subst a14
  obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14
  have ⟨hsa15, hTokId, _, hVaultKey⟩ := checkDexVaultAndMint_ok_pure ha15; subst a15
  obtain ⟨_, a16, ha16, ka16⟩ := bind_ok_elim ka15; have ⟨hsa16, hDtNeVp⟩ := requireKeyNe_ok_pure ha16; subst a16
  obtain ⟨ins, a17, ha17, ka17⟩ := bind_ok_elim ka16; have ⟨hInsEq, hsa17⟩ := loadU64_ok_pure ha17; subst a17
  obtain ⟨_, a18, ha18, ka18⟩ := bind_ok_elim ka17; have ⟨_, hsa18⟩ := loadU8_ok_pure ha18; subst a18
  obtain ⟨_, a19, ha19, ka19⟩ := bind_ok_elim ka18; have ⟨_, hsa19⟩ := require_ok_elim ha19; subst a19
  obtain ⟨oiL, a20, ha20, ka20⟩ := bind_ok_elim ka19; have ⟨_, hsa20⟩ := loadU64_ok_pure ha20; subst a20
  obtain ⟨oiS, a21, ha21, ka21⟩ := bind_ok_elim ka20; have ⟨_, hsa21⟩ := loadU64_ok_pure ha21; subst a21
  obtain ⟨rL, a22, ha22, ka22⟩ := bind_ok_elim ka21; have ⟨_, hsa22⟩ := loadU64_ok_pure ha22; subst a22
  obtain ⟨rS, a23, ha23, ka23⟩ := bind_ok_elim ka22; have ⟨_, hsa23⟩ := loadU64_ok_pure ha23; subst a23
  -- Helper after optional `!isEmpty` check:
  have hAfterEmpty : ∀ (b0 : SvmState), AccMemUnchanged s b0 → 64 ≤ b0.stackSp.toNat → b0.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        let burnShares ← loadU64 ix.ptr 1
        SolanaM.require (burnShares > 0) PErr.invalidParams
        let curSh ← loadU64 (AccountView.dataPtr receipt) InsOff.shares
        let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
        SolanaM.require (curSh <= totSh) PErr.nonzeroState
        SolanaM.require (curSh >= burnShares) PErr.insufficientFunds
        let payout ← mulDiv64 burnShares ins totSh
        storeU64 (AccountView.dataPtr receipt) InsOff.shares (curSh - burnShares)
        subU64At (AccountView.dataPtr mkt) MktOff.totalInsShares burnShares
        if payout > 0 then
          subU64At (AccountView.dataPtr mkt) MktOff.insurance payout
          subU64At (AccountView.dataPtr dex) DexOff.totalInsurance payout
          subU64At (AccountView.dataPtr dex) DexOff.vaultBalance payout
          let dec  ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
          tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda payout dec
            TAG_DEX_VAULT (AccountView.keyPtr dex) bump) b0 = .ok () s' →
      ∃ payout : UInt64,
        (payout > 0 → ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
         ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
         HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
         HdrDisj tokProg (AccountView.dataPtr mkt) MktOff.size →
         HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size →
         HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
         HdrDisj vaultPda (AccountView.dataPtr mkt) MktOff.size →
         HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size →
         HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
         HdrDisj destTok (AccountView.dataPtr mkt) MktOff.size →
         HdrDisj destTok (AccountView.dataPtr receipt) InsOff.size →
         SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
        (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
         ValidAccBuf tokProg 0 →
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr receipt) InsOff.size →
         spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr receipt) InsOff.size →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
         spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr receipt) InsOff.size →
         (payout > 0 →
           ValidAccBuf vaultPda SPL_TOKEN_SIZE ∧ ValidAccBuf destTok SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
           spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE) →
         (payout > 0 → payout.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - payout.toNat ∧ splBalance s destTok ≤ splBalance s' destTok) ∧
         payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
         payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat ∧
         payout.toNat ≤ mktIns s (AccountView.dataPtr mkt) ∧
         (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - payout.toNat ∧
         (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat = (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat - payout.toNat ∧
         mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) - payout.toNat ∧
         dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - payout.toNat ∧
         s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
         s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
         s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
         s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
         s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
         readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
         readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
         readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
         MktMetaEq (AccountView.dataPtr mkt) s s' ∧
         mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
         mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
         s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
         (payout > 0 →
          spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
          spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
          ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
            readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
            readPubkey s (AccountView.keyPtr dex) = dK) ∧
         (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
           ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
           ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
           ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
           ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
           ¬ inSpan (AccountView.dataPtr receipt + InsOff.shares) 8 a →
           (payout = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                          ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
           s'.mem a = s.mem a) ∧
         MktInsOp9Nav (AccountView.dataPtr mkt) s s') := by
    intro b0 hUb0 hSpB0Lo hSpB0Hi hb0
    obtain ⟨bSh, b1, hb1, kb1⟩ := bind_ok_elim hb0; have ⟨_, hsb1⟩ := loadU64_ok_pure hb1; subst b1
    obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := require_ok_elim hb2; subst b2
    obtain ⟨cSh, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    obtain ⟨tSh, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hTShB0, hsb4⟩ := loadU64_ok_pure hb4; subst b4
    obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨hCLeTB, hsb5⟩ := require_ok_elim hb5; subst b5
    obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨hBLeCB, hsb6⟩ := require_ok_elim hb6; subst b6
    have hBLeT : bSh.toNat ≤ tSh.toNat := by
      have h1 : cSh.toNat ≤ tSh.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCLeTB)
      have h2 : bSh.toNat ≤ cSh.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBLeCB)
      omega
    obtain ⟨payout, b7, hb7, kb7⟩ := bind_ok_elim kb6
    have ⟨hUb7, _, hPayEq⟩ := mulDiv64_ok_accUnchanged (by omega) hSpB0Hi hb7
    have hUp := hUb0.trans hUb7
    obtain ⟨_, t1, ht1, kt1⟩ := bind_ok_elim kb7; have hst1 := storeU64_ok_pure ht1
    obtain ⟨_, t2, ht2, kt2⟩ := bind_ok_elim kt1; have ⟨hleTSh, hst2⟩ := subU64At_ok_pure ht2
    refine ⟨payout, fun hPos hDBuf hMBuf hRBuf hTp0 hVp0 hDt0 hTD hTM hTR hVD' hVM' hVR' hDtD' hDtM' hDtR' => ?_,
      fun hDBuf hMBuf hRBuf hTpBuf hDM hDR hMR hTpD hTpM hTpR hTokDisj => ?_⟩
    · simp only [hPos, ↓reduceIte] at kt2
      obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨_, hst3⟩ := subU64At_ok_pure ht3
      obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨_, hst4⟩ := subU64At_ok_pure ht4
      obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨_, hst5⟩ := subU64At_ok_pure ht5
      obtain ⟨dec, t6, ht6, kt6⟩ := bind_ok_elim kt5; have ⟨_, hst6⟩ := loadU8_ok_pure ht6; subst t6
      obtain ⟨bump, t7, ht7, kt7⟩ := bind_ok_elim kt6; have ⟨_, hst7⟩ := loadU8_ok_pure ht7; subst t7
      have hDD := validAccBuf_dataPtr hDBuf; have hMD := validAccBuf_dataPtr hMBuf; have hRcD := validAccBuf_dataPtr hRBuf
      have hT5Out : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex) DexOff.size a →
          ¬ inSpan (AccountView.dataPtr mkt) MktOff.size a →
          ¬ inSpan (AccountView.dataPtr receipt) InsOff.size a → t5.mem a = s.mem a := fun a haLo hND hNM hNR => by
        rw [hst5, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hND,
            hst4, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) hND,
            hst3, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) hNM,
            hst2, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.totalInsShares) (by decide) hNM,
            hst1, mem_writeU64_of_not_inSpan_base hRcD.2.2 (off := InsOff.shares) (by decide) hNR,
            hUp.memAbove a haLo]
      have hTokT5 : readPubkey t5 (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [← hTokId]; exact keyPtr_eq_of_hdr_eq hTp0 (fun a ha => hT5Out a (by unfold inSpan at ha; have := hTp0.1; omega) (spansDisjoint_not_inSpan hTD ha) (spansDisjoint_not_inSpan hTM ha) (spansDisjoint_not_inSpan hTR ha))
      have ⟨_, hVpT5, hDtT5, _, _, _, _, _⟩ :=
        hSplLaw.2 tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t5 s' (by rw [hst5, hst4, hst3, hst2, hst1]; exact hUp.cpiEq) hTokT5 kt7
      exact ⟨splTokAcc_of_hdr_eq hVp0 (fun a ha => hT5Out a (by unfold inSpan at ha; have := hVp0.1; omega) (spansDisjoint_not_inSpan hVD' ha) (spansDisjoint_not_inSpan hVM' ha) (spansDisjoint_not_inSpan hVR' ha)) hVpT5,
             splTokAcc_of_hdr_eq hDt0 (fun a ha => hT5Out a (by unfold inSpan at ha; have := hDt0.1; omega) (spansDisjoint_not_inSpan hDtD' ha) (spansDisjoint_not_inSpan hDtM' ha) (spansDisjoint_not_inSpan hDtR' ha)) hDtT5⟩
    let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt; let rd := AccountView.dataPtr receipt
    let vd := AccountView.dataPtr vaultPda; let dtd := AccountView.dataPtr destTok
    have hDD : d.toNat = dex.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ d.toNat ∧ d.toNat + DexOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hDBuf
    have hMD : m.toNat = mkt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ m.toNat ∧ m.toNat + MktOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hMBuf
    have hRcD : rd.toNat = receipt.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ rd.toNat ∧ rd.toNat + InsOff.size.toNat < 2 ^ 64 := validAccBuf_dataPtr hRBuf
    have hTpK := validAccBuf_keyPtr hTpBuf
    have h208 : DexOff.size.toNat = 208 := rfl; have h416 : MktOff.size.toNat = 416 := rfl
    have h88 : InsOff.size.toNat = 88 := rfl; have h165 : SPL_TOKEN_SIZE.toNat = 165 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hT2Pre : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ inSpan (m + MktOff.totalInsShares) 8 a → ¬ inSpan (rd + InsOff.shares) 8 a → t2.mem a = s.mem a := by
      intro a haLo hNS hNR
      have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
      have hrs := u64_add_toNat_noWrap rd InsOff.shares (by have := hRcD.2.2; have : InsOff.shares.toNat = 80 := rfl; omega)
      have : MktOff.totalInsShares.toNat = 248 := rfl; have : InsOff.shares.toNat = 80 := rfl
      rw [hst2, mem_writeU64_outside_pure t1 _ a _ (by have := hMD.2.2; omega) hNS,
          hst1, mem_writeU64_outside_pure b7 _ a _ (by have := hRcD.2.2; omega) hNR,
          hUp.memAbove a haLo]
    -- Helper to finish all postconditions from `(hLeVp, hLeV, hLeI, hLeMI, hSplFin, hVEq, hIEq, hMIEq, hFrame)`:
    have hFinish :
        (payout > 0 → payout.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - payout.toNat ∧ splBalance s destTok ≤ splBalance s' destTok) →
        payout.toNat ≤ (s.readU64 (d + DexOff.vaultBalance)).toNat →
        payout.toNat ≤ (s.readU64 (d + DexOff.totalInsurance)).toNat →
        payout.toNat ≤ mktIns s m →
        (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat - payout.toNat →
        (s'.readU64 (d + DexOff.totalInsurance)).toNat = (s.readU64 (d + DexOff.totalInsurance)).toNat - payout.toNat →
        mktIns s' m = mktIns s m - payout.toNat →
        (payout > 0 →
         spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
         spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
         ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
           readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
           readPubkey s (AccountView.keyPtr dex) = dK) →
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalInsurance) 8 a →
          ¬ inSpan (m + MktOff.insurance) 8 a → ¬ inSpan (m + MktOff.totalInsShares) 8 a →
          ¬ inSpan (rd + InsOff.shares) 8 a →
          (payout = 0 ∨ (¬ inSpan (vd + SPL_TOKEN_AMOUNT_OFF) 8 a ∧ ¬ inSpan (dtd + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
          s'.mem a = s.mem a) →
        (mktIns s m * (s'.readU64 (m + MktOff.totalInsShares)).toNat ≤
          mktIns s' m * (s.readU64 (m + MktOff.totalInsShares)).toNat) →
        (payout > 0 → payout.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - payout.toNat ∧ splBalance s destTok ≤ splBalance s' destTok) ∧
        payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
        payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat ∧
        payout.toNat ≤ mktIns s (AccountView.dataPtr mkt) ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
          (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - payout.toNat ∧
        (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
          (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat - payout.toNat ∧
        mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) - payout.toNat ∧
        dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - payout.toNat ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
        s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
        s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
        MktMetaEq (AccountView.dataPtr mkt) s s' ∧
        mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
        mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
        s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
        (payout > 0 →
         spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
         spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
         ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
           readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
           readPubkey s (AccountView.keyPtr dex) = dK) ∧
        (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
          ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
          ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
          ¬ inSpan (AccountView.dataPtr receipt + InsOff.shares) 8 a →
          (payout = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                         ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
          s'.mem a = s.mem a) ∧
        MktInsOp9Nav (AccountView.dataPtr mkt) s s' := by
      intro hSplPos hLeV hLeI hLeMI hVEq hIEq hMIEq hPdaUniq hFrame hNav9
      have hSafeD : ∀ a : UInt64, inSpan d DexOff.size a →
          ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalInsurance) 8 a → s'.mem a = s.mem a :=
        fun a ha hNV hNI => hFrame a (by unfold inSpan at ha; have := hDD.2.1; omega) hNV hNI
          (fun hin => spansDisjoint_not_inSpan hDM ha (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDM ha (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDR ha (inSpan_sub_offset hRcD.2.2 (by decide) hin))
          (if hp0 : payout = 0 then Or.inl hp0 else
            let hpGt : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hp0 (u64_eq_of_toNat h)))
            let ⟨hVBuf, hDtBuf, hDV, hDDt, _, _, _, _⟩ := hTokDisj hpGt
            let hVD := validAccBuf_dataPtr hVBuf; let hDtD := validAccBuf_dataPtr hDtBuf
            Or.inr ⟨fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin),
                    fun hin => spansDisjoint_not_inSpan hDDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin)⟩)
      have hSafeM : ∀ a : UInt64, inSpan m MktOff.size a →
          ¬ inSpan (m + MktOff.insurance) 8 a → ¬ inSpan (m + MktOff.totalInsShares) 8 a → s'.mem a = s.mem a :=
        fun a ha hNI hNS => hFrame a (by unfold inSpan at ha; have := hMD.2.1; omega)
          (fun hin => spansDisjoint_not_inSpan hDM.symm ha (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hDM.symm ha (inSpan_sub_offset hDD.2.2 (by decide) hin))
          hNI hNS (fun hin => spansDisjoint_not_inSpan hMR ha (inSpan_sub_offset hRcD.2.2 (by decide) hin))
          (if hp0 : payout = 0 then Or.inl hp0 else
            let hpGt : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero (fun h => hp0 (u64_eq_of_toNat h)))
            let ⟨hVBuf, hDtBuf, _, _, hMV, hMDt, _, _⟩ := hTokDisj hpGt
            let hVD := validAccBuf_dataPtr hVBuf; let hDtD := validAccBuf_dataPtr hDtBuf
            Or.inr ⟨fun hin => spansDisjoint_not_inSpan hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin),
                    fun hin => spansDisjoint_not_inSpan hMDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin)⟩)
      have hD64 : ∀ off : UInt64, off.toNat + 8 ≤ 208 → (off.toNat + 8 ≤ 160 ∨ (168 ≤ off.toNat ∧ off.toNat + 8 ≤ 176) ∨ 184 ≤ off.toNat) →
          s'.readU64 (d + off) = s.readU64 (d + off) := fun off hfit hd => by
        have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readU64_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega) (fun a h1 h2 =>
          hSafeD a (inSpan_sub_offset (off := off) (len := 8) hDD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega))
      have hDPk : ∀ off : UInt64, off.toNat + 32 ≤ 160 → readPubkey s' (d + off) = readPubkey s (d + off) := fun off hfit => by
        have hadd := u64_add_toNat_noWrap d off (by have := hDD.2.2; omega)
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readPubkey_eq_of_mem_span_pure s' s _ (by have := hDD.2.2; omega) (fun a h1 h2 =>
          hSafeD a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega))
      have hM64 : ∀ off : UInt64, off.toNat + 8 ≤ 416 → (off.toNat + 8 ≤ 224 ∨ (232 ≤ off.toNat ∧ off.toNat + 8 ≤ 248) ∨ 256 ≤ off.toNat) →
          s'.readU64 (m + off) = s.readU64 (m + off) := fun off hfit hd => by
        have hadd := u64_add_toNat_noWrap m off (by have := hMD.2.2; omega)
        have hi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hs := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact readU64_eq_of_mem_span_pure s' s _ (by have := hMD.2.2; omega) (fun a h1 h2 =>
          hSafeM a (inSpan_sub_offset (off := off) (len := 8) hMD.2.2 hfit ⟨h1, by rw [h8]; exact h2⟩)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega)
            (fun hin => by unfold inSpan at hin; rcases hd with h | h | h <;> omega))
      have hMLo : memEqRange s'.mem s.mem m 216 := fun a ha => by
        have h216 : (216 : UInt64).toNat = 216 := rfl; unfold inSpan at ha
        have hi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hs := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact hSafeM a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      have hC := hD64 DexOff.totalCapital  (by decide) (by decide)
      have hR := hD64 DexOff.totalResidual (by decide) (by decide)
      have hS := hD64 DexOff.totalSurplus  (by decide) (by decide)
      have hF := hD64 DexOff.totalRewards  (by decide) (by decide)
      have h216 : (216 : UInt64).toNat = 216 := rfl
      refine ⟨hSplPos, hLeV, hLeI, hLeMI, hVEq, hIEq, hMIEq, by unfold dexFiveSum; dsimp only [d] at *; rw [hC, hR, hS, hF]; omega, hC, hR, hS, hF, ?_,
        hDPk DexOff.quoteMint (by decide), hDPk DexOff.vaultPda (by decide), hDPk DexOff.feeVault (by decide),
        ⟨readU32_eq_of_memEqRange s' s rfl rfl (sz := 216) hMLo (by dsimp only [m] at *; have := hMD.2.2; omega) (by decide),
         hMLo (m + MktOff.status) (by dsimp only [m] at *; have : MktOff.status.toNat = 4 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.status (by have := hMD.2.2; omega); exact ⟨by omega, by omega⟩),
         readPubkey_eq_of_mem_span_pure s' s _ (by dsimp only [m] at *; have := hMD.2.2; have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by omega); omega) (fun a h1 h2 => hMLo a (by dsimp only [m] at *; have : MktOff.dex.toNat = 16 := rfl; have := u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.dex (by have := hMD.2.2; omega); exact ⟨by omega, by omega⟩)),
         hM64 MktOff.rewardBps (by decide) (by decide)⟩,
        congrArg UInt64.toNat (hM64 MktOff.realizedPool (by decide) (by decide)),
        congrArg UInt64.toNat (hM64 MktOff.rewardAccrued (by decide) (by decide)),
        hM64 MktOff.oiLong (by decide) (by decide), hM64 MktOff.oiShort (by decide) (by decide), hPdaUniq, hFrame,
        ⟨readU16_eq_of_memEqRange s' s rfl rfl (sz := 216) hMLo (by dsimp only [m] at *; have := hMD.2.2; omega) (by decide), hNav9⟩⟩
      have h4 : (4 : UInt64).toNat = 4 := rfl
      exact readU32_eq_of_memEqRange s' s rfl rfl (base := d) (sz := 4) (fun a ha => by
        unfold inSpan at ha
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl
        exact hSafeD a ⟨by omega, by omega⟩ (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; omega))
        (by have := hDD.2.2; omega) (by decide)
    -- Case split on `payout > 0`:
    by_cases hPos : payout > 0
    · simp only [hPos, ↓reduceIte] at kt2
      have ⟨hVBuf, hDtBuf, hDV, hDDt, hMV, hMDt, hRV, hRDt⟩ := hTokDisj hPos
      have hVD : vd.toNat = vaultPda.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ vd.toNat ∧ vd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hVBuf
      have hDtD : dtd.toNat = destTok.toNat + 88 ∧ ACC_MEM_LO.toNat ≤ dtd.toNat ∧ dtd.toNat + SPL_TOKEN_SIZE.toNat < 2 ^ 64 := validAccBuf_dataPtr hDtBuf
      obtain ⟨_, t3, ht3, kt3⟩ := bind_ok_elim kt2; have ⟨hleMI, hst3⟩ := subU64At_ok_pure ht3
      obtain ⟨_, t4, ht4, kt4⟩ := bind_ok_elim kt3; have ⟨hleI, hst4⟩ := subU64At_ok_pure ht4
      obtain ⟨_, t5, ht5, kt5⟩ := bind_ok_elim kt4; have ⟨hleV, hst5⟩ := subU64At_ok_pure ht5
      obtain ⟨dec, t6, ht6, kt6⟩ := bind_ok_elim kt5; have ⟨_, hst6⟩ := loadU8_ok_pure ht6; subst t6
      obtain ⟨bump, t7, ht7, kt7⟩ := bind_ok_elim kt6; have ⟨_, hst7⟩ := loadU8_ok_pure ht7; subst t7
      have hT5Pre : ∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ inSpan (d + DexOff.vaultBalance) 8 a → ¬ inSpan (d + DexOff.totalInsurance) 8 a →
          ¬ inSpan (m + MktOff.insurance) 8 a → ¬ inSpan (m + MktOff.totalInsShares) 8 a →
          ¬ inSpan (rd + InsOff.shares) 8 a → t5.mem a = s.mem a := by
        intro a haLo hNV hNI hNMI hNS hNR
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl; have : DexOff.totalInsurance.toNat = 176 := rfl; have : MktOff.insurance.toNat = 224 := rfl
        rw [hst5, mem_writeU64_outside_pure t4 _ a _ (by have := hDD.2.2; omega) hNV,
            hst4, mem_writeU64_outside_pure t3 _ a _ (by have := hDD.2.2; omega) hNI,
            hst3, mem_writeU64_outside_pure t2 _ a _ (by have := hMD.2.2; omega) hNMI,
            hT2Pre a haLo hNS hNR]
      have hTokT5 : readPubkey t5 (AccountView.keyPtr tokProg) = splTokenProgId := by
        rw [← hTokId]; apply readPubkey_eq_of_mem_span_pure t5 s _ (by have := hTpBuf.2; omega)
        intro a h1 h2
        have hInT : inSpan (AccountView.keyPtr tokProg) 32 a := ⟨by omega, by omega⟩
        exact hT5Pre a (by have := hTpBuf.1; omega)
          (fun hin => spansDisjoint_not_inSpan hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hTpD hInT (inSpan_sub_offset hDD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hTpM hInT (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hTpM hInT (inSpan_sub_offset hMD.2.2 (by decide) hin))
          (fun hin => spansDisjoint_not_inSpan hTpR hInT (inSpan_sub_offset hRcD.2.2 (by decide) hin))
      have hVpNeDtPtr : vaultPda ≠ destTok := fun heq => hDtNeVp (by rw [heq])
      have ⟨hLeVp5, _, _, _, _, _, hNeSpl, _⟩ :=
        hSplLaw.2 tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t5 s' (by rw [hst5, hst4, hst3, hst2, hst1]; exact hUp.cpiEq) hTokT5 kt7
      have ⟨hSplBal', hDtBal', hSplMem⟩ := hNeSpl hVpNeDtPtr
      have hDtBal5 : splBalance t5 destTok = splBalance s destTok := by
        unfold splBalance; apply congrArg UInt64.toNat
        have hda := u64_add_toNat_noWrap dtd SPL_TOKEN_AMOUNT_OFF (by have := hDtD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        exact readU64_eq_of_mem_span_pure t5 s _ (by dsimp only [dtd] at *; have := hDtD.2.2; omega) (fun a h1 h2 => by
          have hInDt : inSpan dtd SPL_TOKEN_SIZE a := by dsimp only [dtd] at *; exact ⟨by omega, by omega⟩
          exact hT5Pre a (by dsimp only [dtd] at *; have := hDtD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDDt.symm hInDt (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMDt.symm hInDt (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMDt.symm hInDt (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hRDt.symm hInDt (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hDtGe : splBalance s destTok ≤ splBalance s' destTok := by rw [hDtBal', hDtBal5]; exact Nat.le_add_right _ _
      have hPdaUniq : payout > 0 →
          spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
          spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
          ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
            readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
            readPubkey s (AccountView.keyPtr dex) = dK := by
        intro _ hDisjDkM hDisjDkR dK vK hPdaLaw hOwnV
        have hDk := validAccBuf_keyPtr hDBuf
        have hVoT5 : readPubkey t5 (vd + SPL_TOKEN_OWNER_OFF) = vK := by
          rw [← hOwnV]
          have hva := u64_add_toNat_noWrap vd SPL_TOKEN_OWNER_OFF (by have := hVD.2.2; have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl; omega)
          have : SPL_TOKEN_OWNER_OFF.toNat = 32 := rfl
          apply readPubkey_eq_of_mem_span_pure t5 s _ (by dsimp only [vd] at *; have := hVD.2.2; omega)
          intro a h1 h2
          have hInV : inSpan vd SPL_TOKEN_SIZE a := by dsimp only [vd] at *; exact ⟨by omega, by omega⟩
          exact hT5Pre a (by dsimp only [vd] at *; have := hVD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hRV.symm hInV (inSpan_sub_offset hRcD.2.2 (by decide) hin))
        have hDkT5 : readPubkey t5 (AccountView.keyPtr dex) = readPubkey s (AccountView.keyPtr dex) := by
          apply readPubkey_eq_of_mem_span_pure t5 s _ (by have := hDBuf.2; omega)
          intro a h1 h2
          have hInDk : inSpan (AccountView.keyPtr dex) 32 a := ⟨by omega, by omega⟩
          exact hT5Pre a (by have := hDBuf.1; omega)
            (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
            (fun hin => by have hSub := inSpan_sub_offset hDD.2.2 (by decide) hin; unfold inSpan at hSub; omega)
            (fun hin => spansDisjoint_not_inSpan hDisjDkM hInDk (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDisjDkM hInDk (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDisjDkR hInDk (inSpan_sub_offset hRcD.2.2 (by decide) hin))
        rw [← hDkT5]
        exact hPdaLaw tokProg vaultPda mint destTok vaultPda payout dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump t5 s' (by rw [hst5, hst4, hst3, hst2, hst1]; exact hUp.cpiEq) hTokT5 kt7 hVoT5
      have hVpBal5 : splBalance t5 vaultPda = splBalance s vaultPda := by
        unfold splBalance; apply congrArg UInt64.toNat
        have hva := u64_add_toNat_noWrap vd SPL_TOKEN_AMOUNT_OFF (by have := hVD.2.2; have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
        have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
        exact readU64_eq_of_mem_span_pure t5 s _ (by dsimp only [vd] at *; have := hVD.2.2; omega) (fun a h1 h2 => by
          have hInV : inSpan vd SPL_TOKEN_SIZE a := by dsimp only [vd] at *; exact ⟨by omega, by omega⟩
          exact hT5Pre a (by dsimp only [vd] at *; have := hVD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDV.symm hInV (inSpan_sub_offset hDD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hMV.symm hInV (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hRV.symm hInV (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hMI2 : t2.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) := by
        have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact readU64_eq_of_mem_span_pure t2 s _ (by have := hMD.2.2; omega) (fun a h1 h2 =>
          hT2Pre a (by have := hMD.2.1; omega) (fun hin => by unfold inSpan at hin; omega)
            (fun hin => spansDisjoint_not_inSpan hMR (inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩) (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hI3 : t3.readU64 (d + DexOff.totalInsurance) = s.readU64 (d + DexOff.totalInsurance) := by
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readU64_eq_of_mem_span_pure t3 s _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
          have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.totalInsurance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
          rw [hst3, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM hInD)]
          exact hT2Pre a (by have := hDD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDR hInD (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hV4 : t4.readU64 (d + DexOff.vaultBalance) = s.readU64 (d + DexOff.vaultBalance) := by
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl
        rw [hst4, readU64_writeU64_sameAcc_disj t3 d DexOff.totalInsurance DexOff.vaultBalance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide)]
        exact readU64_eq_of_mem_span_pure t3 s _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
          have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
          rw [hst3, mem_writeU64_of_not_inSpan_base hMD.2.2 (off := MktOff.insurance) (by decide) (spansDisjoint_not_inSpan hDM hInD)]
          exact hT2Pre a (by have := hDD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDR hInD (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hT5D : memEqRange s'.mem t5.mem d DexOff.size := fun a ha => hSplMem a (by unfold inSpan at ha; have := hDD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hDV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hDDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
      have hT5M : memEqRange s'.mem t5.mem m MktOff.size := fun a ha => hSplMem a (by unfold inSpan at ha; have := hMD.2.1; omega)
        (fun hin => spansDisjoint_not_inSpan hMV ha (inSpan_sub_offset hVD.2.2 (by decide) hin))
        (fun hin => spansDisjoint_not_inSpan hMDt ha (inSpan_sub_offset hDtD.2.2 (by decide) hin))
      have hVEq : (s'.readU64 (d + DexOff.vaultBalance)).toNat = (s.readU64 (d + DexOff.vaultBalance)).toNat - payout.toNat := by
        rw [readU64_eq_of_memEqRange s' t5 rfl rfl (off := DexOff.vaultBalance) hT5D hDD.2.2 (by decide),
            hst5, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleV, hV4]
      have hIEq : (s'.readU64 (d + DexOff.totalInsurance)).toNat = (s.readU64 (d + DexOff.totalInsurance)).toNat - payout.toNat := by
        rw [readU64_eq_of_memEqRange s' t5 rfl rfl (off := DexOff.totalInsurance) hT5D hDD.2.2 (by decide),
            hst5, readU64_writeU64_sameAcc_disj t4 d DexOff.vaultBalance DexOff.totalInsurance _ DexOff.size hDD.2.2 (by decide) (by decide) (by decide),
            hst4, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleI, hI3]
      have hMIEq : mktIns s' m = mktIns s m - payout.toNat := by
        unfold mktIns
        have hEq3 : t5.readU64 (m + MktOff.insurance) = t3.readU64 (m + MktOff.insurance) := by
          have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
          have : MktOff.insurance.toNat = 224 := rfl
          exact readU64_eq_of_mem_span_pure t5 t3 _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
            have hOutD := spansDisjoint_not_inSpan hDM.symm (inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
            rw [hst5, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD,
                hst4, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) hOutD])
        rw [readU64_eq_of_memEqRange s' t5 rfl rfl (off := MktOff.insurance) hT5M hMD.2.2 (by decide),
            hEq3, hst3, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleMI, hMI2]
      have hTShS : tSh = s.readU64 (m + MktOff.totalInsShares) := by
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.totalInsShares.toNat = 248 := rfl
        rw [hTShB0]; exact hUb0.readU64_eq _ (by dsimp only [m] at *; have := hMD.2.1; omega) (by dsimp only [m] at *; have := hMD.2.2; omega)
      have hT1Sh : t1.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares) := by
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have hrs := u64_add_toNat_noWrap rd InsOff.shares (by have := hRcD.2.2; have : InsOff.shares.toNat = 80 := rfl; omega)
        have : MktOff.totalInsShares.toNat = 248 := rfl; have : InsOff.shares.toNat = 80 := rfl
        exact readU64_eq_of_mem_span_pure t1 s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
          have hNR : ¬ inSpan (rd + InsOff.shares) 8 a := fun hin =>
            spansDisjoint_not_inSpan hMR (inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
              (inSpan_sub_offset hRcD.2.2 (by decide) hin)
          rw [hst1, mem_writeU64_outside_pure b7 _ a _ (by have := hRcD.2.2; omega) hNR,
              hUp.memAbove a (by have := hMD.2.1; omega)])
      have hShEqPos : (s'.readU64 (m + MktOff.totalInsShares)).toNat = tSh.toNat - bSh.toNat := by
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have : MktOff.totalInsShares.toNat = 248 := rfl; have : MktOff.insurance.toNat = 224 := rfl
        have hEq2 : t5.readU64 (m + MktOff.totalInsShares) = t2.readU64 (m + MktOff.totalInsShares) :=
          readU64_eq_of_mem_span_pure t5 t2 _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
            have hOutD := spansDisjoint_not_inSpan hDM.symm (inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
            rw [hst5, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.vaultBalance) (by decide) hOutD,
                hst4, mem_writeU64_of_not_inSpan_base hDD.2.2 (off := DexOff.totalInsurance) (by decide) hOutD,
                hst3, mem_writeU64_outside_pure t2 _ a _ (by dsimp only [m] at *; have := hMD.2.2; omega) (fun ⟨_, h2'⟩ => by dsimp only [m] at *; omega)])
        rw [readU64_eq_of_memEqRange s' t5 rfl rfl (off := MktOff.totalInsShares) hT5M hMD.2.2 (by decide),
            hEq2, hst2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleTSh, hT1Sh, ← hTShS]
      have hNavPos : mktIns s m * (s'.readU64 (m + MktOff.totalInsShares)).toNat ≤
          mktIns s' m * (s.readU64 (m + MktOff.totalInsShares)).toNat := by
        have hDivMul : payout.toNat * tSh.toNat ≤ bSh.toNat * ins.toNat := by
          rw [hPayEq]; exact Nat.div_mul_le_self (bSh.toNat * ins.toNat) tSh.toNat
        have hBIns : bSh.toNat * ins.toNat ≤ ins.toNat * tSh.toNat := by
          rw [Nat.mul_comm bSh.toNat ins.toNat]; exact Nat.mul_le_mul_left ins.toNat hBLeT
        rw [hMIEq, hShEqPos, ← hTShS]
        unfold mktIns; rw [← hInsEq, Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm ins.toNat bSh.toNat]
        omega
      exact hFinish (fun _ => ⟨by rw [← hVpBal5]; exact hLeVp5, by rw [hSplBal', hVpBal5], hDtGe⟩) (by rw [← hV4]; exact hleV) (by rw [← hI3]; exact hleI)
        (by unfold mktIns; rw [← hMI2]; exact hleMI) hVEq hIEq hMIEq hPdaUniq
        (fun a haLo hNV hNI hNMI hNS hNR hTok => by
          have ⟨hNVA, hNDt⟩ := hTok.resolve_left (fun h0' => by rw [h0'] at hPos; exact absurd hPos (by decide))
          rw [hSplMem a haLo hNVA hNDt, hT5Pre a haLo hNV hNI hNMI hNS hNR])
        hNavPos
    · simp only [hPos, ↓reduceIte] at kt2
      have hT2EqS' : s' = t2 := by injection kt2 with _ hEq; exact hEq.symm
      have h0n : (0 : UInt64).toNat = 0 := rfl
      have hPay0 : payout = 0 := u64_eq_of_toNat (by
        have : ¬ (0 < payout.toNat) := fun h1 => hPos (UInt64.lt_iff_toNat_lt.mpr (by omega)); omega)
      subst hPay0
      have hVEq2 : s'.readU64 (d + DexOff.vaultBalance) = s.readU64 (d + DexOff.vaultBalance) := by
        rw [hT2EqS']
        have hv := u64_add_toNat_noWrap d DexOff.vaultBalance (by have := hDD.2.2; have : DexOff.vaultBalance.toNat = 160 := rfl; omega)
        have : DexOff.vaultBalance.toNat = 160 := rfl
        exact readU64_eq_of_mem_span_pure t2 s _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
          have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.vaultBalance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
          exact hT2Pre a (by have := hDD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDR hInD (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hIEq2 : s'.readU64 (d + DexOff.totalInsurance) = s.readU64 (d + DexOff.totalInsurance) := by
        rw [hT2EqS']
        have hi := u64_add_toNat_noWrap d DexOff.totalInsurance (by have := hDD.2.2; have : DexOff.totalInsurance.toNat = 176 := rfl; omega)
        have : DexOff.totalInsurance.toNat = 176 := rfl
        exact readU64_eq_of_mem_span_pure t2 s _ (by have := hDD.2.2; omega) (fun a h1 h2 => by
          have hInD : inSpan d DexOff.size a := inSpan_sub_offset (off := DexOff.totalInsurance) (len := 8) hDD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩
          exact hT2Pre a (by have := hDD.2.1; omega)
            (fun hin => spansDisjoint_not_inSpan hDM hInD (inSpan_sub_offset hMD.2.2 (by decide) hin))
            (fun hin => spansDisjoint_not_inSpan hDR hInD (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hMI2 : s'.readU64 (m + MktOff.insurance) = s.readU64 (m + MktOff.insurance) := by
        rw [hT2EqS']
        have hmi := u64_add_toNat_noWrap m MktOff.insurance (by have := hMD.2.2; have : MktOff.insurance.toNat = 224 := rfl; omega)
        have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
        have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.totalInsShares.toNat = 248 := rfl
        exact readU64_eq_of_mem_span_pure t2 s _ (by have := hMD.2.2; omega) (fun a h1 h2 =>
          hT2Pre a (by have := hMD.2.1; omega) (fun hin => by unfold inSpan at hin; omega)
            (fun hin => spansDisjoint_not_inSpan hMR (inSpan_sub_offset (off := MktOff.insurance) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩) (inSpan_sub_offset hRcD.2.2 (by decide) hin)))
      have hNavZero : mktIns s m * (s'.readU64 (m + MktOff.totalInsShares)).toNat ≤
          mktIns s' m * (s.readU64 (m + MktOff.totalInsShares)).toNat := by
        have hT1Sh : t1.readU64 (m + MktOff.totalInsShares) = s.readU64 (m + MktOff.totalInsShares) := by
          have hts := u64_add_toNat_noWrap m MktOff.totalInsShares (by have := hMD.2.2; have : MktOff.totalInsShares.toNat = 248 := rfl; omega)
          have hrs := u64_add_toNat_noWrap rd InsOff.shares (by have := hRcD.2.2; have : InsOff.shares.toNat = 80 := rfl; omega)
          have : MktOff.totalInsShares.toNat = 248 := rfl; have : InsOff.shares.toNat = 80 := rfl
          exact readU64_eq_of_mem_span_pure t1 s _ (by have := hMD.2.2; omega) (fun a h1 h2 => by
            have hNR : ¬ inSpan (rd + InsOff.shares) 8 a := fun hin =>
              spansDisjoint_not_inSpan hMR (inSpan_sub_offset (off := MktOff.totalInsShares) (len := 8) hMD.2.2 (by decide) ⟨h1, by rw [h8]; exact h2⟩)
                (inSpan_sub_offset hRcD.2.2 (by decide) hin)
            rw [hst1, mem_writeU64_outside_pure b7 _ a _ (by have := hRcD.2.2; omega) hNR,
                hUp.memAbove a (by have := hMD.2.1; omega)])
        have hShLe : (s'.readU64 (m + MktOff.totalInsShares)).toNat ≤ (s.readU64 (m + MktOff.totalInsShares)).toNat := by
          rw [hT2EqS', hst2, readU64_writeU64_same_pure, u64_sub_toNat_noWrap' _ _ hleTSh, hT1Sh]
          exact Nat.sub_le _ _
        unfold mktIns; rw [hMI2]
        exact Nat.mul_le_mul_left _ hShLe
      exact hFinish (fun hgt => absurd hgt (by decide)) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (by rw [hVEq2, h0n, Nat.sub_zero])
        (by rw [hIEq2, h0n, Nat.sub_zero]) (by unfold mktIns; rw [hMI2, h0n, Nat.sub_zero])
        (fun hgt => absurd hgt (by decide))
        (fun a haLo _ _ _ hNS hNR _ => by rw [hT2EqS']; exact hT2Pre a haLo hNS hNR)
        hNavZero
  -- Branch on `!isEmpty`:
  by_cases hNe : (!(oiL == 0 && oiS == 0 && rL == 0 && rS == 0)) = true
  · replace ka23 := ops_ite_true hNe ka23
    obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim ka23; have ⟨_, hsc1⟩ := loadU64_ok_pure hc1; subst c1
    obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨_, hsc2⟩ := require_ok_elim hc2; subst c2
    obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨_, hsc3⟩ := loadU64_ok_pure hc3; subst c3
    obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨_, hsc4⟩ := loadU64_ok_pure hc4; subst c4
    obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨_, hsc5⟩ := require_ok_elim hc5; subst c5
    obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5
    have ⟨hUc6, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi hc6
    have hspc6 := stack_drop_getClockSlot (by omega) hc6
    obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have ⟨_, hsc7⟩ := loadU32_ok_pure hc7; subst c7
    obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨_, hsc8⟩ := require_ok_elim hc8; subst c8
    obtain ⟨payout, hRest⟩ := hAfterEmpty c6 hUc6 (by omega) (Nat.le_trans hUc6.stackLe hSpHi) kc8
    exact ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, payout,
      h0, hLpSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hRecOwn, hRecLen, hRecMag,
      hMktDex, hTokId, hVaultKey, hDtNeVp, hLpOwn, hRest⟩
  · replace ka23 := ops_ite_false hNe ka23
    obtain ⟨payout, hRest⟩ := hAfterEmpty s (AccMemUnchanged.refl _) (by omega) hSpHi ka23
    exact ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, payout,
      h0, hLpSig, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag, hRecOwn, hRecLen, hRecMag,
      hMktDex, hTokId, hVaultKey, hDtNeVp, hLpOwn, hRest⟩

/-- **Op 9 (`handleWithdrawInsurance`)**:
    `V, I, mkt.insurance, splBalance(vaultPda)` ALL decrease by exact `payout` (with `payout = 0`
    whenever `mkt.status = STATUS_TOMBSTONED`, since `ins = 0 → mulDiv64 _ 0 _ = 0`),
    preserving `MktMetaEq`, `mktRes`, `mktRew`, `oiLong`, `oiShort`, all other DEX buckets (`C, R, S, F`),
    and EVERY byte outside `{dex.V, dex.I, mkt.ins, mkt.totSh, receipt.shares, opt vaultPda/destTok.amt}`! -/
theorem compiled_op9_withdrawInsurance_spec {input : Ptr} {s s' : SvmState}
    (hSplLaw : SplTokenV1RuntimeLaw ACC_MEM_LO s.cpiHandler)
    (hSpLo : 128 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr) (payout : UInt64),
      parseStrict8 input PErr.aliasedAccounts s = .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size ∧
      s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      readPubkey s (AccountView.keyPtr vaultPda) = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
      readPubkey s (AccountView.keyPtr destTok) ≠ readPubkey s (AccountView.keyPtr vaultPda) ∧
      (payout > 0 → ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
       ValidAccBuf tokProg 0 → ValidAccBuf vaultPda 0 → ValidAccBuf destTok 0 →
       HdrDisj tokProg (AccountView.dataPtr dex) DexOff.size →
       HdrDisj tokProg (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj tokProg (AccountView.dataPtr receipt) InsOff.size →
       HdrDisj vaultPda (AccountView.dataPtr dex) DexOff.size →
       HdrDisj vaultPda (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj vaultPda (AccountView.dataPtr receipt) InsOff.size →
       HdrDisj destTok (AccountView.dataPtr dex) DexOff.size →
       HdrDisj destTok (AccountView.dataPtr mkt) MktOff.size →
       HdrDisj destTok (AccountView.dataPtr receipt) InsOff.size →
       SplTokAcc s vaultPda ∧ SplTokAcc s destTok) ∧
      (ValidAccBuf dex DexOff.size → ValidAccBuf mkt MktOff.size → ValidAccBuf receipt InsOff.size →
       ValidAccBuf tokProg 0 →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr receipt) InsOff.size →
       spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr receipt) InsOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr dex) DexOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr mkt) MktOff.size →
       spansDisjoint (AccountView.keyPtr tokProg) 32 (AccountView.dataPtr receipt) InsOff.size →
       (payout > 0 →
         ValidAccBuf vaultPda SPL_TOKEN_SIZE ∧ ValidAccBuf destTok SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr dex) DexOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr mkt) MktOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr vaultPda) SPL_TOKEN_SIZE ∧
         spansDisjoint (AccountView.dataPtr receipt) InsOff.size (AccountView.dataPtr destTok) SPL_TOKEN_SIZE) →
       (payout > 0 → payout.toNat ≤ splBalance s vaultPda ∧ splBalance s' vaultPda = splBalance s vaultPda - payout.toNat ∧ splBalance s destTok ≤ splBalance s' destTok) ∧
       payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat ∧
       payout.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat ∧
       payout.toNat ≤ mktIns s (AccountView.dataPtr mkt) ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat - payout.toNat ∧
       (s'.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat =
         (s.readU64 (AccountView.dataPtr dex + DexOff.totalInsurance)).toNat - payout.toNat ∧
       mktIns s' (AccountView.dataPtr mkt) = mktIns s (AccountView.dataPtr mkt) - payout.toNat ∧
       dexFiveSum s' (AccountView.dataPtr dex) = dexFiveSum s (AccountView.dataPtr dex) - payout.toNat ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) = s.readU64 (AccountView.dataPtr dex + DexOff.totalResidual) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalSurplus) ∧
       s'.readU64 (AccountView.dataPtr dex + DexOff.totalRewards)  = s.readU64 (AccountView.dataPtr dex + DexOff.totalRewards) ∧
       s'.readU32 (AccountView.dataPtr dex + DexOff.magic) = s.readU32 (AccountView.dataPtr dex + DexOff.magic) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.quoteMint) = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.vaultPda)  = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
       readPubkey s' (AccountView.dataPtr dex + DexOff.feeVault)  = readPubkey s (AccountView.dataPtr dex + DexOff.feeVault) ∧
       MktMetaEq (AccountView.dataPtr mkt) s s' ∧
       mktRes s' (AccountView.dataPtr mkt) = mktRes s (AccountView.dataPtr mkt) ∧
       mktRew s' (AccountView.dataPtr mkt) = mktRew s (AccountView.dataPtr mkt) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong) ∧
       s'.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) = s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort) ∧
       (payout > 0 →
        spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr mkt) MktOff.size →
        spansDisjoint (AccountView.keyPtr dex) 32 (AccountView.dataPtr receipt) InsOff.size →
        ∀ dK vK, PdaSeedUniqueLaw dK vK s.cpiHandler →
          readPubkey s (AccountView.dataPtr vaultPda + SPL_TOKEN_OWNER_OFF) = vK →
          readPubkey s (AccountView.keyPtr dex) = dK) ∧
       (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
         ¬ inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
         ¬ inSpan (AccountView.dataPtr mkt + MktOff.totalInsShares) 8 a →
         ¬ inSpan (AccountView.dataPtr receipt + InsOff.shares) 8 a →
         (payout = 0 ∨ (¬ inSpan (AccountView.dataPtr vaultPda + SPL_TOKEN_AMOUNT_OFF) 8 a ∧
                        ¬ inSpan (AccountView.dataPtr destTok + SPL_TOKEN_AMOUNT_OFF) 8 a)) →
         s'.mem a = s.mem a)) := by
  obtain ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, payout,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h15, h16⟩ :=
    compiled_op9_withdrawInsurance_spec_ext hSplLaw hSpLo hSpHi h
  exact ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, payout,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =>
      let ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, _⟩ :=
        h16 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23⟩⟩

/-! ===========================================================================
    SECTION 7: OP 10 (`handleRefreshLeg`) & OP 11 (`handleTrade`)
    =========================================================================== -/

private theorem nextCursor_eq_of_accUnchanged {acc p : Ptr} {sz : UInt64} {s s1 : SvmState}
    (hBuf : ValidAccBuf acc sz) (hU : AccMemUnchanged s s1)
    (h : AccountView.nextCursor acc s1 = .ok p s1) :
    AccountView.nextCursor acc s = .ok p s := by
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hDlen := u64_add_toNat_noWrap acc ABI.accDataLenOffset (by have := hBuf.2; omega)
  have hDup : s1.readU8 acc = s.readU8 acc := hU.readU8_eq acc hBuf.1
  have hLen : s1.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) :=
    hU.readU64_eq (acc + ABI.accDataLenOffset) (by have := hBuf.1; omega) (by have := hBuf.2; omega)
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  change SolanaM.bind (fun st => SvmStep.ok (st.readU8 acc) st) _ s1 = .ok p s1 at h
  change SolanaM.bind (fun st => SvmStep.ok (st.readU8 acc) st) _ s = .ok p s
  unfold SolanaM.bind at h ⊢; dsimp only at h ⊢
  rw [← hDup]
  by_cases hd : (s1.readU8 acc == ABI.nonDupMarker) = true
  · simp only [hd, ↓reduceIte] at h ⊢
    change SolanaM.bind (fun st => SvmStep.ok (st.readU64 (acc + ABI.accDataLenOffset)) st) _ s1 = .ok p s1 at h
    change SolanaM.bind (fun st => SvmStep.ok (st.readU64 (acc + ABI.accDataLenOffset)) st) _ s = .ok p s
    unfold SolanaM.bind at h ⊢; dsimp only at h ⊢
    rw [← hLen]
    injection h with hp _; rw [hp]; rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    injection h with hp _; rw [hp]; rfl

/-- **Op 10 (`handleRefreshLeg`)**:
    1. Works in `STATUS_ACTIVE` or `STATUS_WINDDOWN`, preserving `KernelRel1 dData mData fData s s'`
       across ALL 3 branches (`optFlag == 2` probeBankrupt, `optFlag == 1` owner-signed forceHaircut,
       and `optFlag == 0` permissionless settlement)!
    2. Exposes `optFlag` AND proves that `optFlag == 1` (`forceHaircut`) requires `owner` to be a
       signer with `owner.key = pfl.owner` and `rawBasis = 0`! -/
theorem compiled_op10_refreshLeg_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (optFlag : UInt8),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      3 ≤ n.toNat ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok pfl s ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pfl) = readPubkey s progId ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
      (optFlag ≠ 0 ∧ optFlag ≠ 2 → ValidAccBuf pfl PflOff.size →
        4 ≤ n.toNat ∧
        ∃ owner : AccountView,
          AccountView.nextCursor pfl s = .ok owner s ∧
          (ValidAccBuf owner 0 →
            s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
            readPubkey s (AccountView.keyPtr owner) = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))) ∧
      (ValidLayout1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) →
       KernelRel1 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) s s') := by
  unfold Program.handleRefreshLeg at h
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h; have hs0 := parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨hn3B, hs1⟩ := require_ok_elim h1; subst s1
  have hn3 : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn3B)
  obtain ⟨mkt, s2, h2, k2⟩ := bind_ok_elim k1; have hs2 := nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := nextCursor_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [requireNonDup_ok_pure h4] at k4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [requireNonDup_ok_pure h5] at k5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [requireNonDup_ok_pure h6] at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [requireWritable_ok_pure h7] at k7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [requireWritable_ok_pure h8] at k8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok_elim k8; rw [requireWritable_ok_pure h9] at k9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k9
  have ⟨hs10, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok_elim k10
  have ⟨hs11, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok_elim k11
  have ⟨hs12, hPflOwn, hPflLen, hPflMag⟩ := checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok_elim k12; have ⟨hs13, hMktDex⟩ := requireKeyEq_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k14⟩ := bind_ok_elim k13; have ⟨hs14, hPflDex⟩ := requireKeyEq_ok_pure h14; subst s14
  obtain ⟨st, s15, h15, k15⟩ := bind_ok_elim k14; have ⟨_, hs15⟩ := loadU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k16⟩ := bind_ok_elim k15; have ⟨_, hs16⟩ := require_ok_elim h16; subst s16
  obtain ⟨curSlot, a1, ha1, ka1⟩ := bind_ok_elim k16
  have ⟨hUa1, _⟩ := getClockSlot_ok_accUnchanged (by omega) hSpHi ha1
  have hspa1 := stack_drop_getClockSlot (by omega) ha1
  obtain ⟨mid, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨_, hsa2⟩ := loadU64_ok_pure ha2; subst a2
  obtain ⟨slotIdx, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [findLegLoop_ok_pure _ _ _ ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hSlotB, hsa4⟩ := require_ok_elim ha4; subst a4
  have hSlotLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlotB)
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hsa5, _⟩ := requireKeyEq_ok_pure ha5; subst a5
  let d := AccountView.dataPtr dex; let m := AccountView.dataPtr mkt; let p := AccountView.dataPtr pfl
  have hAfterOpt : ∀ (optFlag : UInt8),
      (if optFlag == 2 then do
        let lp := legPtrAt p slotIdx
        let side ← loadU8 lp LegOff.side
        let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide  ← loadU64 m (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss     ← mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1   ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 p PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8  lp LegOff.bankruptMark 1
        storeU64 lp LegOff.lastRefreshSlot curSlot
      else do
        let forceHaircut := optFlag != 0
        if forceHaircut then
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor pfl
          requireNonDup owner
          requireSigner owner
          requireKeyEq (AccountView.keyPtr owner) (p + PflOff.owner) PErr.ownerMismatch
          SolanaM.require ((← loadU64 (legPtrAt p slotIdx) LegOff.rawBasis) == 0) PErr.nonzeroState
        let _ ← Program.settleAndRefreshLeg d m p slotIdx curSlot forceHaircut false
        Program.freeLegIfEmpty p slotIdx) a1 = .ok () s' →
      (optFlag ≠ 0 ∧ optFlag ≠ 2 → ValidAccBuf pfl PflOff.size →
        4 ≤ n.toNat ∧
        ∃ owner : AccountView,
          AccountView.nextCursor pfl s = .ok owner s ∧
          (ValidAccBuf owner 0 →
            s.mem (owner + ABI.accIsSignerOffset) ≠ 0 ∧
            readPubkey s (AccountView.keyPtr owner) = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))) ∧
      (ValidLayout1 d m p → KernelRel1 d m p s s') := by
    intro optFlag ka6
    by_cases hOpt2 : (optFlag == 2) = true
    · replace ka6 := ops_ite_true hOpt2 ka6
      have hOpt2Eq : optFlag = 2 := beq_iff_eq.mp hOpt2
      obtain ⟨side, b1, hb1, kb1⟩ := bind_ok_elim ka6; have ⟨_, hsb1⟩ := loadU8_ok_pure hb1; subst b1
      obtain ⟨rawB, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := require_ok_elim hb3; subst b3
      obtain ⟨kSide, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨_, hsb4⟩ := loadU64_ok_pure hb4; subst b4
      obtain ⟨entryK, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨_, hsb5⟩ := loadU64_ok_pure hb5; subst b5
      obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; have ⟨_, hsb6⟩ := require_ok_elim hb6; subst b6
      obtain ⟨loss, b7, hb7, kb7⟩ := bind_ok_elim kb6
      have hUb7 := mulDiv64CeilSat_ok_accUnchanged (by omega) (Nat.le_trans hUa1.stackLe hSpHi) hb7
      obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; have ⟨_, hsb8⟩ := loadU64_ok_pure hb8; subst b8
      obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; have ⟨_, hsb9⟩ := loadU64_ok_pure hb9; subst b9
      obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; have ⟨_, _, _, hsb10⟩ := checkedAdd64_ok_pure hb10; subst b10
      obtain ⟨_, b11, hb11, kb11⟩ := bind_ok_elim kb10; have ⟨_, hsb11⟩ := loadU64_ok_pure hb11; subst b11
      obtain ⟨_, b12, hb12, kb12⟩ := bind_ok_elim kb11; have ⟨_, _, _, hsb12⟩ := checkedAdd64_ok_pure hb12; subst b12
      obtain ⟨_, b13, hb13, kb13⟩ := bind_ok_elim kb12; have ⟨_, hsb13⟩ := require_ok_elim hb13; subst b13
      obtain ⟨_, b14, hb14, kb14⟩ := bind_ok_elim kb13; have hsb14 := storeU8_ok_pure hb14
      have hsb15 := storeU64_ok_pure kb14
      refine ⟨fun ⟨_, hne2⟩ _ => absurd hOpt2Eq hne2, fun hL => ?_⟩
      have hR0 : KernelRel1 d m p s b7 := KernelRel1.of_accUnchanged hL (hUa1.trans hUb7)
      have hP976 : PflOff.size.toNat = 976 := rfl; have hH144 : PflOff.headerSize.toNat = 144 := rfl
      have hS104 : PflOff.legStride.toNat = 104 := rfl; have hM8 : MAX_LEGS.toNat = 8 := rfl
      have hLp : (legPtrAt p slotIdx).toNat = p.toNat + 144 + slotIdx.toNat * 104 := by
        unfold legPtrAt
        have hm : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
          rw [UInt64.toNat_mul, hS104, Nat.mod_eq_of_lt (by omega)]
        have ha1 := u64_add_toNat_noWrap p PflOff.headerSize (by have := hL.pHi; omega)
        have ha2 := u64_add_toNat_noWrap (p + PflOff.headerSize) (slotIdx * PflOff.legStride) (by have := hL.pHi; omega)
        omega
      have hBm : LegOff.bankruptMark.toNat = 2 := rfl; have hLrs : LegOff.lastRefreshSlot.toNat = 88 := rfl
      have hL16 : PflOff.totalLockedMm.toNat = 16 := rfl; have hD24 : PflOff.dex.toNat = 24 := rfl; have hC88 : PflOff.capital.toNat = 88 := rfl
      have h4 : (4 : UInt64).toNat = 4 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h64 : (64 : UInt64).toNat = 64 := rfl
      have hP16 := u64_add_toNat_noWrap p PflOff.totalLockedMm (by have := hL.pHi; omega)
      have hP24 := u64_add_toNat_noWrap p PflOff.dex (by have := hL.pHi; omega)
      have hP88 := u64_add_toNat_noWrap p PflOff.capital (by have := hL.pHi; omega)
      have hD14 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 b7 b14 := by
        rw [hsb14]
        refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl _) rfl (fun a hCond => ?_)
        have hBmAdd := u64_add_toNat_noWrap (legPtrAt p slotIdx) LegOff.bankruptMark (by have := hL.pHi; omega)
        exact mem_writeU8_other b7 _ a 1 (fun heq => by
          rw [heq] at hCond
          rcases hCond with h1 | h2 | h3 | h4' | h5' <;> (unfold inSpan at *; omega))
      have hD15 : AcctDelta1 d m p 0 0 0 0 0 0 0 0 0 b14 s' := by
        rw [hsb15]
        refine delta1_of_pfl_nonCapMeta hL (Nat.le_refl _) rfl (fun a hCond => ?_)
        have hLrsAdd := u64_add_toNat_noWrap (legPtrAt p slotIdx) LegOff.lastRefreshSlot (by have := hL.pHi; omega)
        exact mem_writeU64_outside_pure b14 _ a curSlot (by have := hL.pHi; omega) (fun hin => by
          rcases hCond with h1 | h2 | h3 | h4' | h5' <;> (unfold inSpan at *; omega))
      exact hR0.trans ((hD14.trans hD15).toRel1 (by omega) (by omega) (by omega) (by omega) (by omega))
    · replace ka6 := ops_ite_false hOpt2 ka6
      have hOptNe2 : optFlag ≠ 2 := fun h2' => hOpt2 (beq_iff_eq.mpr h2')
      have hTail : ∀ (b0 : SvmState), b0 = a1 →
          (do
            let _ ← Program.settleAndRefreshLeg d m p slotIdx curSlot (optFlag != 0) false
            Program.freeLegIfEmpty p slotIdx) b0 = .ok () s' →
          ValidLayout1 d m p → KernelRel1 d m p s s' := by
        intro b0 hb0 hExec hL; subst hb0
        obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim hExec
        have ⟨hRc1, _⟩ := compiled_settleAndRefreshLeg_rel hL hSlotLt (by omega) (Nat.le_trans hUa1.stackLe hSpHi) hc1
        have hRc2 := compiled_freeLegIfEmpty_rel hL hSlotLt kc1
        exact ((KernelRel1.of_accUnchanged hL hUa1).trans hRc1).trans hRc2.1
      by_cases hFh : (optFlag != 0) = true
      · replace ka6 := ops_ite_true hFh ka6
        obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim ka6; have ⟨hn4B, hsc1⟩ := require_ok_elim hc1; subst c1
        have hn4 : 4 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn4B)
        obtain ⟨owner, c2, hc2, kc2⟩ := bind_ok_elim kc1; rw [nextCursor_ok_pure hc2] at kc2
        obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; rw [requireNonDup_ok_pure hc3] at kc3
        obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨hsc4, hOwnSigA1⟩ := requireSigner_ok_pure hc4; subst c4
        obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨hsc5, hOwnKeyA1⟩ := requireKeyEq_ok_pure hc5; subst c5
        obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have ⟨_, hsc6⟩ := loadU64_ok_pure hc6; subst c6
        obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have ⟨_, hsc7⟩ := require_ok_elim hc7; subst c7
        refine ⟨fun _ hPBuf => ?_, hTail a1 rfl kc7⟩
        have hNcEq : AccountView.nextCursor pfl a1 = .ok owner a1 := by
          have hEq := nextCursor_ok_pure hc2; rwa [hEq] at hc2
        refine ⟨hn4, owner, nextCursor_eq_of_accUnchanged hPBuf hUa1 hNcEq, fun hOBuf => ?_⟩
        have hPD := validAccBuf_dataPtr hPBuf; have hOK := validAccBuf_keyPtr hOBuf
        have hSigAdd := u64_add_toNat_noWrap owner ABI.accIsSignerOffset (by have := hOBuf.2; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)
        have hOwnAdd := u64_add_toNat_noWrap (AccountView.dataPtr pfl) PflOff.owner (by have := hPD.2.2; have : PflOff.owner.toNat = 56 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
        have : ABI.accIsSignerOffset.toNat = 1 := rfl; have : PflOff.owner.toNat = 56 := rfl; have : PflOff.size.toNat = 976 := rfl
        refine ⟨by rw [← hUa1.memAbove (owner + ABI.accIsSignerOffset) (by have := hOBuf.1; omega)]; exact hOwnSigA1, ?_⟩
        rw [← hUa1.readPubkey_eq (AccountView.keyPtr owner) (by have := hOBuf.1; omega) (by have := hOBuf.2; omega),
            ← hUa1.readPubkey_eq (AccountView.dataPtr pfl + PflOff.owner) (by have := hPD.2.1; omega) (by have := hPD.2.2; omega)]
        exact hOwnKeyA1
      · replace ka6 := ops_ite_false hFh ka6
        have hOpt0 : optFlag = 0 := by
          cases hb : (optFlag == 0)
          · exfalso; apply hFh; simp [bne, hb]
          · exact beq_iff_eq.mp hb
        exact ⟨fun ⟨hne0, _⟩ _ => absurd hOpt0 hne0, hTail a1 rfl ka6⟩
  by_cases h2' : ix.len ≥ 2
  · replace ka5 := ops_ite_true h2' ka5
    obtain ⟨optFlag, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨_, hsa6⟩ := loadU8_ok_pure ha6; subst a6
    have ⟨hAuth, hRel⟩ := hAfterOpt optFlag ka6
    exact ⟨n, dex, mkt, pfl, ix, progId, optFlag, h0, hn3, h2, h3, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
      hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hAuth, hRel⟩
  · replace ka5 := ops_ite_false h2' ka5
    obtain ⟨optFlag, a6, ha6, ka6⟩ := bind_ok_elim ka5; injection ha6 with h0' hsa6; subst optFlag; subst a6
    have ⟨hAuth, hRel⟩ := hAfterOpt 0 ka6
    exact ⟨n, dex, mkt, pfl, ix, progId, 0, h0, hn3, h2, h3, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
      hPflOwn, hPflLen, hPflMag, hMktDex, hPflDex, hAuth, hRel⟩

set_option maxHeartbeats 400000 in
/-- **Op 11 (`handleTrade`)**:
    Requires BOTH `ownerL` (`pflL.owner`) AND `ownerS` (`pflS.owner`) to be signers,
    and preserves `KernelRel2 dData mData fLData fSData s s'` across ALL 5 modes (`0, 1, 2, 3, 4`)! -/
theorem compiled_op11_trade_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 4096 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleTrade input s = .ok () s') :
    ∃ (dex mkt pflL ownerL pflS ownerSRaw ownerS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parse6 input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId) s ∧
      AccountView.resolveDup ownerSRaw 3 ownerL PErr.aliasedAccounts s = .ok ownerS s ∧
      s.mem (ownerL + ABI.accIsSignerOffset) ≠ 0 ∧
      s.mem (ownerS + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.keyPtr pflL) ≠ readPubkey s (AccountView.keyPtr pflS) ∧
      readPubkey s (AccountView.ownerPtr dex) = readPubkey s progId ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      readPubkey s (AccountView.ownerPtr mkt) = readPubkey s progId ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      readPubkey s (AccountView.ownerPtr pflL) = readPubkey s progId ∧
      s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pflL) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.ownerPtr pflS) = readPubkey s progId ∧
      s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pflS) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pflL + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pflS + PflOff.dex) ∧
      readPubkey s (AccountView.keyPtr ownerL) = readPubkey s (AccountView.dataPtr pflL + PflOff.owner) ∧
      readPubkey s (AccountView.keyPtr ownerS) = readPubkey s (AccountView.dataPtr pflS + PflOff.owner) ∧
      (ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) →
       (s.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat →
       KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s s') := by
  unfold Program.handleTrade at h
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := parse6_ok_pure h0; subst s0
  obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k0; rw [requireNonDup_ok_pure ha1] at ka1
  obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [requireNonDup_ok_pure ha2] at ka2
  obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [requireNonDup_ok_pure ha3] at ka3
  obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; rw [requireNonDup_ok_pure ha4] at ka4
  obtain ⟨_, a5, ha5, ka5⟩ := bind_ok_elim ka4; rw [requireNonDup_ok_pure ha5] at ka5
  obtain ⟨ownerS, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hsa6, _⟩ := resolveDup_ok_pure ha6; subst a6
  obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨_, hsa7⟩ := require_ok_elim ha7; subst a7
  obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; have ⟨hsa8, hSigL⟩ := requireSigner_ok_pure ha8; subst a8
  obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, hSigS⟩ := requireSigner_ok_pure ha9; subst a9
  obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [requireWritable_ok_pure ha10] at ka10
  obtain ⟨_, a11, ha11, ka11⟩ := bind_ok_elim ka10; rw [requireWritable_ok_pure ha11] at ka11
  obtain ⟨_, a12, ha12, ka12⟩ := bind_ok_elim ka11; rw [requireWritable_ok_pure ha12] at ka12
  obtain ⟨_, a13, ha13, ka13⟩ := bind_ok_elim ka12; rw [requireWritable_ok_pure ha13] at ka13
  obtain ⟨_, a14, ha14, ka14⟩ := bind_ok_elim ka13; have ⟨hsa14, hPflNe⟩ := requireKeyNe_ok_pure ha14; subst a14
  obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14; have ⟨hsa15, hDexOwn, hDexLen, hDexMag⟩ := checkOwnedMagic_ok_pure ha15; subst a15
  obtain ⟨_, a16, ha16, ka16⟩ := bind_ok_elim ka15; have ⟨hsa16, hMktOwn, hMktLen, hMktMag⟩ := checkOwnedMagic_ok_pure ha16; subst a16
  obtain ⟨_, a17, ha17, ka17⟩ := bind_ok_elim ka16; have ⟨hsa17, hPflLOwn, hPflLLen, hPflLMag⟩ := checkOwnedMagic_ok_pure ha17; subst a17
  obtain ⟨_, a18, ha18, ka18⟩ := bind_ok_elim ka17; have ⟨hsa18, hPflSOwn, hPflSLen, hPflSMag⟩ := checkOwnedMagic_ok_pure ha18; subst a18
  obtain ⟨_, a19, ha19, ka19⟩ := bind_ok_elim ka18; have ⟨hsa19, hMktDex⟩ := requireKeyEq_ok_pure ha19; subst a19
  obtain ⟨_, a20, ha20, ka20⟩ := bind_ok_elim ka19; have ⟨hsa20, hPflLDex⟩ := requireKeyEq_ok_pure ha20; subst a20
  obtain ⟨_, a21, ha21, ka21⟩ := bind_ok_elim ka20; have ⟨hsa21, hPflSDex⟩ := requireKeyEq_ok_pure ha21; subst a21
  obtain ⟨_, a22, ha22, ka22⟩ := bind_ok_elim ka21; have ⟨hsa22, hOwnLKey⟩ := requireKeyEq_ok_pure ha22; subst a22
  obtain ⟨_, a23, ha23, ka23⟩ := bind_ok_elim ka22; have ⟨hsa23, hOwnSKey⟩ := requireKeyEq_ok_pure ha23; subst a23
  obtain ⟨mode, b1, hb1, kb1⟩ := bind_ok_elim ka23; have ⟨_, hsb1⟩ := loadU8_ok_pure hb1; subst b1
  obtain ⟨qty, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨_, hsb2⟩ := loadU64_ok_pure hb2; subst b2
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ownerS, ix, progId,
    h0, ha6, hSigL, hSigS, hPflNe, hDexOwn, hDexLen, hDexMag, hMktOwn, hMktLen, hMktMag,
    hPflLOwn, hPflLLen, hPflLMag, hPflSOwn, hPflSLen, hPflSMag,
    hMktDex, hPflLDex, hPflSDex, hOwnLKey, hOwnSKey, fun hL hRewBps => ?_⟩
  have hAfterEp : ∀ (execPrice : UInt64),
      (do
        SolanaM.require (execPrice <= MAX_PRICE) PErr.invalidParams
        let nAccs ← numAccounts input
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownerSRaw else pure 0
        let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr mkt)
        storeU64 args 8 mode.toUInt64
        storeU8  args 9 1
        storeU64 args 16 qty
        storeU64 args 24 execPrice
        storeU64 args 32 freshCtx
        if mode == 4 then
          Program.tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
        else
          Program.tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args) s = .ok () s' →
      KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s s' := by
    intro execPrice hEp
    obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim hEp; have ⟨_, hsb4⟩ := require_ok_elim hb4; subst b4
    obtain ⟨nAccs, b5, hb5, kb5⟩ := bind_ok_elim kb4; unfold numAccounts at hb5; have ⟨_, hsb5⟩ := rawLoadU64_ok_pure hb5; subst b5
    have hAfterTs : ∀ (trailStart : UInt64),
        (do
          let mktArr ← stackAlloc 8
          storeU64 mktArr 0 mkt
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 progId
          storeU64 freshCtx 8 mktArr
          storeU64 freshCtx 16 1
          storeU64 freshCtx 24 trailStart
          storeU64 freshCtx 32 (if nAccs > 6 then nAccs - 6 else 0)
          let args ← stackAlloc 40
          storeU64 args 0 (AccountView.keyPtr mkt)
          storeU64 args 8 mode.toUInt64
          storeU8  args 9 1
          storeU64 args 16 qty
          storeU64 args 24 execPrice
          storeU64 args 32 freshCtx
          if mode == 4 then
            Program.tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
          else
            Program.tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args) s = .ok () s' →
        KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s s' := by
      intro trailStart kb6
      have hAl8  : (((8 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 8 := by decide
      have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
      have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have h0n : (0 : UInt64).toNat = 0 := rfl
      obtain ⟨mktArr, c1, hc1, kc1⟩ := bind_ok_elim kb6
      have ⟨hUc1, hMaEq⟩ := stackAlloc_ok_accUnchanged (by omega) hc1
      have hSpC1Lo : 4088 ≤ c1.stackSp.toNat := by
        unfold stackAlloc rawStackAlloc at hc1; dsimp only at hc1; cases hc1
        change 4088 ≤ (s.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' s.stackSp _ (by omega), hAl8]; omega
      obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have hsc2 := storeU64_ok_pure hc2
      have hUc2 : AccMemUnchanged s c2 := by
        rw [hsc2, hMaEq]; apply hUc1.trans
        have := u64_add_toNat_noWrap c1.stackSp 0 (by have := hUc1.stackLe; omega)
        exact writeU64_below_accMemLo_accUnchanged c1 _ _ (by have := hUc1.stackLe; omega)
      have hSpC2 : c2.stackSp = c1.stackSp := by rw [hsc2]; rfl
      obtain ⟨freshCtx, c3, hc3, kc3⟩ := bind_ok_elim kc2
      have ⟨hUc3, hFcEq⟩ := stackAlloc_ok_accUnchanged (by rw [hSpC2]; omega) hc3
      have hSpC3Lo : 4048 ≤ c3.stackSp.toNat := by
        unfold stackAlloc rawStackAlloc at hc3; dsimp only at hc3; cases hc3
        change 4048 ≤ (c2.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' c2.stackSp _ (by rw [hSpC2]; omega), hAl40, hSpC2]; omega
      have hSpC3Hi : c3.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUc3.stackLe (Nat.le_trans hUc2.stackLe hSpHi)
      obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have hsc4 := storeU64_ok_pure hc4; subst c4
      obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have hsc5 := storeU64_ok_pure hc5; subst c5
      obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have hsc6 := storeU64_ok_pure hc6; subst c6
      obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; have hsc7 := storeU64_ok_pure hc7; subst c7
      obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have hsc8 := storeU64_ok_pure hc8
      have hWrFc : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (freshCtx + off) v) :=
        fun st off v ho => by
          rw [hFcEq]
          have := u64_add_toNat_noWrap c3.stackSp off (by omega)
          exact writeU64_below_accMemLo_accUnchanged st (c3.stackSp + off) v (by omega)
      have hUc8 : AccMemUnchanged s c8 := by
        rw [hsc8]
        exact ((((((hUc2.trans hUc3).trans (hWrFc c3 0 progId (by decide))).trans
          (hWrFc _ 8 mktArr (by decide))).trans (hWrFc _ 16 1 (by decide))).trans
          (hWrFc _ 24 trailStart (by decide))).trans (hWrFc _ 32 _ (by decide)))
      have hSpC8 : c8.stackSp = c3.stackSp := by rw [hsc8]; rfl
      obtain ⟨args, c9, hc9, kc9⟩ := bind_ok_elim kc8
      have ⟨hUc9, hArEq⟩ := stackAlloc_ok_accUnchanged (by rw [hSpC8]; omega) hc9
      have hSpC9Lo : 4008 ≤ c9.stackSp.toNat := by
        unfold stackAlloc rawStackAlloc at hc9; dsimp only at hc9; cases hc9
        change 4008 ≤ (c8.stackSp - _).toNat; rw [u64_sub_toNat_noWrap' c8.stackSp _ (by rw [hSpC8]; omega), hAl40, hSpC8]; omega
      have hSpC9Hi : c9.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hUc9.stackLe (Nat.le_trans hUc8.stackLe hSpHi)
      obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have hsc10 := storeU64_ok_pure hc10; subst c10
      obtain ⟨_, c11, hc11, kc11⟩ := bind_ok_elim kc10; have hsc11 := storeU64_ok_pure hc11; subst c11
      obtain ⟨_, c12, hc12, kc12⟩ := bind_ok_elim kc11; have hsc12 := storeU8_ok_pure hc12; subst c12
      obtain ⟨_, c13, hc13, kc13⟩ := bind_ok_elim kc12; have hsc13 := storeU64_ok_pure hc13; subst c13
      obtain ⟨_, c14, hc14, kc14⟩ := bind_ok_elim kc13; have hsc14 := storeU64_ok_pure hc14; subst c14
      obtain ⟨_, c15, hc15, kc15⟩ := bind_ok_elim kc14; have hsc15 := storeU64_ok_pure hc15
      have hWrAr64 : ∀ (st : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 → AccMemUnchanged st (st.writeU64 (args + off) v) :=
        fun st off v ho => by
          rw [hArEq]
          have := u64_add_toNat_noWrap c9.stackSp off (by omega)
          exact writeU64_below_accMemLo_accUnchanged st (c9.stackSp + off) v (by omega)
      have hWrAr8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat < 40 → AccMemUnchanged st (st.writeU8 (args + off) v) :=
        fun st off v ho => by
          rw [hArEq]
          have := u64_add_toNat_noWrap c9.stackSp off (by omega)
          exact writeU8_below_accMemLo_accUnchanged st (c9.stackSp + off) v (by omega)
      have hUc15 : AccMemUnchanged s c15 := by
        rw [hsc15]
        exact (((((((hUc8.trans hUc9).trans (hWrAr64 c9 0 (AccountView.keyPtr mkt) (by decide))).trans
          (hWrAr64 _ 8 mode.toUInt64 (by decide))).trans (hWrAr8 _ 9 1 (by decide))).trans
          (hWrAr64 _ 16 qty (by decide))).trans (hWrAr64 _ 24 execPrice (by decide))).trans
          (hWrAr64 _ 32 freshCtx (by decide)))
      have hSpC15 : c15.stackSp = c9.stackSp := by rw [hsc15]; rfl
      have hR0 : KernelRel2 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) s c15 :=
        KernelRel2.of_accUnchanged hL hUc15
      have hRb15 : (c15.readU64 (AccountView.dataPtr mkt + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := by
        rw [hR0.mktMeta.2.2.2]; exact hRewBps
      by_cases hm4 : (mode == 4) = true
      · simp only [hm4, ↓reduceIte] at kc15
        have ⟨hRt, _⟩ := compiled_tradeNettedCore_rel hL hRb15 (by rw [hSpC15]; omega) (by rw [hSpC15]; exact hSpC9Hi) kc15
        exact hR0.trans hRt
      · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at kc15
        have ⟨hRt, _⟩ := compiled_tradeCore_rel hL hRb15 (by rw [hSpC15]; omega) (by rw [hSpC15]; exact hSpC9Hi) kc15
        exact hR0.trans hRt
    by_cases ht : (if nAccs > 6 then nAccs - 6 else 0) > 0
    · replace kb5 := ops_ite_true ht kb5
      obtain ⟨ts, b6, hb6, kb6⟩ := bind_ok_elim kb5; have hsb6 := nextCursor_ok_pure hb6; subst b6
      exact hAfterTs ts kb6
    · replace kb5 := ops_ite_false ht kb5
      obtain ⟨ts, b6, hb6, kb6⟩ := bind_ok_elim kb5; injection hb6 with hts hsb6; subst ts; subst b6
      exact hAfterTs 0 kb6
  by_cases h18 : ix.len ≥ 18
  · replace kb2 := ops_ite_true h18 kb2
    obtain ⟨ep, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨_, hsb3⟩ := loadU64_ok_pure hb3; subst b3
    exact hAfterEp ep kb3
  · replace kb2 := ops_ite_false h18 kb2
    obtain ⟨ep, b3, hb3, kb3⟩ := bind_ok_elim kb2; injection hb3 with hep hsb3; subst ep; subst b3
    exact hAfterEp 0 kb3

end Percolator.UserSecurity
