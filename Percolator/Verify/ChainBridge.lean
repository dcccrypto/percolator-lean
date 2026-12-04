/-
  Percolator.Verify.ChainBridge
  Account-Database `ChainStep` / `ChainTrace` / `ExtendedChainTrace` Bridge — ZERO `hTargetCommit`,
  ALL 24 Opcodes Discharged (including arbitrary external `Op 23` matchers under `AgaveMatcherCpiLaw`)
  + Z1 chain-byte `maxFrontBps = 0` & birth-parameter immutability.
  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.T4Fronting
import Percolator.Verify.ChainLift
import Percolator.Verify.ChainTargetPure
import Percolator.Verify.ChainTargetSpl
import Percolator.Verify.ChainTargetSpl2
import Percolator.Verify.ChainTargetOp12
import Percolator.Verify.Op23MatcherDerive

namespace Percolator.Verify.ChainBridge

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainTargetPure Percolator.Verify.ChainTargetSpl
open Percolator.Verify.ChainTargetSpl2 Percolator.Verify.ChainTargetOp12

/-! SECTION 1: SPECIALIZED `PercolatorChainStep` & `PercolatorChainTrace` -/

/-- Account-Database `ChainStep` executing compiled `Percolator.Program.dispatch`. -/
abbrev PercolatorChainStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-- Multi-transaction Account-Database `ChainTrace` for `Percolator.Program.dispatch`. -/
abbrev PercolatorChainTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners : Pubkey → Prop) : Chain → Chain → Prop :=
  ChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners

/-! SECTION 2: DERIVED PER-TX & CPI RUNTIME LAWS -/

/-- Derived per-tx runtime laws from `serializeTx` + `tcb.vaultPdaIsOffCurve`. -/
theorem chainTargetTx_runtime_laws_derived
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop}
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
    (hMaxAccs : metas.length ≤ 255)
    (hDataSmall : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (hNoWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64) :
    let sPre := serializeTx c metas signers ix df.percProgId
    (32768 ≤ sPre.stackSp.toNat ∧ sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) ∧
    (sPre.cpiHandler = defaultCpiHandler ∧ sPre.txDataAllocated = 0) ∧
    ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
    (∀ (k : Nat) (hk : k < metas.length),
      ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
      (sPre.readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accIsSignerOffset) ≠ 0 ↔
        (metas[k]'hk).key ∈ signers)) ∧
    (df.vaultPdaKey ∉ signers) := by
  have hReset := serializeTx_resets_runtime c metas signers ix df.percProgId
  refine ⟨⟨by rw [hReset.1]; decide, by rw [hReset.1]; exact Nat.le_refl _⟩, ⟨hReset.2.2.1, hReset.2.1⟩,
    serializeTx_valid_input c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap,
    fun k hk hnd => serializeTx_isSigner_iff c metas signers ix df.percProgId hMaxAccs hDataSmall hNoWrap hk hnd,
    offCurve_not_in_signers tcb.vaultPdaIsOffCurve (fun k hk => (hSign k hk).2)⟩

/-- Derived SPL Token v1 `TransferChecked` law from `LeanSVM.Verify`. -/
theorem defaultCpiHandler_splTransferChecked_derived
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest) (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧ cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧ src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    mem (src.dataPtr + 108) = 1 ∧ mem (dst.dataPtr + 108) = 1 ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memEq32 mem src.keyPtr dst.keyPtr = false → memReadU32 mem (src.dataPtr + 109) = 0 →
      spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8 →
      (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64 → (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 →
      (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x → mem' x = mem x) := by
  have h := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Derived SPL Token v1 `InitializeAccount3` law from `LeanSVM.Verify`. -/
theorem defaultCpiHandler_initDex_derived
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (acc mint : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 33) (hOp : mem inv.dataPtr = 18)
    (hInfos : inv.infos = acc :: mint :: rest) (hOk : defaultCpiHandler mem inv = (0, mem'))
    (hNW : acc.dataPtr.toNat + 165 ≤ 2 ^ 64) :
    mem (acc.dataPtr + 108) = 0 ∧ mem' (acc.dataPtr + 108) = 1 ∧
    memReadU64 mem' (acc.dataPtr + 64) = 0 ∧ memReadU32 mem' (acc.dataPtr + 72) = 0 ∧
    memReadU32 mem' (acc.dataPtr + 109) = 0 ∧ (∀ x, ¬ inSpanNat acc.dataPtr 165 x → mem' x = mem x) := by
  have h := defaultCpiHandler_splInitializeAccount3_ok mem mem' inv acc mint rest hProg hLen hOp hInfos hOk
  have hSub := h.2.2.2.2.2.2.2.2 hNW
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hSub.1, hSub.2.1, hSub.2.2.1, hSub.2.2.2.2.2.2⟩

/-- Unconditional matcher / CPI foreign-account isolation over all `s.cpiHandler`. -/
theorem cpiCallMatcher_foreign_isolation_derived
    (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (s s' : SvmState) (rc : UInt64)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64,
      (∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated).infos,
        cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated) info = true →
        ¬ (x - info.lamportsPtr < 8) ∧
        (memEq32 s.mem info.ownerPtr (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen s.callerProgramId s.txDataAllocated).progKeyPtr = false ∨
         (info.dataLen ≤ info.dataLen + MAX_PERMITTED_DATA_INCREASE ∧
          ¬ (x - info.ownerPtr < 32) ∧ ¬ (x - (info.infoPtr + 16) < 8) ∧
          ¬ (x - (info.lamportsPtr + 8) < 8) ∧ ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE)))) →
      s'.mem x = s.mem x) := by
  have hMeta := sysInvokeSignedC_preserves_caller_meta ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep
  exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2,
    fun x hx => sysInvokeSignedC_preserves_foreign_account_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hstep x hx⟩

/-! SECTION 3: OP 23 (`handleTradeWithMatcher`) REJECTION UNDER `defaultCpiHandler` -/

private theorem checkDistinctMarketIdLoop_pure :
    ∀ (n : Nat) (mktArr mid j cnt : UInt64) (s s' : SvmState),
      cnt.toNat - j.toNat ≤ n → Program.checkDistinctMarketIdLoop mktArr mid j cnt s = .ok () s' → s' = s
  | 0, _, _, _, _, _, _, hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h; split at h
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · cases h; rfl
  | n + 1, mktArr, mid, j, cnt, s, s', hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h; split at h
    · next hlt =>
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
      obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
      obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h3; subst s3
      have hj1 : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact checkDistinctMarketIdLoop_pure n mktArr mid (j + 1) cnt s s' (by omega) h
    · cases h; rfl

private theorem prepMatcherOffersLoop_preserves_reqHdr
    (n : Nat) (curMkt ctxBuf reqBuf mktArr i : UInt64) (s s' : SvmState) (ret : Ptr)
    (hle : MAX_LEGS.toNat - i.toNat ≤ n)
    (hCR : ctxBuf.toNat + 56 = reqBuf.toNat) (hRM : reqBuf.toNat + 416 = mktArr.toNat)
    (hMHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hMA : s.readU64 (ctxBuf + 24) = mktArr) (hRB : s.readU64 (ctxBuf + 32) = reqBuf)
    (h : Program.prepMatcherOffersLoop curMkt ctxBuf i s = .ok ret s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → s'.mem x = s.mem x) := by
  induction n generalizing curMkt i s with
  | zero =>
    unfold Program.prepMatcherOffersLoop at h; split at h
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    unfold Program.prepMatcherOffersLoop at h; split at h
    · next hlt =>
      have hlt8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt
      have hStHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      obtain ⟨k, s1, h1, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
      by_cases hik : i < k
      · simp only [hik, ↓reduceIte] at h
        obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
        obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
        obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
        obtain ⟨mA, s5, h5, h⟩ := bind_ok_elim h; have ⟨hmA, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
        obtain ⟨rB, s6, h6, h⟩ := bind_ok_elim h; have ⟨hrB, _⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
        rw [hmA, hMA, hrB, hRB] at h
        obtain ⟨_, s7, h7, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure h7; subst s7
        obtain ⟨_, s8, h8, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h8; subst s8
        obtain ⟨_, s9, h9, h⟩ := bind_ok_elim h; have _ := UserSecurity.requireWritable_ok_pure h9; subst s9
        obtain ⟨_, s10, h10, h⟩ := bind_ok_elim h; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
        obtain ⟨_, s11, h11, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h11; subst s11
        obtain ⟨mid, s12, h12, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h12; subst s12
        obtain ⟨_, s13, h13, h⟩ := bind_ok_elim h; have := checkDistinctMarketIdLoop_pure i.toNat mktArr mid 0 i s s13 (by omega) h13; subst s13
        obtain ⟨_, w1, hw1, h⟩ := bind_ok_elim h; have hsw1 := UserSecurity.storeU64_ok_pure hw1
        obtain ⟨_, s14, h14, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h14; subst s14
        obtain ⟨_, s15, h15, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h15; subst s15
        obtain ⟨_, s16, h16, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h16; subst s16
        obtain ⟨_, s17, h17, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h17; subst s17
        obtain ⟨_, s18, h18, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.require_ok_elim h18; subst s18
        obtain ⟨_, s19, h19, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19; obtain ⟨_, s20, h20, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
        obtain ⟨_, s21, h21, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h21; subst s21; obtain ⟨_, s22, h22, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
        obtain ⟨_, w2, hw2, h⟩ := bind_ok_elim h; have hsw2 := UserSecurity.storeU8_ok_pure hw2; obtain ⟨_, w3, hw3, h⟩ := bind_ok_elim h; have hsw3 := UserSecurity.storeU8_ok_pure hw3
        obtain ⟨_, w4, hw4, h⟩ := bind_ok_elim h; have hsw4 := UserSecurity.storeU8_ok_pure hw4; obtain ⟨_, w5, hw5, h⟩ := bind_ok_elim h; have hsw5 := UserSecurity.storeU64_ok_pure hw5
        obtain ⟨_, w6, hw6, h⟩ := bind_ok_elim h; have hsw6 := UserSecurity.storeU64_ok_pure hw6; obtain ⟨_, w7, hw7, h⟩ := bind_ok_elim h; have hsw7 := UserSecurity.storeU64_ok_pure hw7
        obtain ⟨_, s23, h23, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h23; subst s23; obtain ⟨_, w8, hw8, h⟩ := bind_ok_elim h; have hsw8 := UserSecurity.storeU64_ok_pure hw8
        obtain ⟨_, s24, h24, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h24; subst s24; obtain ⟨_, w9, hw9, h⟩ := bind_ok_elim h; have hsw9 := UserSecurity.storeU64_ok_pure hw9
        obtain ⟨nxt, s25, h25, h⟩ := bind_ok_elim h; have _ := UserSecurity.nextCursor_ok_pure h25; subst s25
        have hMOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
          have hm : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [hm]; omega), hm]
        have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
          have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
          have hm : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [h32, hm]; omega), h32, hm]
        have hRAdd : ∀ off : UInt64, off.toNat ≤ 40 → ((reqBuf + 32 + i * 48) + off).toNat = reqBuf.toNat + 32 + i.toNat * 48 + off.toNat :=
          fun off hoff => by rw [u64_add_toNat_noWrap (by rw [hROff]; omega), hROff]
        have hW8 : ∀ (st : SvmState) (p v x : UInt64), reqBuf.toNat + 32 ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
            (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → (st.writeU64 p v).mem x = st.mem x := fun st p v x hp1 hp2 hx =>
          UserSecurity.mem_writeU64_outside_pure st p x v hp2 (by rcases hx with h1 | h2 <;> (unfold inSpanNat at *; omega))
        have hRW8 : ∀ (st : SvmState) (off v x : UInt64), off.toNat ≤ 40 → (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) →
            (st.writeU64 ((reqBuf + 32 + i * 48) + off) v).mem x = st.mem x :=
          fun st off v x hoff hx => hW8 st _ v x (by rw [hRAdd off hoff]; omega) (by rw [hRAdd off hoff]; omega) hx
        have hRW1 : ∀ (st : SvmState) (off : UInt64) (v : UInt8) (x : UInt64), off.toNat ≤ 40 → (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) →
            (st.writeU8 ((reqBuf + 32 + i * 48) + off) v).mem x = st.mem x := fun st off v x hoff hx => by
          unfold SvmState.writeU8; dsimp only
          simp [show x ≠ (reqBuf + 32 + i * 48) + off from fun hEq => by subst hEq; have := hRAdd off hoff; rcases hx with h1 | h2 <;> (unfold inSpanNat at *; omega)]
        have hStepMem : ∀ x, (inSpanNat ctxBuf 56 x ∨ inSpanNat reqBuf 4 x) → w9.mem x = s.mem x := fun x hx => by
          rw [hsw9, hRW8 _ 40 _ x (by decide) hx, hsw8, hRW8 _ 32 _ x (by decide) hx, hsw7, hRW8 _ 24 _ x (by decide) hx,
              hsw6, hRW8 _ 16 _ x (by decide) hx, hsw5, hRW8 _ 8 _ x (by decide) hx, hsw4, hRW1 _ 2 _ x (by decide) hx,
              hsw3, hRW1 _ 1 _ x (by decide) hx, hsw2, hRW1 _ 0 _ x (by decide) hx, hsw1, hW8 _ _ _ x (by rw [hMOff]; omega) (by rw [hMOff]; omega) hx]
        have hCpi9 : w9.cpiHandler = s.cpiHandler := by rw [hsw9, hsw8, hsw7, hsw6, hsw5, hsw4, hsw3, hsw2, hsw1]; rfl
        have hSp9 : w9.stackSp = s.stackSp := by rw [hsw9, hsw8, hsw7, hsw6, hsw5, hsw4, hsw3, hsw2, hsw1]; rfl
        have hCtxU64 : ∀ (off : UInt64), off.toNat + 8 ≤ 56 → w9.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hoff => by
          have hco := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
          exact readU64_eq_of_memEqRange (by rw [hco]; omega) fun x hx =>
            hStepMem x (Or.inl (by unfold inSpan at hx; unfold inSpanNat; rw [hco] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
        have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have ⟨hc, hsp, hmem⟩ := ih nxt (i + 1) w9 (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          ((hCtxU64 24 (by decide)).trans hMA) ((hCtxU64 32 (by decide)).trans hRB) h
        exact ⟨hc.trans hCpi9, hsp.trans hSp9, fun x hx => (hmem x hx).trans (hStepMem x hx)⟩
      · simp only [hik, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · cases h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Op 23 (`handleTradeWithMatcher`) always fails under `defaultCpiHandler`. -/
theorem op23_defaultCpi_fails {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    Program.handleTradeWithMatcher input s ≠ .ok () s' := by
  intro hCall; unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨k8, s2, h2, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, hCall⟩ := bind_ok_elim hCall; have ⟨hkB, _⟩ := UserSecurity.require_ok_elim h3; subst s3
  have hk8Ne : k8 ≠ 0 := fun h0 => by
    have hge : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).1)
    rw [h0] at hge; exact absurd hge (by decide)
  obtain ⟨_, s4, h4, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h4; subst s4; obtain ⟨_, s5, h5, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h5; subst s5
  obtain ⟨_, s6, h6, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6; obtain ⟨_, s7, h7, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h8; subst s8; obtain ⟨_, s9, h9, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h10; subst s10; obtain ⟨_, s11, h11, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.nextCursor_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12; obtain ⟨_, s13, h13, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h14; subst s14; obtain ⟨_, s15, h15, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h15; subst s15
  obtain ⟨_, s16, h16, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h16; subst s16; obtain ⟨_, s17, h17, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := perc_requireNonDup_ok h17; subst s17
  obtain ⟨_, s18, h18, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h18; subst s18; obtain ⟨_, s19, h19, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h20; subst s20; obtain ⟨_, s21, h21, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.requireWritable_ok_pure h22; subst s22; obtain ⟨_, s23, h23, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h23; subst s23
  obtain ⟨_, s24, h24, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h24; subst s24; obtain ⟨_, s25, h25, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h25; subst s25
  obtain ⟨_, s26, h26, hCall⟩ := bind_ok_elim hCall; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h26; subst s26; obtain ⟨_, s27, h27, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h27; subst s27
  obtain ⟨_, s28, h28, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h28; subst s28; obtain ⟨_, s29, h29, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h29; subst s29
  obtain ⟨_, s30, h30, hCall⟩ := bind_ok_elim hCall; have _ := UserSecurity.pubkeyIsZero_ok_pure h30; subst s30; obtain ⟨_, s31, h31, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h31; subst s31
  obtain ⟨_, s32, h32, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h32; subst s32
  obtain ⟨_, s33, h33, hCall⟩ := bind_ok_elim hCall
  have hs33 : s33 = s := by unfold AccountView.isExecutable at h33; obtain ⟨_, sa, ha, hb⟩ := bind_ok_elim h33; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure ha; subst sa; cases hb; rfl
  subst s33
  obtain ⟨_, s34, h34, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h34; subst s34; obtain ⟨_, s35, h35, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h35; subst s35
  obtain ⟨_, s36, h36, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h36; subst s36; obtain ⟨_, s37, h37, hCall⟩ := bind_ok_elim hCall; have hs37 : s37 = s := (UserSecurity.rawLoadU64_ok_pure h37).2; subst s37
  obtain ⟨_, s38, h38, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim h38; subst s38; obtain ⟨_, s39, h39, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h39; subst s39
  obtain ⟨curSlot, c0, hc0, hCall⟩ := bind_ok_elim hCall
  have hClk := (UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi hc0).1
  have hSpC0Hi : c0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hClk.stackLe hSpHi
  have hSpC0Lo : 1800 ≤ c0.stackSp.toNat := by have := UserSecurity.stack_drop_getClockSlot (by omega) hc0; omega
  have hCpiC0 : c0.cpiHandler = defaultCpiHandler := hClk.cpiEq.trans hCpi
  have hAl : ∀ {sz : UInt64} {st st' : SvmState} {r : Ptr},
      ((sz + 7) &&& (18446744073709551608 : UInt64)) = sz → stackAlloc sz st = .ok r st' →
      r = st.stackSp - sz ∧ st' = { st with stackSp := st.stackSp - sz } := fun hA h => by
    unfold stackAlloc rawStackAlloc at h; dsimp only at h; rw [hA] at h; cases h; exact ⟨rfl, rfl⟩
  obtain ⟨mktArr, a1, ha1, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha1
  obtain ⟨reqBuf, a2, ha2, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha2
  obtain ⟨ctxBuf, a3, ha3, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha3
  have hStHi : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  let mktA := c0.stackSp - 64; let reqB := c0.stackSp - 64 - 416; let ctxB := c0.stackSp - 64 - 416 - 56
  have hMAN : mktA.toNat = c0.stackSp.toNat - 64 := u64_sub_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega)
  have hRBN : reqB.toNat = c0.stackSp.toNat - 480 := by rw [u64_sub_toNat_noWrap (by rw [hMAN]; have : (416 : UInt64).toNat = 416 := rfl; omega), hMAN]; have : (416 : UInt64).toNat = 416 := rfl; omega
  have hCBN : ctxB.toNat = c0.stackSp.toNat - 536 := by rw [u64_sub_toNat_noWrap (by rw [hRBN]; have : (56 : UInt64).toNat = 56 := rfl; omega), hRBN]; have : (56 : UInt64).toNat = 56 := rfl; omega
  obtain ⟨_, b1, hb1, hCall⟩ := bind_ok_elim hCall; have hsb1 := UserSecurity.storeU8_ok_pure hb1; obtain ⟨_, b2, hb2, hCall⟩ := bind_ok_elim hCall; have hsb2 := UserSecurity.storeU8_ok_pure hb2
  obtain ⟨_, b2a, hb2a, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2a; subst b2a; obtain ⟨_, b3, hb3, hCall⟩ := bind_ok_elim hCall; have hsb3 := UserSecurity.storeU64_ok_pure hb3
  obtain ⟨_, b4, hb4, hCall⟩ := bind_ok_elim hCall; have hsb4 := UserSecurity.storeU64_ok_pure hb4; obtain ⟨_, b5, hb5, hCall⟩ := bind_ok_elim hCall; have hsb5 := UserSecurity.storeU64_ok_pure hb5
  obtain ⟨_, b6, hb6, hCall⟩ := bind_ok_elim hCall; have hsb6 := UserSecurity.storeU64_ok_pure hb6; obtain ⟨_, b7, hb7, hCall⟩ := bind_ok_elim hCall; have hsb7 := UserSecurity.storeU64_ok_pure hb7
  obtain ⟨_, b8, hb8, hCall⟩ := bind_ok_elim hCall; have hsb8 := UserSecurity.storeU64_ok_pure hb8; obtain ⟨_, b9, hb9, hCall⟩ := bind_ok_elim hCall; have hsb9 := UserSecurity.storeU64_ok_pure hb9
  obtain ⟨_, b10, hb10, hCall⟩ := bind_ok_elim hCall; have hsb10 := UserSecurity.storeU64_ok_pure hb10; obtain ⟨_, b11, hb11, hCall⟩ := bind_ok_elim hCall; have hsb11 := UserSecurity.storeU64_ok_pure hb11
  obtain ⟨_, b12, hb12, hCall⟩ := bind_ok_elim hCall; have hsb12 := UserSecurity.storeU64_ok_pure hb12
  have hCAdd : ∀ off : UInt64, off.toNat ≤ 48 → (ctxB + off).toNat = ctxB.toNat + off.toNat := fun off hoff => u64_add_toNat_noWrap (by omega)
  have hRAdd : ∀ off : UInt64, off.toNat ≤ 24 → (reqB + off).toNat = reqB.toNat + off.toNat := fun off hoff => u64_add_toNat_noWrap (by omega)
  have hCOut : ∀ (st : SvmState) (off v x : UInt64), off.toNat ≤ 48 →
      (x.toNat < ctxB.toNat + off.toNat ∨ reqB.toNat ≤ x.toNat) → (st.writeU64 (ctxB + off) v).mem x = st.mem x :=
    fun st off v x hoff hd => UserSecurity.mem_writeU64_outside_pure st (ctxB + off) x v (by rw [hCAdd off hoff]; omega) (by rw [hCAdd off hoff]; omega)
  have hROut : ∀ (st : SvmState) (off v x : UInt64), 8 ≤ off.toNat → off.toNat ≤ 24 → x.toNat < reqB.toNat + 8 →
      (st.writeU64 (reqB + off) v).mem x = st.mem x :=
    fun st off v x h1 h2 hx => UserSecurity.mem_writeU64_outside_pure st (reqB + off) x v (by rw [hRAdd off h2]; omega) (by rw [hRAdd off h2]; omega)
  have hB12_req : ∀ x, inSpanNat reqB 2 x → b12.mem x = b2.mem x := fun x hx => by
    unfold inSpanNat at hx
    rw [hsb12, hCOut _ 48 _ x (by decide) (Or.inr hx.1), hsb11, hCOut _ 40 _ x (by decide) (Or.inr hx.1),
        hsb10, hCOut _ 32 _ x (by decide) (Or.inr hx.1), hsb9, hCOut _ 24 _ x (by decide) (Or.inr hx.1),
        hsb8, hCOut _ 16 _ x (by decide) (Or.inr hx.1), hsb7, hCOut _ 8 _ x (by decide) (Or.inr hx.1),
        hsb6, hCOut _ 0 _ x (by decide) (Or.inr hx.1), hsb5, hROut _ 24 _ x (by decide) (by decide) (by omega),
        hsb4, hROut _ 16 _ x (by decide) (by decide) (by omega), hsb3, hROut _ 8 _ x (by decide) (by decide) (by omega)]
  have hB12_0 : b12.mem reqB = 2 := by
    rw [hB12_req reqB (by unfold inSpanNat; omega), hsb2]; unfold SvmState.writeU8; dsimp only
    have hne : (reqB == reqB + 1) = false := beq_false_of_ne fun hEq => by
      have h1 := congrArg UInt64.toNat hEq; rw [hRAdd 1 (by decide)] at h1; have : (1 : UInt64).toNat = 1 := rfl; omega
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hsb1]; unfold SvmState.writeU8; dsimp only
    rw [beq_iff_eq.mpr (u64_add_0 _).symm]; rfl
  have hB12_1 : b12.mem (reqB + 1) = k8 := by
    rw [hB12_req (reqB + 1) (by unfold inSpanNat; rw [hRAdd 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega), hsb2]
    unfold SvmState.writeU8; dsimp only; rw [beq_iff_eq.mpr rfl]; rfl
  have hB12_MA : b12.readU64 (ctxB + 24) = mktA := by
    have h24 := hCAdd 24 (by decide)
    rw [readU64_eq_of_memEqRange (s2 := b9) (by rw [h24]; have : (24 : UInt64).toNat = 24 := rfl; omega) fun x hx => by
      unfold inSpan at hx; rw [h24] at hx; have : (24 : UInt64).toNat = 24 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      rw [hsb12, hCOut _ 48 _ x (by decide) (Or.inl (by have : (48 : UInt64).toNat = 48 := rfl; omega)),
          hsb11, hCOut _ 40 _ x (by decide) (Or.inl (by have : (40 : UInt64).toNat = 40 := rfl; omega)),
          hsb10, hCOut _ 32 _ x (by decide) (Or.inl (by have : (32 : UInt64).toNat = 32 := rfl; omega))],
      hsb9, SvmState.readU64_writeU64_same]
  have hB12_RB : b12.readU64 (ctxB + 32) = reqB := by
    have h32 := hCAdd 32 (by decide)
    rw [readU64_eq_of_memEqRange (s2 := b10) (by rw [h32]; have : (32 : UInt64).toNat = 32 := rfl; omega) fun x hx => by
      unfold inSpan at hx; rw [h32] at hx; have : (32 : UInt64).toNat = 32 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      rw [hsb12, hCOut _ 48 _ x (by decide) (Or.inl (by have : (48 : UInt64).toNat = 48 := rfl; omega)),
          hsb11, hCOut _ 40 _ x (by decide) (Or.inl (by have : (40 : UInt64).toNat = 40 := rfl; omega))],
      hsb10, SvmState.readU64_writeU64_same]
  have hCpi12 : b12.cpiHandler = defaultCpiHandler := by rw [hsb12, hsb11, hsb10, hsb9, hsb8, hsb7, hsb6, hsb5, hsb4, hsb3, hsb2, hsb1]; exact hCpiC0
  have hSp12 : b12.stackSp = ctxB := by rw [hsb12, hsb11, hsb10, hsb9, hsb8, hsb7, hsb6, hsb5, hsb4, hsb3, hsb2, hsb1]; rfl
  obtain ⟨afterMkts, sLoop, hLoop, hCall⟩ := bind_ok_elim hCall
  have ⟨hCpiL, hSpL, hMemL⟩ := prepMatcherOffersLoop_preserves_reqHdr 8 _ ctxB reqB mktA 0 b12 sLoop afterMkts
    (by decide) (by omega) (by omega) (by omega) hB12_MA hB12_RB hLoop
  have hSpLEq : sLoop.stackSp = ctxB := hSpL.trans hSp12
  have hB0L : sLoop.mem reqB = 2 := (hMemL reqB (Or.inr (by unfold inSpanNat; omega))).trans hB12_0
  have hB1L : sLoop.mem (reqB + 1) ≠ 0 := by
    rw [hMemL (reqB + 1) (Or.inr (by unfold inSpanNat; rw [hRAdd 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega)), hB12_1]; exact hk8Ne
  have hSub256 : (sLoop.stackSp - 256).toNat = ctxB.toNat - 256 := by
    rw [hSpLEq, u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)]; rfl
  have hReqDisj : ∀ x : UInt64, inSpanNat (sLoop.stackSp - 256) 256 x → ¬ inSpanNat reqB 4 x := fun x h1 h2 => by
    unfold inSpanNat at h1 h2; rw [hSub256] at h1; omega
  have ⟨_, _, _, _, _, q3, hq3⟩ : ∃ mp mc tp lp r q3, Program.cpiCallMatcher mp mc tp lp reqB r sLoop = .ok () q3 := by
    by_cases hn7 : n >= 7 + k8.toUInt64
    · simp only [hn7, ↓reduceIte] at hCall
      obtain ⟨_, q1, hq1, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.rawLoadU8_ok_pure hq1; subst q1
      obtain ⟨_, q2, hq2, hCall⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.require_ok_elim hq2; subst q2
      obtain ⟨_, q3, hq3, _⟩ := bind_ok_elim hCall; exact ⟨_, _, _, _, _, q3, hq3⟩
    · simp only [hn7, ↓reduceIte] at hCall
      obtain ⟨_, q3, hq3, _⟩ := bind_ok_elim hCall; exact ⟨_, _, _, _, _, q3, hq3⟩
  exact defaultCpi_cpiCallMatcher_fails_of_op23 _ _ _ _ reqB _ sLoop q3 (hCpiL.trans hCpi12)
    (by rw [hSpLEq]; omega) (by rw [hSpLEq]; omega) hReqDisj (by omega) hB0L hB1L hq3

/-! SECTION 4: ALL 24 COMPILED OPCODES OF `Program.dispatch` DISCHARGED! -/

private theorem ite_ok_elim {α : Type} {c : Bool} {t e : SolanaM α} {s s' : SvmState} {v : α}
    (h : (if c = true then t else e) s = .ok v s') : (t s = .ok v s') ∨ (e s = .ok v s') := by
  by_cases hc : c = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
  · exact Or.inl h
  · exact Or.inr h

/-- Complete 24-opcode `targetTx` discharge under Agave's `defaultCpiHandler`. -/
theorem targetTx_preserves_chain_invariants
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers) (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix) (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hPosShares : 0 < chainMktTotalInsShares (commitTx c metas signers sPost) mKey)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op0_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · unfold Program.handleUpdateCreateFee at k2; cases k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op2_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · unfold Program.handleUpdateMarketAuth at k2; cases k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op4_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op5_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op6_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op7_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op8_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op9_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv hPosShares k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op10_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op11_ok df c metas signers ix sPost hNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op12_ok df tcb c metas signers ix sPost hNotSig hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op13_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op14_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op15_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op16_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op17_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op18_ok df c metas signers ix sPost hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op19_ok df c metas signers ix sPost hNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op20_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op21_ok df tcb c metas signers ix sPost hVaultNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2; · exact targetTx_op22_ok df c metas signers ix sPost hNotSig hB hInv k2
  rcases ite_ok_elim k2 with k2 | k2
  · exact absurd k2 (op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide))
  · cases k2

/-! SECTION 5: UNCONDITIONAL `externalTx`, `readOnly`, & `PercolatorAgaveStep` -/

/-- Unconditional `externalTx` preservation of full `ChainWatchInv`. -/
theorem percolator_chainStep_external_preserves_all
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners : Pubkey → Prop} {u pKey mKey rKey : Pubkey} {c c' : Chain}
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
      ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
    (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
      c'.accts k = some a' → a'.owner = df.percProgId → ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
    (hSplAuth : ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
      ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
      (a.splDelegateOpt = 0 ∨ ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
      ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
        a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧ a'.splIsNative = a.splIsNative ∧
        a.splAmount.toNat ≤ a'.splAmount.toNat) :
    ChainStepOk df u pKey mKey rKey c c' := by
  have hOwnedUnch : ∀ k, (∀ a, c.accts k = some a → a.owner = df.percProgId) →
      ∀ old, c.accts k = some old → ∃ a', c'.accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k hOwn old hOld => by
    obtain ⟨lam', _, hEq⟩ := hProgOwned k old hOld (hOwn old hOld); exact ⟨{ old with lamports := lam' }, hEq, rfl, rfl⟩
  obtain ⟨dexAcct, vaultAcct, hVpEq, hDexEq, hVaultEq, hDexOwn, hDexSize, hDexMagic, hDexVault,
    hVaultInit, hVaultOwner, hVaultNoDel, hVaultNat, hFiveSum, hVaultBacked⟩ := hInv.1
  obtain ⟨lamD, _, hDex'⟩ := hProgOwned df.dexKey dexAcct hDexEq hDexOwn
  obtain ⟨v', hv', hVInit', _, hVOwn', hVDel', _, hVNat', hVBal'⟩ := hSplAuth df.vaultTokKey vaultAcct hVaultEq hVaultInit
    (Or.inl ⟨by rw [hVaultOwner]; exact tcb.vaultPdaIsOffCurve, hVaultOwner⟩) (Or.inl hVaultNoDel)
  have ⟨hUsr', hCapLe⟩ := chainIdleUser_of_unchanged hInv.2.1 (hOwnedUnch pKey fun a hA => by obtain ⟨_, hP, hO, _⟩ := hInv.2.1; rw [hP] at hA; cases hA; exact hO)
  have ⟨hMkt', hNav⟩ := chainMktIns_of_unchanged hInv.2.2.1 (hOwnedUnch mKey fun a hA => by obtain ⟨_, hM, hO, _⟩ := hInv.2.2.1; rw [hM] at hA; cases hA; exact hO)
  have ⟨hRec', hRecSh⟩ := chainInsReceipt_of_unchanged hInv.2.2.2.1 (hOwnedUnch rKey fun a hA => by obtain ⟨_, hR, hO, _⟩ := hInv.2.2.2.1; rw [hR] at hA; cases hA; exact hO)
  have hRew' : ChainDexMktRewBpsLe df c' := fun k a' hA' hOwn' hSz' hMag' => by
    have hZeroBad : (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) → False := fun hNo => by
      have hZ := hNoFakeProg k a' hNo hA' hOwn'
      have h0 : byteArrayReadU32 a'.data 0 = 0 := by
        unfold byteArrayReadU32
        rw [hZ 0 (by rw [hSz']; decide), hZ 1 (by rw [hSz']; decide), hZ 2 (by rw [hSz']; decide), hZ 3 (by rw [hSz']; decide)]; decide
      exact absurd (h0.symm.trans hMag') (by decide)
    cases hOld : c.accts k with
    | none => exact absurd (fun _ h => by rw [hOld] at h; cases h) hZeroBad
    | some a =>
      by_cases hOwn : a.owner = df.percProgId
      · obtain ⟨lam', _, hEq'⟩ := hProgOwned k a hOld hOwn; rw [hEq'] at hA'; cases hA'; exact hInv.2.2.2.2 k a hOld hOwn hSz' hMag'
      · exact absurd (fun a0 h0 => by rw [hOld] at h0; cases h0; exact hOwn) hZeroBad
  exact ⟨⟨⟨{ dexAcct with lamports := lamD }, v', hVpEq, hDex', hv', hDexOwn, hDexSize, hDexMagic, hDexVault,
            hVInit', hVOwn'.trans hVaultOwner, hVDel'.trans hVaultNoDel, hVNat'.trans hVaultNat,
            hFiveSum, Nat.le_trans hVaultBacked hVBal'⟩, hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecSh⟩

/-- Read-only account preservation on `ChainStep.targetTx`. -/
theorem percolator_targetTx_readOnly_preserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) {k : Pubkey} (hRO : metaIsWritable metas k = false) :
    (executeChainTxn c df.percProgId Program.dispatch metas signers ix).accts k = c.accts k := by
  unfold executeChainTxn; dsimp only
  cases Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) with
  | err _ _ => rfl
  | ok u sPost => cases u; exact commitTx_readOnly_eq c metas signers sPost hRO

/-! SECTION 6: OP 23 (`TradeWithMatcher`) DISCHARGE UNDER ARBITRARY MATCHER CPI -/

private theorem parseIxOnly_withCpi_iff (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr} :
    Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok r (serializeTxWithCpi c metas signers ix progId hCpi) →
    Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok r (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ r h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem nextCursor_withCpi_iff (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) {a b : AccountView} :
    AccountView.nextCursor a (serializeTxWithCpi c metas signers ix progId hCpi) = .ok b (serializeTxWithCpi c metas signers ix progId hCpi) →
    AccountView.nextCursor a (serializeTx c metas signers ix progId) = .ok b (serializeTx c metas signers ix progId) := fun h => by
  have h1 := (ChainOpSwap.cfs_nextCursor (R := fun _ => False) a).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ b h
  rwa [show { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId from with_cpi_default (serializeTx_resets_runtime c metas signers ix progId).2.2.1] at h1

private theorem of_mem_eq {s1 s2 : SvmState} (h : s1.mem = s2.mem) :
    (∀ p, s1.readU8 p = s2.readU8 p) ∧ (∀ p, s1.readU16 p = s2.readU16 p) ∧
    (∀ p, s1.readU32 p = s2.readU32 p) ∧ (∀ p, s1.readU64 p = s2.readU64 p) ∧
    (∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p) ∧
    (∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p) ∧
    (∀ d, UserSecurity.dexFiveSum s1 d = UserSecurity.dexFiveSum s2 d) ∧
    (∀ d sPost, UserSecurity.DexMetaEq d s1 sPost → UserSecurity.DexMetaEq d s2 sPost) ∧
    (∀ m sPost, UserSecurity.MktMetaEq m s1 sPost → UserSecurity.MktMetaEq m s2 sPost) ∧
    (∀ m sPost, UserSecurity.MktInsPres m s1 sPost → UserSecurity.MktInsPres m s2 sPost) := by
  have h8 : ∀ p, s1.readU8 p = s2.readU8 p := fun p => by unfold SvmState.readU8; rw [h]
  have h16 : ∀ p, s1.readU16 p = s2.readU16 p := fun p => by unfold SvmState.readU16; rw [h]
  have h32 : ∀ p, s1.readU32 p = s2.readU32 p := fun p => by unfold SvmState.readU32; rw [h]
  have h64 : ∀ p, s1.readU64 p = s2.readU64 p := fun p => by unfold SvmState.readU64; simp only [h32]
  have hupk : ∀ p, UserSecurity.readPubkey s1 p = UserSecurity.readPubkey s2 p := fun p => by unfold UserSecurity.readPubkey; simp only [h64]
  have hlpk : ∀ p, LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p := fun p => by unfold LeanSVM.Verify.readPubkey; simp only [h64]
  refine ⟨h8, h16, h32, h64, hupk, hlpk, fun d => by unfold UserSecurity.dexFiveSum; simp only [h64],
    fun d sPost ⟨a1, a2, a3, a4, a5⟩ => ⟨a1.trans (h32 _), a2.trans (hupk _), a3.trans (hupk _), a4.trans (hupk _), a5.trans (h64 _)⟩,
    fun m sPost ⟨a1, a2, a3, a4⟩ => ⟨a1.trans (h32 _), a2.trans (h8 _), a3.trans (hupk _), a4.trans (h64 _)⟩,
    fun m sPost ⟨a1, a2, a3⟩ => ⟨a1.trans (h16 _), a2.trans (h64 _), fun hMfb hPos => by
      have := a3 ((h16 _).trans hMfb) (by rw [h64]; exact hPos); unfold UserSecurity.mktIns at this ⊢; rwa [h64] at this⟩⟩

/-- Bridge from `LeanSVM.Verify.CpiPolicy` (via `Op23MatcherDerive.cpiPolicy_implies_agaveMatcherCpiLawRelaxed`)
    directly to `UserSecurity.AgaveMatcherCpiLaw`. -/
theorem cpiPolicy_implies_agaveMatcherCpiLaw (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (hPol : CpiPolicy progId hCpi) :
    UserSecurity.AgaveMatcherCpiLaw ⟨progId.w0, progId.w1, progId.w2, progId.w3⟩ UserSecurity.ACC_MEM_LO hCpi := by
  have hRel := Op23MatcherDerive.cpiPolicy_implies_agaveMatcherCpiLawRelaxed progId hCpi hPol
  intro matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s s'
    hCpiEq hSpLo hSpHi hSpReq hReq2 hPm hMpLo hMpHi hMcLo hMcHi hMpNeP hMcOwn hCall
  have hPm' : packedMeta &&& 3 = 1 ∨
      (packedMeta &&& 3 = 3 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr extraAcc).toNat ∧
        (AccountView.keyPtr extraAcc).toNat + 32 ≤ 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
        (AccountView.keyPtr lpPfl).toNat + 32 ≤ 2 ^ 64 ∧
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr extraAcc) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherCtx) ∧
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr lpPfl) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherCtx)) :=
    hPm.elim Or.inl fun ⟨h3, h1, h2, h4, h5, h6, h7⟩ =>
      Or.inr ⟨h3, h1, h2, h4, h5, readPubkey_ne_of_user h6, readPubkey_ne_of_user h7⟩
  have hMpNeP' : LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ≠ progId := fun heq =>
    hMpNeP (by
      have h0 := congrArg Pubkey.w0 heq; have h1 := congrArg Pubkey.w1 heq
      have h2 := congrArg Pubkey.w2 heq; have h3 := congrArg Pubkey.w3 heq
      simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
      exact ⟨h0, h1, h2, h3⟩)
  have ⟨hNeSpl, hSpLe, hSpDr, hSt, hAcc⟩ := hRel matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s s'
    hCpiEq hSpLo hSpHi hSpReq hReq2 hPm' hMpLo hMpHi hMcLo hMcHi hMpNeP' (readPubkey_eq_of_user hMcOwn) hCall
  refine ⟨fun heq => hNeSpl ?_, hSpLe, hSpDr, hSt, hAcc⟩
  have h0 := congrArg UserSecurity.Pubkey.w0 heq; have h1 := congrArg UserSecurity.Pubkey.w1 heq
  have h2 := congrArg UserSecurity.Pubkey.w2 heq; have h3 := congrArg UserSecurity.Pubkey.w3 heq
  simp only [LeanSVM.Verify.readPubkey, splTokenProgId, Pubkey.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

private theorem nonDup_of_marker (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hM : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker) :
    ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hS := hv.slotsValid j hj'; unfold ValidAccSlot at hS
  cases hD : ((txAccSpecs c metas signers)[j]'hj').isDup with
  | false => rfl
  | true =>
    simp only [hD, ↓reduceIte] at hS
    exact False.elim (hS.2 (hS.1.symm.trans hM))

private theorem accPtr_injective (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) :
    i = j := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hi' : i < (txAccSpecs c metas signers).length := hLenS ▸ hi
  have hj' : j < (txAccSpecs c metas signers).length := hLenS ▸ hj
  have hStrPos : ∀ k (hk : k < (txAccSpecs c metas signers).length), 8 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := by
    intro k hk
    have hS := hv.slotsValid k hk; unfold ValidAccSlot at hS
    cases hD : ((txAccSpecs c metas signers)[k]'hk).isDup with
    | true => unfold SerializedAccSpec.stride; simp [hD]
    | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hS
      have hBnd := accStride_bounds _ hS.2.2.2.2.2.2.2.2
      unfold SerializedAccSpec.stride; simp only [hD, Bool.false_eq_true, ↓reduceIte]; omega
  exact Classical.byContradiction fun hne => by
    have hD := hv.slots_disjoint hi' hj' hne
    have hSi := hStrPos i hi'; have hSj := hStrPos j hj'
    have hEqN := congrArg UInt64.toNat hEq
    rcases hD with d | d <;> omega

private theorem op23_matcher_extract_rel (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hPol : CpiPolicy df.percProgId hCpi) (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    let sPre0 := serializeTx c metas signers ix df.percProgId
    ∃ (h6Lt : 6 < metas.length) (mkts : List AccountView) (mcLen : UInt64),
      (∀ j (hj : j < metas.length), j < 6 → ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) ∧
      (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = DexOff.size.toNat ∧
      (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PflOff.size.toNat ∧
      (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = PflOff.size.toNat ∧
      mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId ∧
      (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ splTokenProgId ∧
      (metas[1]'(by omega)).key ≠ pKey ∧ (metas[3]'(by omega)).key ≠ pKey ∧
      (∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
        ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false ∧
        m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat) ∧
      (∀ m ∈ mkts, (sPre0.readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat) ∧
      (∀ a : UInt64, ACC_MEM_LO.toNat ≤ a.toNat →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) PflOff.size a →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) PflOff.size a →
        (∀ m ∈ mkts, ¬ UserSecurity.inSpan (AccountView.dataPtr m) MktOff.size a) →
        ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ a.toNat ∧
           a.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
        sPost.mem a = sPre0.mem a) ∧
      UserSecurity.DexMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) sPre0 sPost ∧
      UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) =
        UserSecurity.dexFiveSum sPre0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) ∧
      (∀ m ∈ mkts, UserSecurity.MktMetaEq (AccountView.dataPtr m) sPre0 sPost) ∧
      (∀ m ∈ mkts, UserSecurity.MktInsPres (AccountView.dataPtr m) sPre0 sPost) := by
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hSpEq : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).stackSp = (serializeTx c metas signers ix df.percProgId).stackSp := rfl
  have hMemW : (serializeTxWithCpi c metas signers ix df.percProgId hCpi).mem = (serializeTx c metas signers ix df.percProgId).mem := rfl
  obtain ⟨_, _, hR32, hR64, hUPk, hLPk, hD5, hDM, hMM, hMI⟩ := of_mem_eq hMemW
  have hMatcherLaw := cpiPolicy_implies_agaveMatcherCpiLaw df.percProgId hCpi hPol
  obtain ⟨n, k, dex, takerPfl, takerOwner, lpPfl, matcherProg, matcherCtx, afterMkts, ix0, progId0, mkts,
    hP0, hN1, hN2, hN3, hN4, hN5, hk1, hk8, hnk, hMktsLen, hSigT, hTNeL,
    hDexOwn, hDexLen, hDexMag, hTpOwn, hTpLen, hTpMag, hLpOwn, hLpLen, hLpMag,
    hTpDex, hLpDex, hTpOwnKey, hMcKey, hMpNeP, hMcOwn, hNd05, hMktReach, hMktValid, hBody⟩ :=
    UserSecurity.compiled_op23_tradeWithMatcher_spec_agave hMatcherLaw
      (by rw [hSpEq, hRes.1]; decide) (by rw [hSpEq, hRes.1]; decide) hCall
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hP0', hN1', hN2', hN3', hN4', hN5', _, _, _, _, hLpMcNZ, _, _, _⟩ :=
    T3.op23_requires_taker_signed_and_lp_matcher_nonzero hCall
  rw [hP0] at hP0'; cases hP0'; rw [hN1] at hN1'; cases hN1'; rw [hN2] at hN2'; cases hN2'
  rw [hN3] at hN3'; cases hN3'; rw [hN4] at hN4'; cases hN4'; rw [hN5] at hN5'; cases hN5'
  have hP0_0 := parseIxOnly_withCpi_iff c metas signers ix df.percProgId hCpi hP0
  have hProgInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB hP0_0
  have hProgEq := parseIxOnly_progId_eq c metas signers ix df.percProgId hB hP0_0
  have hv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hP0_v := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv
  rw [hP0_v] at hP0_0; cases hP0_0
  have hnNat : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = metas.length := by
    rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  have h6Lt : 6 < metas.length := by omega
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
    have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
  have hR0 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (serializeTx c metas signers ix df.percProgId) 0 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) := .zero
  have hR1 := UserSecurity.CursorReachableN.next hR0 (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hN1)
  have hR2 := UserSecurity.CursorReachableN.next hR1 (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hN2)
  have hR3 := UserSecurity.CursorReachableN.next hR2 (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hN3)
  have hR4 := UserSecurity.CursorReachableN.next hR3 (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hN4)
  have hR5 := UserSecurity.CursorReachableN.next hR4 (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hN5)
  have hIdxOfReach : ∀ (idx : Nat) (hidx : idx < metas.length) (a : AccountView),
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (serializeTx c metas signers ix df.percProgId) idx a →
      a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx := fun idx hidx a hr =>
    ChainOpFrames.cursorReachable_accPtr hv idx a (by rw [hLenS]; exact hidx) (hAcc0 ▸ hr)
  have hTpEq := hIdxOfReach 1 (by omega) _ hR1; have hToEq := hIdxOfReach 2 (by omega) _ hR2
  have hLpEq := hIdxOfReach 3 (by omega) _ hR3; have hMpEq := hIdxOfReach 4 (by omega) _ hR4
  have hMcEq := hIdxOfReach 5 (by omega) _ hR5
  have hND0 : ((txAccSpecs c metas signers)[0]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      ((congrFun hMemW (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)).symm.trans hNd05.1)
  have hND1 : ((txAccSpecs c metas signers)[1]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hTpEq]; exact (congrFun hMemW takerPfl).symm.trans hNd05.2.1)
  have hND2 : ((txAccSpecs c metas signers)[2]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hToEq]; exact (congrFun hMemW takerOwner).symm.trans hNd05.2.2.1)
  have hND3 : ((txAccSpecs c metas signers)[3]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hLpEq]; exact (congrFun hMemW lpPfl).symm.trans hNd05.2.2.2.1)
  have hND4 : ((txAccSpecs c metas signers)[4]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hMpEq]; exact (congrFun hMemW matcherProg).symm.trans hNd05.2.2.2.2.1)
  have hND5 : ((txAccSpecs c metas signers)[5]'(by rw [hLenS]; omega)).isDup = false :=
    nonDup_of_marker c metas signers ix df.percProgId hB (by omega)
      (by rw [← hMcEq]; exact (congrFun hMemW matcherCtx).symm.trans hNd05.2.2.2.2.2)
  have hND05All : ∀ j (hj : j < metas.length), j < 6 → ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
    intro j hj hj6
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hDSz  := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 ((hR64 _).symm.trans hDexLen)
  have hTpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 1) (by omega) hND1 ((hR64 _).symm.trans (hTpEq ▸ hTpLen))
  have hLpSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 ((hR64 _).symm.trans (hLpEq ▸ hLpLen))
  have hMcInfo := slotInfo c metas signers ix df.percProgId hB (j := 5) (by omega) hND5
  have hMpInfo := slotInfo c metas signers ix df.percProgId hB (j := 4) (by omega) hND4
  have hLpInfo := slotInfo c metas signers ix df.percProgId hB (j := 3) (by omega) hND3
  let mcLen : UInt64 := (serializeTx c metas signers ix df.percProgId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + ABI.accDataLenOffset)
  have hMcLenNat : mcLen.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).data.size :=
    (slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := 5) (by omega) hND5 rfl).symm
  have hDexVB : UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) DexOff.size :=
    serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := 0) (by omega) hND0 (by rw [hDSz]; decide)
  have hCombMc : ∀ d a, UserSecurity.CursorReachableN matcherCtx (serializeTxWithCpi c metas signers ix df.percProgId hCpi) d a →
      UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (serializeTx c metas signers ix df.percProgId) (5 + d) a := by
    intro d a hr; induction hr with | zero => exact hR5 | next _ hst ih => exact .next ih (nextCursor_withCpi_iff c metas signers ix df.percProgId hCpi hst)
  have ⟨hAfterReach, hAfterNd, hMktReachR⟩ := hMktReach (fun d a hd hr => by
    have hidx : 5 + d < metas.length := by omega
    rw [hIdxOfReach (5 + d) hidx a (hCombMc d a hr)]
    have hPtrN := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hidx))
    have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
    refine ⟨by omega, fun hM => ?_⟩
    have hnd := nonDup_of_marker c metas signers ix df.percProgId hB hidx hM
    have hIA := slotInfo c metas signers ix df.percProgId hB hidx hnd
    omega) hDexVB hProgInfo.1 hProgInfo.2.1
  have hMktIdx : ∀ m ∈ mkts, ∃ idx : Nat, ∃ hidx : idx < metas.length, 6 ≤ idx ∧
      ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false ∧
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx ∧ (c.acctOrEmpty (metas[idx]'hidx).key).data.size = MktOff.size.toNat := fun m hm => by
    obtain ⟨d, hd, hrm, hmLen, hmNd⟩ := hMktReachR m hm; have hidx : 5 + (d + 1) < metas.length := by omega
    have hEq := hIdxOfReach (5 + (d + 1)) hidx m (hCombMc (d + 1) m hrm)
    have hnd := nonDup_of_marker c metas signers ix df.percProgId hB hidx (by rw [← hEq]; exact hmNd)
    exact ⟨5 + (d + 1), hidx, by omega, hnd, hEq,
      slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hidx hnd ((hR64 _).symm.trans (hEq ▸ hmLen))⟩
  have hMktVB : ∀ m ∈ mkts, UserSecurity.ValidAccBuf m MktOff.size := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm
    exact serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hidx hnd (by rw [hSz]; decide)
  have ⟨hMktMetaPre, _⟩ := hMktValid hDexVB hProgInfo.1 hProgInfo.2.1 hMktVB
  have hSlotDataDisj : ∀ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length), i ≠ j →
      ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ (li lj : UInt64), li.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size → lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
        UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) li
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj := fun {i j} hi hj hij hndi hndj li lj hli hlj =>
    slot_disj_data_pair c metas signers ix df.percProgId hB hi hj hij hndi hndj hli hlj
  have hMcDisjData : ∀ {j : Nat} (hj : j < metas.length), j ≠ 5 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ (lj : UInt64), lj.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size →
      ∀ a, UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) lj a →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun {j} hj hj5 hndj lj hlj a ha => by
    rw [hMcEq]
    have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
    have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj hj5.symm hND5 hndj
    have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold UserSecurity.inSpan at ha; rw [hPD] at ha
    rcases hD with d | d <;> omega
  have hMpKeyB : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat ∧ (AccountView.keyPtr matcherProg).toNat + 32 < 2 ^ 64 := by
    rw [hMpEq, keyPtr_toNat (by omega)]; omega
  have hProgEqU : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi)
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) =
      ⟨df.percProgId.w0, df.percProgId.w1, df.percProgId.w2, df.percProgId.w3⟩ := by
    rw [hUPk]
    have h0 := congrArg Pubkey.w0 hProgEq; have h1 := congrArg Pubkey.w1 hProgEq
    have h2 := congrArg Pubkey.w2 hProgEq; have h3 := congrArg Pubkey.w3 hProgEq
    simp only [UserSecurity.readPubkey, UserSecurity.Pubkey.mk.injEq]
    exact ⟨h0, h1, h2, h3⟩
  have hExtraReq : 7 + k.toNat ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat →
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧
      (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
      (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) ∧
      UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := by
    intro h7k
    have hIdx6k : 5 + (k.toNat + 1) < metas.length := by omega
    have hAfEq := hIdxOfReach (5 + (k.toNat + 1)) hIdx6k afterMkts (hCombMc (k.toNat + 1) afterMkts hAfterReach)
    have hAfLo : UserSecurity.ACC_MEM_LO.toNat ≤ afterMkts.toNat := by
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      rw [hAfEq]; have := hv.accPtr_toNat (Nat.le_of_lt (hLenS ▸ hIdx6k)); omega
    have hNdAf := nonDup_of_marker c metas signers ix df.percProgId hB hIdx6k
      (by rw [← hAfEq]; exact hAfterNd h7k hAfLo)
    have hAfInfo := slotInfo c metas signers ix df.percProgId hB hIdx6k hNdAf
    have hAfK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr afterMkts).toNat ∧ (AccountView.keyPtr afterMkts).toNat + 32 < 2 ^ 64 := by
      rw [hAfEq, keyPtr_toNat (by omega)]; omega
    have hLpK : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧ (AccountView.keyPtr lpPfl).toNat + 32 < 2 ^ 64 := by
      rw [hLpEq, keyPtr_toNat (by omega)]; omega
    have hAfNeMc : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr afterMkts) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hAfEq, hMcEq, hAfInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers hIdx6k (by omega) (by omega) hNdAf hND5 hL
    have hLpNeMc : UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr lpPfl) ≠
        UserSecurity.readPubkey (serializeTxWithCpi c metas signers ix df.percProgId hCpi) (AccountView.keyPtr matcherCtx) := fun heq => by
      have hL := readPubkey_eq_of_user ((hUPk _).symm.trans (heq.trans (hUPk _)))
      rw [hLpEq, hMcEq, hLpInfo.2.2.2.1, hMcInfo.2.2.2.1] at hL
      exact txAccSpecs_nonDup_key_ne c metas signers (by omega) (by omega) (by decide) hND3 hND5 hL
    exact ⟨hAfK.1, hAfK.2, hLpK.1, hLpK.2, hAfNeMc, hLpNeMc⟩
  have hMktVL2 : ∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (AccountView.dataPtr m)
      (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; rw [hTpEq, hLpEq]
    exact vl2_of_eq c metas signers ix df.percProgId hB (by omega) hidx (by omega) (by omega)
      hND0 hnd hND1 hND3 hDSz hSz hTpSz hLpSz (by decide)
  have hMktRewLe : ∀ m ∈ mkts, ((serializeTx c metas signers ix df.percProgId).readU64 (AccountView.dataPtr m + MktOff.rewardBps)).toNat ≤ BPS_DEN.toNat := fun m hm => by
    obtain ⟨idx, hidx, _, hnd, rfl, hSz⟩ := hMktIdx m hm; obtain ⟨hMO, _, hMM, _⟩ := hMktMetaPre _ hm
    have hIm := slotInfo c metas signers ix df.percProgId hB hidx hnd
    cases hC : c.accts (metas[idx]'hidx).key with
    | none => have hEmp : (c.acctOrEmpty (metas[idx]'hidx).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
              rw [hSz] at hEmp; exact absurd hEmp (by decide)
    | some mA =>
      have hOr : c.acctOrEmpty (metas[idx]'hidx).key = mA := by unfold Chain.acctOrEmpty; rw [hC]
      have hOldSz : mA.data.size = MktOff.size.toNat := hOr ▸ hSz
      have hMagM : byteArrayReadU32 mA.data 0 = MAGIC_MARKET := by
        have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hidx hnd 0 (by rw [hOr, hOldSz]; decide)
        rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h.symm.trans ((hR32 _).symm.trans hMM)
      have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hidx hnd MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
      rw [h64]; exact hInv.2.2.2.2 _ mA hC (by rw [← hOr, ← hIm.2.2.2.2.1]; exact (readPubkey_eq_of_user ((hUPk _).symm.trans (hMO.trans (hUPk _)))).trans hProgEq) hOldSz hMagM
  obtain ⟨hMpNeSpl, hFrame, hDexMeta, _, _, hMktMeta, hFiveEq, _, _, _, _, _, _, hMktInsPres⟩ :=
    hBody mcLen (by rw [hMcEq]; exact hR64 _) hDexVB
      (by rw [hMcEq]; exact hMcInfo.1) (by rw [hMcEq, hMcLenNat]; exact hMcInfo.2.1)
      hMpKeyB.1 hMpKeyB.2 hProgInfo.1 hProgInfo.2.1 hProgEqU hExtraReq hMktVB hMktVL2
      (fun x hx y hy hxy => by
        obtain ⟨ix1, hix1, _, hnd1, rfl, hSz1⟩ := hMktIdx x hx; obtain ⟨ix2, hix2, _, hnd2, rfl, hSz2⟩ := hMktIdx y hy
        exact hSlotDataDisj hix1 hix2 (fun h => hxy (by subst h; rfl)) hnd1 hnd2 MktOff.size MktOff.size (by rw [hSz1]; exact Nat.le_refl _) (by rw [hSz2]; exact Nat.le_refl _))
      (hMcDisjData (j := 0) (by omega) (by decide) hND0 DexOff.size (by rw [hDSz]; exact Nat.le_refl _))
      (by rw [hTpEq]; exact hMcDisjData (j := 1) (by omega) (by decide) hND1 PflOff.size (by rw [hTpSz]; exact Nat.le_refl _))
      (by rw [hLpEq]; exact hMcDisjData (j := 3) (by omega) (by decide) hND3 PflOff.size (by rw [hLpSz]; exact Nat.le_refl _))
      (fun m hm => by
        obtain ⟨idx, hidx, hge6, hnd, rfl, hSz⟩ := hMktIdx m hm
        exact hMcDisjData hidx (by omega) hnd MktOff.size (by rw [hSz]; exact Nat.le_refl _))
      (fun m hm => by rw [hR64]; exact hMktRewLe m hm)
  have hMcOwn0 := readPubkey_eq_of_user ((hUPk _).symm.trans (hMcOwn.trans (hUPk _)))
  have hMcOwnerNePerc : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ df.percProgId := fun hEq =>
    readPubkey_ne_of_user (fun h => hMpNeP ((hUPk _).trans (h.trans (hUPk _).symm))) <|
      hMcOwn0.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hProgEq.symm))
  have hMcOwnerNeSpl : (c.acctOrEmpty (metas[5]'(by omega)).key).owner ≠ splTokenProgId := fun hEq => hMpNeSpl <| by
    rw [hUPk]
    have hK : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.keyPtr matcherProg) = splTokenProgId :=
      hMcOwn0.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans hEq)
    have : ∀ k : Pubkey, k = splTokenProgId → (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey) = UserSecurity.splTokenProgId := by rintro _ rfl; rfl
    exact this _ hK
  have hTpNeP : (metas[1]'(by omega)).key ≠ pKey := fun hkj => by
    obtain ⟨pA, hPEq, _, hPSz0, _, _, hPOwner, _, _⟩ := hInv.2.1
    have hOr : c.acctOrEmpty (metas[1]'(by omega)).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
    have hI2 := slotInfo c metas signers ix df.percProgId hB (j := 2) (by omega) hND2
    have hO56 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 1) (by omega) hND1 PflOff.owner.toNat (by rw [hOr, hPSz0]; decide)
    rw [hOr] at hO56
    have hEqU : (metas[2]'(by omega)).key = u := by
      rw [← hI2.2.2.2.1, ← hToEq, readPubkey_eq_of_user ((hUPk _).symm.trans (hTpOwnKey.trans (hUPk _))), hTpEq]
      simpa [UInt64.ofNat_toNat] using hO56.trans hPOwner
    exact hNotSig (hEqU ▸ hI2.2.2.2.2.2.2.2.1.mp (by rw [← hToEq, ← congrFun hMemW]; exact hSigT))
  have hLpNeP : (metas[3]'(by omega)).key ≠ pKey := fun hkj => by
    obtain ⟨pA, hPEq, _, hPSz0, _, _, _, hPMc0, _⟩ := hInv.2.1
    have hOr : c.acctOrEmpty (metas[3]'(by omega)).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
    have hM112 := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB (j := 3) (by omega) hND3 PflOff.matcherCtx.toNat (by rw [hOr, hPSz0]; decide)
    rw [hOr] at hM112
    exact hLpMcNZ (by rw [hLPk, hLpEq]; simpa [UInt64.ofNat_toNat] using hM112.trans hPMc0)
  exact ⟨h6Lt, mkts, mcLen, hND05All, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMcOwnerNeSpl, hTpNeP, hLpNeP, hMktIdx, hMktRewLe,
    fun a hLo h0 h1 h3 hM h5 => (hFrame a hLo h0 (by rw [hTpEq]; exact h1) (by rw [hLpEq]; exact h3) hM (by rw [hMcEq]; exact h5)).trans (congrFun hMemW a),
    hDM _ _ hDexMeta, hFiveEq.trans (hD5 _), fun m hm => hMM _ _ (hMktMeta m hm), fun m hm => hMI _ _ (hMktInsPres m hm)⟩

/-- Op 23 (`TradeWithMatcher`) discharge under ANY external matcher `hCpi` satisfying `CpiPolicy df.percProgId hCpi`
    — ZERO `hMatcherLaw`, ZERO `hNoDup`! -/
theorem targetTx_op23_matcher_ok
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hPol : CpiPolicy df.percProgId hCpi) (hNotSig : u ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre0 := serializeTx c metas signers ix df.percProgId
  obtain ⟨h6Lt, mkts, mcLen, hND05, hDSz, hTpSz, hLpSz, hMcLenNat, hMcOwnerNePerc, hMcOwnerNeSpl,
    hTpNeP, hLpNeP, hMktIdx, hMktRewLe, hFrame, hDexMeta, hFiveEq, hMktMeta, hMktInsPres⟩ :=
    op23_matcher_extract_rel df c metas signers ix hCpi sPost hPol hNotSig hB hInv hCall
  have hMktMemInfo : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => by
    obtain ⟨idx, hidx, _, hnd, hEq, hSz⟩ := hMktIdx _ hm
    have hji : j = idx := accPtr_injective c metas signers ix df.percProgId hB hj hidx hEq
    subst hji; exact ⟨hnd, hSz⟩
  have hMktMemSz : ∀ j (hj : j < metas.length), accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts →
      (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hm => (hMktMemInfo j hj hm).2
  have hFrameOf : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ k' (hk' : k' < metas.length) (len : UInt64), len.toNat ≤ (c.acctOrEmpty (metas[k']'hk').key).data.size →
        (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
        ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k')) len x) →
      ¬ ((accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 72 ≤ x.toNat ∧
         x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5).toNat + 88 + mcLen.toNat + 10240) →
      sPost.mem x = sPre0.mem x := fun x hLo hOut hNotMc =>
    hFrame x hLo (hOut 0 (by omega) DexOff.size (by rw [hDSz]; exact Nat.le_refl _) (Or.inl rfl))
      (hOut 1 (by omega) PflOff.size (by rw [hTpSz]; exact Nat.le_refl _) (Or.inr (Or.inl rfl)))
      (hOut 3 (by omega) PflOff.size (by rw [hLpSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inl rfl))))
      (fun m hm => by obtain ⟨idx, hidx, _, _, rfl, hSz⟩ := hMktIdx m hm; exact hOut idx hidx MktOff.size (by rw [hSz]; exact Nat.le_refl _) (Or.inr (Or.inr (Or.inr hm))))
      hNotMc
  have hTagNonDup : ∀ k' (hk' : k' < metas.length),
      (k' = 0 ∨ k' = 1 ∨ k' = 3 ∨ accPtr ACC_MEM_LO (txAccSpecs c metas signers) k' ∈ mkts) →
      ((txAccSpecs c metas signers)[k']'(by rw [txAccSpecs_length]; exact hk')).isDup = false := fun k' hk' hTag => by
    rcases hTag with rfl | rfl | rfl | hm
    · exact hND05 0 hk' (by decide)
    · exact hND05 1 hk' (by decide)
    · exact hND05 3 hk' (by decide)
    · exact (hMktMemInfo k' hk' hm).1
  have hOwnUnch : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre0.mem x :=
    fun j hj hndj x hx => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
      have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
      have hP40 := ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
      refine hFrameOf x (hNB.1 x (Or.inl hx)).1 (fun k' hk' len hfit hTag => ?_) ?_
      · have h := slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inl hx) 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        rwa [u64_add_0] at h
      · by_cases hj5 : j = 5
        · subst hj5; unfold inSpanNat at hx; rw [show accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 + 40 = AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) from rfl, hP40] at hx; omega
        · have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
          have hBnd := hNB.1 x (Or.inl hx); have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          rcases hD with d | d <;> omega
  have hHdrUnch : ∀ (j : Nat) (hj : j < metas.length), j ≠ 5 →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre0.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre0.mem x) :=
    fun j hj hj5 hndj => by
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm hj5) (hND05 5 (by omega) (by decide)) hndj
      refine ⟨hOwnUnch j hj hndj, fun x hx => hFrameOf x (hNB.1 x (Or.inr hx)).1 (fun k' hk' len hfit hTag => ?_) ?_⟩
      · have h := slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hk' hndj (hTagNonDup k' hk' hTag) (Or.inr hx) 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        rwa [u64_add_0] at h
      · have hBnd := hNB.1 x (Or.inr hx); have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rcases hD with d | d <;> omega
  have hUnchSlot : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 → accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre0.mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre0.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x → sPost.mem x = sPre0.mem x) :=
    fun j hj hndj h0 h1 h3 h5 hNM => by
      have ⟨hO, hL⟩ := hHdrUnch j hj h5 hndj; have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hndj
      have hD := serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB (i := 5) (j := j) (by omega) hj (Ne.symm h5) (hND05 5 (by omega) (by decide)) hndj
      refine ⟨hO, hL, fun x hx => hFrameOf x (hNB.2 x hx).1 (fun k' hk' len hfit hTag => ?_) ?_⟩
      · have hne : j ≠ k' := fun h => by subst h; rcases hTag with rfl | rfl | rfl | hm <;> contradiction
        have h := slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hk' hne hndj (hTagNonDup k' hk' hTag) hx 0 len (by have : (0 : UInt64).toNat = 0 := rfl; omega)
        rwa [u64_add_0] at h
      · have hBnd := hNB.2 x hx; have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        rcases hD with d | d <;> omega
  have hUnchOf : ∀ (k' : Pubkey),
      (∀ old, c.accts k' = some old → ∀ j (hj : j < metas.length), (metas[j]'hj).key = k' →
        j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 5 ∧ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∉ mkts) →
      ∀ old, c.accts k' = some old → ∃ a', (commitTx c metas signers sPost).accts k' = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k' hNM old hOld => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k' old hB hOld fun j hj hkj hndj => by
      have ⟨h0, h1, h3, h5, hm⟩ := hNM old hOld j hj hkj; have ⟨a1, a2, a3⟩ := hUnchSlot j hj hndj h0 h1 h3 h5 hm
      exact ⟨a1, a2, fun x hx => a3 x (by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hx)⟩
    exact ⟨a', hA', hO, hD⟩
  have hUnchBySizeOwner : ∀ (k' : Pubkey) (old : ChainAcct), c.accts k' = some old →
      old.owner ≠ (c.acctOrEmpty (metas[5]'(by omega)).key).owner →
      old.data.size ≠ DexOff.size.toNat → old.data.size ≠ PflOff.size.toNat → old.data.size ≠ MktOff.size.toNat →
      ∃ a', (commitTx c metas signers sPost).accts k' = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data :=
    fun k' old hOld hOwnNe hNeD hNeP hNeM => hUnchOf k' (fun old' hOld' j hj hkj => by
      rw [hOld] at hOld'; cases hOld'; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      exact ⟨fun h => hNeD (by subst h; rwa [hOr] at hDSz), fun h => hNeP (by subst h; rwa [hOr] at hTpSz),
        fun h => hNeP (by subst h; rwa [hOr] at hLpSz), fun h => hOwnNe (by subst h; rw [hOr]),
        fun hm => hNeM (by have := hMktMemSz j hj hm; rwa [hOr] at this)⟩) old hOld
  have hVaultUnch : ∀ vA, c.accts df.vaultTokKey = some vA →
      ∃ vA', (commitTx c metas signers sPost).accts df.vaultTokKey = some vA' ∧ vA'.owner = vA.owner ∧ vA'.data = vA.data := fun vA hV => by
    obtain ⟨_, vA0, _, _, hV0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hInv.1; rw [hV0] at hV; cases hV
    exact hUnchBySizeOwner df.vaultTokKey vA hV0 (by rw [hVI0.1]; exact hMcOwnerNeSpl.symm)
      (by rw [hVI0.2.1]; decide) (by rw [hVI0.2.1]; decide) (by rw [hVI0.2.1]; decide)
  have hDex' : ChainDexConserved df (commitTx c metas signers sPost) := by
    by_cases hD0 : (metas[0]'(by omega)).key = df.dexKey
    · exact commitTx_dex_conserved_of_fiveSum_eq df c metas signers ix sPost hB hInv.1 (fun vA hV => by
        obtain ⟨_, vA0, _, _, hV0, _, _, _, _, hVI0, _, _, _, _, _⟩ := hInv.1; rw [hV0] at hV; cases hV
        obtain ⟨vA', hV', hVO, hVD⟩ := hVaultUnch vA hV0
        exact ⟨vA', hV', ⟨hVO.trans hVI0.1, by rw [hVD]; exact hVI0.2.1, by unfold ChainAcct.splState; rw [hVD]; exact hVI0.2.2⟩,
          by unfold ChainAcct.splOwner; rw [hVD], by unfold ChainAcct.splDelegateOpt; rw [hVD],
          by unfold ChainAcct.splIsNative; rw [hVD], by unfold ChainAcct.splAmount; rw [hVD]; exact Nat.le_refl _⟩)
        fun j hj hkj hndj _ => by
          have hj0 : j = 0 := Classical.byContradiction fun hne =>
            txAccSpecs_nonDup_key_ne c metas signers hj (by omega) hne hndj (hND05 0 (by omega) (by decide)) (hkj.trans hD0.symm)
          subst hj0; have ⟨hO, hL⟩ := hHdrUnch 0 hj (by decide) hndj; exact ⟨hO, hL, hDexMeta, hFiveEq⟩
    · exact chainDex_of_unchanged hInv.1 (hUnchOf df.dexKey fun old hOld j hj hkj => by
        obtain ⟨dA, _, _, hDEq, _, hDOwn, hDSz0, _⟩ := hInv.1; rw [hDEq] at hOld; cases hOld
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hDEq]
        exact ⟨fun h => hD0 (by subst h; exact hkj), fun h => by subst h; rw [hOr, hDSz0] at hTpSz; exact absurd hTpSz (by decide),
          fun h => by subst h; rw [hOr, hDSz0] at hLpSz; exact absurd hLpSz (by decide),
          fun h => hMcOwnerNePerc (by subst h; rw [hOr]; exact hDOwn),
          fun hm => by have := hMktMemSz j hj hm; rw [hOr, hDSz0] at this; exact absurd this (by decide)⟩) hVaultUnch
  have ⟨hUsr', hCapLe⟩ := chainIdleUser_of_unchanged hInv.2.1 (hUnchOf pKey fun old hOld j hj hkj => by
    obtain ⟨pA, hPEq, hPOwn, hPSz0, _⟩ := hInv.2.1; rw [hPEq] at hOld; cases hOld
    have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hPEq]
    exact ⟨fun h => by subst h; rw [hOr, hPSz0] at hDSz; exact absurd hDSz (by decide),
      fun h => hTpNeP (by subst h; exact hkj), fun h => hLpNeP (by subst h; exact hkj),
      fun h => hMcOwnerNePerc (by subst h; rw [hOr]; exact hPOwn),
      fun hm => by have := hMktMemSz j hj hm; rw [hOr, hPSz0] at this; exact absurd this (by decide)⟩)
  have ⟨hMkt', hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
      chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
        chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
    by_cases hHit : ∃ jm, ∃ hjm : jm < metas.length, (metas[jm]'hjm).key = mKey ∧ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∈ mkts
    · obtain ⟨jm, hjm, hHitM, hInM⟩ := hHit
      have hndJm := (hMktMemInfo jm hjm hInM).1
      have hJmNe5 : jm ≠ 5 := by
        obtain ⟨idx, hidx, hge6, _, hEq, _⟩ := hMktIdx _ hInM
        have := accPtr_injective c metas signers ix df.percProgId hB hjm hidx hEq; omega
      obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, hMFb, _, hMShPos⟩ := hInv.2.2.1
      have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
      have hPreFb : sPre0.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) = 0 := by
        have h := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hjm hndJm MktOff.maxFrontBps.toNat (by rw [hOrM, hMSz0]; decide)
        rw [hOrM, show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl] at h; exact h.trans hMFb
      have hPreShPos : 0 < (sPre0.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat := by
        have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndJm MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
        rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at h; rw [h]; exact hMShPos
      have hMP := hMktInsPres _ hInM
      exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv.2.2.1 hjm hHitM hndJm (hHdrUnch jm hjm hJmNe5 hndJm) (hMktMeta _ hInM) hMP.1
        (by rw [hMP.2.1]; exact Nat.mul_le_mul_right _ (hMP.2.2 hPreFb hPreShPos)) (fun _ => by rw [hMP.2.1]; exact hPreShPos)
    · exact chainMktIns_of_unchanged hInv.2.2.1 (hUnchOf mKey fun old hOld j hj hkj => by
        obtain ⟨mA, hMEq, hMOwn, hMSz0, _⟩ := hInv.2.2.1; rw [hMEq] at hOld; cases hOld
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hMEq]
        exact ⟨fun h => by subst h; rw [hOr, hMSz0] at hDSz; exact absurd hDSz (by decide),
          fun h => by subst h; rw [hOr, hMSz0] at hTpSz; exact absurd hTpSz (by decide),
          fun h => by subst h; rw [hOr, hMSz0] at hLpSz; exact absurd hLpSz (by decide),
          fun h => hMcOwnerNePerc (by subst h; rw [hOr]; exact hMOwn), fun hm => hHit ⟨j, hj, hkj, hm⟩⟩)
  have ⟨hRec', hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hInv.2.2.2.1 fun rA hREq => by
    obtain ⟨rA0, hR0, hROwn, hRSz0, _⟩ := hInv.2.2.2.1; rw [hR0] at hREq; cases hREq
    exact hUnchBySizeOwner rKey rA hR0 (by rw [hROwn]; exact hMcOwnerNePerc.symm)
      (by rw [hRSz0]; decide) (by rw [hRSz0]; decide) (by rw [hRSz0]; decide)
  have hRew' : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hInv.2.2.2.2 fun k' j hj hkj hndj _ hOwn' hSz' hMag' => by
      by_cases hInM : accPtr ACC_MEM_LO (txAccSpecs c metas signers) j ∈ mkts
      · have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
        have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have hLenN : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = MktOff.size.toNat := by
          unfold readChainAcctFromSlot at hSz'; dsimp only at hSz'; rwa [readByteArray_size] at hSz'
        have hRPost : byteArrayReadU64 (readChainAcctFromSlot sPost k' (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k').executable).data MktOff.rewardBps.toNat =
            sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps) := by
          unfold readChainAcctFromSlot; dsimp only
          simpa [UInt64.ofNat_toNat] using byteArrayReadU64_readByteArray sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
            (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat MktOff.rewardBps.toNat
            (by rw [hLenN]; decide) (by rw [hPD]; have : MktOff.rewardBps.toNat = 352 := rfl; omega)
        rw [hRPost, (hMktMeta _ hInM).2.2.2]; exact hMktRewLe _ hInM
      · have h5 : j ≠ 5 := fun h => by
          subst h; have hI := slotInfo c metas signers ix df.percProgId hB hj hndj
          have hP40 := ownerPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5) (by omega)
          have hO := hOwnUnch 5 hj hndj
          have hEqO : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)) = (c.acctOrEmpty (metas[5]'hj).key).owner :=
            (readPubkey_eq_of_mem_agree (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5))
              (by rw [hP40]; omega) (by rw [hP40]; omega) fun x _ hx => hO x hx).trans hI.2.2.2.2.1
          exact hMcOwnerNePerc (hEqO.symm.trans hOwn')
        have ⟨_, hL⟩ := hHdrUnch j hj h5 hndj
        have h0 : j ≠ 0 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hndj hL (by rw [hDSz]; decide) hSz'
        have h1 : j ≠ 1 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hndj hL (by rw [hTpSz]; decide) hSz'
        have h3 : j ≠ 3 := fun h => by subst h; exact slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hndj hL (by rw [hLpSz]; decide) hSz'
        have ⟨a1, a2, a3⟩ := hUnchSlot j hj hndj h0 h1 h3 h5 hInM
        exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hInv.2.2.2.2 k' j hj hkj hndj
          ⟨a1, a2, fun x hx => a3 x (by rw [hkj]; exact hx)⟩ hOwn' hSz' hMag'
  exact ⟨⟨hDex', hUsr', hMkt', hRec', hRew'⟩, hCapLe, hNav, hRecShEq⟩

/-! SECTION 7: `PercolatorBoundedStep` / `PercolatorBoundedTrace` (ZERO `hPosShares`!) & Z1 TYPES -/

/-- **Mainnet Account-Database step with ZERO `hPosShares`, ZERO `hMatcherLaw`, and ZERO `hNoDup`!**
    Covers all 5 mainnet transitions (`tick`, `externalTx`, `targetTx`, `inboundCpi`, `matcherTx`),
    without any market-specific `mKey` or `hPosShares` hypothesis! -/
inductive PercolatorBoundedStep
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) : Chain → Chain → Prop where
  | tick {c c' : Chain} (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c c'
  | externalTx {c c' : Chain}
      (hProgOwned : ∀ k a, c.accts k = some a → a.owner = df.percProgId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c'.accts k = some { a with lamports := lam' })
      (hNoFakeProg : ∀ k a', (∀ a, c.accts k = some a → a.owner ≠ df.percProgId) →
        c'.accts k = some a' → a'.owner = df.percProgId → ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ k a, c.accts k = some a → a.isInitSplTokenV1 →
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
        ∃ a', c'.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧ a'.splIsNative = a.splIsNative ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c.slot.toNat ≤ c'.slot.toNat) :
      PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c c'
  | targetTx {c : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ tcb.isOffCurve k)
      (hBounds : AgaveTxBounds c metas signers ix) :
      PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c (executeChainTxn c df.percProgId Program.dispatch metas signers ix)
  | inboundCpi {c : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hBounds : AgaveTxBounds c metas signers ix) :
      PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c (executeChainTxn c df.percProgId Program.dispatch metas signers ix)
  | matcherTx {c : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicy df.percProgId hCpi)
      (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hBounds : AgaveTxBounds c metas signers ix) :
      PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c (executeChainTxnWithCpi c df.percProgId Program.dispatch metas signers ix hCpi)

/-- Every `PercolatorBoundedStep` embeds into `LeanSVM.Verify.ExtendedChainStep`. -/
theorem PercolatorBoundedStep.toExtendedChainStep
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c c' : Chain}
    (h : PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c c') :
    ExtendedChainStep df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c c' := by
  cases h with
  | tick hSlot hAccts => exact ExtendedChainStep.tick hSlot hAccts
  | externalTx hProg hNoFake hSpl hSlot =>
      exact ExtendedChainStep.externalTx hProg (fun k a' hNone => hNoFake k a' (fun _ h => by rw [hNone] at h; cases h))
        (fun k a hA hI hO hD => let ⟨a', h1, h2, h3, h4, h5, h6, _, h7⟩ := hSpl k a hA hI hO hD; ⟨a', h1, h2, h3, h4, h5, h6, h7⟩) hSlot
  | targetTx metas signers ix hSign _ =>
      rw [← executeChainTxnWithCpi_default]
      exact ExtendedChainStep.targetTx _ metas signers ix defaultCpiHandler (defaultCpiHandler_satisfies_cpiPolicy df.percProgId) hSign
  | inboundCpi metas signers ix hSign _ =>
      rw [← executeChainTxnWithCpi_default]
      exact ExtendedChainStep.inboundCpi _ metas signers ix defaultCpiHandler (defaultCpiHandler_satisfies_cpiPolicy df.percProgId) hSign
  | matcherTx metas signers ix hCpi hPol _ hSign _ => exact ExtendedChainStep.inboundCpi _ metas signers ix hCpi hPol hSign

/-- Multi-transaction trace over `PercolatorBoundedStep` (ZERO `hPosShares`!). -/
inductive PercolatorBoundedTrace
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) : Chain → Chain → Prop where
  | refl (c : Chain) : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c c
  | step {c₀ c₁ c₂ : Chain}
      (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ c₁)
      (hStep : PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c₁ c₂) :
      PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ c₂

/-- Every `PercolatorBoundedTrace` embeds into `LeanSVM.Verify.ExtendedChainTrace`. -/
theorem PercolatorBoundedTrace.toExtendedChainTrace
    {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {c₀ cₙ : Chain}
    (h : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    ExtendedChainTrace df.percProgId Program.dispatch tcb.isOffCurve (fun k => k = df.vaultPdaKey) allowedSigners allowedInboundPdas c₀ cₙ := by
  induction h with | refl => exact ExtendedChainTrace.refl _ | step _ hStep ih => exact ExtendedChainTrace.step ih hStep.toExtendedChainStep

/-- Exact set of immutable market birth-parameter byte offsets inside a `Market` account (416 B). -/
def MktBirthParamOff (i : Nat) : Prop :=
  (0 ≤ i ∧ i < 4) ∨ (6 ≤ i ∧ i < 112) ∨ (136 ≤ i ∧ i < 152) ∨
  (160 ≤ i ∧ i < 216) ∨ (344 ≤ i ∧ i < 360) ∨ (368 ≤ i ∧ i < 408)

/-- Predicate: `a` is an initialized `Percolator` `Market` account on `Chain`. -/
def ChainIsInitMarket (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_MARKET

/-- Z1 birth-parameter immutability over `PercolatorBoundedTrace` via `frozenFields_preserved_over_extendedChainTrace`. -/
theorem percolator_boundedTrace_z1_birth_params_immutable
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey : Pubkey)
    (hHandlerFrozen : ∀ c metas signers ix hCpi sPost a,
      c.accts mKey = some a → ChainIsInitMarket df.percProgId a → CpiPolicy df.percProgId hCpi →
      ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers →
      Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix df.percProgId hCpi) = .ok () sPost →
      ∃ a', (commitTx c metas signers sPost).accts mKey = some a' ∧ ChainIsInitMarket df.percProgId a' ∧
        (∀ i, MktBirthParamOff i → byteArrayRead a'.data i = byteArrayRead a.data i))
    {c₀ cₙ : Chain} {a₀ : ChainAcct}
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts mKey = some a₀) (hStartInit : ChainIsInitMarket df.percProgId a₀) :
    ∃ aₙ, cₙ.accts mKey = some aₙ ∧ ChainIsInitMarket df.percProgId aₙ ∧
      (∀ i, MktBirthParamOff i → byteArrayRead aₙ.data i = byteArrayRead a₀.data i) ∧
      LeanSVM.Verify.byteArrayReadU16 aₙ.data MktOff.maxFrontBps.toNat =
        LeanSVM.Verify.byteArrayReadU16 a₀.data MktOff.maxFrontBps.toNat := by
  obtain ⟨aₙ, hGetN, hInitN, hBytesN⟩ :=
    frozenFields_preserved_over_extendedChainTrace mKey MktBirthParamOff (ChainIsInitMarket df.percProgId)
      (fun _ h => h.1) (fun _ _ h => h) hHandlerFrozen hTr.toExtendedChainTrace hStart hStartInit
  refine ⟨aₙ, hGetN, hInitN, hBytesN, ?_⟩
  unfold LeanSVM.Verify.byteArrayReadU16
  rw [show MktOff.maxFrontBps.toNat = 6 from rfl,
    hBytesN 6 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
    hBytesN 7 (Or.inr (Or.inl ⟨by decide, by decide⟩))]

end Percolator.Verify.ChainBridge
