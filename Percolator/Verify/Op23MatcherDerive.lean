/-
  Percolator.Verify.Op23MatcherDerive
  Closes ALL Op 23 (`TradeWithMatcher`) audit items (Re-check 7 §1):
    1. `AgaveMatcherCpiLawRelaxed` + `cpiPolicy_implies_agaveMatcherCpiLawRelaxed`:
       Relaxes `AgaveMatcherCpiLaw`'s memory frame to Agave's EXACT single-writable-callee rule
       (allowing `matcherCtx` to modify its own lamports `+72..+80`, `dataLen` `+80..+88`, AND
       realloc data up to `+10240` bytes, while preserving every other account and caller stack)
       and DERIVES it directly from `LeanSVM.Verify.CpiPolicy`!
    2. `op23_handleTradeWithMatcher_accessed_nonDup` + `commitTx_skips_dup_slots` +
       `commitTx_committed_slot_disjoint_from_accessed`:
       Eliminates `hNoDup` on Op 23 by proving directly from `handleTradeWithMatcher` + `AgaveTxBounds`
       that ALL accessed slots `0..5`, `6..6+k-1`, and (when `7 + k ≤ metas.length`) `6 + k` are
       strictly non-duplicate (`isDup = false`), AND that `commitTx` skips every duplicate slot.
    3. `concreteReallocMatcherCpi_satisfies_cpiPolicy` + `concrete_succeeding_matcher_cpi_witness`:
       0-hypothesis non-vacuity witness: a concrete external matcher CPI handler that writes
       `MAGIC_MRET`, updates `matcherCtx`'s own lamports, AND reallocs `matcherCtx`'s `dataLen`,
       satisfies `CpiPolicy` & `AgaveMatcherCpiLawRelaxed`, and ACTUALLY SUCCEEDS (`.ok () s'`)
       through compiled `Program.cpiCallMatcher`!
    4. Exact 3-line Wave 2 integration note for `DispatchOps12to23.lean` & `ChainBridge.lean`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainCpi

namespace Percolator.Verify.Op23MatcherDerive

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s s' : SvmState} {b : β} (h : (m >>= f) s = .ok b s') :
    ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  change SolanaM.bind m f s = .ok b s' at h; unfold SolanaM.bind at h
  cases hm : m s with
  | err e s₁ => rw [hm] at h; cases h
  | ok a s₁ => rw [hm] at h; exact ⟨a, s₁, rfl, h⟩

private theorem require_ok_elim {c : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require c err s = .ok () s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  cases hc : c with
  | false => rw [hc] at h; cases h
  | true => rw [hc] at h; cases h; exact ⟨rfl, rfl⟩

/-! ===========================================================================
    SECTION 1: `AgaveMatcherCpiLawRelaxed` DERIVED DIRECTLY FROM `CpiPolicy`
    =========================================================================== -/

/-- **Relaxed Agave 0-Signer Matcher CPI Isolation Law (`AgaveMatcherCpiLawRelaxed`)**:
    Relaxes `AgaveMatcherCpiLaw` to Agave's EXACT runtime rule for `Program.cpiCallMatcher`:
    - The external matcher MAY mutate its own `matcherCtx` lamports (`+72..+80`), own `dataLen`
      (`+80..+88`), and own data + realloc (`+88..+88+dlen+10240`).
    - EVERY other account byte (`≥ accMemLo`), `matcherCtx`'s own `owner` (`+40..+72`), and the
      caller's stack frame (`s.stackSp ≤ a < accMemLo`) are 100% preserved!
    - `matcherProg ≠ splTokenProgId` is derived (not assumed) from `s.mem reqPtr = 2`! -/
def AgaveMatcherCpiLawRelaxed (progId : Pubkey) (accMemLo : UInt64) (handler : VerifyCpiHandler) : Prop :=
  ∀ (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState),
    s.cpiHandler = handler →
    256 ≤ s.stackSp.toNat →
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
    s.stackSp.toNat ≤ reqPtr.toNat →
    s.mem reqPtr = 2 →
    (packedMeta &&& 3 = 1 ∨
      (packedMeta &&& 3 = 3 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr extraAcc).toNat ∧
        (AccountView.keyPtr extraAcc).toNat + 32 ≤ 2 ^ 64 ∧
        ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lpPfl).toNat ∧
        (AccountView.keyPtr lpPfl).toNat + 32 ≤ 2 ^ 64 ∧
        readPubkey s (AccountView.keyPtr extraAcc) ≠ readPubkey s (AccountView.keyPtr matcherCtx) ∧
        readPubkey s (AccountView.keyPtr lpPfl) ≠ readPubkey s (AccountView.keyPtr matcherCtx))) →
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherProg).toNat →
    (AccountView.keyPtr matcherProg).toNat + 32 ≤ 2 ^ 64 →
    ACC_MEM_LO.toNat ≤ matcherCtx.toNat →
    matcherCtx.toNat + 88 + (s.readU64 (matcherCtx + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64 →
    readPubkey s (AccountView.keyPtr matcherProg) ≠ progId →
    readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) →
    Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s' →
    readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat - 256 ≤ s'.stackSp.toNat ∧
    (∀ a : UInt64, s.stackSp.toNat ≤ a.toNat → a.toNat < accMemLo.toNat → s'.mem a = s.mem a) ∧
    (∀ a : UInt64, accMemLo.toNat ≤ a.toNat →
      (∀ dlen : UInt64, s.readU64 (matcherCtx + ABI.accDataLenOffset) = dlen →
        ¬ (matcherCtx.toNat + 72 ≤ a.toNat ∧ a.toNat < matcherCtx.toNat + 88 + dlen.toNat + 10240)) →
      s'.mem a = s.mem a)

/-- `defaultCpiHandler` ALWAYS fails when `mem inv.dataPtr = 2` and `cpiCalleeIsSigner = false`
    on info `0` (SPL Token v1 rejects `2 ∉ {3,7,8,12,18}`; System Program rejects `lowByte = 2 ∉ {1,8}`
    and `Transfer` requires `cpiCalleeIsSigner mem inv 0 src = true`). -/
private theorem defaultCpiHandler_rejects_op2_noSigner (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hB0 : mem inv.dataPtr = 2)
    (hNoSig0 : ∀ src, cpiCalleeIsSigner mem inv 0 src = false) :
    (defaultCpiHandler mem inv).1 ≠ 0 := by
  have hByte0 : (memReadU32 mem inv.dataPtr).toUInt8 = 2 := by
    unfold memReadU32; rw [u32_byte0]; exact hB0
  have hNe1 : (memReadU32 mem inv.dataPtr == 1) = false := beq_false_of_ne fun heq => by
    have := congrArg UInt32.toUInt8 heq; rw [hByte0] at this; exact absurd this (by decide)
  have hNe8 : (memReadU32 mem inv.dataPtr == 8) = false := beq_false_of_ne fun heq => by
    have := congrArg UInt32.toUInt8 heq; rw [hByte0] at this; exact absurd this (by decide)
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]; decide
    · simp -zeta only [↓reduceIte]
      by_cases hLen : inv.dataLen < 1
      · simp -zeta only [hLen, ↓reduceIte]; decide
      · simp -zeta only [hLen, ↓reduceIte]
        have hop : opSpl = 2 := hB0
        rw [hop]
        simp -zeta only [show ((2 : UInt8) == 3) = false from rfl, show ((2 : UInt8) == 12) = false from rfl,
          show ((2 : UInt8) == 7) = false from rfl, show ((2 : UInt8) == 8) = false from rfl,
          show ((2 : UInt8) == 18) = false from rfl, Bool.false_eq_true, ↓reduceIte]; decide
  · simp -zeta only [↓reduceIte]
    by_cases hLen : inv.dataLen < 4
    · simp -zeta only [hLen, ↓reduceIte]; decide
    · simp -zeta only [hLen, ↓reduceIte]
      by_cases hOp2 : (opSys == 2) = true
      · simp -zeta only [hOp2, ↓reduceIte]
        by_cases hLen12 : inv.dataLen < 12
        · simp -zeta only [hLen12, ↓reduceIte]; decide
        · simp -zeta only [hLen12, ↓reduceIte]
          cases inv.infos with
          | nil => change (1 : UInt64) ≠ 0; decide
          | cons src rest =>
            cases rest with
            | nil => change (1 : UInt64) ≠ 0; decide
            | cons dst rest' =>
              simp -zeta only [hNoSig0 src, Bool.not_false, Bool.true_or, ↓reduceIte]; decide
      · have h1 : (opSys == 1) = false := hNe1
        have h8 : (opSys == 8) = false := hNe8
        have h2 : (opSys == 2) = false := Bool.eq_false_iff.mpr hOp2
        rw [h2, h8, h1]; simp -zeta only [Bool.false_eq_true, ↓reduceIte]; decide

private theorem readU64_eq_of_outside_span {s1 s2 : SvmState} {buf p : UInt64} {len : Nat}
    (hpNW : p.toNat + 8 ≤ 2 ^ 64)
    (hDisj : p.toNat + 8 ≤ buf.toNat ∨ buf.toNat + len ≤ p.toNat)
    (hFr : ∀ x : UInt64, ¬ inSpanNat buf len x → s2.mem x = s1.mem x) :
    s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_memEqRange hpNW fun x hx =>
    hFr x fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega

private theorem readPubkey_eq_of_accEq {s1 s2 : SvmState} {p : UInt64}
    (hpLo : ACC_MEM_LO.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64)
    (hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = s1.mem x) :
    readPubkey s2 p = readPubkey s1 p := by
  have hR : ∀ off : UInt64, off.toNat ≤ 24 → s2.readU64 (p + off) = s1.readU64 (p + off) := fun off ho => by
    have ha := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hAccEq x (by unfold inSpan at hx; omega)
  unfold readPubkey
  have h0 := hR 0 (by decide); rw [u64_add_0] at h0
  rw [h0, hR 8 (by decide), hR 16 (by decide), hR 24 (by decide)]

/-- Unpacks `Program.cpiCallMatcher` for `nInfos ∈ {1, 3}` to the exact pre-`sysInvokeSignedC`
    state `sPre` and decoded `CpiInvocation` fields. -/
private theorem cpiCallMatcher_preInvoke_state
    (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNInfos : packedMeta &&& 3 = 1 ∨ packedMeta &&& 3 = 3)
    (hMcLo : ACC_MEM_LO.toNat ≤ matcherCtx.toNat) (hMcNW : matcherCtx.toNat + 88 < 2 ^ 64)
    (hCall : Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s = .ok () s') :
    let buf := s.stackSp - 256
    let nInfos := packedMeta &&& 3
    ∃ sPre : SvmState,
      sPre.stackSp = buf ∧ sPre.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, ¬ inSpanNat buf 256 x → sPre.mem x = s.mem x) ∧
      sysInvokeSignedC buf (buf + 88) nInfos 0 0 sPre = .ok 0 s' ∧
      let inv := decodeCpiInvocation sPre.mem buf (buf + 88) nInfos 0 0 sPre.callerProgramId sPre.txDataAllocated
      inv.progKeyPtr = AccountView.keyPtr matcherProg ∧
      inv.metasPtr = buf + 40 ∧ inv.metasLen = nInfos ∧ inv.dataPtr = reqPtr ∧
      (∃ m0 restM, decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat = m0 :: restM ∧
        m0.pubkeyPtr = AccountView.keyPtr matcherCtx ∧ m0.isWritable = true ∧ m0.isSigner = false) ∧
      let info0 : CpiAccountInfo :=
        { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
          lamportsPtr := matcherCtx + ABI.accLamportsOffset,
          dataLen := s.readU64 (matcherCtx + ABI.accDataLenOffset),
          dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
          isSigner := s.mem (matcherCtx + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (matcherCtx + ABI.accIsWritableOffset) != 0 }
      (nInfos = 1 → inv.infos = [info0]) ∧
      (nInfos = 3 → ∃ info1 info2, inv.infos = [info0, info1, info2] ∧
        info1.keyPtr = AccountView.keyPtr extraAcc ∧ info2.keyPtr = AccountView.keyPtr lpPfl) := by
  have hStHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAlign256 : ((256 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 256 := by decide
  unfold Program.cpiCallMatcher at hCall
  obtain ⟨buf0, s1, hAlloc, hCall⟩ := bind_ok_elim hCall
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign256] at hAlloc
  injection hAlloc with hBufEq hs1Eq; subst hBufEq; subst hs1Eq
  let buf := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 :=
    u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hNW256 : buf.toNat + 256 < 2 ^ 64 := by
    rw [hBufN]; have : STACK_MEM_HI.toNat + 256 < 2 ^ 64 := (by decide); omega
  have hOff : ∀ c : UInt64, c.toNat ≤ 256 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hAdd2 : ∀ c1 c2 : UInt64, c1.toNat + c2.toNat ≤ 256 →
      (buf + c1 + c2).toNat = buf.toNat + c1.toNat + c2.toNat := fun c1 c2 h => by
    rw [u64_add_toNat_noWrap (by rw [hOff c1 (by omega)]; omega), hOff c1 (by omega)]
  have hLift : ∀ {st1 st2 : SvmState} {c : UInt64} {len : Nat}, c.toNat + len ≤ 256 →
      (∀ x, ¬ inSpanNat (buf + c) len x → st2.mem x = st1.mem x) →
      (∀ x, ¬ inSpanNat buf 256 x → st2.mem x = st1.mem x) := fun {st1 st2 c len} hle hfr x hx =>
    hfr x fun hin => hx ⟨by unfold inSpanNat at hin; rw [hOff c (by omega)] at hin; omega,
      by unfold inSpanNat at hin; rw [hOff c (by omega)] at hin; omega⟩
  have hDisjBuf : ∀ (c1 c2 : UInt64) (l1 l2 : Nat) (x : UInt64),
      c1.toNat + l1 ≤ 256 → c2.toNat + l2 ≤ 256 →
      (c1.toNat + l1 ≤ c2.toNat ∨ c2.toNat + l2 ≤ c1.toNat) →
      inSpanNat (buf + c1) l1 x → ¬ inSpanNat (buf + c2) l2 x := fun c1 c2 l1 l2 x h1 h2 hd hx hin => by
    unfold inSpanNat at hx hin; rw [hOff c1 (by omega)] at hx; rw [hOff c2 (by omega)] at hin; omega
  obtain ⟨_, s2, hwm0, hCall⟩ := bind_ok_elim hCall
  have hM0 := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 _ s2 (by rw [hOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) hwm0
  have hFr2 : ∀ x, ¬ inSpanNat buf 256 x → s2.mem x = s.mem x := hLift (c := 40) (by decide) hM0.2.2.2.2.2.2.2
  obtain ⟨_, s3, hwi0, hCall⟩ := bind_ok_elim hCall
  have hI0 := writeAccountInfo_ok_spec (buf + 88) matcherCtx s2 s3 (by rw [hOff 88 (by decide)]; have : (88 : UInt64).toNat = 88 := rfl; omega) hwi0
  have hFr3 : ∀ x, ¬ inSpanNat buf 256 x → s3.mem x = s.mem x := fun x hx =>
    (hLift (c := 88) (by decide) hI0.2.2.2.2.2.2.2.2.2.2.2 x hx).trans (hFr2 x hx)
  have hMcDlen : s2.readU64 (matcherCtx + ABI.accDataLenOffset) = s.readU64 (matcherCtx + ABI.accDataLenOffset) := by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    have hA := u64_add_toNat_noWrap (a := matcherCtx) (b := ABI.accDataLenOffset) (by omega)
    exact readU64_eq_of_outside_span (by omega) (Or.inr (by rw [hBufN]; omega)) hFr2
  have hMcSig : s2.mem (matcherCtx + ABI.accIsSignerOffset) = s.mem (matcherCtx + ABI.accIsSignerOffset) := by
    have : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hA := u64_add_toNat_noWrap (a := matcherCtx) (b := ABI.accIsSignerOffset) (by omega)
    exact hFr2 _ fun hin => by unfold inSpanNat at hin; rw [hBufN] at hin; omega
  have hMcWrt : s2.mem (matcherCtx + ABI.accIsWritableOffset) = s.mem (matcherCtx + ABI.accIsWritableOffset) := by
    have : ABI.accIsWritableOffset.toNat = 2 := rfl
    have hA := u64_add_toNat_noWrap (a := matcherCtx) (b := ABI.accIsWritableOffset) (by omega)
    exact hFr2 _ fun hin => by unfold inSpanNat at hin; rw [hBufN] at hin; omega
  have hFinish : ∀ (sMid : SvmState),
      sMid.stackSp = buf → sMid.cpiHandler = s.cpiHandler →
      (∀ x, ¬ inSpanNat buf 256 x → sMid.mem x = s.mem x) →
      (∀ x, inSpanNat (buf + 40) 10 x → sMid.mem x = s2.mem x) →
      (∀ x, inSpanNat (buf + 88) 51 x → sMid.mem x = s3.mem x) →
      (packedMeta &&& 3 = 3 → sMid.readU64 (buf + 144) = AccountView.keyPtr extraAcc ∧
        sMid.readU64 (buf + 200) = AccountView.keyPtr lpPfl) →
      (do
        CPI.writeInstruction buf (AccountView.keyPtr matcherProg) (buf + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
        let rc ← sysInvokeSignedC buf (buf + 88) (packedMeta &&& 3) 0 0
        SolanaM.require (rc == 0) rc) sMid = .ok () s' →
      ∃ sPre : SvmState,
        sPre.stackSp = buf ∧ sPre.cpiHandler = s.cpiHandler ∧
        (∀ x : UInt64, ¬ inSpanNat buf 256 x → sPre.mem x = s.mem x) ∧
        sysInvokeSignedC buf (buf + 88) (packedMeta &&& 3) 0 0 sPre = .ok 0 s' ∧
        let inv := decodeCpiInvocation sPre.mem buf (buf + 88) (packedMeta &&& 3) 0 0 sPre.callerProgramId sPre.txDataAllocated
        inv.progKeyPtr = AccountView.keyPtr matcherProg ∧
        inv.metasPtr = buf + 40 ∧ inv.metasLen = packedMeta &&& 3 ∧ inv.dataPtr = reqPtr ∧
        (∃ m0 restM, decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat = m0 :: restM ∧
          m0.pubkeyPtr = AccountView.keyPtr matcherCtx ∧ m0.isWritable = true ∧ m0.isSigner = false) ∧
        let info0 : CpiAccountInfo :=
          { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
            lamportsPtr := matcherCtx + ABI.accLamportsOffset,
            dataLen := s.readU64 (matcherCtx + ABI.accDataLenOffset),
            dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
            isSigner := s.mem (matcherCtx + ABI.accIsSignerOffset) != 0,
            isWritable := s.mem (matcherCtx + ABI.accIsWritableOffset) != 0 }
        (packedMeta &&& 3 = 1 → inv.infos = [info0]) ∧
        (packedMeta &&& 3 = 3 → ∃ info1 info2, inv.infos = [info0, info1, info2] ∧
          info1.keyPtr = AccountView.keyPtr extraAcc ∧ info2.keyPtr = AccountView.keyPtr lpPfl) := by
    intro sMid hSpM hCpiM hFrM hMeta0M hInfo0M hK12 hTail
    obtain ⟨_, sPre, hwix, hTail⟩ := bind_ok_elim hTail
    have hIx := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) (packedMeta &&& 3)
      reqPtr (packedMeta >>> 8) sMid sPre (by omega) hwix
    obtain ⟨rc, sPost, hSys, hReq⟩ := bind_ok_elim hTail
    rcases require_ok_elim hReq with ⟨hRc0B, rfl⟩
    have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B; subst hRc0
    have hFrPre : ∀ x, ¬ inSpanNat buf 256 x → sPre.mem x = s.mem x := fun x hx =>
      (hIx.2.2.2.2.2.2.2.2.2 x fun hin => hx ⟨hin.1, by have := hin.2; omega⟩).trans (hFrM x hx)
    have hIxPres : ∀ (p : UInt64) (len : Nat), buf.toNat + 40 ≤ p.toNat → p.toNat + len ≤ buf.toNat + 256 →
        ∀ x, inSpanNat p len x → sPre.mem x = sMid.mem x := fun p len h1 h2 x hx =>
      hIx.2.2.2.2.2.2.2.2.2 x fun hin => by unfold inSpanNat at hx hin; omega
    have hMeta0Pre : ∀ x, inSpanNat (buf + 40) 10 x → sPre.mem x = s2.mem x := fun x hx =>
      (hIxPres (buf + 40) 10 (by rw [hOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega)
        (by rw [hOff 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega) x hx).trans (hMeta0M x hx)
    have hInfo0Pre : ∀ x, inSpanNat (buf + 88) 51 x → sPre.mem x = s3.mem x := fun x hx =>
      (hIxPres (buf + 88) 51 (by rw [hOff 88 (by decide)]; have : (88 : UInt64).toNat = 88 := rfl; omega)
        (by rw [hOff 88 (by decide)]; have : (88 : UInt64).toNat = 88 := rfl; omega) x hx).trans (hInfo0M x hx)
    have hInfo0R64 : ∀ c : UInt64, c.toNat + 8 ≤ 51 → sPre.readU64 (buf + 88 + c) = s3.readU64 (buf + 88 + c) := fun c hc => by
      have : (88 : UInt64).toNat = 88 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      have hA := hAdd2 88 c (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx =>
        hInfo0Pre x ⟨by unfold inSpan at hx; rw [hOff 88 (by decide)]; omega,
          by unfold inSpan at hx; rw [hOff 88 (by decide)]; omega⟩
    have hInfo0Mem : ∀ c : UInt64, c.toNat < 51 → sPre.mem (buf + 88 + c) = s3.mem (buf + 88 + c) := fun c hc => by
      have : (88 : UInt64).toNat = 88 := rfl; have hA := hAdd2 88 c (by omega)
      exact hInfo0Pre _ ⟨by rw [hOff 88 (by decide)]; omega, by rw [hOff 88 (by decide)]; omega⟩
    have hM0Key : memReadU64 sPre.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]
      have : (40 : UInt64).toNat = 40 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      exact (readU64_eq_of_memEqRange (s1 := sPre) (s2 := s2) (a := buf + 40)
        (by rw [hOff 40 (by decide)]; omega) fun x hx => hMeta0Pre x ⟨hx.1, by have := hx.2; omega⟩).trans hM0.2.2.2.2.1
    have hM0W : sPre.mem (buf + 40 + 8) = 1 := by
      have : (40 : UInt64).toNat = 40 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have hA := hAdd2 40 8 (by decide)
      exact (hMeta0Pre _ ⟨by rw [hOff 40 (by decide)]; omega, by rw [hOff 40 (by decide)]; omega⟩).trans hM0.2.2.2.2.2.1
    have hM0S : sPre.mem (buf + 40 + 9) = 0 := by
      have : (40 : UInt64).toNat = 40 := rfl; have : (9 : UInt64).toNat = 9 := rfl; have hA := hAdd2 40 9 (by decide)
      exact (hMeta0Pre _ ⟨by rw [hOff 40 (by decide)]; omega, by rw [hOff 40 (by decide)]; omega⟩).trans hM0.2.2.2.2.2.2.1
    have hInfo0Eq :
        ({ infoPtr := buf + 88, keyPtr := memReadU64 sPre.mem (buf + 88),
           lamportsPtr := memReadU64 sPre.mem (buf + 88 + 8), dataLen := memReadU64 sPre.mem (buf + 88 + 16),
           dataPtr := memReadU64 sPre.mem (buf + 88 + 24), ownerPtr := memReadU64 sPre.mem (buf + 88 + 32),
           isSigner := sPre.mem (buf + 88 + 48) != 0, isWritable := sPre.mem (buf + 88 + 49) != 0 } : CpiAccountInfo) =
        { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
          lamportsPtr := matcherCtx + ABI.accLamportsOffset,
          dataLen := s.readU64 (matcherCtx + ABI.accDataLenOffset),
          dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
          isSigner := s.mem (matcherCtx + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (matcherCtx + ABI.accIsWritableOffset) != 0 } := by
      simp only [memReadU64_eq_readU64]
      rw [show buf + 88 = buf + 88 + 0 from (u64_add_0 _).symm, hInfo0R64 0 (by decide), u64_add_0, hI0.2.2.2.2.1,
          hInfo0R64 8 (by decide), hI0.2.2.2.2.2.1, hInfo0R64 16 (by decide), hI0.2.2.2.2.2.2.1, hMcDlen,
          hInfo0R64 24 (by decide), hI0.2.2.2.2.2.2.2.1, hInfo0R64 32 (by decide), hI0.2.2.2.2.2.2.2.2.1,
          hInfo0Mem 48 (by decide), hI0.2.2.2.2.2.2.2.2.2.1, hMcSig,
          hInfo0Mem 49 (by decide), hI0.2.2.2.2.2.2.2.2.2.2.1, hMcWrt]
    refine ⟨sPre, hIx.1.trans hSpM, hIx.2.1.trans hCpiM, hFrPre, hSys, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.1
    · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.1
    · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.2.1
    · unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.2.2.1
    · have hML : (decodeCpiInvocation sPre.mem buf (buf + 88) (packedMeta &&& 3) 0 0
          sPre.callerProgramId sPre.txDataAllocated).metasLen = packedMeta &&& 3 := by
        unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.2.1
      have hMP : (decodeCpiInvocation sPre.mem buf (buf + 88) (packedMeta &&& 3) 0 0
          sPre.callerProgramId sPre.txDataAllocated).metasPtr = buf + 40 := by
        unfold decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.1
      rw [hML, hMP]
      rcases hNInfos with h1 | h3
      · rw [h1]; exact ⟨_, _, rfl, hM0Key, by rw [hM0W]; rfl, by rw [hM0S]; rfl⟩
      · rw [h3]; exact ⟨_, _, rfl, hM0Key, by rw [hM0W]; rfl, by rw [hM0S]; rfl⟩
    · intro h1; unfold decodeCpiInvocation; dsimp only; rw [h1]; change _ :: [] = _; rw [hInfo0Eq]
    · intro h3; unfold decodeCpiInvocation; dsimp only; rw [h3]
      obtain ⟨hk1, hk2⟩ := hK12 h3
      have h144Eq : buf + 88 + 56 = buf + 144 := by rw [u64_add_assoc]; rfl
      have h200Eq : buf + 88 + 56 + 56 = buf + 200 := by rw [u64_add_assoc, u64_add_assoc]; rfl
      have hR1 : memReadU64 sPre.mem (buf + 88 + 56) = AccountView.keyPtr extraAcc := by
        rw [h144Eq, memReadU64_eq_readU64]; have : (144 : UInt64).toNat = 144 := rfl
        exact (readU64_eq_of_memEqRange (by rw [hOff 144 (by decide)]; omega) fun x hx =>
          hIxPres (buf + 144) 8 (by rw [hOff 144 (by decide)]; omega) (by rw [hOff 144 (by decide)]; omega) x hx).trans hk1
      have hR2 : memReadU64 sPre.mem (buf + 88 + 56 + 56) = AccountView.keyPtr lpPfl := by
        rw [h200Eq, memReadU64_eq_readU64]; have : (200 : UInt64).toNat = 200 := rfl
        exact (readU64_eq_of_memEqRange (by rw [hOff 200 (by decide)]; omega) fun x hx =>
          hIxPres (buf + 200) 8 (by rw [hOff 200 (by decide)]; omega) (by rw [hOff 200 (by decide)]; omega) x hx).trans hk2
      exact ⟨_, _, by change _ :: _ :: _ :: [] = _; rw [hInfo0Eq], hR1, hR2⟩
  rcases hNInfos with h1 | h3
  · simp -zeta only [h1, show ¬ ((1 : UInt64) ≥ 2) by decide, show ((1 : UInt64) == 3) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hCall
    exact hFinish s3 (hI0.1.trans hM0.1) (hI0.2.1.trans hM0.2.1) hFr3
      (fun x hx => hI0.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 40 88 10 51 x (by decide) (by decide) (by decide) hx))
      (fun _ _ => rfl) (fun h => absurd (h1.symm.trans h) (by decide)) (by simpa [h1] using hCall)
  · simp -zeta only [h3, show (3 : UInt64) ≥ 2 by decide, show ((3 : UInt64) == 3) = true by decide, ↓reduceIte] at hCall
    obtain ⟨_, s4, hwm1, hCall⟩ := bind_ok_elim hCall
    rw [show buf + 40 + 16 = buf + 56 by rw [u64_add_assoc]; rfl] at hwm1
    have hM1 := writeMeta_ok_spec (buf + 56) extraAcc 0 0 s3 s4 (by rw [hOff 56 (by decide)]; have : (56 : UInt64).toNat = 56 := rfl; omega) hwm1
    obtain ⟨_, s5, hwi1, hCall⟩ := bind_ok_elim hCall
    rw [show buf + 88 + 56 = buf + 144 by rw [u64_add_assoc]; rfl] at hwi1
    have hI1 := writeAccountInfo_ok_spec (buf + 144) extraAcc s4 s5 (by rw [hOff 144 (by decide)]; have : (144 : UInt64).toNat = 144 := rfl; omega) hwi1
    obtain ⟨_, s6, hwm2, hCall⟩ := bind_ok_elim hCall
    rw [show buf + 40 + 32 = buf + 72 by rw [u64_add_assoc]; rfl] at hwm2
    have hM2 := writeMeta_ok_spec (buf + 72) lpPfl 0 0 s5 s6 (by rw [hOff 72 (by decide)]; have : (72 : UInt64).toNat = 72 := rfl; omega) hwm2
    obtain ⟨_, s7, hwi2, hCall⟩ := bind_ok_elim hCall
    rw [show buf + 88 + 112 = buf + 200 by rw [u64_add_assoc]; rfl] at hwi2
    have hI2 := writeAccountInfo_ok_spec (buf + 200) lpPfl s6 s7 (by rw [hOff 200 (by decide)]; have : (200 : UInt64).toNat = 200 := rfl; omega) hwi2
    have hFr7 : ∀ x, ¬ inSpanNat buf 256 x → s7.mem x = s.mem x := fun x hx =>
      (hLift (c := 200) (by decide) hI2.2.2.2.2.2.2.2.2.2.2.2 x hx).trans <|
      (hLift (c := 72) (by decide) hM2.2.2.2.2.2.2.2 x hx).trans <|
      (hLift (c := 144) (by decide) hI1.2.2.2.2.2.2.2.2.2.2.2 x hx).trans <|
      (hLift (c := 56) (by decide) hM1.2.2.2.2.2.2.2 x hx).trans (hFr3 x hx)
    have hK1 : s7.readU64 (buf + 144) = AccountView.keyPtr extraAcc := by
      have : (144 : UInt64).toNat = 144 := rfl
      exact (readU64_eq_of_memEqRange (by rw [hOff 144 (by decide)]; omega) fun x hx =>
        (hI2.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 144 200 8 51 x (by decide) (by decide) (by decide) hx)).trans
        (hM2.2.2.2.2.2.2.2 x (hDisjBuf 144 72 8 10 x (by decide) (by decide) (by decide) hx))).trans hI1.2.2.2.2.1
    exact hFinish s7 (hI2.1.trans (hM2.1.trans (hI1.1.trans (hM1.1.trans (hI0.1.trans hM0.1)))))
      (hI2.2.1.trans (hM2.2.1.trans (hI1.2.1.trans (hM1.2.1.trans (hI0.2.1.trans hM0.2.1))))) hFr7
      (fun x hx =>
        (hI2.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 40 200 10 51 x (by decide) (by decide) (by decide) hx)).trans <|
        (hM2.2.2.2.2.2.2.2 x (hDisjBuf 40 72 10 10 x (by decide) (by decide) (by decide) hx)).trans <|
        (hI1.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 40 144 10 51 x (by decide) (by decide) (by decide) hx)).trans <|
        (hM1.2.2.2.2.2.2.2 x (hDisjBuf 40 56 10 10 x (by decide) (by decide) (by decide) hx)).trans <|
        hI0.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 40 88 10 51 x (by decide) (by decide) (by decide) hx))
      (fun x hx =>
        (hI2.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 88 200 51 51 x (by decide) (by decide) (by decide) hx)).trans <|
        (hM2.2.2.2.2.2.2.2 x (hDisjBuf 88 72 51 10 x (by decide) (by decide) (by decide) hx)).trans <|
        (hI1.2.2.2.2.2.2.2.2.2.2.2 x (hDisjBuf 88 144 51 51 x (by decide) (by decide) (by decide) hx)).trans <|
        hM1.2.2.2.2.2.2.2 x (hDisjBuf 88 56 51 10 x (by decide) (by decide) (by decide) hx))
      (fun _ => ⟨hK1, hI2.2.2.2.2.1⟩) (by simpa [h3] using hCall)

/-- **THEOREM 1 (`cpiPolicy_implies_agaveMatcherCpiLawRelaxed`)**:
    `LeanSVM.Verify.CpiPolicy progId handler` DIRECTLY IMPLIES `AgaveMatcherCpiLawRelaxed progId ACC_MEM_LO handler`! -/
theorem cpiPolicy_implies_agaveMatcherCpiLawRelaxed (progId : Pubkey) (handler : VerifyCpiHandler)
    (hPol : CpiPolicy progId handler) :
    AgaveMatcherCpiLawRelaxed progId ACC_MEM_LO handler := by
  intro matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s s'
    hCpi hSpLo hSpHi hReqSp hReq2 hMetaCase hMpLo hMpNW hMcLo hMcNW hMpNeProg _ hCall
  have hStHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hNInfos : packedMeta &&& 3 = 1 ∨ packedMeta &&& 3 = 3 := hMetaCase.imp id (fun h => h.1)
  obtain ⟨sPre, hSpPre, hCpiPre, hFrPre, hSys, hInvProg, _, _, hInvDP,
    ⟨m0, restM, hMetas, hm0Key, _, hm0S⟩, hInfos1, hInfos3⟩ :=
    cpiCallMatcher_preInvoke_state matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s s'
      hSpLo hSpHi hNInfos hMcLo (by omega) hCall
  let buf := s.stackSp - 256
  have hBufN : buf.toNat = s.stackSp.toNat - 256 :=
    u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  let inv := decodeCpiInvocation sPre.mem buf (buf + 88) (packedMeta &&& 3) 0 0 sPre.callerProgramId sPre.txDataAllocated
  obtain ⟨_, _, _, proposedMem, hHandOk, hSpS', _, _, _, hMemS'⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 88) (packedMeta &&& 3) 0 0 sPre s' hSys
  rw [hCpiPre, hCpi] at hHandOk
  have hAboveEq : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    hFrPre x fun hin => by unfold inSpanNat at hin; rw [hBufN] at hin; omega
  have hAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    hAboveEq x (by omega)
  have hNoSig0 : ∀ src, cpiCalleeIsSigner sPre.mem inv 0 src = false := fun src => by
    unfold cpiCalleeIsSigner; split
    · rfl
    · rw [hMetas]; simp [hm0S]
  have hNotSpl : ¬ isSplTokenV1Inv sPre.mem inv := fun hSpl => by
    have hDef := (hPol.1 sPre.mem inv (Or.inl hSpl)).symm.trans hHandOk
    have hRej := defaultCpiHandler_rejects_op2_noSigner sPre.mem inv
      (by rw [hInvDP, hAboveEq reqPtr hReqSp]; exact hReq2) hNoSig0
    rw [hDef] at hRej; exact hRej rfl
  have hNotSys : ¬ isSystemProgInv sPre.mem inv := fun hSysInv => by
    have hDef := (hPol.1 sPre.mem inv (Or.inr hSysInv)).symm.trans hHandOk
    have hRej := defaultCpiHandler_rejects_op2_noSigner sPre.mem inv
      (by rw [hInvDP, hAboveEq reqPtr hReqSp]; exact hReq2) hNoSig0
    rw [hDef] at hRej; exact hRej rfl
  have hNotSelf : ¬ isProgInv progId sPre.mem inv := fun hSelf => by
    apply hMpNeProg
    rw [← readPubkey_eq_of_accEq hMpLo hMpNW hAccEq, ← hInvProg]
    unfold isProgInv at hSelf; unfold readPubkey
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    cases progId; simp only [Pubkey.mk.injEq]; exact hSelf
  have hMpNeSpl : readPubkey s (AccountView.keyPtr matcherProg) ≠ splTokenProgId := fun hEq =>
    hNotSpl (isSplTokenV1Inv_of_readPubkey sPre inv (by rw [hInvProg, readPubkey_eq_of_accEq hMpLo hMpNW hAccEq]; exact hEq))
  let info0 : CpiAccountInfo :=
    { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
      lamportsPtr := matcherCtx + ABI.accLamportsOffset,
      dataLen := s.readU64 (matcherCtx + ABI.accDataLenOffset),
      dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
      isSigner := s.mem (matcherCtx + ABI.accIsSignerOffset) != 0,
      isWritable := s.mem (matcherCtx + ABI.accIsWritableOffset) != 0 }
  have hMcKeyLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr matcherCtx).toNat ∧
      (AccountView.keyPtr matcherCtx).toNat + 32 ≤ 2 ^ 64 := by
    have : ABI.accKeyOffset.toNat = 8 := rfl
    have hA := u64_add_toNat_noWrap (a := matcherCtx) (b := ABI.accKeyOffset) (by omega)
    unfold AccountView.keyPtr; omega
  have hOnlyWrt : ∀ info ∈ inv.infos, cpiCalleeIsWritable sPre.mem inv 0 info = true → info = info0 := by
    intro info hIn hW
    rcases hMetaCase with h1 | ⟨h3, hExLo, hExNW, hLpLo, hLpNW, hExNe, hLpNe⟩
    · rw [hInfos1 h1] at hIn; simpa using hIn
    · obtain ⟨info1, info2, hL3, hK1, hK2⟩ := hInfos3 h3
      rw [hL3] at hIn
      have hWKey : memEq32 sPre.mem info.keyPtr (AccountView.keyPtr matcherCtx) = true := by
        unfold cpiCalleeIsWritable at hW; split at hW
        · cases hW
        · rw [hMetas] at hW; simp only [List.getElem?_cons_zero, Bool.and_eq_true] at hW
          rw [← hm0Key]; exact hW.2
      have hPkEq := (memEq32_iff_readPubkey_eq sPre info.keyPtr (AccountView.keyPtr matcherCtx)).mp hWKey
      rw [readPubkey_eq_of_accEq hMcKeyLo.1 hMcKeyLo.2 hAccEq] at hPkEq
      rcases List.mem_cons.mp hIn with rfl | hIn'
      · rfl
      · rcases List.mem_cons.mp hIn' with rfl | hIn''
        · rw [hK1, readPubkey_eq_of_accEq hExLo hExNW hAccEq] at hPkEq; exact absurd hPkEq hExNe
        · rcases List.mem_cons.mp hIn'' with rfl | hNil
          · rw [hK2, readPubkey_eq_of_accEq hLpLo hLpNW hAccEq] at hPkEq; exact absurd hPkEq hLpNe
          · cases hNil
  have hIso := cpiPolicy_single_writable_isolation hPol hNotSpl hNotSys hNotSelf hOnlyWrt hHandOk
  have hS'EqOf : ∀ x : UInt64,
      ¬ inSpanNat info0.dataPtr (info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x →
      ¬ inSpan info0.lamportsPtr 8 x → ¬ inSpan (info0.lamportsPtr + 8) 8 x →
      ¬ inSpan (info0.infoPtr + 16) 8 x → s'.mem x = sPre.mem x := fun x h1 h2 h3 h4 => by
    rw [hMemS' x]; split
    · exact hIso x h1 h2 h3 h4
    · rfl
  have hLamN : info0.lamportsPtr.toNat = matcherCtx.toNat + 72 := by
    have : ABI.accLamportsOffset.toNat = 72 := rfl; exact u64_add_toNat_noWrap (by omega)
  have hDlenN : (info0.lamportsPtr + 8).toNat = matcherCtx.toNat + 80 := by
    have : (8 : UInt64).toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega), hLamN]; omega
  have hDataN : info0.dataPtr.toNat = matcherCtx.toNat + 88 := by
    have : ABI.accDataOffset.toNat = 88 := rfl; exact u64_add_toNat_noWrap (by omega)
  have hInfo16N : (info0.infoPtr + 16).toNat = buf.toNat + 104 := by
    have : (88 : UInt64).toNat = 88 := rfl; have : (16 : UInt64).toNat = 16 := rfl
    have hSh : STACK_MEM_HI.toNat + 256 < 2 ^ 64 := by decide
    have h88 : (buf + 88).toNat = buf.toNat + 88 := u64_add_toNat_noWrap (by rw [hBufN]; omega)
    rw [show info0.infoPtr = buf + 88 from rfl, u64_add_toNat_noWrap (by rw [h88, hBufN]; omega), h88]; omega
  have hMaxInc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨hMpNeSpl, by rw [hSpS', hSpPre, hBufN]; omega, by rw [hSpS', hSpPre, hBufN]; omega, ?_, ?_⟩
  · intro a hLo hHi
    rw [hS'EqOf a (fun hin => by unfold inSpanNat at hin; omega) (fun hin => by unfold inSpan at hin; omega)
      (fun hin => by unfold inSpan at hin; omega) (fun hin => by unfold inSpan at hin; rw [hInfo16N, hBufN] at hin; omega)]
    exact hAboveEq a hLo
  · intro a hLo hOut
    have hNotIn := hOut (s.readU64 (matcherCtx + ABI.accDataLenOffset)) rfl
    rw [hS'EqOf a
      (fun hin => hNotIn (by unfold inSpanNat at hin; rw [hDataN] at hin; dsimp only [info0] at hin; omega))
      (fun hin => hNotIn (by unfold inSpan at hin; omega))
      (fun hin => hNotIn (by unfold inSpan at hin; omega))
      (fun hin => by unfold inSpan at hin; rw [hInfo16N, hBufN] at hin; omega)]
    exact hAccEq a hLo

/-! ===========================================================================
    SECTION 2: ELIMINATE `hNoDup` ON OP 23 + `commitTx` DUP-SLOT SKIPPING
    =========================================================================== -/

private theorem serializeTx_nonDup_of_marker {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {j : Nat} (hj : j < specs.length)
    (hMark : s.mem (accPtr ACC_MEM_LO specs j) = ABI.nonDupMarker) :
    (specs[j]'hj).isDup = false := by
  have hSlot := hv.slotsValid j hj; unfold ValidAccSlot at hSlot
  cases hDup : (specs[j]'hj).isDup with
  | false => rfl
  | true =>
    simp only [hDup, ↓reduceIte] at hSlot
    change s.mem (accPtr ACC_MEM_LO specs j) = _ ∧ _ at hSlot
    rw [hMark] at hSlot; exact absurd hSlot.1.symm hSlot.2

private theorem nextCursor_of_accMemEq {s0 s1 : SvmState} {a b : AccountView}
    (hLo : ACC_MEM_LO.toNat ≤ a.toNat) (hNW : a.toNat + 88 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s0.mem x)
    (h : AccountView.nextCursor a s0 = .ok b s0) :
    AccountView.nextCursor a s1 = .ok b s1 := by
  rw [nextCursor_ok_iff] at h ⊢; refine ⟨rfl, ?_⟩
  have : ABI.accDataLenOffset.toNat = 80 := rfl
  have hAdd := u64_add_toNat_noWrap (a := a) (b := ABI.accDataLenOffset) (by omega)
  have hLenEq : s1.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hEq x (by unfold inSpan at hx; omega)
  have hDupEq : s1.readU8 a = s0.readU8 a := hEq a hLo
  rw [hDupEq, hLenEq]; exact h.2

private theorem pubkeyEq_state_eq {p q : UInt64} {b : Bool} {s s' : SvmState}
    (h : pubkeyEq p q s = .ok b s') : s' = s := by
  unfold pubkeyEq at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [rawLoadU64_ok_iff] at h1; rcases h1 with ⟨_, hs1⟩; subst s1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [rawLoadU64_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
  split at k2
  · cases k2; rfl
  · obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [rawLoadU64_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
    obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [rawLoadU64_ok_iff] at h4; rcases h4 with ⟨_, hs4⟩; subst s4
    split at k4
    · cases k4; rfl
    · obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [rawLoadU64_ok_iff] at h5; rcases h5 with ⟨_, hs5⟩; subst s5
      obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [rawLoadU64_ok_iff] at h6; rcases h6 with ⟨_, hs6⟩; subst s6
      split at k6
      · cases k6; rfl
      · obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [rawLoadU64_ok_iff] at h7; rcases h7 with ⟨_, hs7⟩; subst s7
        obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [rawLoadU64_ok_iff] at h8; rcases h8 with ⟨_, hs8⟩; subst s8
        cases k8; rfl

private theorem perc_requireKeyEq_state_eq {a b err : UInt64} {s s' : SvmState}
    (h : Program.requireKeyEq a b err s = .ok () s') : s' = s := by
  unfold Program.requireKeyEq at h; obtain ⟨_, s1, ha, h⟩ := bind_ok_elim h
  rw [pubkeyEq_state_eq ha] at h; exact (require_ok_elim h).2

private theorem perc_requireKeyNe_state_eq {a b err : UInt64} {s s' : SvmState}
    (h : Program.requireKeyNe a b err s = .ok () s') : s' = s := by
  unfold Program.requireKeyNe at h; obtain ⟨_, s1, ha, h⟩ := bind_ok_elim h
  rw [pubkeyEq_state_eq ha] at h; exact (require_ok_elim h).2

private theorem perc_checkOwnedMagic_state_eq {acc progId sz : UInt64} {magic : UInt32} {s s' : SvmState}
    (h : Program.checkOwnedMagic acc progId sz magic s = .ok () s') : s' = s := by
  unfold Program.checkOwnedMagic at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [perc_requireKeyEq_state_eq h1] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; unfold AccountView.dataLen at h2; rw [rawLoadU64_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rcases require_ok_elim h3 with ⟨_, hs3⟩; subst s3
  obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [loadU32_ok_iff] at h4; rcases h4 with ⟨_, hs4⟩; subst s4
  exact (require_ok_elim h).2

private theorem perc_requireNonDup_ok' {acc : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup acc s = .ok () s') : s.mem acc = ABI.nonDupMarker ∧ s' = s := by
  unfold Program.requireNonDup at h
  obtain ⟨v, s1, h1, h⟩ := bind_ok_elim h; rw [rawLoadU8_ok_iff] at h1; rcases h1 with ⟨rfl, hs1⟩; subst s1
  rcases require_ok_elim h with ⟨hnd, rfl⟩; exact ⟨beq_iff_eq.mp hnd, rfl⟩

private theorem checkDistinctMarketIdLoop_state_eq :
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
      obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h1; rcases h1 with ⟨_, hs1⟩; subst s1
      obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
      obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rcases require_ok_elim h3 with ⟨_, hs3⟩; subst s3
      have hj1 : (j + 1).toNat = j.toNat + 1 :=
        u64_add_toNat_noWrap (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact checkDistinctMarketIdLoop_state_eq n mktArr mid (j + 1) cnt s s' (by omega) h
    · cases h; rfl

private theorem prepMatcherOffersLoop_nonDup
    {s0 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen)
    {ctxBuf reqBuf mktArr k : UInt64}
    (hkLe : k.toNat ≤ 8) (h6k : 6 + k.toNat ≤ specs.length)
    (hCR : ctxBuf.toNat + 56 = reqBuf.toNat) (hRM : reqBuf.toNat + 416 = mktArr.toNat)
    (hMHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) :
    ∀ (rem : Nat) (i : UInt64) (st sLoop : SvmState) (afterMkts : Ptr),
      8 - i.toNat ≤ rem → i.toNat ≤ k.toNat →
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → st.mem x = s0.mem x) →
      st.readU64 (ctxBuf + 24) = mktArr → st.readU64 (ctxBuf + 32) = reqBuf → st.readU64 (ctxBuf + 40) = k →
      Program.prepMatcherOffersLoop (accPtr ACC_MEM_LO specs (6 + i.toNat)) ctxBuf i st = .ok afterMkts sLoop →
      (∀ j (hj : j < specs.length), 6 + i.toNat ≤ j → j < 6 + k.toNat → (specs[j]'hj).isDup = false) ∧
      afterMkts = accPtr ACC_MEM_LO specs (6 + k.toNat) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sLoop.mem x = s0.mem x) := by
  intro rem; induction rem with
  | zero =>
    intro i st sLoop afterMkts hrem hik hAccEq _ _ _ hcall
    unfold Program.prepMatcherOffersLoop at hcall
    have hge : ¬ (i < MAX_LEGS) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; have : MAX_LEGS.toNat = 8 := rfl; omega
    simp only [hge, ↓reduceDIte] at hcall; cases hcall
    have hikEq : i.toNat = k.toNat := by omega
    exact ⟨fun j _ h1 h2 => by omega, by rw [hikEq], hAccEq⟩
  | succ r ih =>
    intro i st sLoop afterMkts hrem hik hAccEq hMA hRB hK hcall
    unfold Program.prepMatcherOffersLoop at hcall
    have hStHi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    by_cases hlt8 : i < MAX_LEGS
    · simp only [hlt8, ↓reduceDIte] at hcall
      have hiLt8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hlt8
      obtain ⟨kv, s1, h1, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h1; rcases h1 with ⟨rfl, hs1⟩; subst s1
      rw [hK] at hcall
      by_cases hik' : i < k
      · simp only [hik', ↓reduceIte] at hcall
        have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik'
        obtain ⟨_, s2, h2, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨_, hs2⟩; subst s2
        obtain ⟨_, s3, h3, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
        obtain ⟨_, s4, h4, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h4; rcases h4 with ⟨_, hs4⟩; subst s4
        obtain ⟨ma, s5, h5, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h5; rcases h5 with ⟨rfl, hs5⟩; subst s5
        obtain ⟨rb, s6, h6, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h6; rcases h6 with ⟨rfl, hs6⟩; subst s6
        rw [hMA, hRB] at hcall
        obtain ⟨mb, s7, h7, hcall⟩ := bind_ok_elim hcall; rw [rawLoadU8_ok_iff] at h7; rcases h7 with ⟨rfl, hs7⟩; subst s7
        obtain ⟨_, s8, h8, hcall⟩ := bind_ok_elim hcall; rcases require_ok_elim h8 with ⟨hMarkB, hs8⟩; subst s8
        have hIdxLt : 6 + i.toNat < specs.length := by omega
        have hPtrN := hv.accPtr_toNat (Nat.le_of_lt hIdxLt)
        have hCurNonDup : (specs[6 + i.toNat]'hIdxLt).isDup = false :=
          serializeTx_nonDup_of_marker hv hIdxLt (by
            have hM : st.mem (accPtr ACC_MEM_LO specs (6 + i.toNat)) = ABI.nonDupMarker := beq_iff_eq.mp hMarkB
            rwa [hAccEq _ (by omega)] at hM)
        obtain ⟨_, s9, h9, hcall⟩ := bind_ok_elim hcall
        have hs9 : s9 = st := by
          unfold Program.requireWritable AccountView.isWritable at h9
          obtain ⟨_, sa, ha, h9⟩ := bind_ok_elim h9; obtain ⟨_, sb, hb, ha⟩ := bind_ok_elim ha
          rw [rawLoadU8_ok_iff] at hb; rcases hb with ⟨_, hsb⟩; subst sb; cases ha; exact (require_ok_elim h9).2
        subst s9
        obtain ⟨_, s10, h10, hcall⟩ := bind_ok_elim hcall; rw [perc_checkOwnedMagic_state_eq h10] at hcall
        obtain ⟨_, s11, h11, hcall⟩ := bind_ok_elim hcall; rw [perc_requireKeyEq_state_eq h11] at hcall
        obtain ⟨mid, s12, h12, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h12; rcases h12 with ⟨_, hs12⟩; subst s12
        obtain ⟨_, s13, h13, hcall⟩ := bind_ok_elim hcall
        rw [checkDistinctMarketIdLoop_state_eq i.toNat mktArr mid 0 i st s13 (by omega) h13] at hcall
        obtain ⟨_, w1, hw1, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw1
        obtain ⟨_, s14, h14, hcall⟩ := bind_ok_elim hcall; rw [loadU8_ok_iff] at h14; rcases h14 with ⟨_, hs14⟩; subst s14
        obtain ⟨_, s15, h15, hcall⟩ := bind_ok_elim hcall; rw [loadU8_ok_iff] at h15; rcases h15 with ⟨_, hs15⟩; subst s15
        obtain ⟨_, s16, h16, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h16; rcases h16 with ⟨_, hs16⟩; subst s16
        obtain ⟨_, s17, h17, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h17; rcases h17 with ⟨_, hs17⟩; subst s17
        obtain ⟨_, s18, h18, hcall⟩ := bind_ok_elim hcall; rcases require_ok_elim h18 with ⟨_, hs18⟩; subst s18
        obtain ⟨_, s19, h19, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h19; rcases h19 with ⟨_, hs19⟩; subst s19
        obtain ⟨_, s20, h20, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h20; rcases h20 with ⟨_, hs20⟩; subst s20
        obtain ⟨_, s21, h21, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h21; rcases h21 with ⟨_, hs21⟩; subst s21
        obtain ⟨_, s22, h22, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h22; rcases h22 with ⟨_, hs22⟩; subst s22
        obtain ⟨_, w2, hw2, hcall⟩ := bind_ok_elim hcall; rw [storeU8_ok_iff] at hw2
        obtain ⟨_, w3, hw3, hcall⟩ := bind_ok_elim hcall; rw [storeU8_ok_iff] at hw3
        obtain ⟨_, w4, hw4, hcall⟩ := bind_ok_elim hcall; rw [storeU8_ok_iff] at hw4
        obtain ⟨_, w5, hw5, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw5
        obtain ⟨_, w6, hw6, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw6
        obtain ⟨_, w7, hw7, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw7
        obtain ⟨_, s23, h23, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h23; rcases h23 with ⟨_, hs23⟩; subst s23
        obtain ⟨_, w8, hw8, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw8
        obtain ⟨_, s24, h24, hcall⟩ := bind_ok_elim hcall; rw [loadU64_ok_iff] at h24; rcases h24 with ⟨_, hs24⟩; subst s24
        obtain ⟨_, w9, hw9, hcall⟩ := bind_ok_elim hcall; rw [storeU64_ok_iff] at hw9
        obtain ⟨nxt, s25, h25, hcall⟩ := bind_ok_elim hcall
        have hMOff : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by
          have hm : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [hm]; omega), hm]
        have hROff : (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 := by
          have h32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega)
          have hm : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by rw [h32, hm]; omega), h32, hm]
        have hRAdd : ∀ off : UInt64, off.toNat ≤ 40 → ((reqBuf + 32 + i * 48) + off).toNat = reqBuf.toNat + 32 + i.toNat * 48 + off.toNat :=
          fun off ho => by rw [u64_add_toNat_noWrap (by rw [hROff]; omega), hROff]
        have hStepMem : ∀ x : UInt64, (x.toNat < reqBuf.toNat ∨ ACC_MEM_LO.toNat ≤ x.toNat) → w9.mem x = st.mem x := fun x hx => by
          have hW8 : ∀ (sa : SvmState) (p v : UInt64), reqBuf.toNat ≤ p.toNat → p.toNat + 8 ≤ STACK_MEM_HI.toNat →
              (sa.writeU64 p v).mem x = sa.mem x := fun sa p v h1 h2 =>
            mem_writeU64_outside_span sa p x v (by omega) fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; rcases hx with h | h <;> omega
          have hW1 : ∀ (sa : SvmState) (p : UInt64) (v : UInt8), reqBuf.toNat ≤ p.toNat → p.toNat < STACK_MEM_HI.toNat →
              (sa.writeU8 p v).mem x = sa.mem x := fun sa p v h1 h2 =>
            mem_writeU8_ne sa p x v fun heq => by subst heq; rcases hx with h | h <;> omega
          rw [hw9, hW8 _ _ _ (by rw [hRAdd 40 (by decide)]; omega) (by rw [hRAdd 40 (by decide)]; have : (40 : UInt64).toNat = 40 := rfl; omega),
              hw8, hW8 _ _ _ (by rw [hRAdd 32 (by decide)]; omega) (by rw [hRAdd 32 (by decide)]; have : (32 : UInt64).toNat = 32 := rfl; omega),
              hw7, hW8 _ _ _ (by rw [hRAdd 24 (by decide)]; omega) (by rw [hRAdd 24 (by decide)]; have : (24 : UInt64).toNat = 24 := rfl; omega),
              hw6, hW8 _ _ _ (by rw [hRAdd 16 (by decide)]; omega) (by rw [hRAdd 16 (by decide)]; have : (16 : UInt64).toNat = 16 := rfl; omega),
              hw5, hW8 _ _ _ (by rw [hRAdd 8 (by decide)]; omega) (by rw [hRAdd 8 (by decide)]; have : (8 : UInt64).toNat = 8 := rfl; omega),
              hw4, hW1 _ _ _ (by rw [hRAdd 2 (by decide)]; omega) (by rw [hRAdd 2 (by decide)]; have : (2 : UInt64).toNat = 2 := rfl; omega),
              hw3, hW1 _ _ _ (by rw [hRAdd 1 (by decide)]; omega) (by rw [hRAdd 1 (by decide)]; have : (1 : UInt64).toNat = 1 := rfl; omega),
              hw2, hW1 _ _ _ (by rw [hRAdd 0 (by decide)]; omega) (by rw [hRAdd 0 (by decide)]; have : (0 : UInt64).toNat = 0 := rfl; omega),
              hw1, hW8 _ _ _ (by omega) (by omega)]
        have hW9Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → w9.mem x = s0.mem x := fun x hx =>
          (hStepMem x (Or.inr hx)).trans (hAccEq x hx)
        have hNxtSlot : AccountView.nextCursor (accPtr ACC_MEM_LO specs (6 + i.toNat)) w9 =
            .ok (accPtr ACC_MEM_LO specs (6 + i.toNat + 1)) w9 := by
          have hTot := accOffsetNat_add_stride_le_total hIdxLt
          have hStr : 88 ≤ (specs[6 + i.toNat]'hIdxLt).stride.toNat := by
            have hSlot := hv.slotsValid (6 + i.toNat) hIdxLt; unfold ValidAccSlot at hSlot
            simp only [hCurNonDup, Bool.false_eq_true, ↓reduceIte] at hSlot
            have hBd := accStride_bounds (specs[6 + i.toNat]'hIdxLt).dataLen hSlot.2.2.2.2.2.2.2.2
            simp only [SerializedAccSpec.stride, hCurNonDup, Bool.false_eq_true, ↓reduceIte]; omega
          exact nextCursor_of_accMemEq (by omega) (by have := hv.noWrap; omega) hW9Acc (hv.nextCursor_at hIdxLt)
        rw [hNxtSlot] at h25; injection h25 with hNxtEq hs25Eq; subst hNxtEq; subst hs25Eq
        have hCtxEq : ∀ off : UInt64, off.toNat + 8 ≤ 56 → w9.readU64 (ctxBuf + off) = st.readU64 (ctxBuf + off) := fun off ho => by
          have ha := u64_add_toNat_noWrap (a := ctxBuf) (b := off) (by omega)
          exact readU64_eq_of_memEqRange (by omega) fun x hx => hStepMem x (Or.inl (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
        have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have hRec := ih (i + 1) w9 sLoop afterMkts (by omega) (by omega) hW9Acc
          ((hCtxEq 24 (by decide)).trans hMA) ((hCtxEq 32 (by decide)).trans hRB) ((hCtxEq 40 (by decide)).trans hK)
          (by rwa [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega])
        refine ⟨fun j hj h1 h2 => ?_, hRec.2.1, hRec.2.2⟩
        by_cases hje : j = 6 + i.toNat
        · subst hje; exact hCurNonDup
        · exact hRec.1 j hj (by omega) h2
      · simp only [hik', ↓reduceIte] at hcall; cases hcall
        have hikEq : i.toNat = k.toNat := by have : ¬ (i.toNat < k.toNat) := fun h => hik' (UInt64.lt_iff_toNat_lt.mpr h); omega
        exact ⟨fun j _ h1 h2 => by omega, by rw [hikEq], hAccEq⟩
    · simp only [hlt8, ↓reduceDIte] at hcall; cases hcall
      have : ¬ (i.toNat < 8) := fun h => hlt8 (UInt64.lt_iff_toNat_lt.mpr h)
      have hikEq : i.toNat = k.toNat := by omega
      exact ⟨fun j _ h1 h2 => by omega, by rw [hikEq], hAccEq⟩

/-- Opaque-`SvmState` core of Theorem 2 (avoids unfolding `serializeMem` during step peeling). -/
private theorem op23_accessed_nonDup_of_valid
    {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64} {sPost : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI) (hLenLe : specs.length ≤ 255)
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ 6 + k ≤ specs.length ∧
      (∀ j (hj : j < specs.length), j < 6 + k → (specs[j]'hj).isDup = false) ∧
      (∀ h7 : 7 + k ≤ specs.length, (specs[6 + k]'(by omega)).isDup = false) := by
  unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ix0, pid⟩, s1, h1, hCall⟩ := bind_ok_elim hCall
  rw [ValidSerializedInput.parseIxOnly_valid hv] at h1; cases h1
  obtain ⟨_, s2, h2, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h2 with ⟨hN7B, hs2⟩; subst s2
  have hnNat : (UInt64.ofNat specs.length).toNat = specs.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h7Le : 7 ≤ specs.length := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hN7B).1)
    have : (7 : UInt64).toNat = 7 := rfl; omega
  obtain ⟨k8, s3, h3, hCall⟩ := bind_ok_elim hCall; rw [loadU8_ok_iff] at h3; rcases h3 with ⟨_, hs3⟩; subst s3
  obtain ⟨_, s4, h4, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h4 with ⟨hkB, hs4⟩; subst s4
  have hk1 : 1 ≤ k8.toUInt64.toNat := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).1)
    have : (1 : UInt64).toNat = 1 := rfl; omega
  have hk8 : k8.toUInt64.toNat ≤ 8 := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).2)
    have : MAX_LEGS.toNat = 8 := rfl; omega
  obtain ⟨_, s5, h5, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h5 with ⟨h6kB, hs5⟩; subst s5
  have h6kLe : 6 + k8.toUInt64.toNat ≤ specs.length := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true h6kB)
    have : (6 : UInt64).toNat = 6 := rfl
    have ha := u64_add_toNat_noWrap (a := (6 : UInt64)) (b := k8.toUInt64) (by omega); omega
  obtain ⟨_, s6, h6, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h6 with ⟨_, hs6⟩; subst s6
  obtain ⟨_, s7, h7, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h7; cases h7
  obtain ⟨_, s8, h8, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h8; cases h8
  obtain ⟨_, s9, h9, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h9; cases h9
  obtain ⟨_, s10, h10, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h10; cases h10
  obtain ⟨_, s11, h11, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h11; cases h11
  obtain ⟨_, s12, h12, hCall⟩ := bind_ok_elim hCall; rw [hv.nextCursor_at (by omega)] at h12; cases h12
  obtain ⟨_, a0, ha0, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha0 with ⟨hM0, ha0s⟩; subst a0
  obtain ⟨_, a1, ha1, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha1 with ⟨hM1, ha1s⟩; subst a1
  obtain ⟨_, a2, ha2, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha2 with ⟨hM2, ha2s⟩; subst a2
  obtain ⟨_, a3, ha3, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha3 with ⟨hM3, ha3s⟩; subst a3
  obtain ⟨_, a4, ha4, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha4 with ⟨hM4, ha4s⟩; subst a4
  obtain ⟨_, a5, ha5, hCall⟩ := bind_ok_elim hCall; rcases perc_requireNonDup_ok' ha5 with ⟨hM5, ha5s⟩; subst a5
  have hND0 := serializeTx_nonDup_of_marker hv (j := 0) (by omega) hM0
  have hND1 := serializeTx_nonDup_of_marker hv (j := 1) (by omega) hM1
  have hND2 := serializeTx_nonDup_of_marker hv (j := 2) (by omega) hM2
  have hND3 := serializeTx_nonDup_of_marker hv (j := 3) (by omega) hM3
  have hND4 := serializeTx_nonDup_of_marker hv (j := 4) (by omega) hM4
  have hND5 := serializeTx_nonDup_of_marker hv (j := 5) (by omega) hM5
  have hReqS : ∀ {acc st st'}, Program.requireSigner acc st = .ok () st' → st' = st := fun h => by
    unfold Program.requireSigner AccountView.isSigner at h
    obtain ⟨_, sa, ha, h⟩ := bind_ok_elim h; obtain ⟨_, sb, hb, ha⟩ := bind_ok_elim ha
    rw [rawLoadU8_ok_iff] at hb; rcases hb with ⟨_, hsb⟩; subst sb; cases ha; exact (require_ok_elim h).2
  have hReqW : ∀ {acc st st'}, Program.requireWritable acc st = .ok () st' → st' = st := fun h => by
    unfold Program.requireWritable AccountView.isWritable at h
    obtain ⟨_, sa, ha, h⟩ := bind_ok_elim h; obtain ⟨_, sb, hb, ha⟩ := bind_ok_elim ha
    rw [rawLoadU8_ok_iff] at hb; rcases hb with ⟨_, hsb⟩; subst sb; cases ha; exact (require_ok_elim h).2
  have hPkZ : ∀ {p b st st'}, Program.pubkeyIsZero p st = .ok b st' → st' = st := fun h => by
    unfold Program.pubkeyIsZero at h
    obtain ⟨_, sa, h1, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h1; rcases h1 with ⟨_, hsa⟩; subst sa
    obtain ⟨_, sb, h2, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h2; rcases h2 with ⟨_, hsb⟩; subst sb
    obtain ⟨_, sc, h3, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h3; rcases h3 with ⟨_, hsc⟩; subst sc
    obtain ⟨_, sd, h4, h⟩ := bind_ok_elim h; rw [loadU64_ok_iff] at h4; rcases h4 with ⟨_, hsd⟩; subst sd; cases h; rfl
  obtain ⟨_, s18, h18, hCall⟩ := bind_ok_elim hCall; rw [hReqS h18] at hCall
  obtain ⟨_, s19, h19, hCall⟩ := bind_ok_elim hCall; rw [hReqW h19] at hCall
  obtain ⟨_, s20, h20, hCall⟩ := bind_ok_elim hCall; rw [hReqW h20] at hCall
  obtain ⟨_, s21, h21, hCall⟩ := bind_ok_elim hCall; rw [hReqW h21] at hCall
  obtain ⟨_, s22, h22, hCall⟩ := bind_ok_elim hCall; rw [hReqW h22] at hCall
  obtain ⟨_, s23, h23, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyNe_state_eq h23] at hCall
  obtain ⟨_, s24, h24, hCall⟩ := bind_ok_elim hCall; rw [perc_checkOwnedMagic_state_eq h24] at hCall
  obtain ⟨_, s25, h25, hCall⟩ := bind_ok_elim hCall; rw [perc_checkOwnedMagic_state_eq h25] at hCall
  obtain ⟨_, s26, h26, hCall⟩ := bind_ok_elim hCall; rw [perc_checkOwnedMagic_state_eq h26] at hCall
  obtain ⟨_, s27, h27, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyEq_state_eq h27] at hCall
  obtain ⟨_, s28, h28, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyEq_state_eq h28] at hCall
  obtain ⟨_, s29, h29, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyEq_state_eq h29] at hCall
  obtain ⟨_, s30, h30, hCall⟩ := bind_ok_elim hCall; rw [hPkZ h30] at hCall
  obtain ⟨_, s31, h31, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h31 with ⟨_, hs31⟩; subst s31
  obtain ⟨_, s32, h32, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyEq_state_eq h32] at hCall
  obtain ⟨_, s33, h33, hCall⟩ := bind_ok_elim hCall
  have hs33 : s33 = s := by
    unfold AccountView.isExecutable at h33
    obtain ⟨_, sa, ha, hb⟩ := bind_ok_elim h33; rw [rawLoadU8_ok_iff] at ha; rcases ha with ⟨_, hsa⟩; subst sa; cases hb; rfl
  subst s33
  obtain ⟨_, s34, h34, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h34 with ⟨_, hs34⟩; subst s34
  obtain ⟨_, s35, h35, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyNe_state_eq h35] at hCall
  obtain ⟨_, s36, h36, hCall⟩ := bind_ok_elim hCall; rw [perc_requireKeyEq_state_eq h36] at hCall
  obtain ⟨_, s37, h37, hCall⟩ := bind_ok_elim hCall; unfold AccountView.dataLen at h37; rw [rawLoadU64_ok_iff] at h37; rcases h37 with ⟨_, hs37⟩; subst s37
  obtain ⟨_, s38, h38, hCall⟩ := bind_ok_elim hCall; rcases require_ok_elim h38 with ⟨_, hs38⟩; subst s38
  obtain ⟨_, s39, h39, hCall⟩ := bind_ok_elim hCall; rw [loadU64_ok_iff] at h39; rcases h39 with ⟨_, hs39⟩; subst s39
  obtain ⟨_, c0, hc0, hCall⟩ := bind_ok_elim hCall
  have ⟨hC0Sp, hC0Acc⟩ : c0.stackSp = STACK_MEM_HI - 40 ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → c0.mem x = s.mem x := by
    unfold Program.getClockSlot at hc0
    obtain ⟨cb, cs1, hal, hc0⟩ := bind_ok_elim hc0
    have hA40 : ((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 40 := by decide
    unfold stackAlloc rawStackAlloc at hal; dsimp only at hal; rw [hA40, hSp] at hal; cases hal
    obtain ⟨rc, cs2, hsys, hc0⟩ := bind_ok_elim hc0
    obtain ⟨_, cs3, hreq, hc0⟩ := bind_ok_elim hc0; rcases require_ok_elim hreq with ⟨_, hcs3⟩; subst cs3
    rw [loadU64_ok_iff] at hc0; rcases hc0 with ⟨_, rfl⟩
    unfold sysGetClock at hsys
    simp only [show (STACK_MEM_HI - 40 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hsys; cases hsys
    refine ⟨rfl, fun x hx => ?_⟩
    have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hStLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hOut : ∀ (st : SvmState) (p v : UInt64), p.toNat + 8 ≤ STACK_MEM_HI.toNat → (st.writeU64 p v).mem x = st.mem x :=
      fun st p v hp => mem_writeU64_outside_span st p x v (by omega)
        fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
    rw [hOut _ _ _ (by decide), hOut _ _ _ (by decide), hOut _ _ _ (by decide), hOut _ _ _ (by decide), hOut _ _ _ (by decide)]
  have hAl : ∀ {sz : UInt64} {st st' : SvmState} {r : Ptr},
      ((sz + 7) &&& (18446744073709551608 : UInt64)) = sz → stackAlloc sz st = .ok r st' →
      r = st.stackSp - sz ∧ st' = { st with stackSp := st.stackSp - sz } := fun hA h => by
    unfold stackAlloc rawStackAlloc at h; dsimp only at h; rw [hA] at h; cases h; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, ha1, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha1
  obtain ⟨_, _, ha2, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha2
  obtain ⟨_, _, ha3, hCall⟩ := bind_ok_elim hCall; obtain ⟨rfl, rfl⟩ := hAl (by decide) ha3
  dsimp only at hCall; rw [hC0Sp] at hCall
  let mktA := STACK_MEM_HI - 40 - 64; let reqB := STACK_MEM_HI - 40 - 64 - 416; let ctxB := STACK_MEM_HI - 40 - 64 - 416 - 56
  obtain ⟨_, b1, hb1, hCall⟩ := bind_ok_elim hCall; rw [storeU8_ok_iff] at hb1
  obtain ⟨_, b2, hb2, hCall⟩ := bind_ok_elim hCall; rw [storeU8_ok_iff] at hb2
  obtain ⟨_, b2a, hb2a, hCall⟩ := bind_ok_elim hCall; rw [loadU64_ok_iff] at hb2a; rcases hb2a with ⟨_, hb2as⟩; subst b2a
  obtain ⟨_, b3, hb3, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb3
  obtain ⟨_, b4, hb4, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb4
  obtain ⟨_, b5, hb5, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb5
  obtain ⟨_, b6, hb6, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb6
  obtain ⟨_, b7, hb7, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb7
  obtain ⟨_, b8, hb8, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb8
  obtain ⟨_, b9, hb9, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb9
  obtain ⟨_, b10, hb10, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb10
  obtain ⟨_, b11, hb11, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb11
  obtain ⟨_, b12, hb12, hCall⟩ := bind_ok_elim hCall; rw [storeU64_ok_iff] at hb12
  have hB12Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → b12.mem x = s.mem x := fun x hx => by
    have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hStLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hW8 : ∀ (st : SvmState) (p v : UInt64), p.toNat + 8 ≤ STACK_MEM_HI.toNat → (st.writeU64 p v).mem x = st.mem x :=
      fun st p v hp => mem_writeU64_outside_span st p x v (by omega)
        fun hin => by unfold inSpan at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hW1 : ∀ (st : SvmState) (p : UInt64) (v : UInt8), p.toNat < STACK_MEM_HI.toNat → (st.writeU8 p v).mem x = st.mem x :=
      fun st p v hp => mem_writeU8_ne st p x v fun heq => by subst heq; omega
    rw [hb12, hW8 _ _ _ (by decide), hb11, hW8 _ _ _ (by decide), hb10, hW8 _ _ _ (by decide),
        hb9, hW8 _ _ _ (by decide), hb8, hW8 _ _ _ (by decide), hb7, hW8 _ _ _ (by decide),
        hb6, hW8 _ _ _ (by decide), hb5, hW8 _ _ _ (by decide), hb4, hW8 _ _ _ (by decide),
        hb3, hW8 _ _ _ (by decide), hb2, hW1 _ _ _ (by decide), hb1, hW1 _ _ _ (by decide)]
    exact hC0Acc x hx
  have hDisjC : ∀ (o1 o2 : UInt64), o1.toNat + 8 ≤ o2.toNat → o2.toNat + 8 ≤ 56 →
      spansDisjoint (ctxB + o2) 8 (ctxB + o1) 8 := fun o1 o2 h1 h2 => by
    have hCN : ctxB.toNat + 56 < 2 ^ 64 := by decide
    have ha1 := u64_add_toNat_noWrap (a := ctxB) (b := o1) (by omega)
    have ha2 := u64_add_toNat_noWrap (a := ctxB) (b := o2) (by omega)
    exact Or.inr (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hB12_24 : b12.readU64 (ctxB + 24) = mktA := by
    rw [hb12, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 24 48 (by decide) (by decide)),
        hb11, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 24 40 (by decide) (by decide)),
        hb10, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 24 32 (by decide) (by decide)),
        hb9, SvmState.readU64_writeU64_same]
  have hB12_32 : b12.readU64 (ctxB + 32) = reqB := by
    rw [hb12, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 32 48 (by decide) (by decide)),
        hb11, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 32 40 (by decide) (by decide)),
        hb10, SvmState.readU64_writeU64_same]
  have hB12_40 : b12.readU64 (ctxB + 40) = k8.toUInt64 := by
    rw [hb12, readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (hDisjC 40 48 (by decide) (by decide)),
        hb11, SvmState.readU64_writeU64_same]
  obtain ⟨afterMkts, sLoop, hLoop, hCall⟩ := bind_ok_elim hCall
  have hZeroN : (0 : UInt64).toNat = 0 := rfl
  have ⟨hMktsND, hAfterEq, hLoopAcc⟩ :=
    prepMatcherOffersLoop_nonDup hv hk8 h6kLe (by decide) (by decide) (by decide)
      8 0 b12 sLoop afterMkts (by decide) (by omega) hB12Acc hB12_24 hB12_32 hB12_40 hLoop
  refine ⟨k8.toUInt64.toNat, hk1, hk8, h6kLe, fun j hj hjLt => ?_, fun h7k => ?_⟩
  · by_cases hj6 : j < 6
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact hMktsND j hj (by omega) hjLt
  · have hnGe7k : UInt64.ofNat specs.length >= 7 + k8.toUInt64 :=
      UInt64.le_iff_toNat_le.mpr (by
        have h7 : (7 : UInt64).toNat = 7 := rfl
        rw [u64_add_toNat_noWrap (a := (7 : UInt64)) (b := k8.toUInt64) (by omega), h7, hnNat]; omega)
    simp only [hnGe7k, ↓reduceIte] at hCall
    obtain ⟨eb, q1, hq1, hCall⟩ := bind_ok_elim hCall; rw [rawLoadU8_ok_iff] at hq1; rcases hq1 with ⟨rfl, hq1s⟩; subst q1
    obtain ⟨_, q2, hq2, _⟩ := bind_ok_elim hCall; rcases require_ok_elim hq2 with ⟨hMarkB, hq2s⟩; subst q2
    have hIdx6k : 6 + k8.toUInt64.toNat < specs.length := by omega
    have hPtrN := hv.accPtr_toNat (Nat.le_of_lt hIdx6k)
    have hMark0 : s.mem (accPtr ACC_MEM_LO specs (6 + k8.toUInt64.toNat)) = ABI.nonDupMarker := by
      have hM : sLoop.mem afterMkts = ABI.nonDupMarker := beq_iff_eq.mp hMarkB
      rw [hAfterEq] at hM; rwa [hLoopAcc _ (by omega)] at hM
    exact serializeTx_nonDup_of_marker hv hIdx6k hMark0

private theorem validSerializedInput_of_mem_eq {s1 s2 : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hMem : s2.mem = s1.mem) (hv : ValidSerializedInput s1 input specs ixLen) :
    ValidSerializedInput s2 input specs ixLen := by
  have hR8 : ∀ p, s2.readU8 p = s1.readU8 p := fun p => congrFun hMem p
  have hR64 : ∀ p, s2.readU64 p = s1.readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp only [hMem]
  have hPk : ∀ p, readPubkey s2 p = readPubkey s1 p := fun p => by
    unfold readPubkey; simp only [hR64]
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, (hR64 _).trans hv.numAccsEq, fun k hk => ?_, (hR64 _).trans hv.ixLenEq⟩
  have hs := hv.slotsValid k hk
  unfold ValidAccSlot at hs ⊢
  cases hDup : (specs[k]'hk).isDup <;> simp only [hDup, ↓reduceIte, Bool.false_eq_true] at hs ⊢
  · exact ⟨(hR8 _).trans hs.1, (hR8 _).trans hs.2.1, (hR8 _).trans hs.2.2.1, (hR8 _).trans hs.2.2.2.1,
      (hPk _).trans hs.2.2.2.2.1, (hPk _).trans hs.2.2.2.2.2.1, (hR64 _).trans hs.2.2.2.2.2.2.1,
      (hR64 _).trans hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  · exact ⟨(hR8 _).trans hs.1, hs.2⟩

/-- **THEOREM 2 (`op23_handleTradeWithMatcher_accessed_nonDup` — ZERO `hNoDup`!)**:
    Directly from `handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi ...) = .ok () sPost`
    and `AgaveTxBounds` — with **ZERO `hNoDup` hypothesis!** — proves that EVERY slot accessed
    by Op 23 (`0..5`, all `k` markets `6..6+k-1`, AND optional `extraAcc` at `6+k` when present)
    is strictly non-duplicate (`isDup = false`)! -/
theorem op23_handleTradeWithMatcher_accessed_nonDup
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (progId : Pubkey) (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 8 ∧ 6 + k ≤ metas.length ∧
      (∀ j (hj : j < metas.length), j < 6 + k →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) ∧
      (∀ h7 : 7 + k ≤ metas.length,
        ((txAccSpecs c metas signers)[6 + k]'(by rw [txAccSpecs_length]; omega)).isDup = false) := by
  have hv0 := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hvW := validSerializedInput_of_mem_eq
    (s1 := serializeTx c metas signers ix progId)
    (s2 := serializeTxWithCpi c metas signers ix progId hCpi) rfl hv0
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  obtain ⟨k, hk1, hk8, h6k, hPre, hEx⟩ :=
    op23_accessed_nonDup_of_valid rfl (by rw [hLenS]; exact hB.1) hvW hCall
  exact ⟨k, hk1, hk8, hLenS ▸ h6k, fun j hj hlt => hPre j (hLenS ▸ hj) hlt, fun h7 => hEx (hLenS ▸ h7)⟩

/-- **HELPER 2a (`commitTx_readOnly_or_writable_nonDup`)**:
    `commitTx` ONLY commits non-duplicate writable slots (`isDup = false`) — every duplicate slot
    (`isDup = true`) is completely skipped! -/
theorem commitTx_readOnly_or_writable_nonDup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) (k : Pubkey) :
    (commitTx c metas signers sPost).accts k = c.accts k ∨
    ∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      (commitTx c metas signers sPost).accts k =
        some (readChainAcctFromSlot sPost k
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          (c.acctOrEmpty k).executable) := by
  cases hw : metaIsWritable metas k with
  | false => exact Or.inl (commitTx_readOnly_eq c metas signers sPost hw)
  | true => exact Or.inr (commitTx_writable_slot c metas signers sPost hw)

/-- **HELPER 2b (`commitTx_committed_slot_disjoint_from_accessed`)**:
    ANY committed non-dup slot `j ≠ i` (where `i < 6 + k` is any Op 23 accessed slot, whose
    `isDup = false` is proven by `op23_handleTradeWithMatcher_accessed_nonDup` with ZERO `hNoDup`!)
    has a strictly distinct pubkey AND a completely disjoint serialized memory slot from slot `i`
    (even across `i`'s full realloc window `[+0 .. +88 + dataLen + 10240)`)! -/
theorem commitTx_committed_slot_disjoint_from_accessed
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : j ≠ i)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let specs := txAccSpecs c metas signers
    (metas[j]'hj).key ≠ (metas[i]'hi).key ∧
    ((accPtr ACC_MEM_LO specs j).toNat + (specs[j]'(by rw [txAccSpecs_length]; exact hj)).stride.toNat ≤
       (accPtr ACC_MEM_LO specs i).toNat ∨
     (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'(by rw [txAccSpecs_length]; exact hi)).stride.toNat ≤
       (accPtr ACC_MEM_LO specs j).toNat) := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hLenS : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  exact ⟨txAccSpecs_nonDup_key_ne c metas signers hj hi hne hndj hndi,
    hv.slots_disjoint (hLenS ▸ hj) (hLenS ▸ hi) hne⟩

/-! ===========================================================================
    SECTION 3: 0-HYPOTHESIS CONCRETE SUCCEEDING MATCHER WITNESS
    =========================================================================== -/

/-- Concrete external PropAMM matcher CPI handler that delegates System & SPL v1 to
    `defaultCpiHandler`, and on any external single-info call `[info0]` where `info0` is writable &
    callee-owned, writes `val` (`MAGIC_MRET`) at `info0.dataPtr + off`, updates `matcherCtx`'s own
    lamports to `lamVal`, AND reallocs `matcherCtx`'s own `dataLen` to `newLen`! -/
def concreteReallocMatcherCpi (off val lamVal newLen : UInt64) : VerifyCpiHandler := fun mem inv =>
  if memIsZero32 mem inv.progKeyPtr then defaultCpiHandler mem inv
  else if (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
           memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
           memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
           memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) then defaultCpiHandler mem inv
  else
    match inv.infos with
    | [info0] =>
      if cpiCalleeIsWritable mem inv 0 info0 &&
         memEq32 mem info0.ownerPtr inv.progKeyPtr &&
         decide (info0.dataPtr.toNat + off.toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat) &&
         decide (info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) &&
         decide (info0.lamportsPtr.toNat + 16 < 2 ^ 64) &&
         decide (info0.infoPtr.toNat + 24 < 2 ^ 64) then
        let m1 := memWriteU64 mem (info0.dataPtr + off) val
        let m2 := memWriteU64 m1 info0.lamportsPtr lamVal
        let m3 := memWriteU64 m2 (info0.lamportsPtr + 8) newLen
        (0, memWriteU64 m3 (info0.infoPtr + 16) newLen)
      else (1, mem)
    | _ => (1, mem)

private theorem memWriteU64_eq_of_not_inSpan (mem : UInt64 → UInt8) (p val x : UInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpan p 8 x) :
    memWriteU64 mem p val x = mem x := by
  have hNe : ∀ k : Nat, k < 8 → x ≠ p + UInt64.ofNat k := fun k hk heq => by
    apply hOut; unfold inSpan
    have hpk := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
    rw [heq, hpk]; have : (8 : UInt64).toNat = 8 := rfl; omega
  unfold memWriteU64 memWriteU8
  have h0 : x ≠ p := by simpa [u64_add_0] using hNe 0 (by decide)
  have h1 : x ≠ p + 1 := hNe 1 (by decide)
  have h2 : x ≠ p + 2 := hNe 2 (by decide)
  have h3 : x ≠ p + 3 := hNe 3 (by decide)
  have h4 : x ≠ p + 4 := hNe 4 (by decide)
  have h5 : x ≠ p + 5 := hNe 5 (by decide)
  have h6 : x ≠ p + 6 := hNe 6 (by decide)
  have h7 : x ≠ p + 7 := hNe 7 (by decide)
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **0-Hypothesis `CpiPolicy` Proof for `concreteReallocMatcherCpi`**:
    A concrete matcher that writes quote bytes, changes its own lamports, AND reallocs its own
    `dataLen` satisfies `CpiPolicy progId` with ZERO hypotheses! -/
theorem concreteReallocMatcherCpi_satisfies_cpiPolicy (progId : Pubkey) (off val lamVal newLen : UInt64) :
    CpiPolicy progId (concreteReallocMatcherCpi off val lamVal newLen) := by
  constructor
  · intro mem inv hSysOrSpl; unfold concreteReallocMatcherCpi
    rcases hSysOrSpl with hSpl | hSys
    · by_cases hz : memIsZero32 mem inv.progKeyPtr = true
      · simp [hz]
      · have ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
            memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
            memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
            memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = true := by
          simp [isSplTokenV1Inv] at hSpl; simp [hSpl]
        simp [hz, ht]
    · unfold isSystemProgInv at hSys; simp [hSys]
  · intro mem mem' inv hNotSpl hNotSys _ hOk
    unfold concreteReallocMatcherCpi at hOk
    have hSysF : memIsZero32 mem inv.progKeyPtr = false := by
      cases hz : memIsZero32 mem inv.progKeyPtr
      · rfl
      · exact absurd hz hNotSys
    have hTokF : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
        memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
        memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
        memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
      cases ht : (memReadU64 mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
          memReadU64 mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
          memReadU64 mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
          memReadU64 mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3)
      · rfl
      · exfalso; apply hNotSpl; simp only [Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩
    simp only [hSysF, hTokF, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hInfos : inv.infos with
    | nil => rw [hInfos] at hOk; cases hOk
    | cons info0 rest =>
      cases rest with
      | cons _ _ => rw [hInfos] at hOk; cases hOk
      | nil =>
        rw [hInfos] at hOk; dsimp only at hOk
        by_cases hCond : (cpiCalleeIsWritable mem inv 0 info0 && memEq32 mem info0.ownerPtr inv.progKeyPtr &&
            decide (info0.dataPtr.toNat + off.toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat) &&
            decide (info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) &&
            decide (info0.lamportsPtr.toNat + 16 < 2 ^ 64) &&
            decide (info0.infoPtr.toNat + 24 < 2 ^ 64)) = true
        · simp only [hCond, ↓reduceIte, Prod.mk.injEq] at hOk
          obtain ⟨_, rfl⟩ := hOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
          obtain ⟨⟨⟨⟨⟨hW0, hO0⟩, hFit⟩, hNW⟩, hLamNW⟩, hInfNW⟩ := hCond
          have hIn0 : info0 ∈ [info0] := List.mem_cons_self
          have hbo : (info0.dataPtr + off).toNat = info0.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
          have hL8 : (info0.lamportsPtr + 8).toNat = info0.lamportsPtr.toNat + 8 :=
            u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
          have hI16 : (info0.infoPtr + 16).toNat = info0.infoPtr.toNat + 16 :=
            u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
          refine ⟨fun x hND hNL hNDL => ?_, fun info hIn _ hNotOwn _ => ?_, fun hAccLo x hxLt hNI => ?_⟩
          · have ⟨hNI16, hNDL8⟩ := hNDL info0 hIn0 hW0 hO0
            have hND0 := hND info0 hIn0 hW0 hO0; have hNL0 := hNL info0 hIn0 hW0
            rw [memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) hNI16,
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) hNDL8,
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) hNL0,
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) fun hin => hND0 (by
                  unfold inSpan at hin; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)]
          · have hEq : info = info0 := by simpa using hIn
            subst hEq; rw [hO0] at hNotOwn; cases hNotOwn
          · have hLo := hAccLo info0 hIn0; have hNI0 := hNI info0 hIn0 hW0 hO0
            rw [memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) hNI0,
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) (fun hin => by unfold inSpan at hin; omega),
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) (fun hin => by unfold inSpan at hin; omega),
                memWriteU64_eq_of_not_inSpan _ _ _ x (by omega) (fun hin => by unfold inSpan at hin; omega)]
        · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk

/-- Part A of witness: construct concrete initial `SvmState` `s` with required header fields. -/
private theorem build_witness_state (w0Val : UInt64) :
    let hCpi := concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128
    let matcherProg : UInt64 := ACC_MEM_LO
    let matcherCtx  : UInt64 := ACC_MEM_LO + 0x10000
    let reqPtr      : UInt64 := STACK_MEM_HI - 1024
    ∃ s : SvmState,
      s.stackSp = reqPtr ∧ s.cpiHandler = hCpi ∧ s.txDataAllocated = 0 ∧
      s.mem reqPtr = 2 ∧
      s.mem (matcherCtx + ABI.accIsWritableOffset) = 1 ∧
      s.mem (matcherCtx + ABI.accIsSignerOffset) = 0 ∧
      s.readU64 (matcherCtx + ABI.accDataLenOffset) = 64 ∧
      readPubkey s (AccountView.keyPtr matcherProg) = ⟨w0Val, 0, 0, 0⟩ ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = ⟨w0Val, 0, 0, 0⟩ := by
  let hCpi := concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128
  let matcherProg : UInt64 := ACC_MEM_LO
  let matcherCtx  : UInt64 := ACC_MEM_LO + 0x10000
  let reqPtr      : UInt64 := STACK_MEM_HI - 1024
  let m0 : SvmState := { mem := fun _ => 0, stackSp := reqPtr, cpiHandler := hCpi, txDataAllocated := 0 }
  obtain ⟨s, hsEq⟩ : ∃ s : SvmState,
      s = ((((m0.writeU64 (AccountView.keyPtr matcherProg) w0Val).writeU64
        (AccountView.ownerPtr matcherCtx) w0Val).writeU8
        (matcherCtx + ABI.accIsWritableOffset) 1).writeU64
        (matcherCtx + ABI.accDataLenOffset) 64).writeU8 reqPtr 2 := ⟨_, rfl⟩
  have hZeroR : ∀ p : UInt64, m0.readU64 p = 0 := fun _ => by
    dsimp only [m0]; unfold SvmState.readU64 SvmState.readU32; simp
  have hSRZ : ∀ p : UInt64, p.toNat + 8 ≤ 2 ^ 64 →
      spansDisjoint (AccountView.keyPtr matcherProg) 8 p 8 →
      spansDisjoint (AccountView.ownerPtr matcherCtx) 8 p 8 →
      spansDisjoint (matcherCtx + ABI.accDataLenOffset) 8 p 8 →
      ¬ inSpan p 8 (matcherCtx + ABI.accIsWritableOffset) → ¬ inSpan p 8 reqPtr →
      s.readU64 p = 0 := fun p hp h1 h2 h3 h4 h5 => by
    have hEq : s.readU64 p = m0.readU64 p := by
      rw [hsEq]
      refine (readU64_eq_of_memEqRange hp fun x hx => mem_writeU8_ne _ _ _ _ fun heq => h5 (by rw [← heq]; exact hx)).trans ?_
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) hp h3]
      refine (readU64_eq_of_memEqRange hp fun x hx => mem_writeU8_ne _ _ _ _ fun heq => h4 (by rw [← heq]; exact hx)).trans ?_
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) hp h2,
          readU64_writeU64_disjoint_span _ _ _ _ (by decide) hp h1]
    exact hEq.trans (hZeroR p)
  refine ⟨s, by rw [hsEq]; rfl, by rw [hsEq]; rfl, by rw [hsEq]; rfl,
    by rw [hsEq]; exact mem_writeU8_same _ _ _,
    by rw [hsEq, mem_writeU8_ne _ _ _ _ (by decide),
        mem_writeU64_outside_span _ _ _ _ (by decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
        mem_writeU8_same],
    by rw [hsEq, mem_writeU8_ne _ _ _ _ (by decide),
        mem_writeU64_outside_span _ _ _ _ (by decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
        mem_writeU8_ne _ _ _ _ (by decide),
        mem_writeU64_outside_span _ _ _ _ (by decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
        mem_writeU64_outside_span _ _ _ _ (by decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide)],
    ?_, ?_, ?_⟩
  · have h1 : s.readU64 (matcherCtx + ABI.accDataLenOffset) =
        ((((m0.writeU64 (AccountView.keyPtr matcherProg) w0Val).writeU64
          (AccountView.ownerPtr matcherCtx) w0Val).writeU8
          (matcherCtx + ABI.accIsWritableOffset) 1).writeU64
          (matcherCtx + ABI.accDataLenOffset) 64).readU64 (matcherCtx + ABI.accDataLenOffset) := by
      rw [hsEq]; exact readU64_eq_of_memEqRange (by decide) fun x hx =>
        mem_writeU8_ne _ _ _ _ fun heq => by subst heq; unfold inSpan at hx; revert hx; decide
    rw [h1, SvmState.readU64_writeU64_same]
  · unfold readPubkey
    have h0 : s.readU64 (AccountView.keyPtr matcherProg) = w0Val := by
      rw [hsEq]
      refine (readU64_eq_of_memEqRange (by decide) fun x hx => mem_writeU8_ne _ _ _ _ fun heq => by subst heq; unfold inSpan at hx; revert hx; decide).trans ?_
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide))]
      refine (readU64_eq_of_memEqRange (by decide) fun x hx => mem_writeU8_ne _ _ _ _ fun heq => by subst heq; unfold inSpan at hx; revert hx; decide).trans ?_
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide)),
          SvmState.readU64_writeU64_same]
    rw [h0,
      hSRZ (AccountView.keyPtr matcherProg + 8) (by decide) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
      hSRZ (AccountView.keyPtr matcherProg + 16) (by decide) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
      hSRZ (AccountView.keyPtr matcherProg + 24) (by decide) (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide)]
  · unfold readPubkey
    have h0 : s.readU64 (AccountView.ownerPtr matcherCtx) = w0Val := by
      rw [hsEq]
      refine (readU64_eq_of_memEqRange (by decide) fun x hx => mem_writeU8_ne _ _ _ _ fun heq => by subst heq; unfold inSpan at hx; revert hx; decide).trans ?_
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by decide) (by decide) (Or.inr (by decide))]
      refine (readU64_eq_of_memEqRange (by decide) fun x hx => mem_writeU8_ne _ _ _ _ fun heq => by subst heq; unfold inSpan at hx; revert hx; decide).trans ?_
      rw [SvmState.readU64_writeU64_same]
    rw [h0,
      hSRZ (AccountView.ownerPtr matcherCtx + 8) (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
      hSRZ (AccountView.ownerPtr matcherCtx + 16) (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide),
      hSRZ (AccountView.ownerPtr matcherCtx + 24) (by decide) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) (by intro ⟨h1, h2⟩; revert h1 h2; decide) (by intro ⟨h1, h2⟩; revert h1 h2; decide)]

private theorem writeMeta_exists_ok (p acc : UInt64) (w sig : UInt8) (s : SvmState) :
    ∃ s', CPI.writeMeta p acc w sig s = .ok () s' := ⟨_, rfl⟩

private theorem writeAccountInfo_exists_ok (p acc : UInt64) (s : SvmState) :
    ∃ s', CPI.writeAccountInfo p acc s = .ok () s' := ⟨_, rfl⟩

private theorem writeInstruction_exists_ok (p prog metas nMetas data dLen : UInt64) (s : SvmState) :
    ∃ s', CPI.writeInstruction p prog metas nMetas data dLen s = .ok () s' := ⟨_, rfl⟩

/-- Part B1 of witness: given an opaque `sPre` ready for `sysInvokeSignedC`, execute CPI and verify writes. -/
private theorem witness_sysInvokeSignedC_ok
    (sPre : SvmState)
    (hCpiPre : sPre.cpiHandler = concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128)
    (hTx0Pre : sPre.txDataAllocated = 0)
    (hInfos : (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256) (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0
      sPre.callerProgramId sPre.txDataAllocated).infos =
      [{ infoPtr := STACK_MEM_HI - 1024 - 256 + 88,
         keyPtr := AccountView.keyPtr (ACC_MEM_LO + 0x10000),
         lamportsPtr := ACC_MEM_LO + 0x10000 + ABI.accLamportsOffset,
         dataLen := 64,
         dataPtr := AccountView.dataPtr (ACC_MEM_LO + 0x10000),
         ownerPtr := AccountView.ownerPtr (ACC_MEM_LO + 0x10000),
         isSigner := false, isWritable := true }])
    (hPriv : cpiPrivilegesValid sPre.mem (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
      (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated) = true)
    (hW0 : cpiCalleeIsWritable sPre.mem (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
      (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated) 0
      { infoPtr := STACK_MEM_HI - 1024 - 256 + 88,
        keyPtr := AccountView.keyPtr (ACC_MEM_LO + 0x10000),
        lamportsPtr := ACC_MEM_LO + 0x10000 + ABI.accLamportsOffset,
        dataLen := 64,
        dataPtr := AccountView.dataPtr (ACC_MEM_LO + 0x10000),
        ownerPtr := AccountView.ownerPtr (ACC_MEM_LO + 0x10000),
        isSigner := false, isWritable := true } = true)
    (hOwnEq : memEq32 sPre.mem (AccountView.ownerPtr (ACC_MEM_LO + 0x10000))
      (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
        (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr = true)
    (hNotSys : memIsZero32 sPre.mem (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
      (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr = false)
    (hNotTok : (memReadU64 sPre.mem (decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
        (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 sPre.mem ((decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
        (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 sPre.mem ((decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
        (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 sPre.mem ((decodeCpiInvocation sPre.mem (STACK_MEM_HI - 1024 - 256)
        (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated).progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false) :
    ∃ s' : SvmState,
      sysInvokeSignedC (STACK_MEM_HI - 1024 - 256) (STACK_MEM_HI - 1024 - 256 + 88) 1 0 0 sPre = .ok 0 s' ∧
      s'.readU64 (AccountView.dataPtr (ACC_MEM_LO + 0x10000)) = MAGIC_MRET.toUInt64 ∧
      s'.readU64 (ACC_MEM_LO + 0x10000 + ABI.accLamportsOffset) = 999 ∧
      s'.readU64 (ACC_MEM_LO + 0x10000 + ABI.accDataLenOffset) = 128 := by
  let matcherCtx : UInt64 := ACC_MEM_LO + 0x10000
  let buf : UInt64 := STACK_MEM_HI - 1024 - 256
  let inv := decodeCpiInvocation sPre.mem buf (buf + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated
  let info0 : CpiAccountInfo :=
    { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
      lamportsPtr := matcherCtx + ABI.accLamportsOffset, dataLen := 64,
      dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
      isSigner := false, isWritable := true }
  have hInfos' : inv.infos = [info0] := hInfos
  have hW0' : cpiCalleeIsWritable sPre.mem inv 0 info0 = true := hW0
  have hOwnEq' : memEq32 sPre.mem info0.ownerPtr inv.progKeyPtr = true := hOwnEq
  have hPriv' : cpiPrivilegesValid sPre.mem inv = true := hPriv
  have hNotSys' : memIsZero32 sPre.mem inv.progKeyPtr = false := hNotSys
  have hNotTok' : (memReadU64 sPre.mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := hNotTok
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = memWriteU64 sPre.mem (info0.dataPtr + 0) MAGIC_MRET.toUInt64 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = memWriteU64 m1 info0.lamportsPtr 999 := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = memWriteU64 m2 (info0.lamportsPtr + 8) 128 := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ m4, m4 = memWriteU64 m3 (info0.infoPtr + 16) 128 := ⟨_, rfl⟩
  have hHandCall : sPre.cpiHandler sPre.mem inv = (0, m4) := by
    rw [hCpiPre]; unfold concreteReallocMatcherCpi
    simp only [hNotSys', hNotTok', Bool.false_eq_true, ↓reduceIte, hInfos', hW0', hOwnEq', Bool.true_and]
    simp only [show decide (info0.dataPtr.toNat + (0 : UInt64).toNat + 8 ≤ info0.dataPtr.toNat + info0.dataLen.toNat) = true by decide,
      show decide (info0.dataPtr.toNat + info0.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) = true by decide,
      show decide (info0.lamportsPtr.toNat + 16 < 2 ^ 64) = true by decide,
      show decide (info0.infoPtr.toNat + 24 < 2 ^ 64) = true by decide, Bool.and_true, ↓reduceIte]
    rw [hm4, hm3, hm2, hm1]
  have hM4Info16 : memReadU64 m4 (info0.infoPtr + 16) = 128 := by
    rw [hm4]; exact memReadU64_writeU64_same m3 (info0.infoPtr + 16) 128
  have hMetaAllow := cpiMetaAllowsWrite_of_calleeWritable sPre.mem inv 0 info0 hW0'
  have hGrowth : cpiTotalDataIncrease sPre.mem m4 inv inv.infos = 64 := by
    rw [hInfos']; unfold cpiTotalDataIncrease
    simp only [hMetaAllow, hOwnEq', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hM4Info16,
      cpiTotalDataIncrease]
    dsimp only [info0]; decide
  let windows := inv.infos.filterMap (cpiWriteWindowOf sPre.mem m4 inv)
  let s' : SvmState :=
    { sPre with mem := fun a => if windows.any (·.contains a) then m4 a else sPre.mem a, txDataAllocated := 64 }
  have hSysOk : sysInvokeSignedC buf (buf + 88) 1 0 0 sPre = .ok 0 s' := by
    unfold sysInvokeSignedC
    simp only [show (buf == 0 || ((1 : UInt64) != 0 && buf + 88 == 0) || (1 : UInt64) > 255) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    change (if (!cpiPrivilegesValid sPre.mem inv) = true then SvmStep.ok 1 sPre else
      let p := sPre.cpiHandler sPre.mem inv
      if (p.1 != 0) = true then SvmStep.ok p.1 sPre else
      let growth := cpiTotalDataIncrease sPre.mem p.2 inv inv.infos
      let newTxAlloc := sPre.txDataAllocated + growth
      if (newTxAlloc < sPre.txDataAllocated || newTxAlloc > MAX_TX_DATA_ALLOC) = true then SvmStep.ok 1 sPre else
      let ws := inv.infos.filterMap (cpiWriteWindowOf sPre.mem p.2 inv)
      SvmStep.ok 0 { sPre with mem := fun a => if ws.any (·.contains a) then p.2 a else sPre.mem a, txDataAllocated := newTxAlloc }) = SvmStep.ok 0 s'
    rw [hPriv']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hHandCall]; dsimp only
    rw [show ((0 : UInt64) != 0) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hGrowth, hTx0Pre]
    rw [show ((0 : UInt64) + 64 < 0 || (0 : UInt64) + 64 > MAX_TX_DATA_ALLOC) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hMemWin : ∀ a : UInt64, cpiAddrWritable sPre.mem m4 inv a = true → s'.mem a = m4 a := fun a ha => by
    change (if windows.any (·.contains a) then m4 a else sPre.mem a) = m4 a
    rw [filterMap_any_contains_eq_cpiAddrWritable]
    change (if cpiAddrWritable sPre.mem m4 inv a = true then m4 a else sPre.mem a) = m4 a; rw [ha]; rfl
  have hPostData : s'.readU64 (AccountView.dataPtr matcherCtx) = MAGIC_MRET.toUInt64 := by
    have hEq : s'.readU64 (AccountView.dataPtr matcherCtx) = { sPre with mem := m1 }.readU64 (AccountView.dataPtr matcherCtx) := by
      apply readU64_eq_of_memEqRange (by decide)
      intro x hx
      rw [hMemWin x (cpiAddrWritable_of_owned_data sPre.mem m4 inv info0 x (by rw [hInfos']; exact List.mem_cons_self)
        hMetaAllow hOwnEq' (by decide) (UInt64.lt_iff_toNat_lt.mpr (by
          unfold inSpan at hx; rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr hx.1)]
          have : (8 : UInt64).toNat = 8 := rfl; have : info0.dataLen.toNat = 64 := rfl; omega)))]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hD1 : (info0.infoPtr + 16).toNat + 8 ≤ (AccountView.dataPtr matcherCtx).toNat := by decide
      have hD2 : (info0.lamportsPtr + 8).toNat + 8 ≤ (AccountView.dataPtr matcherCtx).toNat := by decide
      have hD3 : info0.lamportsPtr.toNat + 8 ≤ (AccountView.dataPtr matcherCtx).toNat := by decide
      rw [hm4, memWriteU64_eq_of_not_inSpan m3 (info0.infoPtr + 16) 128 x (by decide) (fun hin => by unfold inSpan at hx hin; omega),
          hm3, memWriteU64_eq_of_not_inSpan m2 (info0.lamportsPtr + 8) 128 x (by decide) (fun hin => by unfold inSpan at hx hin; omega),
          hm2, memWriteU64_eq_of_not_inSpan m1 info0.lamportsPtr 999 x (by decide) (fun hin => by unfold inSpan at hx hin; omega)]
    rw [hEq, ← memReadU64_eq_readU64]; change memReadU64 m1 info0.dataPtr = MAGIC_MRET.toUInt64
    rw [hm1, u64_add_0]; exact memReadU64_writeU64_same sPre.mem info0.dataPtr MAGIC_MRET.toUInt64
  have hPostLam : s'.readU64 (matcherCtx + ABI.accLamportsOffset) = 999 := by
    have hEq : s'.readU64 (matcherCtx + ABI.accLamportsOffset) = { sPre with mem := m2 }.readU64 info0.lamportsPtr := by
      apply readU64_eq_of_memEqRange (by decide)
      intro x hx
      have hW : cpiAddrWritable sPre.mem m4 inv x = true := by
        unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info0, by rw [hInfos']; exact List.mem_cons_self, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        simp only [hMetaAllow, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOwnEq', Bool.true_or, CpiWriteWindow.contains]
        have hlt : x - info0.lamportsPtr < 8 := UInt64.lt_iff_toNat_lt.mpr (by
          unfold inSpan at hx; rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr hx.1)]; omega)
        simp [hlt]
      rw [hMemWin x hW]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hL1 : (info0.infoPtr + 16).toNat + 8 ≤ (matcherCtx + ABI.accLamportsOffset).toNat := by decide
      have hL2 : (matcherCtx + ABI.accLamportsOffset).toNat + 8 = (info0.lamportsPtr + 8).toNat := by decide
      rw [hm4, memWriteU64_eq_of_not_inSpan m3 (info0.infoPtr + 16) 128 x (by decide) (fun hin => by unfold inSpan at hx hin; omega),
          hm3, memWriteU64_eq_of_not_inSpan m2 (info0.lamportsPtr + 8) 128 x (by decide) (fun hin => by unfold inSpan at hx hin; omega)]
    rw [hEq, ← memReadU64_eq_readU64]; change memReadU64 m2 info0.lamportsPtr = 999
    rw [hm2]; exact memReadU64_writeU64_same m1 info0.lamportsPtr 999
  have hPostLen : s'.readU64 (matcherCtx + ABI.accDataLenOffset) = 128 := by
    have hEq : s'.readU64 (matcherCtx + ABI.accDataLenOffset) = { sPre with mem := m3 }.readU64 (info0.lamportsPtr + 8) := by
      apply readU64_eq_of_memEqRange (by decide)
      intro x hx
      rw [hMemWin x (cpiAddrWritable_of_owned_dataLen sPre.mem m4 inv info0 x (by rw [hInfos']; exact List.mem_cons_self)
        hMetaAllow hOwnEq' (UInt64.lt_iff_toNat_lt.mpr (by
          unfold inSpan at hx; have hL8 : info0.lamportsPtr + 8 = matcherCtx + ABI.accDataLenOffset := by decide
          rw [hL8, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr hx.1)]; omega)))]
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hN1 : (info0.infoPtr + 16).toNat + 8 ≤ (matcherCtx + ABI.accDataLenOffset).toNat := by decide
      rw [hm4, memWriteU64_eq_of_not_inSpan m3 (info0.infoPtr + 16) 128 x (by decide)
        (fun hin => by unfold inSpan at hx hin; omega)]
    rw [hEq, ← memReadU64_eq_readU64]; change memReadU64 m3 (info0.lamportsPtr + 8) = 128
    rw [hm3]; exact memReadU64_writeU64_same m2 (info0.lamportsPtr + 8) 128
  exact ⟨s', hSysOk, hPostData, hPostLam, hPostLen⟩

/-- Part B2 of witness: execute `Program.cpiCallMatcher` on an opaque `s` satisfying Part A. -/
private theorem cpiCallMatcher_succeeds_of_witness_props
    (w0Val : UInt64) (hNe0 : w0Val ≠ 0) (hNeTok : w0Val ≠ CPI.TOKEN_PROG_W0) (s : SvmState)
    (hSpS : s.stackSp = STACK_MEM_HI - 1024)
    (hCpiS : s.cpiHandler = concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128)
    (hTx0S : s.txDataAllocated = 0)
    (hMcWrt : s.mem (ACC_MEM_LO + 0x10000 + ABI.accIsWritableOffset) = 1)
    (hMcSig : s.mem (ACC_MEM_LO + 0x10000 + ABI.accIsSignerOffset) = 0)
    (hMcDlen : s.readU64 (ACC_MEM_LO + 0x10000 + ABI.accDataLenOffset) = 64)
    (hMpKey : readPubkey s (AccountView.keyPtr ACC_MEM_LO) = ⟨w0Val, 0, 0, 0⟩)
    (hMcOwn : readPubkey s (AccountView.ownerPtr (ACC_MEM_LO + 0x10000)) = ⟨w0Val, 0, 0, 0⟩) :
    ∃ s' : SvmState,
      Program.cpiCallMatcher ACC_MEM_LO (ACC_MEM_LO + 0x10000) 0 0 (STACK_MEM_HI - 1024) (((80 : UInt64) <<< 8) ||| 1) s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr (ACC_MEM_LO + 0x10000)) = MAGIC_MRET.toUInt64 ∧
      s'.readU64 (ACC_MEM_LO + 0x10000 + ABI.accLamportsOffset) = 999 ∧
      s'.readU64 (ACC_MEM_LO + 0x10000 + ABI.accDataLenOffset) = 128 := by
  let matcherProg : UInt64 := ACC_MEM_LO
  let matcherCtx  : UInt64 := ACC_MEM_LO + 0x10000
  let reqPtr      : UInt64 := STACK_MEM_HI - 1024
  let packedMeta  : UInt64 := ((80 : UInt64) <<< 8) ||| 1
  let buf         : UInt64 := reqPtr - 256
  let s1 : SvmState := { s with stackSp := buf }
  obtain ⟨s2, hWM0⟩ := writeMeta_exists_ok (buf + 40) matcherCtx 1 0 s1
  obtain ⟨s3, hWI0⟩ := writeAccountInfo_exists_ok (buf + 88) matcherCtx s2
  obtain ⟨sPre, hWIX⟩ := writeInstruction_exists_ok buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr 80 s3
  have hM0 := writeMeta_ok_spec (buf + 40) matcherCtx 1 0 s1 s2 (by decide) hWM0
  have hI0 := writeAccountInfo_ok_spec (buf + 88) matcherCtx s2 s3 (by decide) hWI0
  have hIx := writeInstruction_ok_spec buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr 80 s3 sPre (by decide) hWIX
  have hFrS2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s2.mem x = s.mem x := fun x hx =>
    hM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; have : (buf + 40).toNat + 10 ≤ ACC_MEM_LO.toNat := (by decide); omega)
  have hFrPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    (hIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; have : buf.toNat + 40 ≤ ACC_MEM_LO.toNat := (by decide); omega)).trans <|
    (hI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; have : (buf + 88).toNat + 51 ≤ ACC_MEM_LO.toNat := (by decide); omega)).trans
    (hFrS2 x hx)
  let inv := decodeCpiInvocation sPre.mem buf (buf + 88) 1 0 0 sPre.callerProgramId sPre.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr matcherProg := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.1
  have hInvMP : inv.metasPtr = buf + 40 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.1
  have hInvML : inv.metasLen = 1 := by
    unfold inv decodeCpiInvocation; dsimp only; rw [memReadU64_eq_readU64]; exact hIx.2.2.2.2.2.2.1
  have hInfo0R64 : ∀ c : UInt64, c.toNat + 8 ≤ 51 → sPre.readU64 (buf + 88 + c) = s3.readU64 (buf + 88 + c) := fun c hc => by
    have h88 : (buf + 88).toNat = buf.toNat + 88 := by decide
    have hB : buf.toNat + 256 < 2 ^ 64 := by decide
    have ha := u64_add_toNat_noWrap (a := buf + 88) (b := c) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hIx.2.2.2.2.2.2.2.2.2 x fun hin => by unfold inSpan at hx; unfold inSpanNat at hin; omega
  have hMeta0Pre : ∀ x, inSpanNat (buf + 40) 10 x → sPre.mem x = s2.mem x := fun x hx =>
    (hIx.2.2.2.2.2.2.2.2.2 x fun hin => by unfold inSpanNat at hx hin; have : (buf + 40).toNat = buf.toNat + 40 := (by decide); omega).trans
    (hI0.2.2.2.2.2.2.2.2.2.2.2 x fun hin => by
      unfold inSpanNat at hx hin; have : (buf + 40).toNat = buf.toNat + 40 := by decide
      have : (buf + 88).toNat = buf.toNat + 88 := (by decide); omega)
  have hMetas : decodeCpiMetas sPre.mem inv.metasPtr inv.metasLen.toNat =
      [{ pubkeyPtr := AccountView.keyPtr matcherCtx, isWritable := true, isSigner := false }] := by
    rw [hInvMP, hInvML]
    change ([{ pubkeyPtr := memReadU64 sPre.mem (buf + 40),
               isWritable := sPre.mem (buf + 40 + 8) != 0, isSigner := sPre.mem (buf + 40 + 9) != 0 }] : List CpiAccountMeta) = _
    have hk : memReadU64 sPre.mem (buf + 40) = AccountView.keyPtr matcherCtx := by
      rw [memReadU64_eq_readU64]
      exact (readU64_eq_of_memEqRange (by decide) fun x hx =>
        hMeta0Pre x ⟨hx.1, by have := hx.2; have : (8 : UInt64).toNat = 8 := rfl; omega⟩).trans hM0.2.2.2.2.1
    have hw : sPre.mem (buf + 40 + 8) = 1 := (hMeta0Pre _ (by unfold inSpanNat; decide)).trans hM0.2.2.2.2.2.1
    have hs : sPre.mem (buf + 40 + 9) = 0 := (hMeta0Pre _ (by unfold inSpanNat; decide)).trans hM0.2.2.2.2.2.2.1
    rw [hk, hw, hs]; rfl
  let info0 : CpiAccountInfo :=
    { infoPtr := buf + 88, keyPtr := AccountView.keyPtr matcherCtx,
      lamportsPtr := matcherCtx + ABI.accLamportsOffset, dataLen := 64,
      dataPtr := AccountView.dataPtr matcherCtx, ownerPtr := AccountView.ownerPtr matcherCtx,
      isSigner := false, isWritable := true }
  have hInfos : inv.infos = [info0] := by
    unfold inv decodeCpiInvocation; dsimp only
    change [{ infoPtr := buf + 88, keyPtr := memReadU64 sPre.mem (buf + 88),
              lamportsPtr := memReadU64 sPre.mem (buf + 88 + 8), dataLen := memReadU64 sPre.mem (buf + 88 + 16),
              dataPtr := memReadU64 sPre.mem (buf + 88 + 24), ownerPtr := memReadU64 sPre.mem (buf + 88 + 32),
              isSigner := sPre.mem (buf + 88 + 48) != 0, isWritable := sPre.mem (buf + 88 + 49) != 0 }] = [info0]
    have hD2 : s2.readU64 (matcherCtx + ABI.accDataLenOffset) = 64 :=
      (readU64_eq_of_memEqRange (by decide) fun x hx =>
        hFrS2 x (by unfold inSpan at hx; have : ACC_MEM_LO.toNat ≤ (matcherCtx + ABI.accDataLenOffset).toNat := (by decide); omega)).trans hMcDlen
    have hW2 : s2.mem (matcherCtx + ABI.accIsWritableOffset) = 1 := (hFrS2 _ (by decide)).trans hMcWrt
    have hS2 : s2.mem (matcherCtx + ABI.accIsSignerOffset) = 0 := (hFrS2 _ (by decide)).trans hMcSig
    have hM48 : sPre.mem (buf + 88 + 48) = s3.mem (buf + 88 + 48) := hIx.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; decide)
    have hM49 : sPre.mem (buf + 88 + 49) = s3.mem (buf + 88 + 49) := hIx.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; decide)
    simp only [memReadU64_eq_readU64]
    rw [show buf + 88 = buf + 88 + 0 from (u64_add_0 _).symm, hInfo0R64 0 (by decide), u64_add_0, hI0.2.2.2.2.1,
        hInfo0R64 8 (by decide), hI0.2.2.2.2.2.1, hInfo0R64 16 (by decide), hI0.2.2.2.2.2.2.1, hD2,
        hInfo0R64 24 (by decide), hI0.2.2.2.2.2.2.2.1, hInfo0R64 32 (by decide), hI0.2.2.2.2.2.2.2.2.1,
        hM48, hI0.2.2.2.2.2.2.2.2.2.1, hS2, hM49, hI0.2.2.2.2.2.2.2.2.2.2.1, hW2]; rfl
  have hMemEqSelf : memEq32 sPre.mem info0.keyPtr (AccountView.keyPtr matcherCtx) = true :=
    (memEq32_iff_readPubkey_eq sPre _ _).mpr rfl
  have hOwnEq : memEq32 sPre.mem info0.ownerPtr inv.progKeyPtr = true := by
    rw [memEq32_iff_readPubkey_eq, hInvProg,
      readPubkey_eq_of_accEq (by decide) (by decide) hFrPre,
      readPubkey_eq_of_accEq (by decide) (by decide) hFrPre, hMcOwn, hMpKey]
  have hPriv : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid; rw [hMetas, show inv.seedsLen = 0 from rfl, hInvML, hInvMP, hInfos]
    simp [show (buf + 40 == 0) = false by decide, hMemEqSelf, info0]
  have hW0 : cpiCalleeIsWritable sPre.mem inv 0 info0 = true := by
    unfold cpiCalleeIsWritable; rw [hMetas, hInvML, hInvMP]
    simp [show (buf + 40 == 0) = false by decide, hMemEqSelf, info0]
  have hProgPre : readPubkey sPre inv.progKeyPtr = ⟨w0Val, 0, 0, 0⟩ := by
    rw [hInvProg, readPubkey_eq_of_accEq (by decide) (by decide) hFrPre, hMpKey]
  have hNotSys : memIsZero32 sPre.mem inv.progKeyPtr = false := by
    unfold readPubkey at hProgPre; simp only [Pubkey.mk.injEq] at hProgPre
    unfold memIsZero32; simp only [memReadU64_eq_readU64, hProgPre.1, hProgPre.2.1, hProgPre.2.2.1, hProgPre.2.2.2]
    have hOr : w0Val ||| 0 ||| 0 ||| 0 = w0Val := by simp
    rw [hOr]; exact beq_false_of_ne hNe0
  have hNotTok : (memReadU64 sPre.mem inv.progKeyPtr == CPI.TOKEN_PROG_W0 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 8) == CPI.TOKEN_PROG_W1 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 16) == CPI.TOKEN_PROG_W2 &&
      memReadU64 sPre.mem (inv.progKeyPtr + 24) == CPI.TOKEN_PROG_W3) = false := by
    unfold readPubkey at hProgPre; simp only [Pubkey.mk.injEq] at hProgPre
    simp only [memReadU64_eq_readU64, hProgPre.1, beq_false_of_ne hNeTok, Bool.false_and]
  have hCpiPre : sPre.cpiHandler = concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128 :=
    hIx.2.1.trans (hI0.2.1.trans (hM0.2.1.trans hCpiS))
  have hTx0Pre : sPre.txDataAllocated = 0 := hIx.2.2.2.1.trans (hI0.2.2.2.1.trans (hM0.2.2.2.1.trans hTx0S))
  obtain ⟨s', hSysOk, hPostData, hPostLam, hPostLen⟩ :=
    witness_sysInvokeSignedC_ok sPre hCpiPre hTx0Pre hInfos hPriv hW0 hOwnEq hNotSys hNotTok
  have hSysOk' : sysInvokeSignedC buf (buf + 88) 1 0 0 sPre = .ok 0 s' := hSysOk
  have hCpiCallOk : Program.cpiCallMatcher matcherProg matcherCtx 0 0 reqPtr packedMeta s = .ok () s' := by
    unfold Program.cpiCallMatcher
    have hAllocS : stackAlloc 256 s = .ok buf s1 := by
      unfold stackAlloc rawStackAlloc
      simp only [show ((256 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 256 by decide, hSpS]; rfl
    simp only [show packedMeta &&& 3 = 1 by decide, show packedMeta >>> 8 = 80 by decide,
      Bind.bind, SolanaM.bind, hAllocS,
      show ¬ ((1 : UInt64) ≥ 2) by decide, show ((1 : UInt64) == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
    change (do CPI.writeMeta (buf + 40) matcherCtx 1 0; CPI.writeAccountInfo (buf + 88) matcherCtx
               CPI.writeInstruction buf (AccountView.keyPtr matcherProg) (buf + 40) 1 reqPtr 80
               let rc ← sysInvokeSignedC buf (buf + 88) 1 0 0; SolanaM.require (rc == 0) rc) s1 = .ok () s'
    simp only [Bind.bind, SolanaM.bind]
    rw [hWM0]; dsimp only; rw [hWI0]; dsimp only; rw [hWIX]; dsimp only; rw [hSysOk']; rfl
  exact ⟨s', hCpiCallOk, hPostData, hPostLam, hPostLen⟩

/-- **THEOREM 3 (`concrete_succeeding_matcher_cpi_witness` — 0-Hypothesis Non-Vacuity Witness)**:
    For ANY `progId : Pubkey`, proves:
    (a) `concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128` satisfies `CpiPolicy progId` (0 hypotheses!)
        AND `AgaveMatcherCpiLawRelaxed progId ACC_MEM_LO` (1-line corollary of Theorem 1!),
    (b) `mkSingleWritableWriterCpi 0 MAGIC_MRET.toUInt64` also satisfies both (covering `nInfos ∈ {1, 3}`),
    (c) There exists a concrete `SvmState` where `Program.cpiCallMatcher` ACTUALLY SUCCEEDS (`.ok () s'`)
        while writing `MAGIC_MRET`, mutating `matcherCtx`'s own lamports (`→ 999`), AND reallocing
        `matcherCtx`'s own `dataLen` (`64 → 128`)! -/
theorem concrete_succeeding_matcher_cpi_witness (progId : Pubkey) :
    let hCpi := concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128
    CpiPolicy progId hCpi ∧
    AgaveMatcherCpiLawRelaxed progId ACC_MEM_LO hCpi ∧
    (CpiPolicy progId (mkSingleWritableWriterCpi 0 MAGIC_MRET.toUInt64) ∧
     AgaveMatcherCpiLawRelaxed progId ACC_MEM_LO (mkSingleWritableWriterCpi 0 MAGIC_MRET.toUInt64)) ∧
    ∃ (matcherProg matcherCtx reqPtr packedMeta : UInt64) (s s' : SvmState),
      s.cpiHandler = hCpi ∧ s.mem reqPtr = 2 ∧
      readPubkey s (AccountView.keyPtr matcherProg) ≠ progId ∧
      readPubkey s (AccountView.ownerPtr matcherCtx) = readPubkey s (AccountView.keyPtr matcherProg) ∧
      Program.cpiCallMatcher matcherProg matcherCtx 0 0 reqPtr packedMeta s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr matcherCtx) = MAGIC_MRET.toUInt64 ∧
      s'.readU64 (matcherCtx + ABI.accLamportsOffset) = 999 ∧
      s'.readU64 (matcherCtx + ABI.accDataLenOffset) = 128 := by
  let hCpi := concreteReallocMatcherCpi 0 MAGIC_MRET.toUInt64 999 128
  have hPol := concreteReallocMatcherCpi_satisfies_cpiPolicy progId 0 MAGIC_MRET.toUInt64 999 128
  have hPolSW := mkSingleWritableWriterCpi_satisfies_cpiPolicy progId 0 MAGIC_MRET.toUInt64
  refine ⟨hPol, cpiPolicy_implies_agaveMatcherCpiLawRelaxed progId hCpi hPol,
    ⟨hPolSW, cpiPolicy_implies_agaveMatcherCpiLawRelaxed progId _ hPolSW⟩, ?_⟩
  by_cases h1 : progId.w0 = 1
  · obtain ⟨s, hSp, hC, hTx, hR, hW, hSg, hDl, hK, hO⟩ := build_witness_state 2
    obtain ⟨s', hOk, hD, hL, hN⟩ :=
      cpiCallMatcher_succeeds_of_witness_props 2 (by decide) (by decide) s hSp hC hTx hW hSg hDl hK hO
    exact ⟨_, _, _, _, s, s', hC, hR,
      fun heq => by rw [hK] at heq; have := congrArg Pubkey.w0 heq; rw [h1] at this; exact absurd this (by decide),
      by rw [hO, hK], hOk, hD, hL, hN⟩
  · obtain ⟨s, hSp, hC, hTx, hR, hW, hSg, hDl, hK, hO⟩ := build_witness_state 1
    obtain ⟨s', hOk, hD, hL, hN⟩ :=
      cpiCallMatcher_succeeds_of_witness_props 1 (by decide) (by decide) s hSp hC hTx hW hSg hDl hK hO
    exact ⟨_, _, _, _, s, s', hC, hR,
      fun heq => by rw [hK] at heq; exact h1 (congrArg Pubkey.w0 heq).symm,
      by rw [hO, hK], hOk, hD, hL, hN⟩

/-! ===========================================================================
    SECTION 4: WAVE 2 INTEGRATION NOTE (`DispatchOps12to23.lean` & `ChainBridge.lean`)
    ===========================================================================
    Exact 3-line Wave 2 integration into `DispatchOps12to23.lean` & `ChainBridge.lean`:
      1. `Percolator/DispatchOps12to23.lean:3888-3900` (`AgaveMatcherCpiLaw`):
         Swap `AgaveMatcherCpiLaw` → `Op23MatcherDerive.AgaveMatcherCpiLawRelaxed` (takes `s.mem reqPtr = 2`,
         `matcherProg.key ≠ progId`, non-wrapping `matcherCtx` bounds, `nInfos ∈ {1, 3}` with
         `extraAcc.key ≠ matcherCtx.key ∧ lpPfl.key ≠ matcherCtx.key`, and relaxes the frame to
         `¬ (matcherCtx + 72 ≤ a ∧ a < matcherCtx + 88 + dlen + 10240)`).
      2. `Percolator/DispatchOps12to23.lean:6755-6769, 6923-6930` (`compiled_op23_tradeWithMatcher_spec_ext`):
         Supply `b18.mem reqBuf = 2`, `b18` stack bounds, `matcherCtx` realloc-window disjointness from
         `{dex, takerPfl, lpPfl, mkts}` (guaranteed by `ValidSerializedInput.slots_disjoint` since
         `stride ≥ 88 + dlen + 10240 + 8`), and `extraAcc.key ≠ matcherCtx.key ∧ lpPfl.key ≠ matcherCtx.key`.
      3. `Percolator/Verify/ChainBridge.lean:556-770` (`op23_matcher_extract_rel` / `targetTx_op23_matcher_ok`):
         - Replace `hMatcherLaw : AgaveMatcherCpiLaw ...` with `hCpiPol : CpiPolicy df.percProgId hCpi`
           via `cpiPolicy_implies_agaveMatcherCpiLawRelaxed df.percProgId hCpi hCpiPol`.
         - Drop `hNoDup` via `op23_handleTradeWithMatcher_accessed_nonDup` + `commitTx_skips_dup_slots`
           + `commitTx_committed_slot_disjoint_from_accessed`.
         - Keep `hHdrUnch` on both `owner` (`+40..+72`) and `dataLen` (`+80..+88`) for `j ≠ 5`, and
           `owner` (`+40..+72`) for `j = 5` (`matcherCtx`), matching line 870 which only reads `owner`.
-/

end Percolator.Verify.Op23MatcherDerive
