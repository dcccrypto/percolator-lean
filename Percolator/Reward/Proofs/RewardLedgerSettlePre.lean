import Percolator.Reward.Audit.RewardLiveness
import Percolator.Reward.Proofs.RewardSettle
import Percolator.Reward.Proofs.RewardBurnPrep

/-!
# Percolator.Reward.Proofs.RewardLedgerSettlePre

Ledger step extractor for Op 3 (`SettleEpoch`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

private theorem bind_ok_rw {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (hm : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  show (match m s with | .ok x st => f x st | .err e st => .err e st) = f a s₁
  rw [hm]

private theorem slot_readU32_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  rw [rb.data_eq]
  have hEnd := rb.span_valid.2
  have h := byteArrayReadU32_readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size off.toNat hFit (by omega)
  simpa [UInt64.ofNat_toNat] using h

private theorem slot_readPubkey_of_readback {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {sPost : SvmState} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  have hEnd := rb.span_valid.2
  have hO := u64_add_toNat_noWrap (a := b.dataPtr i.val) (b := off) (by omega)
  have hW (k : Nat) (hk : k + 8 ≤ 32) :
      byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data (off.toNat + k) =
        sPost.readU64 (b.dataPtr i.val + off + UInt64.ofNat k) := by
    have h1 := slot_readU64_of_readback rb (off := off + UInt64.ofNat k) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at h1
    rw [← UInt64.add_assoc] at h1
    exact h1
  unfold byteArrayReadPubkey readPubkey
  have h0 := hW 0 (by decide)
  have h8 := hW 8 (by decide)
  have h16 := hW 16 (by decide)
  have h24 := hW 24 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0 : UInt64) = 0 from rfl, UInt64.add_zero] at h0
  rw [h0, h8, h16, h24]
  rfl

private theorem list_ge7 {α : Type} {l : List α} (h : 7 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 rest, l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: rest => exact ⟨a0, a1, a2, a3, a4, a5, a6, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => simp at h

private theorem memWriteU32_outside (mem : UInt64 → UInt8) (p x : UInt64) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hOut : ¬ inSpan p 4 x) :
    memWriteU32 mem p v x = mem x := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hNe (k : UInt64) (hk : k.toNat < 4) : (x == p + k) = false :=
    beq_false_of_ne (fun h1 => hOut (by
      unfold inSpan
      rw [h1, u64_add_toNat_noWrap (by omega)]
      omega))
  unfold memWriteU32 memWriteU8
  have h0 := hNe 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [hNe 3 (by decide), hNe 2 (by decide), hNe 1 (by decide), h0, Bool.false_eq_true, ↓reduceIte]

private theorem memWriteU64_outside' (mem : UInt64 → UInt8) (p x : UInt64) (v : UInt64)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hOut : ¬ inSpan p 8 x) :
    memWriteU64 mem p v x = mem x := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hNe (k : UInt64) (hk : k.toNat < 8) : (x == p + k) = false :=
    beq_false_of_ne (fun h1 => hOut (by
      unfold inSpan
      rw [h1, u64_add_toNat_noWrap (by omega)]
      omega))
  unfold memWriteU64 memWriteU8
  have h0 := hNe 0 (by decide)
  rw [UInt64.add_zero] at h0
  simp only [hNe 7 (by decide), hNe 6 (by decide), hNe 5 (by decide), hNe 4 (by decide),
    hNe 3 (by decide), hNe 2 (by decide), hNe 1 (by decide), h0, Bool.false_eq_true, ↓reduceIte]

private theorem resolveCpiMetaInfos_singleton {mem : UInt64 → UInt8}
    {infos : List CpiAccountInfo} {m : CpiAccountMeta} {cs : List CpiCallerSlot}
    {res : List CpiAccountInfo} (h : resolveCpiMetaInfos mem infos [m] cs = some res) :
    ∃ a, res = [a] := by
  unfold resolveCpiMetaInfos at h
  dsimp only at h
  cases h1 : List.find? (fun info => memEq32 mem info.keyPtr m.pubkeyPtr) infos with
  | some a =>
    simp only [h1] at h
    unfold resolveCpiMetaInfos at h
    cases h
    exact ⟨a, rfl⟩
  | none =>
    simp only [h1] at h
    cases h2 : List.find? (fun c : CpiCallerSlot => c.isExecutable && memEq32 mem c.info.keyPtr m.pubkeyPtr) cs with
    | none =>
      simp only [h2] at h
      cases h
    | some c =>
      simp only [h2] at h
      unfold resolveCpiMetaInfos at h
      cases h
      exact ⟨c.info, rfl⟩

private theorem defaultCpiHandler_burn_elim (mem propMem : UInt64 → UInt8) (inv : CpiInvocation)
    (i0 i1 a2 : CpiAccountInfo)
    (hRes : resolveDefaultCpiInfos mem inv = some [i0, i1, a2])
    (hDl : inv.dataLen = 9) (hOp : mem inv.dataPtr = 8)
    (hNW0 : i0.dataPtr.toNat + 165 < 2 ^ 64) (hNW1 : i1.dataPtr.toNat + 82 < 2 ^ 64)
    (hOk : defaultCpiHandler mem inv = (0, propMem)) :
    i0.dataLen = 165 ∧ i1.dataLen = 82 ∧
    (∀ x, ¬ inSpan i0.dataPtr 165 x → ¬ inSpan i1.dataPtr 82 x → propMem x = mem x) := by
  unfold defaultCpiHandler at hOk
  simp only [hRes, hDl, hOp,
    show ¬ ((9 : UInt64) < 1) by decide,
    show ¬ ((9 : UInt64) < 9) by decide,
    show ((9 : UInt64) < 12) by decide,
    show ((9 : UInt64) < 36) by decide,
    show ((8 : UInt8) == 3) = false by decide,
    show ((8 : UInt8) == 12) = false by decide,
    show ((8 : UInt8) == 7) = false by decide,
    show ((8 : UInt8) == 8) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hOk
  split at hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · cases hOk
  · split at hOk
    · split at hOk
      · cases hOk
      next hNotBad =>
        have hVal := Bool.eq_false_iff.mpr hNotBad
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hVal
        have hDL165 : i0.dataLen = 165 := beq_iff_eq.mp hVal.1.1.1.1.1.2
        have hDL82 : i1.dataLen = 82 := beq_iff_eq.mp hVal.1.1.1.1.2
        generalize (!(if (memReadU32 mem (i0.dataPtr + 72) == 1 && memEq32 mem (i0.dataPtr + 76) a2.keyPtr) = true
            then decide (memReadU64 mem (i0.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1))
            else memEq32 mem (i0.dataPtr + 32) a2.keyPtr)) = authBad at hOk
        split at hOk
        · cases hOk
        split at hOk
        · cases hOk
        cases hOk
        have hM36 : (i1.dataPtr + 36).toNat = i1.dataPtr.toNat + 36 :=
          u64_add_ofNat_toNat_noWrap (k := 36) (by omega)
        have hE64 : (i0.dataPtr + 64).toNat = i0.dataPtr.toNat + 64 :=
          u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
        have hE72 : (i0.dataPtr + 72).toNat = i0.dataPtr.toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have hE121 : (i0.dataPtr + 121).toNat = i0.dataPtr.toNat + 121 :=
          u64_add_ofNat_toNat_noWrap (k := 121) (by omega)
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h4 : (4 : UInt64).toNat = 4 := rfl
        have h82 : (82 : UInt64).toNat = 82 := rfl
        have h165 : (165 : UInt64).toNat = 165 := rfl
        refine ⟨hDL165, hDL82, fun x hxE hxM => ?_⟩
        rw [memWriteU64_outside' _ (i1.dataPtr + 36) x _ (by omega) (fun hi => hxM (by
            unfold inSpan at hi ⊢
            omega)),
          memWriteU64_outside' _ (i0.dataPtr + 64) x _ (by omega) (fun hi => hxE (by
            unfold inSpan at hi ⊢
            omega))]
        split
        · split
          · rw [memWriteU32_outside _ (i0.dataPtr + 72) x _ (by omega) (fun hi => hxE (by
              unfold inSpan at hi ⊢
              omega)),
              memWriteU64_outside' _ (i0.dataPtr + 121) x _ (by omega) (fun hi => hxE (by
              unfold inSpan at hi ⊢
              omega))]
          · rw [memWriteU64_outside' _ (i0.dataPtr + 121) x _ (by omega) (fun hi => hxE (by
              unfold inSpan at hi ⊢
              omega))]
        · rfl
    · cases hOk

/-- Under `defaultCpiHandler`, a passing `tokenBurnSigned` MUST be SPL Token v1 `Burn` (`op = 8`),
    requiring `esc.dataLen = 165` and `mint.dataLen = 82`, and ONLY modifies data bytes inside
    `dataPtr esc` (165B) and `dataPtr mint` (82B) — leaving `auth` (slot 2), all headers, and
    every other account 100% untouched. -/
private theorem tokenBurnSigned_default_exact
    {tok esc mint auth cfg : AccountView} {amt : UInt64} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hRoom : StackRoom s 345)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscHi : esc.toNat + 88 + 165 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 + 82 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 < 2 ^ 64)
    (hNeEM : readPubkey s (keyPtr esc) ≠ readPubkey s (keyPtr mint))
    (hOk : tokenBurnSigned tok esc mint auth amt (keyPtr cfg) bump s = .ok () s') :
    s.readU64 (esc + ABI.accDataLenOffset) = 165 ∧
    s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧
    s'.stackSp = s.stackSp - 344 ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (dataPtr esc) 165 x → ¬ inSpan (dataPtr mint) 82 x → s'.mem x = s.mem x) := by
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  have hBufN : (s.stackSp - 344).toNat = s.stackSp.toNat - 344 :=
    u64_sub_toNat_noWrap (by
      change 344 ≤ s.stackSp.toNat
      omega)
  obtain ⟨s11, bp⟩ := tokenBurnSigned_build_prefix (tok := tok) (esc := esc) (mint := mint)
    (auth := auth) (cfg := cfg) (amt := amt) (bump := bump)
    hEscLo (by omega) hMintLo (by omega) hAuthLo hAuthHi hRoom
  have hRunSys : (do
      let rc ← sysInvokeSignedC (s.stackSp - 344) ((s.stackSp - 344) + 88) 3
        ((s.stackSp - 344) + 272 + 56) 1
      SolanaM.require (rc == 0) rc) s11 = .ok () s' := by
    rw [← bp.run _ rfl]
    exact hOk
  rcases (bind_ok_iff ..).mp hRunSys with ⟨rc, sSys, hSys, hReq⟩
  obtain ⟨hRc0, hEqS⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  subst hEqS
  obtain ⟨_, _, _, propMem, hCpiCall, hSpPost, _, _, _, hMemPost, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ s11 s' hSys
  have hHand11 : s11.cpiHandler = defaultCpiHandler := by
    rcases bp.plain with ⟨m, sp, hEq⟩
    rw [hEq]
    exact hHand
  rw [hHand11] at hCpiCall
  let buf := s.stackSp - 344
  let inv := decodeCpiInvocation s11.mem buf (buf + 88) 3 (buf + 272 + 56) 1
    s11.callerProgramId s11.txDataAllocated s11.callerSlotPrivileges
    s11.slot s11.epochStartTimestamp s11.epoch s11.leaderScheduleEpoch s11.unixTimestamp s11.rent
    s11.callerSlotOrigDataLens
  have hInvDp : inv.dataPtr = buf + 256 := by
    show memReadU64 s11.mem (buf + 24) = buf + 256
    rw [memReadU64_eq_readU64]
    exact bp.ixDp
  have hInvDl : inv.dataLen = 9 := by
    show memReadU64 s11.mem (buf + 32) = 9
    rw [memReadU64_eq_readU64]
    exact bp.ixDl
  have hInvMp : inv.metasPtr = buf + 40 := by
    show memReadU64 s11.mem (buf + 8) = buf + 40
    rw [memReadU64_eq_readU64]
    exact bp.ixMp
  have hInvMl : inv.metasLen = 3 := by
    show memReadU64 s11.mem (buf + 16) = 3
    rw [memReadU64_eq_readU64]
    exact bp.ixMl
  have hInvOp : s11.mem inv.dataPtr = 8 := by
    rw [hInvDp]
    exact bp.d0
  have hOutAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s11.mem x = s.mem x := fun x hx =>
    bp.outside x (fun hi => by
      unfold inSpanNat at hi
      omega)
  have hInvInfos : inv.infos =
      [{ infoPtr := buf + 88, keyPtr := keyPtr esc, lamportsPtr := esc + ABI.accLamportsOffset,
         dataLen := s.readU64 (esc + ABI.accDataLenOffset), dataPtr := dataPtr esc,
         ownerPtr := ownerPtr esc,
         isSigner := s.mem (esc + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (esc + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 88 + 56, keyPtr := keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
         dataLen := s.readU64 (mint + ABI.accDataLenOffset), dataPtr := dataPtr mint,
         ownerPtr := ownerPtr mint,
         isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 88 + 112, keyPtr := keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
         dataLen := s.readU64 (auth + ABI.accDataLenOffset), dataPtr := dataPtr auth,
         ownerPtr := ownerPtr auth,
         isSigner := s.mem (auth + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (auth + ABI.accIsWritableOffset) != 0 }] := by
    show decodeCpiInfos s11.mem (buf + 88) (3 : UInt64).toNat = _
    exact bp.infos
  have hRes : ∃ resolved, resolveDefaultCpiInfos s11.mem inv = some resolved := by
    unfold defaultCpiHandler at hCpiCall
    cases hR : resolveDefaultCpiInfos s11.mem inv with
    | none =>
      rw [hR] at hCpiCall
      cases hCpiCall
    | some r => exact ⟨r, rfl⟩
  obtain ⟨resolved, hResEq⟩ := hRes
  have hMemEq32Refl : ∀ p : Ptr, memEq32 s11.mem p p = true := fun p => by
    unfold memEq32
    simp
  have hMemEq32Acc : ∀ p q : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      ACC_MEM_LO.toNat ≤ q.toNat → q.toNat + 32 ≤ 2 ^ 64 →
      memEq32 s11.mem p q = true → readPubkey s p = readPubkey s q := by
    intro p q hp1 hp2 hq1 hq2 hEq
    have hRd (a : Ptr) (ha1 : ACC_MEM_LO.toNat ≤ a.toNat) (ha2 : a.toNat + 32 ≤ 2 ^ 64)
        (o : UInt64) (ho : o.toNat + 8 ≤ 32) :
        memReadU64 s11.mem (a + o) = s.readU64 (a + o) := by
      rw [memReadU64_eq_readU64]
      have hA := u64_add_toNat_noWrap (a := a) (b := o) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hOutAcc x (by
        unfold inSpan at hx
        omega)
    unfold memEq32 at hEq
    simp only [Bool.and_eq_true, beq_iff_eq] at hEq
    have h0 : memReadU64 s11.mem p = s.readU64 p := by
      have h := hRd p hp1 hp2 0 (by decide)
      rwa [UInt64.add_zero] at h
    have h0q : memReadU64 s11.mem q = s.readU64 q := by
      have h := hRd q hq1 hq2 0 (by decide)
      rwa [UInt64.add_zero] at h
    unfold readPubkey
    rw [← h0, ← h0q, ← hRd p hp1 hp2 8 (by decide), ← hRd q hq1 hq2 8 (by decide),
      ← hRd p hp1 hp2 16 (by decide), ← hRd q hq1 hq2 16 (by decide),
      ← hRd p hp1 hp2 24 (by decide), ← hRd q hq1 hq2 24 (by decide),
      hEq.1.1.1, hEq.1.1.2, hEq.1.2, hEq.2]
  have hNeEM11 : memEq32 s11.mem (keyPtr esc) (keyPtr mint) = false := by
    cases h : memEq32 s11.mem (keyPtr esc) (keyPtr mint)
    · rfl
    · exfalso
      have hK3 : (keyPtr esc).toNat = esc.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hK4 : (keyPtr mint).toNat = mint.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      exact hNeEM (hMemEq32Acc (keyPtr esc) (keyPtr mint) (by omega) (by omega) (by omega) (by omega) h)
  have hResFirst3 : ∃ a2 : CpiAccountInfo, resolved =
      [ { infoPtr := buf + 88, keyPtr := keyPtr esc, lamportsPtr := esc + ABI.accLamportsOffset,
          dataLen := s.readU64 (esc + ABI.accDataLenOffset), dataPtr := dataPtr esc,
          ownerPtr := ownerPtr esc,
          isSigner := s.mem (esc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (esc + ABI.accIsWritableOffset) != 0 },
        { infoPtr := buf + 88 + 56, keyPtr := keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
          dataLen := s.readU64 (mint + ABI.accDataLenOffset), dataPtr := dataPtr mint,
          ownerPtr := ownerPtr mint,
          isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 },
        a2 ] := by
    unfold resolveDefaultCpiInfos at hResEq
    rw [hInvMl, hInvMp, hInvInfos] at hResEq
    have hBufToNat : buf.toNat = s.stackSp.toNat - 344 := hBufN
    have hBuf40Ne0 : (buf + 40 == 0) = false := by
      have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hB40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
      exact beq_false_of_ne (fun hz => by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have := congrArg UInt64.toNat hz
        omega)
    simp only [show ((3 : UInt64) != 0) = true from rfl, hBuf40Ne0,
      show decide ((3 : UInt64) > 255) = false from rfl, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hResEq
    have hM0 : memReadU64 s11.mem (buf + 40) = keyPtr esc := by
      rw [memReadU64_eq_readU64]
      exact bp.m0K
    have hM1 : memReadU64 s11.mem (buf + 40 + 16) = keyPtr mint := by
      rw [memReadU64_eq_readU64]
      exact bp.m1K
    rw [show (3 : UInt64).toNat = 3 from rfl] at hResEq
    simp only [decodeCpiMetas] at hResEq
    unfold resolveCpiMetaInfos at hResEq
    simp only [List.find?, hM0, hMemEq32Refl] at hResEq
    split at hResEq
    · cases hResEq
    next r1 hR1 =>
      cases hResEq
      unfold resolveCpiMetaInfos at hR1
      simp only [List.find?, hM1, hNeEM11, hMemEq32Refl] at hR1
      split at hR1
      · cases hR1
      next r2 hR2 =>
        cases hR1
        obtain ⟨a2, rfl⟩ := resolveCpiMetaInfos_singleton hR2
        exact ⟨a2, rfl⟩
  obtain ⟨a2, hResList⟩ := hResFirst3
  have hResComb := hResEq.trans (congrArg some hResList)
  have hDE : (dataPtr esc).toNat = esc.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hDM : (dataPtr mint).toNat = mint.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hBody : s.readU64 (esc + ABI.accDataLenOffset) = 165 ∧
      s.readU64 (mint + ABI.accDataLenOffset) = 82 ∧
      (∀ x, ¬ inSpan (dataPtr esc) 165 x → ¬ inSpan (dataPtr mint) 82 x → propMem x = s11.mem x) :=
    defaultCpiHandler_burn_elim s11.mem propMem inv _ _ a2 hResComb hInvDl hInvOp
      (by
        change (dataPtr esc).toNat + 165 < 2 ^ 64
        omega)
      (by
        change (dataPtr mint).toNat + 82 < 2 ^ 64
        omega) hCpiCall
  refine ⟨hBody.1, hBody.2.1, hSpPost.trans bp.sp, fun x hxAcc hxE hxM => ?_⟩
  rw [hMemPost x]
  have hPm := hBody.2.2 x hxE hxM
  rw [hPm]
  simp only [ite_self]
  exact hOutAcc x hxAcc

/-- Peel `handleSettleEpoch` up to the tail, returning the tight CPI footprint (`[3, 4]` with
    sizes `165, 82` in `burnMode = 0`, `[3, 6]` with sizes `165, 165` in `burnMode = 1`, or empty
    when `totBids = 0`) and exact post-CPI `dataLen` bounds on any modified CPI slot. -/
theorem settleEpoch_tight_extract {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3) {sPost : SvmState}
    (hDisp : dispatch ACC_MEM_LO S.slots.sPre = .ok () sPost) :
    ∃ hLen6 : 6 ≤ ms.length,
      let c0 := (S.slots.acct ⟨0, by omega⟩).data
      let e0 := (S.slots.acct ⟨1, by omega⟩).data
      c0.size = 408 ∧ e0.size = 112 ∧
      metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true ∧
      metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true ∧
      S.slots.key ⟨3, by omega⟩ = rewTargetEscrow c0 ∧
      ∃ sMid qp,
        StackRoom sMid 8 ∧
        (epTotalBids e0 = 0 →
          MemStackOr S.slots.sPre sMid (fun _ => False)) ∧
        (0 < epTotalBids e0 → rewBurnMode c0 = 0 →
          (S.slots.acct ⟨3, by omega⟩).data.size = 165 ∧
          (S.slots.acct ⟨4, by omega⟩).data.size = 82 ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ inSpan (dataPtr (S.slots.slotPtr 3)) 165 x →
            ¬ inSpan (dataPtr (S.slots.slotPtr 4)) 82 x →
            sMid.mem x = S.slots.sPre.mem x)) ∧
        (0 < epTotalBids e0 → rewBurnMode c0 ≠ 0 →
          ∃ hLen7 : 7 ≤ ms.length,
            (S.slots.acct ⟨3, by omega⟩).data.size = 165 ∧
            (S.slots.acct ⟨6, by omega⟩).data.size = 165 ∧
            metaIsWritable ms (S.slots.key ⟨3, by omega⟩) = true ∧
            metaIsWritable ms (S.slots.key ⟨6, by omega⟩) = true ∧
            sMid.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
            sMid.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset) = 165 ∧
            (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [3, 6] x →
              sMid.mem x = S.slots.sPre.mem x)) ∧
        (do
          let rollover ← LeanSVM.checkedSub64 (epQuotePot e0) qp Err.arithmeticOverflow
          let prevRate ← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6
          let nextRate ← nextReserveRateU64 prevRate (epQuotePot e0) (epTotalBids e0) (epVirtBids e0)
          storeU8 (dataPtr (S.slots.slotPtr 1)) EpochOff.settled 1
          storeU64 (dataPtr (S.slots.slotPtr 1)) EpochOff.quotePaid qp
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote 0
          let newRoll ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote) rollover
          let newPend ← LeanSVM.checkedAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims) qp
          let newTotQ := RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent) qp
          let newTotB := RewardModule.satAdd64 (← loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned)
            (epTotalBids e0)
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.rolloverQuote newRoll
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.pendingClaims newPend
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalQuoteSpent newTotQ
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.totalTargetBurned newTotB
          storeU64 (dataPtr (S.slots.slotPtr 0)) RewOff.reserveRateE6 nextRate
          log64 EVT_SETTLE_EPOCH (epEpochId e0) qp (epTotalBids e0) nextRate) sMid = .ok () sPost := by
  have hRun : handleSettleEpoch ACC_MEM_LO S.slots.sPre = .ok () sPost := by
    have hD := dispatch_eq_handler S hPos
    rw [hOp] at hD
    simp only [show ((3 : UInt8) == 0) = false from rfl,
      show ((3 : UInt8) == 1) = false from rfl,
      show ((3 : UInt8) == 2) = false from rfl,
      show ((3 : UInt8) == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hD
    rw [← hD]
    exact hDisp
  unfold handleSettleEpoch checkRewardCfg checkEpochAcc RewardModule.requireNonDup at hRun
  simp only [bind_assoc] at hRun
  rw [bind_ok_rw (TxForward.fwd_parseIxOnly S.slots).run] at hRun
  dsimp only at hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, hN6, hRun⟩
  obtain ⟨hN6B, hS1⟩ := (require_ok_iff ..).mp hN6
  rw [hS1] at hRun
  have hLen6 : 6 ≤ ms.length := by
    have hGe : (6 : UInt64).toNat ≤ (UInt64.ofNat ms.length).toNat :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN6B)
    rw [UInt64.toNat_ofNat'] at hGe
    exact Nat.le_trans hGe (Nat.mod_le _ _)
  rw [bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 0) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 1) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 2) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 3) (by omega)).run,
    bind_ok_rw (TxForward.fwd_nextCursor S.slots (i := 4) (by omega)).run] at hRun
  have peelReq {b : Bool} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (SolanaM.require b e >>= k) u = .ok () sPost) : b = true ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, u', hr, hk⟩
    obtain ⟨hb, hu⟩ := (require_ok_iff ..).mp hr
    rw [hu] at hk
    exact ⟨hb, hk⟩
  have peelNd {a : AccountView} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (AccountView.requireNonDup a PErr.aliasedAccounts >>= k) u = .ok () sPost) :
      k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨_, u', hr, hk⟩
    rw [((AccountView.requireNonDup_ok_iff ..).mp hr).2] at hk
    exact hk
  have peelPk {a b : Ptr} {e : UInt64} {u : SvmState} {k : Unit → SolanaM Unit}
      (h : (pubkeyEq a b >>= fun eq => SolanaM.require eq e >>= k) u = .ok () sPost) :
      readPubkey u a = readPubkey u b ∧ k () u = .ok () sPost := by
    rcases (bind_ok_iff ..).mp h with ⟨r, u1, hp, hk⟩
    have hEq := (pubkeyEq_ok_iff a b r u u1).mp hp
    rw [hEq.2] at hk
    obtain ⟨hc, hrest⟩ := peelReq hk
    exact ⟨of_decide_eq_true (hEq.1.symm.trans hc), hrest⟩
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  have hRun := peelNd hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hW0L, hRun⟩
  cases hW0L
  obtain ⟨hW0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hW1L, hRun⟩
  cases hW1L
  obtain ⟨hW1B, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hDL0L, hRun⟩
  cases hDL0L
  obtain ⟨hDL0B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hMg0L, hRun⟩
  cases hMg0L
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hDL1L, hRun⟩
  cases hDL1L
  obtain ⟨hDL1B, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hMg1L, hRun⟩
  cases hMg1L
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hActL, hRun⟩
  cases hActL
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hSetL, hRun⟩
  cases hSetL
  obtain ⟨_, hRun⟩ := peelReq hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨curSlot, sSlot, hSlot, hRun⟩
  have hGSl := getSlot_full_spec (S.room (by decide)) hSlot
  have hFrSlot : MemStackOr S.slots.sPre sSlot (fun _ => False) := hGSl.1
  have hSpSlot : sSlot.stackSp = S.slots.sPre.stackSp - 40 := hGSl.2.2.1
  have hHSlot : sSlot.cpiHandler = defaultCpiHandler := hGSl.2.2.2
  have hPrivSlot : sSlot.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by
    unfold getSlot at hSlot
    rcases (bind_ok_iff ..).mp hSlot with ⟨_, _, hAl, hClk⟩
    rcases (bind_ok_iff ..).mp hClk with ⟨_, _, hSys, hRest⟩
    rcases (bind_ok_iff ..).mp hRest with ⟨_, _, hReq, hLd⟩
    obtain ⟨hRc, hSReq⟩ := (require_ok_iff ..).mp hReq
    rw [hSReq] at hLd
    cases hLd
    unfold sysGetClock at hSys
    split at hSys
    · cases hSys
      cases hRc
    · split at hSys
      · cases hSys
      · cases hSys
        unfold stackAlloc rawStackAlloc at hAl
        cases hAl
        rfl
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hEndL, hRun⟩
  cases hEndL
  obtain ⟨_, hRun⟩ := peelReq hRun
  obtain ⟨hEscBindS, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  obtain ⟨_, hRun⟩ := peelPk hRun
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hQpL, hRun⟩
  cases hQpL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hVbL, hRun⟩
  cases hVbL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hTbL, hRun⟩
  cases hTbL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hIdL, hRun⟩
  cases hIdL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hBumpL, hRun⟩
  cases hBumpL
  rcases (bind_ok_iff ..).mp hRun with ⟨_, _, hBmL, hRun⟩
  cases hBmL
  have f0 := S.facts 0 (by omega)
  have f1 := S.facts 1 (by omega)
  have f3 := S.facts 3 (by omega)
  have hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408 := by
    have hLt : (S.slots.acct ⟨0, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hN := congrArg UInt64.toNat (f0.dataLen.symm.trans (beq_iff_eq.mp hDL0B))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
    exact hN
  have hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112 := by
    have hLt : (S.slots.acct ⟨1, by omega⟩).data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 _ (List.getElem_mem (by omega)))
    have hN := congrArg UInt64.toNat (f1.dataLen.symm.trans (beq_iff_eq.mp hDL1B))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN
    exact hN
  have hWr0 : metaIsWritable ms (S.slots.key ⟨0, by omega⟩) = true := f0.writable.mp (bne_iff_ne.mp hW0B)
  have hWr1 : metaIsWritable ms (S.slots.key ⟨1, by omega⟩) = true := f1.writable.mp (bne_iff_ne.mp hW1B)
  have hStLeAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hEqPreU64 (p : Ptr) (hp1 : ACC_MEM_LO.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ 2 ^ 64) :
      sSlot.readU64 p = S.slots.sPre.readU64 p :=
    readU64_eq_of_memEqRange hp2 fun x hx => hFrSlot x (by
      rintro (hLt | hF)
      · unfold inSpan at hx
        omega
      · exact hF.elim)
  have hEqPrePk (p : Ptr) (hp1 : ACC_MEM_LO.toNat ≤ p.toNat) (hp2 : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey sSlot p = readPubkey S.slots.sPre p :=
    readPubkey_eq_of_memEqRange hp2 fun x hx => hFrSlot x (by
      rintro (hLt | hF)
      · unfold inSpan at hx
        omega
      · exact hF.elim)
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hI2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hI3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hI4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  have hI5 := S.slots.slot_info (S.nonDup ⟨5, by omega⟩)
  dsimp only at hI0 hI1 hI2 hI3 hI4 hI5
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hEscK : S.slots.key ⟨3, by omega⟩ = rewTargetEscrow (S.slots.acct ⟨0, by omega⟩).data := by
    have hK3N : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hOT : (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + 200 :=
      u64_add_toNat_noWrap (by
        have : RewOff.targetEscrow.toNat = 200 := rfl
        omega)
    have hBind : readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 3)) =
        readPubkey S.slots.sPre (dataPtr (S.slots.slotPtr 0) + RewOff.targetEscrow) := by
      rw [← hEqPrePk _ (by omega) (by omega), ← hEqPrePk _ (by omega) (by omega)]
      exact hEscBindS
    exact f3.key.symm.trans (hBind.trans (f0.readPubkey RewOff.targetEscrow (by
      rw [hSz0]
      decide)))
  have hE1U64 (o : UInt64) (ho : o.toNat + 8 ≤ 112) :
      sSlot.readU64 (dataPtr (S.slots.slotPtr 1) + o) =
        byteArrayReadU64 (S.slots.acct ⟨1, by omega⟩).data o.toNat := by
    have hO := u64_add_toNat_noWrap (a := dataPtr (S.slots.slotPtr 1)) (b := o) (by omega)
    exact (hEqPreU64 _ (by omega) (by omega)).trans (f1.readU64 o (by omega))
  have hQpEq := hE1U64 EpochOff.quotePot (by decide)
  have hVbEq := hE1U64 EpochOff.virtBids (by decide)
  have hTbEq := hE1U64 EpochOff.totalBids (by decide)
  have hIdEq := hE1U64 EpochOff.epochId (by decide)
  have hBmSlot : sSlot.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) =
      rewBurnMode (S.slots.acct ⟨0, by omega⟩).data := by
    have hO : (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + 5 :=
      u64_add_toNat_noWrap (by
        have : RewOff.burnMode.toNat = 5 := rfl
        omega)
    have hM : sSlot.mem (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) =
        S.slots.sPre.mem (dataPtr (S.slots.slotPtr 0) + RewOff.burnMode) :=
      hFrSlot _ (by
        rintro (hLt | hF)
        · omega
        · exact hF.elim)
    exact hM.trans (f0.readU8 RewOff.burnMode (by
      rw [hSz0]
      decide))
  rw [hQpEq, hVbEq, hTbEq, hIdEq, hBmSlot] at hRun
  refine ⟨hLen6, hSz0, hSz1, hWr0, hWr1, hEscK, ?_⟩
  by_cases hPosB : epTotalBids (S.slots.acct ⟨1, by omega⟩).data > 0
  · rw [ite_eq_left hPosB] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨denom, sD, hAdd, hRun⟩
    obtain ⟨_, hDenEq, _, hSD⟩ := (checkedAdd64_ok_iff ..).mp hAdd
    rw [hDenEq, hSD] at hRun
    rcases (bind_ok_iff ..).mp hRun with ⟨qp, sMd, hMd, hRun⟩
    have hSpSlotRoom : StackRoom sSlot 464 := by
      unfold StackRoom
      rw [hSpSlot]
      have hSt : S.slots.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      have hSub : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
      have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
      change 464 ≤ (STACK_MEM_HI - 40).toNat ∧ (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
      rw [hSub, hHi]
      decide
    have hSpMd := mulDiv64_memStackOr (k := 456) hSpSlotRoom hMd
    have hFrMd : MemStackOr S.slots.sPre sMd (fun _ => False) :=
      fun x hx => (hSpMd.1 x hx).trans (hFrSlot x hx)
    have hHMd : sMd.cpiHandler = defaultCpiHandler :=
      (LeanSVM.Verify.SvmCpiPres.md _ _ _ _ _ _ hMd).trans hHSlot
    have hPrivMd : sMd.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by
      have hMdSt := MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hMd
      rcases hMdSt with rfl | rfl
      · exact hPrivSlot
      · exact hPrivSlot
    have hRdMdPre {j : Nat} (hj : j < ms.length) {p : Ptr}
        (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
        (hp2 : p.toNat + 8 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
        sMd.readU64 p = S.slots.sPre.readU64 p := by
      have hIJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
      dsimp only at hIJ
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hFrMd x (by
        rintro (hLt | hF)
        · unfold inSpan at hx
          omega
        · exact hF.elim)
    have hPkMdPre {j : Nat} (hj : j < ms.length) {p : Ptr}
        (hp1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
        (hp2 : p.toNat + 32 ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size) :
        readPubkey sMd p = readPubkey S.slots.sPre p := by
      have hIJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
      dsimp only at hIJ
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hFrMd x (by
        rintro (hLt | hF)
        · unfold inSpan at hx
          omega
        · exact hF.elim)
    by_cases hMode0 : rewBurnMode (S.slots.acct ⟨0, by omega⟩).data = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hMode0)] at hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨_, sMid, hBurn, hTail⟩
      have hNe34 : readPubkey sMd (keyPtr (S.slots.slotPtr 3)) ≠ readPubkey sMd (keyPtr (S.slots.slotPtr 4)) := by
        have hK3 : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hK4 : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        rw [hPkMdPre (j := 3) (by omega) (by omega) (by omega),
          hPkMdPre (j := 4) (by omega) (by omega) (by omega)]
        change accKey S.slots.sPre (S.slots.slotPtr 3) ≠ accKey S.slots.sPre (S.slots.slotPtr 4)
        rw [(S.facts 3 (by omega)).key, (S.facts 4 (by omega)).key]
        exact S.key_ne (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 4))
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      obtain ⟨hDL3, hDL4, hSpMid, hMemMid⟩ := tokenBurnSigned_default_exact
        (tok := S.slots.slotPtr 5) (esc := S.slots.slotPtr 3) (mint := S.slots.slotPtr 4)
        (auth := S.slots.slotPtr 2) (cfg := S.slots.slotPtr 0)
        hHMd (hSpMd.2.mono (by decide))
        hI3.1 (by omega) hI4.1 (by omega) hI2.1 (by omega) hNe34 hBurn
      have hSz3 : (S.slots.acct ⟨3, by omega⟩).data.size = 165 := by
        have h80 : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        have hE := (hRdMdPre (j := 3) (by omega) (by omega) (by omega)).symm.trans hDL3
        have hN := congrArg UInt64.toNat ((S.facts 3 (by omega)).dataLen.symm.trans hE)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
        exact hN
      have hSz4 : (S.slots.acct ⟨4, by omega⟩).data.size = 82 := by
        have h80 : (S.slots.slotPtr 4 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 4).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        have hE := (hRdMdPre (j := 4) (by omega) (by omega) (by omega)).symm.trans hDL4
        have hN := congrArg UInt64.toNat ((S.facts 4 (by omega)).dataLen.symm.trans hE)
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
        exact hN
      refine ⟨sMid, qp, ?_, fun h0 => absurd (h0 ▸ hPosB) (by decide),
        fun _ _ => ⟨hSz3, hSz4, fun x hxAcc hx3 hx4 =>
          (hMemMid x hxAcc hx3 hx4).trans (hFrMd x (by
            rintro (hLt | hF)
            · omega
            · exact hF.elim))⟩,
        fun _ hNe => absurd hMode0 hNe, hTail⟩
      unfold StackRoom
      have hMdLo : 456 ≤ sMd.stackSp.toNat := hSpMd.2.1
      have hMdHi : sMd.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpMd.2.2
      rw [hSpMid, u64_sub_toNat_noWrap (by
        change 344 ≤ sMd.stackSp.toNat
        omega)]
      change 8 ≤ sMd.stackSp.toNat - 344 ∧ sMd.stackSp.toNat - 344 ≤ STACK_MEM_HI.toNat
      omega
    · rw [ite_eq_right (fun hb => hMode0 (beq_iff_eq.mp hb))] at hRun
      obtain ⟨hN7B, hRun⟩ := peelReq hRun
      have hLen7 : 7 ≤ ms.length := by
        have hGe : (7 : UInt64).toNat ≤ (UInt64.ofNat ms.length).toNat :=
          UInt64.le_iff_toNat_le.mp (of_decide_eq_true hN7B)
        rw [UInt64.toNat_ofNat'] at hGe
        exact Nat.le_trans hGe (Nat.mod_le _ _)
      rcases (bind_ok_iff ..).mp hRun with ⟨sink, sNc6, hNc6, hRun⟩
      have hSNc6 : sNc6 = sMd := nextCursor_state_eq hNc6
      rw [hSNc6] at hRun
      have hNc6Pre : nextCursor (S.slots.slotPtr 5) S.slots.sPre = .ok sink S.slots.sPre := by
        have h80 : (S.slots.slotPtr 5 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 5).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        have hDL5 := hRdMdPre (j := 5) (by omega) (p := S.slots.slotPtr 5 + ABI.accDataLenOffset) (by omega) (by omega)
        have hDup5 : sMd.readU8 (S.slots.slotPtr 5) = S.slots.sPre.readU8 (S.slots.slotPtr 5) :=
          hFrMd _ (by
            rintro (hLt | hF)
            · omega
            · exact hF.elim)
        unfold AccountView.nextCursor rawLoadU64 rawLoadU8 at hNc6 ⊢
        simp only [Bind.bind, SolanaM.bind, Pure.pure] at hNc6 ⊢
        rw [hDup5] at hNc6
        split at hNc6
        · rw [ite_eq_left (by assumption)]
          dsimp only [SolanaM.bind, SolanaM.pure] at hNc6 ⊢
          rw [show (4 + 1 : Nat) = 5 from rfl] at hNc6
          rw [hDL5] at hNc6
          cases hNc6
          rfl
        · rw [ite_eq_right (by assumption)]
          cases hNc6
          rfl
      have hE6 : sink = S.slots.slotPtr 6 := slotPtr_of_nextCursor S (by omega) hNc6Pre
      subst hE6
      have hRun := peelNd hRun
      obtain ⟨_, hRun⟩ := peelPk hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨rAl, uAl, hNeA, hRun⟩
      have hNeAE := (pubkeyEq_ok_iff ..).mp hNeA
      rw [hNeAE.2] at hRun
      obtain ⟨hNeB, hRun⟩ := peelReq hRun
      rcases (bind_ok_iff ..).mp hRun with ⟨tDec, _, hLdDec, hRun⟩
      cases hLdDec
      rcases (bind_ok_iff ..).mp hRun with ⟨_, sMid, hTcs, hTail⟩
      have hI6 := S.slots.slot_info (S.nonDup ⟨6, by omega⟩)
      dsimp only at hI6
      have hTokSplMd := tokenTransferCheckedSigned_default_spl hHMd
        (by
          have := hSpMd.2.1
          omega) hSpMd.2.2 hI5.1 (by omega) hTcs
      have hDL3Eq : (sMd.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat =
          (S.slots.acct ⟨3, by omega⟩).data.size := by
        have h80 : (S.slots.slotPtr 3 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 3).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        rw [hRdMdPre (j := 3) (by omega) (by omega) (by omega),
          (S.facts 3 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDL6Eq : (sMd.readU64 (S.slots.slotPtr 6 + ABI.accDataLenOffset)).toNat =
          (S.slots.acct ⟨6, by omega⟩).data.size := by
        have h80 : (S.slots.slotPtr 6 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 6).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        rw [hRdMdPre (j := 6) (by omega) (by omega) (by omega),
          (S.facts 6 (by omega)).dataLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hDist36 : accKey sMd (S.slots.slotPtr 3) ≠ accKey sMd (S.slots.slotPtr 6) := by
        unfold accKey
        have hK3 : (keyPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hK6 : (keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        rw [hPkMdPre (j := 3) (by omega) (by omega) (by omega),
          hPkMdPre (j := 6) (by omega) (by omega) (by omega)]
        change accKey S.slots.sPre (S.slots.slotPtr 3) ≠ accKey S.slots.sPre (S.slots.slotPtr 6)
        rw [(S.facts 3 (by omega)).key, (S.facts 6 (by omega)).key]
        exact S.key_ne (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 6))
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hDisj36 : spansDisjoint (S.slots.slotPtr 3) 253 (S.slots.slotPtr 6) 253 :=
        S.slotSpanDisjoint (i := ⟨3, by omega⟩) (j := ⟨6, by omega⟩)
          (Fin.ne_of_val_ne (by decide : (3 : Nat) ≠ 6))
          (by
            change 253 ≤ 88 + _ + 10240
            omega)
          (by
            change 253 ≤ 88 + _ + 10240
            omega)
      have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have hTcsSpec := tokenTransferCheckedSigned_general_ok_spec
        (defaultCpiHandler_satisfies_cpiPolicyAgave pid) hHMd
        (by
          have := hSpMd.2.1
          omega) hSpMd.2.2
        hI5.1 (by omega) hTokSplMd
        hI3.1 (by
          rw [hDL3Eq]
          omega)
        hI6.1 (by
          rw [hDL6Eq]
          omega)
        hI4.1 (by omega) hI2.1 (by omega) (by omega) (by omega) hDist36 hDisj36 hTcs
      rcases hTcsSpec with ⟨hSpTcs, _, _, _, _, _, _, _, _, _, hDL3Post, hDL6Post,
        _, _, _, _, _, _, _, _, _, _, _, _, hWr3Md, hWr6Md, _, hCpiFr, _, _, _,
        hDL3Md165, hDL6Md165, _, _, _⟩
      have hSz3 : (S.slots.acct ⟨3, by omega⟩).data.size = 165 := by
        rw [← hDL3Eq, hDL3Md165]
        rfl
      have hSz6 : (S.slots.acct ⟨6, by omega⟩).data.size = 165 := by
        rw [← hDL6Eq, hDL6Md165]
        rfl
      have hWr3 : metaIsWritable ms (S.slots.key ⟨3, by omega⟩) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivMd
          (j := 3) (by omega) (S.slots.hNonDup ⟨3, by omega⟩ (S.nonDup ⟨3, by omega⟩))).mp hWr3Md
      have hWr6 : metaIsWritable ms (S.slots.key ⟨6, by omega⟩) = true :=
        (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds hPrivMd
          (j := 6) (by omega) (S.slots.hNonDup ⟨6, by omega⟩ (S.nonDup ⟨6, by omega⟩))).mp hWr6Md
      have hFr36 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ S.slots.inDirtySlots [3, 6] x →
          sMid.mem x = S.slots.sPre.mem x := by
        intro x hGeAcc hx
        have hNotFoot : ¬ SplTransferFootprintGen (S.slots.slotPtr 3) (S.slots.slotPtr 6) x := by
          rintro (h3 | h6 | h3b | h6b)
          · apply hx ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, ?_⟩
            dsimp only
            have hD3 : (dataPtr (S.slots.slotPtr 3)).toNat = (S.slots.slotPtr 3).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            have h64 : (dataPtr (S.slots.slotPtr 3) + 64).toNat = (dataPtr (S.slots.slotPtr 3)).toNat + 64 :=
              u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
            unfold inSpan at h3
            unfold inSlotFull inSpanNat
            rw [hSz3]
            have : (65 : UInt64).toNat = 65 := rfl
            omega
          · apply hx ⟨⟨6, by omega⟩, by simp, S.nonDup ⟨6, by omega⟩, ?_⟩
            dsimp only
            have hD6 : (dataPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 88 :=
              u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
            have h64 : (dataPtr (S.slots.slotPtr 6) + 64).toNat = (dataPtr (S.slots.slotPtr 6)).toNat + 64 :=
              u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
            unfold inSpan at h6
            unfold inSlotFull inSpanNat
            rw [hSz6]
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          · apply hx ⟨⟨3, by omega⟩, by simp, S.nonDup ⟨3, by omega⟩, ?_⟩
            dsimp only
            have h72 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            unfold inSpan at h3b
            unfold inSlotFull inSpanNat
            rw [hSz3]
            have : (8 : UInt64).toNat = 8 := rfl
            omega
          · apply hx ⟨⟨6, by omega⟩, by simp, S.nonDup ⟨6, by omega⟩, ?_⟩
            dsimp only
            have h72 : (S.slots.slotPtr 6 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 6).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            unfold inSpan at h6b
            unfold inSlotFull inSpanNat
            rw [hSz6]
            have : (8 : UInt64).toNat = 8 := rfl
            omega
        exact (hCpiFr x hGeAcc hNotFoot).trans (hFrMd x (by
          rintro (hLt | hF)
          · omega
          · exact hF.elim))
      refine ⟨sMid, qp, ?_, fun h0 => absurd (h0 ▸ hPosB) (by decide),
        fun _ h0 => absurd h0 hMode0,
        fun _ _ => ⟨hLen7, hSz3, hSz6, hWr3, hWr6, hDL3Post, hDL6Post, hFr36⟩, hTail⟩
      unfold StackRoom
      have hMdLo : 456 ≤ sMd.stackSp.toNat := hSpMd.2.1
      have hMdHi : sMd.stackSp.toNat ≤ STACK_MEM_HI.toNat := hSpMd.2.2
      rw [hSpTcs, u64_sub_toNat_noWrap (by
        change 448 ≤ sMd.stackSp.toNat
        omega)]
      change 8 ≤ sMd.stackSp.toNat - 448 ∧ sMd.stackSp.toNat - 448 ≤ STACK_MEM_HI.toNat
      omega
  · rw [ite_eq_right hPosB] at hRun
    have hB0 : epTotalBids (S.slots.acct ⟨1, by omega⟩).data = 0 :=
      UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hp => hPosB (UInt64.lt_iff_toNat_lt.mpr hp))
    refine ⟨sSlot, 0, ?_, fun _ => hFrSlot,
      fun hp _ => absurd (hB0 ▸ hp) (by decide),
      fun hp _ => absurd (hB0 ▸ hp) (by decide), hRun⟩
    unfold StackRoom
    rw [hSpSlot]
    have hSub : (STACK_MEM_HI - 40).toNat = 0x300000000 - 40 := by decide
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    change 8 ≤ (STACK_MEM_HI - 40).toNat ∧ (STACK_MEM_HI - 40).toNat ≤ STACK_MEM_HI.toNat
    rw [hSub, hHi]
    decide


end Percolator.Reward.Proofs
