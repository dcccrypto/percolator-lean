import Percolator.Verify.TypedVaultSpecs
import Percolator.Verify.TypedWindDownAndLiveness
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.MultiAccountFrameAuto
namespace Percolator.Verify.TypedWindDownTrace
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.ChainLiveness
open LeanSVM.Input
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.StructFrameAuto
open LeanSVM.Verify.DispatchFrameTactic LeanSVM.Verify.MultiAccountFrameAuto
open Percolator.Verify.TypedWindDownAndLiveness
open Percolator.TypedAccounts
private theorem readbackAbove {s t : SvmState} {lo : UInt64} (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)
theorem op7_readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)
theorem op7_readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)
/-! SPL Token v1 PDA-signed transfer liveness. -/
theorem op7_callerAccount {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) : CallerAccount b.sPre (b.slotPtr i.val) := by
  have info := b.slot_info nd
  refine ⟨info.1, by
    have := info.2.1
    omega, ?_⟩
  rw [b.bundle_callerSlotPrivileges_at nd]
  simp
theorem op7_callerWritable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {i : Fin n} (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true) :
    accCallerWritable b.sPre (b.slotPtr i.val) = true :=
  (accCallerWritable_iff_metaIsWritable c metas sg ix pid b.hB rfl
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd)).mpr wr
theorem op7_callerWritable_eq {s t : SvmState} {a : AccountView}
    (priv : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (wr : t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset)) :
    accCallerWritable t a = accCallerWritable s a := by
  unfold accCallerWritable
  rw [priv, wr]
theorem op7_delegate_of_unchanged {s t : SvmState} {a : AccountView}
    (hu : AccMemUnchanged s t a 253) (span : SpanValid a 253)
    (key : accKey t a = accKey s a)
    (h : s.readU32 (a.dataPtr + 72) = 1 → readPubkey s (a.dataPtr + 76) ≠ accKey s a) :
    t.readU32 (a.dataPtr + 72) = 1 → readPubkey t (a.dataPtr + 76) ≠ accKey t a := by
  have tag := hu.readU32 span (off := 160) (by decide)
  have pk := hu.readPubkey span (off := 164) (by decide)
  simp only [AccountView.dataPtr, u64_add_assoc] at h ⊢
  intro ht hk
  exact h (tag.trans ht) (pk.trans (hk.trans key))
private theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]
/-- Account-window reads of `t` agreeing with a reference `s0` on the five transfer accounts. -/
private theorem acctReads {t s0 : SvmState} {vaultPda mint destTok tokProg dex : AccountView}
    (aV : AccMemUnchanged s0 t vaultPda 253) (aM : AccMemUnchanged s0 t mint 170)
    (aD : AccMemUnchanged s0 t destTok 253) (aT : AccMemUnchanged s0 t tokProg 88) (aX : AccMemUnchanged s0 t dex 88)
    (hDexNW : dex.toNat + 88 < 2 ^ 64) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64) :
    accKey t vaultPda = accKey s0 vaultPda ∧ accKey t mint = accKey s0 mint ∧ accKey t destTok = accKey s0 destTok ∧
      accKey t tokProg = accKey s0 tokProg ∧ accKey t dex = accKey s0 dex ∧
      accOwner t vaultPda = accOwner s0 vaultPda ∧ accOwner t mint = accOwner s0 mint ∧
      accOwner t destTok = accOwner s0 destTok ∧ t.mem (mint.dataPtr + 45) = s0.mem (mint.dataPtr + 45) ∧
      t.mem (mint.dataPtr + 44) = s0.mem (mint.dataPtr + 44) ∧
      t.mem (vaultPda.dataPtr + 108) = s0.mem (vaultPda.dataPtr + 108) ∧
      t.mem (destTok.dataPtr + 108) = s0.mem (destTok.dataPtr + 108) ∧
      readPubkey t vaultPda.dataPtr = readPubkey s0 vaultPda.dataPtr ∧
      readPubkey t destTok.dataPtr = readPubkey s0 destTok.dataPtr ∧
      readPubkey t (vaultPda.dataPtr + 32) = readPubkey s0 (vaultPda.dataPtr + 32) ∧
      t.readU32 (vaultPda.dataPtr + 109) = s0.readU32 (vaultPda.dataPtr + 109) ∧
      t.readU32 (destTok.dataPtr + 109) = s0.readU32 (destTok.dataPtr + 109) ∧
      splBalance t vaultPda = splBalance s0 vaultPda ∧ splBalance t destTok = splBalance s0 destTok ∧
      t.mem (vaultPda + ABI.accIsWritableOffset) = s0.mem (vaultPda + ABI.accIsWritableOffset) ∧
      t.mem (destTok + ABI.accIsWritableOffset) = s0.mem (destTok + ABI.accIsWritableOffset) ∧
      t.readU64 (vaultPda + ABI.accDataLenOffset) = s0.readU64 (vaultPda + ABI.accDataLenOffset) ∧
      t.readU64 (mint + ABI.accDataLenOffset) = s0.readU64 (mint + ABI.accDataLenOffset) ∧
      t.readU64 (destTok + ABI.accDataLenOffset) = s0.readU64 (destTok + ABI.accDataLenOffset) := by
  have : (253 : UInt64).toNat = 253 := rfl
  have : (170 : UInt64).toNat = 170 := rfl
  have : (88 : UInt64).toNat = 88 := rfl
  have rg {a sz : UInt64} (o w : UInt64) (A : AccMemUnchanged s0 t a sz) (fit : o.toNat + w.toNat ≤ sz.toNat)
      (acc : a.toNat + sz.toNat < 2 ^ 64) :
      (a + o).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange t.mem s0.mem (a + o) w := by
    have := u64_add_toNat_noWrap (a := a) (b := o) (by omega)
    exact ⟨by omega, memEqRange_symm (memEqRange_sub A (by omega) (by omega))⟩
  unfold accKey accOwner splBalance AccountView.keyPtr AccountView.ownerPtr AccountView.dataPtr
  simp only [SPL_TOKEN_AMOUNT_OFF.eq_1, u64_add_assoc]
  and_intros
  all_goals first
    | exact (rg _ 32 (by assumption) (by decide) (by omega)).elim readPubkey_eq_of_memEqRange
    | exact (rg _ 8 (by assumption) (by decide) (by omega)).elim readU64_eq_of_memEqRange
    | exact (rg _ 4 (by assumption) (by decide) (by omega)).elim readU32_eq_of_memEqRange
    | exact (rg _ 1 (by assumption) (by decide) (by omega)).2 _ ⟨Nat.le_refl _, Nat.lt_add_one _⟩
/-- **Constructive SPL Token v1 PDA-Signed `TransferChecked` Liveness (`tokenTransferCheckedSigned_succeeds`)**:
    Directly executes compiled `LeanSVM.CPI.tokenTransferCheckedSigned` under `defaultCpiHandler`
    via `LeanSVM.Verify.defaultCpiHandler_splTransferChecked_succeeds` (ZERO assumed `SplTokenV1LivenessLaw`!). -/
theorem tokenTransferCheckedSigned_succeeds_agave {tokProg vaultPda mint destTok dex : AccountView} {amount : UInt64}
    {dec bump : UInt8} {tagU32 : UInt32} {s : SvmState} (hCpi : s.cpiHandler = defaultCpiHandler)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (hCallerL : s.callerProgramId.length = 32)
    (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat) (hDexNW : dex.toNat + 88 < 2 ^ 64)
    (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat) (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64)
    (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat) (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hVaultW : accCallerWritable s vaultPda = true) (hDestW : accCallerWritable s destTok = true)
    (hTokId : accKey s tokProg = splTokenProgId) (hVaultOwn : accOwner s vaultPda = splTokenProgId)
    (hMintOwn : accOwner s mint = splTokenProgId) (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = dec) (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72) = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hKeyNe : accKey s vaultPda ≠ accKey s destTok) (hMintNeDest : accKey s mint ≠ accKey s destTok)
    (hMintNeVault : accKey s mint ≠ accKey s vaultPda)
    (hDisjBal : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hBal : amount.toNat ≤ (splBalance s vaultPda).toNat) (hNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (accKey s dex) bump) s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amount dec tagU32
        (AccountView.keyPtr dex) bump s = .ok () s' ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have c0 : (0 : UInt64).toNat = 0 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have c104 : (104 : UInt64).toNat = 104 := rfl
  have c88 : (88 : UInt64).toNat = 88 := rfl
  have c253 : (253 : UInt64).toNat = 253 := rfl
  have c170 : (170 : UInt64).toNat = 170 := rfl
  have c344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨st, extend, _, _, _, sp, cpiS, cidS, alS, privS, baseS, _, linkedS, a0, a8, a16, a24, tagS, bumpS, s40,
    s48, s56, s64, s72, s80, s88, s96, frS⟩ :=
    ConstructiveAuto.writePda3Sbuf_spec s vaultPda mint destTok vaultPda tagU32 (AccountView.keyPtr dex) bump (by omega)
  have hSb : (s.stackSp - 104).toNat = s.stackSp.toNat - 104 := u64_sub_toNat_noWrap (by omega)
  have hSt : st.stackSp.toNat = s.stackSp.toNat - 104 := by rw [sp, hSb]
  have aS (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : st.mem x = s.mem x :=
    frS x fun h => h.elim (by omega) id
  obtain ⟨sPre, runBuf, _, _, _, _, cpiB, cidB, alB, privB, baseB, _, linkedB, pk, mp, nm, dp, dl, d0, d1, d9,
    metasRaw, infosEq, frB⟩ :=
    ConstructiveAuto.writeTransferCheckedBuf_spec st tokProg vaultPda mint destTok vaultPda amount dec
      (by omega) (by omega) hVaultHi (by omega) hMintHi (by omega) hDestHi (by omega) hVaultHi (by omega)
  have hBuf : (st.stackSp - 344).toNat = s.stackSp.toNat - 448 := (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  have pre (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sPre.mem x = s.mem x :=
    (frB x fun h => absurd h.2 (by omega)).trans (aS x hx)
  have hPreW : WritesOnlyRanges s sPre [] := fun x hx _ => pre x hx
  have up {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat) : AccMemUnchanged s sPre a sz :=
    hPreW.accMemUnchanged lo (by simp)
  obtain ⟨kV, kM, kD, kT, _, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, _, _, zV, zM, zD⟩ :=
    acctReads (up hVaultHi) (up hMintHi) (up hDestHi) (up hTokHi) (up hDexHi) hDexNW hTokNW hVaultNW hMintNW
      hDestNW
  have xK := keyPtr_toNat_of_lt (a := dex) (by omega)
  have vD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have dD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have v64 := offsetNat vaultPda.dataPtr 64 64 rfl (by omega)
  have d64 := offsetNat destTok.dataPtr 64 64 rfl (by omega)
  have meq {p q : UInt64} {k : Pubkey} (hp : readPubkey sPre p = k) (hq : readPubkey sPre q = k) :
      memEq32 sPre.mem p q = true := (memEq32_iff_readPubkey ..).mpr (hp.trans hq.symm)
  have signed := ConstructiveAuto.pda3_signedBySeeds_ok s st sPre (AccountView.keyPtr dex) vaultPda tagU32 bump
    (s.stackSp - 104) hCallerL (cidB.trans cidS) (by omega) (by omega) (by omega) (by omega) hVaultHi (by omega)
    (fun x hx => frB x fun hTc => absurd (And.intro hx.1 hTc.2) (by omega)) pre tagS
    (by simpa [SvmState.readU8] using bumpS) s40 s48 s56 s64 s72 s80 s88 s96 (by simpa [accKey] using hPda) hPdaOffCurve
  generalize hBg : st.stackSp - 344 = B at *
  have nz {p : UInt64} (c : UInt64) (n : Nat) (val : c.toNat = n) (fit : p.toNat + n < 2 ^ 64) (pos : 0 < p.toNat) :
      p + c ≠ 0 := fun h => absurd (congrArg UInt64.toNat h ▸ offsetNat p c n val fit) (by omega)
  have ne (c : UInt64) (hc : c.toNat ≤ 344) : B + c ≠ 0 := nz c _ rfl (by omega) (by omega)
  have sgNe : (s.stackSp - 104 + 88 == 0) = false := beq_false_of_ne (nz 88 88 rfl (by omega) (by omega))
  have infoEq (p : Ptr) (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
      expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := ConstructiveAuto.accountHeaderAbove aS lo hi
    simp only [expectedCpiInfo, len, sig, wr]
  have infos : decodeCpiInfos sPre.mem (B + 104) 4 =
      expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda] := by
    rw [infosEq]
    simp only [expectedCpiInfosList, infoEq (B + 104) vaultPda hVaultHi (by omega),
      infoEq (B + 104 + 56) mint hMintHi (by omega), infoEq (B + 104 + 56 + 56) destTok hDestHi (by omega),
      infoEq (B + 104 + 56 + 56 + 56) vaultPda hVaultHi (by omega)]
  have metasEq : decodeCpiMetas sPre.mem (B + 40) 4 =
      expectedCpiMetasList [(vaultPda, 1, 0), (mint, 0, 0), (destTok, 1, 0), (vaultPda, 0, 1)] := by
    simpa [expectedCpiMetasList, expectedCpiMeta] using metasRaw
  let inv : CpiInvocation := ⟨tokProg.keyPtr, B + 40, 4, B + 328, 10,
    expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda], s.stackSp - 104 + 88, 1,
    sPre.callerProgramId, sPre.txDataAllocated, sPre.callerSlotPrivileges⟩
  have invEq : decodeCpiInvocation sPre.mem B (B + 104) 4 (s.stackSp - 104 + 88) 1 sPre.callerProgramId
      sPre.txDataAllocated sPre.callerSlotPrivileges = inv := by
    simp only [decodeCpiInvocation, inv, pk, mp, nm, dp, dl, show (4 : UInt64).toNat = 4 from rfl, infos]
  have caller (p : Ptr) (a : AccountView) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 72 < 2 ^ 64) :
      cpiCallerPrivileges inv.callerSlotPrivileges sPre.mem (expectedCpiInfo s p a) =
        (accCallerSigner s a, accCallerWritable s a) := by
    change cpiCallerPrivileges sPre.callerSlotPrivileges sPre.mem _ = _
    rw [privB, privS]
    exact cpiCallerPrivileges_eq_accCaller_hi rfl rfl lo hi pre
  have callerV (p : Ptr) := caller p vaultPda hVaultHi (by omega)
  have callerD (p : Ptr) := caller p destTok hDestHi (by omega)
  have hW0 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104) (idx := 0)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (by rw [callerV, hVaultW]) (congrArg (·[0]?) metasEq) (by decide)
  have hW2 := cpiCalleeIsWritable_of_expected (inv := inv) (infoPtr := B + 104 + 56 + 56) (idx := 2)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (by rw [callerD, hDestW]) (congrArg (·[2]?) metasEq) (by decide)
  have hS3 := cpiCalleeIsSigner_of_expected (inv := inv) (s0 := s) (infoPtr := B + 104) (idx := 3)
    (by decide : (4 : UInt64) ≠ 0) (ne 40 (by decide)) (Or.inr signed) (congrArg (·[3]?) metasEq) (by decide)
  have tokK : readPubkey sPre inv.progKeyPtr = splTokenProgId := kT.trans hTokId
  have amt : memReadU64 sPre.mem (inv.dataPtr + 1) = amount := d1
  have nVD : memEq32 sPre.mem vaultPda.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hKeyNe (kV.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have nMD : memEq32 sPre.mem mint.keyPtr destTok.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h => hMintNeDest (kM.symm.trans (((memEq32_iff_readPubkey ..).mp h).trans kD))
  have nVM : memEq32 sPre.mem vaultPda.keyPtr mint.keyPtr = false :=
    Bool.eq_false_iff.mpr fun h =>
      hMintNeVault (kM.symm.trans (((memEq32_iff_readPubkey ..).mp h).symm.trans kV))
  have hResolved : resolveDefaultCpiInfos sPre.mem inv =
      some [expectedCpiInfo s (B + 104) vaultPda, expectedCpiInfo s (B + 104 + 56) mint,
        expectedCpiInfo s (B + 104 + 56 + 56) destTok, expectedCpiInfo s (B + 104) vaultPda] := by
    have hGuard : ((inv.metasLen != 0 && inv.metasPtr == 0) || inv.metasLen > 255) = false := by
      simp [inv, beq_false_of_ne (ne 40 (by decide))]
    simp only [resolveDefaultCpiInfos, hGuard, Bool.false_eq_true, ↓reduceIte,
      show inv.metasLen.toNat = 4 from rfl, inv, metasEq, expectedCpiMetasList,
      expectedCpiInfosList, expectedCpiMeta, expectedCpiInfo, resolveCpiMetaInfos,
      List.find?_cons, memEq32_self, nVM, nVD, nMD]
  have hV72 := offsetNat vaultPda.dataPtr 72 72 rfl (by omega)
  have hV76 := offsetNat vaultPda.dataPtr 76 76 rfl (by omega)
  have hDelTag := hPreW.readU32_eq (p := vaultPda.dataPtr + 72) (by omega) (by omega) (by simp)
  have hDelPk := hPreW.readPubkey_eq (p := vaultPda.dataPtr + 76) (by omega) (by omega) (by simp)
  obtain ⟨hHand, hSrcB, hDstB⟩ := defaultCpiHandler_splTransferChecked_succeeds sPre.mem inv _ _ _ _ []
    ((isSplTokenV1Inv_iff_readPubkey ..).mpr tokK) (UInt64.le_refl 10) d0 hResolved hW0.1 hW2.1 hS3.1
    (meq (oV.trans hVaultOwn) tokK) (meq (oM.trans hMintOwn) tokK) (meq (oD.trans hDestOwn) tokK)
    hVaultSz hDestSz hMintSz (mI.trans hMintInit) (mDec.trans (hMintDec.trans d9.symm)) (vS.trans hVaultSt)
    (dS.trans hDestSt) (meq (vM.trans hVaultMint) kM) (meq (vM.trans hVaultMint) (dM.trans hDestMint))
    (vN.trans hVaultNN) (dN.trans hDestNN) (meq (vA.trans hVaultAuth) kV)
    (by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨tag, key⟩ := (Bool.and_eq_true _ _).mp h
      exact hVaultDelegate (hDelTag.symm.trans (beq_iff_eq.mp tag))
        (hDelPk.symm.trans (((memEq32_iff_readPubkey ..).mp key).trans kV)))
    nVD hDisjBal (show (vaultPda.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega)
    (show (destTok.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 by omega)
    (amt ▸ (vB ▸ hBal : amount.toNat ≤ (splBalance sPre vaultPda).toNat))
    (amt ▸ (dB ▸ hNoOv : (splBalance sPre destTok).toNat + amount.toNat < 2 ^ 64))
  have hPriv : cpiPrivilegesValid sPre.mem inv = true := by
    unfold cpiPrivilegesValid
    simp only [inv, show (decide ((1 : UInt64) > MAX_CPI_SIGNERS)) = false by decide,
      beq_false_of_ne (ne 40 (by decide)), sgNe,
      show (decide ((4 : UInt64) > 255)) = false by decide, show ((4 : UInt64) == 0) = false by decide,
      Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl]
    rw [metasEq]
    simp only [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, List.all_cons,
      List.all_nil, List.find?_cons, expectedCpiInfo, memEq32_self, nVD, nMD]
    have cv := callerV (B + 104)
    have cd := callerD (B + 104 + 56 + 56)
    simp only [inv, expectedCpiInfo] at cv cd
    cases memEq32 sPre.mem vaultPda.keyPtr mint.keyPtr
    all_goals simp [cv, cd, hVaultW, hDestW, signed]
  generalize hPm : memWriteU64 _ _ _ = pm at hHand hSrcB hDstB
  simp only [expectedCpiInfo] at hPm hSrcB hDstB
  have pmOut (x : UInt64) (hv : ¬ inSpan (vaultPda.dataPtr + 64) 8 x) (hd : ¬ inSpan (destTok.dataPtr + 64) 8 x) :
      pm x = sPre.mem x := by
    rw [← hPm, memWriteU64_outside _ _ x _ (by omega) hd, memWriteU64_outside _ _ x _ (by omega) hv]
  have hPmW : WritesOnlyRanges sPre { sPre with mem := pm }
      [(vaultPda.dataPtr + 64, 8), (destTok.dataPtr + 64, 8)] :=
    fun x _ hOut => pmOut x (fun h => hOut ⟨_, List.mem_cons_self, h⟩)
      (fun h => hOut ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  have lowB (c : UInt64) (hc : c.toNat + 8 ≤ 344) : memReadU64 pm (B + c) = memReadU64 sPre.mem (B + c) := by
    have := offsetNat B c c.toNat rfl (by omega)
    exact readU64_eq_of_memEqRange (s1 := { sPre with mem := pm }) (s2 := sPre) (by omega) fun x hx => pmOut x
      (fun h => absurd (And.intro hx.2 h.1) (by omega)) fun h => absurd (And.intro hx.2 h.1) (by omega)
  have hG : cpiTotalDataIncrease sPre.mem pm inv inv.infos = 0 := by
    refine ConstructiveAuto.cpiNoGrowth _ _ _ _ fun info hi => ?_
    rw [← ConstructiveAuto.decodedDataLen sPre.mem _ 4 ((congrArg CpiInvocation.infos invEq).symm ▸ hi)]
    simp only [inv, expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    all_goals simp only [expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd]
    all_goals exact lowB _ (by decide)
  have hCpiPre : sPre.cpiHandler = defaultCpiHandler := cpiB.trans (cpiS.trans hCpi)
  have hPinned : cpiAccountInfosValid inv = true :=
    expectedCpiInfosList_valid s inv (B + 104) [vaultPda, mint, destTok, vaultPda] rfl (privB.trans privS)
      fun a ha => hSlots a (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with rfl | rfl | rfl | rfl
        all_goals simp)
  have pmLen (a : AccountView) (ha : STACK_MEM_HI.toNat ≤ a.toNat) (nw : a.toNat + 88 ≤ 2 ^ 64)
      (dv : a.toNat + 88 ≤ vaultPda.toNat + 152 ∨ vaultPda.toNat + 160 ≤ a.toNat + 80)
      (dd : a.toNat + 88 ≤ destTok.toNat + 152 ∨ destTok.toNat + 160 ≤ a.toNat + 80) :
      memReadU64 pm (a + 80) = sPre.readU64 (a + 80) := by
    have := offsetNat a 80 80 rfl (by omega)
    exact hPmW.readU64_eq (p := a + 80) (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  simp only [spansDisjoint, c253, c170] at hVD hVM hDM
  have lenV := pmLen vaultPda hVaultHi (by omega) (Or.inl (by omega)) (by omega)
  have lenD := pmLen destTok hDestHi (by omega) (by omega) (Or.inl (by omega))
  have lenM := pmLen mint hMintHi (by omega) (by omega) (by omega)
  have hLens : cpiDataLensValid sPre.mem pm inv inv.infos = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hi
    simp only [inv, expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hi
    have check (a : AccountView) (p c sz : UInt64) (hc : c.toNat + 8 ≤ 344) (hp : p + 16 = B + c)
        (hiP : expectedCpiInfo s p a ∈ expectedCpiInfosList s (B + 104) [vaultPda, mint, destTok, vaultPda])
        (hs : s.readU64 (a + 80) = sz)
        (same : sPre.readU64 (a + 80) = s.readU64 (a + 80)) (prop : memReadU64 pm (a + 80) = sPre.readU64 (a + 80))
        (fit : sz ≤ MAX_ACCOUNT_DATA_LEN) :
        (if !cpiMetaAllowsWrite sPre.mem inv (expectedCpiInfo s p a) ||
            !memEq32 sPre.mem (expectedCpiInfo s p a).ownerPtr inv.progKeyPtr then true
         else
           ((expectedCpiInfo s p a).dataLen == memReadU64 sPre.mem ((expectedCpiInfo s p a).lamportsPtr + 8)) &&
           ((expectedCpiInfo s p a).dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
           (memReadU64 pm (p + 16) == memReadU64 pm ((expectedCpiInfo s p a).lamportsPtr + 8)) &&
           ((memReadU64 pm (p + 16)).toNat ≤
             (expectedCpiInfo s p a).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
           (memReadU64 pm (p + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
      have buf : memReadU64 pm (p + 16) = sz := by
        have hD := ConstructiveAuto.decodedDataLen sPre.mem (B + 104) 4 (info := expectedCpiInfo s p a) (infos ▸ hiP)
        rw [hp, lowB c hc, ← hp]
        exact hD.trans hs
      split
      · rfl
      · simp only [expectedCpiInfo, ABI.accLamportsOffset, ABI.accDataLenOffset, u64_add_assoc, UInt64.reduceAdd]
        change (s.readU64 (a + 80) == sPre.readU64 (a + 80) && decide (s.readU64 (a + 80) ≤ MAX_ACCOUNT_DATA_LEN) &&
          (memReadU64 pm (p + 16) == memReadU64 pm (a + 80)) &&
          decide ((memReadU64 pm (p + 16)).toNat ≤ (s.readU64 (a + 80)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
          decide (memReadU64 pm (p + 16) ≤ MAX_ACCOUNT_DATA_LEN)) = true
        rw [prop, same, hs, buf]
        simp [fit]
    have hA (p c : Ptr) (h : p + 16 = B + c := by simp only [u64_add_assoc, UInt64.reduceAdd]) : p + 16 = B + c := h
    rcases hi with rfl | rfl | rfl | rfl
    · exact check vaultPda (B + 104) 120 165 (by decide) (hA ..) (by simp [expectedCpiInfosList]) hVaultSz zV lenV
        (by decide)
    · exact check mint (B + 104 + 56) 176 82 (by decide) (hA ..) (by simp [expectedCpiInfosList]) hMintSz zM lenM
        (by decide)
    · exact check destTok (B + 104 + 56 + 56) 232 165 (by decide) (hA ..) (by simp [expectedCpiInfosList])
        hDestSz zD lenD (by decide)
    · exact check vaultPda (B + 104 + 56 + 56 + 56) 288 165 (by decide) (hA ..)
        (by simp [expectedCpiInfosList]) hVaultSz zV lenV (by decide)
  obtain ⟨sPost, hSys⟩ := LeanSVM.Verify.AgaveAuto.invoke_ok (s := sPre) (ip := B) (ap := B + 104) (al := 4)
    (by simpa only [u64_add_0] using ne 0 (by decide)) (fun _ => ne 104 (by decide)) (by decide)
    (invEq.symm ▸ hPriv) (invEq.symm ▸ hPinned) (invEq.symm ▸ hLens)
    (by simp [baseB, baseS, hBase]) (by rw [invEq, hCpiPre, hHand])
    (by
      intro h
      rw [cpiModeOf, linkedB, linkedS, hLinked] at h
      change false = true at h
      cases h)
    (by
      simp only [invEq, hG, u64_add_0, UInt64.le_refl, true_and]
      exact alB.trans alS ▸ hTxAlloc)
  obtain ⟨-, -, -, pm', hCall, -, -, -, -, hMem, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
  simp only [invEq, hCpiPre, hHand, Prod.mk.injEq, true_and] at hCall hMem
  subst hCall
  have post (a : UInt64) : sPost.mem a = pm a := by
    rw [hMem]
    split
    · rfl
    · exact (pmOut a (fun hv => ‹¬ _› (cpiAddrWritable_mono_mode _ _ _ _ _ (ConstructiveAuto.balanceWriteAllowed
        List.mem_cons_self hW0.1 (meq (oV.trans hVaultOwn) tokK) hVaultSz v64 hv)))
        fun hd => ‹¬ _› (cpiAddrWritable_mono_mode _ _ _ _ _ (ConstructiveAuto.balanceWriteAllowed
          (by simp [inv, expectedCpiInfosList]) hW2.1 (meq (oD.trans hDestOwn) tokK) hDestSz d64 hd))).symm
  have rdPost (p : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) : sPost.readU64 p = memReadU64 pm p :=
    readU64_eq_of_memEqRange (s2 := { sPre with mem := pm }) hp fun x _ => post x
  refine ⟨sPost, ?_,
    (rdPost (vaultPda.dataPtr + 64) (by omega)).trans ((amt ▸ hSrcB).trans (congrArg (· - amount) vB)),
    (rdPost (destTok.dataPtr + 64) (by omega)).trans ((amt ▸ hDstB).trans (congrArg (· + amount) dB)),
    fun x hx hv hd => by rw [post, pmOut x hv hd, pre x hx]⟩
  rw [ConstructiveAuto.tokenTransferCheckedSigned_eq_body]
  refine extend _ () sPost (ConstructiveAuto.transferBodyRun a0 a8 a16 a24 (runBuf (fun b infos => do
    let rc ← sysInvokeSignedC b infos 4 (s.stackSp - 104 + 88)
      (if (s.stackSp - 104 + 88) == 0 then 0 else 1)
    SolanaM.require (rc == 0) rc) () sPost ?_))
  rw [sgNe]
  exact bind_step hSys ((require_ok_iff ..).mpr ⟨rfl, rfl⟩)
section Op7Steps
theorem op7_ld64 {β : Type} {p o : UInt64} {f : UInt64 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU64 (p + o)) s = .ok b s') : (loadU64 p o >>= f) s = .ok b s' :=
  bind_step ((loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_ld8 {β : Type} {p o : UInt64} {f : UInt8 → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f (s.readU8 (p + o)) s = .ok b s') : (loadU8 p o >>= f) s = .ok b s' :=
  bind_step ((loadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) hf
theorem op7_st64 {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hf : f () (s.writeU64 (p + o) v) = .ok b s') : (storeU64 p o v >>= f) s = .ok b s' :=
  bind_step ((storeU64_ok_iff ..).mpr rfl) hf
theorem op7_req {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {b : β} {s s' : SvmState}
    (hc : c = true) (hf : f () s = .ok b s') : (SolanaM.require c e >>= f) s = .ok b s' :=
  bind_step (guard hc) hf
private theorem op7_legPtr_toNat (p j : UInt64) (hp : p.toNat + 976 ≤ 2 ^ 64) (hj : j.toNat < 8) :
    (Core.Kernels.legPtrAt p j).toNat = p.toNat + 144 + j.toNat * 104 := by
  change (p + 144 + j * 104).toNat = _
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  omega
/-- An all-flat portfolio passes the Op 7 freshness loop without touching state. -/
private theorem op7_flatLoop {p ctx slot : UInt64} {s t : SvmState} (hp : STACK_MEM_HI.toNat ≤ p.toNat)
    (hpw : p.toNat + 976 ≤ 2 ^ 64) (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (flat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt p j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt p j + LegOff.side) = SIDE_FLAT) :
    ∀ (k : Nat) (idx : UInt64), idx.toNat + k = 8 →
      Core.Kernels.checkAllLegsFreshLoop p ctx slot idx true t = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro idx hk
    rw [Core.Kernels.checkAllLegsFreshLoop,
      dite_eq_left (c := idx ≥ MAX_LEGS) (UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk.symm))]
    rfl
  | succ k ih =>
    intro idx hk
    have step : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega : idx.toNat + 1 < 2 ^ 64)
    have next := ih (idx + 1) (by omega)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right (c := idx ≥ MAX_LEGS) fun h =>
      absurd (UInt64.le_iff_toNat_le.mp h) (Nat.not_le.mpr (by omega : idx.toNat < 8))]
    have lp := op7_legPtr_toNat p idx (by omega) (by omega)
    have rd (off : UInt64) (fit : off.toNat < 104) :
        t.readU8 (Core.Kernels.legPtrAt p idx + off) = s.mem (Core.Kernels.legPtrAt p idx + off) :=
      same _ (by
        rw [u64_add_toNat_noWrap (by omega), lp]
        omega)
    rcases flat idx (by omega) with h | h
    · have inactive : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [rd _ (by decide)]
        simpa using h
      svm_fwd using [fwd_of_eq next]
    · have flatSide : ¬ (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
        simpa [rd Leg.sideOff (by decide)] using h
      by_cases active : (t.readU8 (Core.Kernels.legPtrAt p idx + Leg.activeOff) != 0) = true
      all_goals svm_fwd using [fwd_of_eq next]
theorem op7_clock (s : SvmState) (hSpLo : 48 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ s', Core.Kernels.getClockSlot s = .ok s.slot s' ∧ s'.stackSp = s.stackSp - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
      s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  obtain ⟨r, t, clock, rfl, sp⟩ := fwd_getClockSlot s ⟨by omega, hSpHi⟩ hAlign
  have iff (e : UInt64) :=
    getClockSlotWithErr_ok_iff e s.slot s t (by omega) (Nat.lt_of_le_of_lt hSpHi (by decide)) hAlign
  have same := (iff Err.unsupportedSysvar).mp clock.run
  exact ⟨t, by simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, u64_add_0] using
    (iff Err.invalidAccountData).mpr same, sp, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl, same.2 ▸ rfl,
      same.2 ▸ rfl,
    fun x hx => clock.mem x (by simp [stackOrRegion, Nat.not_lt.mpr hx])⟩
theorem op7_checkOwnedMagic {acc : AccountView} {progId : Ptr} {exactLen : UInt64} {magic : UInt32}
    {err : UInt64} {s : SvmState} (hO : accOwner s acc = readPubkey s progId)
    (hL : s.readU64 (acc + ABI.accDataLenOffset) = exactLen) (hM : s.readU32 (AccountView.dataPtr acc + 0) = magic) :
    checkOwnedMagic acc progId exactLen magic err s = .ok () s :=
  bind_step (fwd_checkOwned acc progId exactLen s hO hL).run
    (fwd_checkMagic acc magic err s (by simpa only [u64_add_0] using! hM)).run
theorem op7_checkDexVault {dData : Ptr} {mint vaultPda tokProg : AccountView} {s : SvmState} (hT : s.mem tokProg =
    ABI.nonDupMarker) (hM : s.mem mint = ABI.nonDupMarker) (hV : s.mem vaultPda = ABI.nonDupMarker) (hTok : accKey s
    tokProg = splTokenProgId) (hMint : accKey s mint = readPubkey s (dData + DexOff.quoteMint)) (hVault : accKey s
    vaultPda = readPubkey s (dData + DexOff.vaultPda)) (hMintOwn : accOwner s mint = splTokenProgId)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) :
    Core.Kernels.checkDexVaultAndMint dData mint vaultPda tokProg s = .ok () s :=
  bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hT, rfl⟩) (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr
    ⟨hM, rfl⟩) (bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨hV, rfl⟩) (bind_step
    ((Percolator.Verify.TypedVaultSpecs.kernel_checkToken_iff _ _ _).mpr ⟨Or.inl hTok, rfl⟩) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hMint, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hVault, rfl⟩) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hMintOwn.trans hTok.symm, rfl⟩) ((requireKeyEq_ok_iff ..).mpr
    ⟨hVaultOwn.trans hTok.symm, rfl⟩)))))))
private def freshContext {α : Type} (progId : Ptr) (k : Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc Core.Kernels.FreshCtx.size
  Core.Kernels.FreshCtx.set_progId p progId
  Core.Kernels.FreshCtx.set_mktArr p 0
  Core.Kernels.FreshCtx.set_nArr p 0
  Core.Kernels.FreshCtx.set_trailStart p 0
  Core.Kernels.FreshCtx.set_trailCnt p 0
  k p
private theorem freshContext_frame {progId p : Ptr} {s t : SvmState}
    (lo : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freshContext progId pure s = .ok p t) : MemStackOr s t (fun _ => False) := by
  unfold freshContext Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr
    Core.Kernels.FreshCtx.set_nArr Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt at run
  svm_symexec run
  svm_frame_close
private theorem freshContext_continue {α : Type} {progId p : Ptr} {s t u : SvmState}
    {k : Ptr → SolanaM α} {r : α} (prep : freshContext progId pure s = .ok p t)
    (next : k p t = .ok r u) : freshContext progId k s = .ok r u := by
  simpa only [freshContext, bind_assoc, pure_bind] using bind_step prep next
/-- State-level Core Op 7 liveness on flat portfolios. -/
theorem op7_core_withdraw_flat {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, 0, ix, progId) s) (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat)
    (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (_hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (_hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0)
    (hVaultCallerW : accCallerWritable s vaultPda = true) (hDestCallerW : accCallerWritable s destTok = true)
    (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hMintNeV : accKey s mint ≠ accKey s vaultPda)
    (hSpAlign : s.stackSp.toNat % 8 = 0)
    (hFlat : ∀ j : UInt64, j.toNat < 8 → s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
      s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
    (hCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) + (s.readU64
      (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤ ((s.readU64 (AccountView.dataPtr pfl +
      PflOff.capital)).toNat - amount.toNat) + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165) (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72) = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) = s.readU64 (AccountView.dataPtr pfl + PflOff.capital) -
        amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x →
        ¬ inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (AccountView.dataPtr vaultPda + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  have hDsz : DexOff.size.toNat = 136 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have c8 : (8 : UInt64).toNat = 8 := rfl
  have hDS : (88 + DexOff.size).toNat = 224 := rfl
  have hPS : (88 + PflOff.size).toNat = 1064 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have c253 : (253 : UInt64).toNat = 253 := rfl
  have dp : dex.toNat + 224 ≤ pfl.toNat ∨ pfl.toNat + 1064 ≤ dex.toNat := hDisjDP
  have hDD := dataPtr_toNat_of_lt (a := dex) (by omega)
  have hFD := dataPtr_toNat_of_lt (a := pfl) (by omega)
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked, hClkHi⟩ :=
    op7_clock s (by omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by rw [hClkSp, u64_sub_toNat_noWrap (by omega), h40]
  obtain ⟨sF, prep, hFSp, hFCpi, hFCid, hFAl, hFPriv, hFBase, hFLinked⟩ : ∃ t, freshContext progId pure sClk = .ok
    (sClk.stackSp - 40) t ∧ t.stackSp = sClk.stackSp - 40 ∧ t.cpiHandler = sClk.cpiHandler ∧
      t.callerProgramId = sClk.callerProgramId ∧ t.txDataAllocated = sClk.txDataAllocated ∧
      t.callerSlotPrivileges = sClk.callerSlotPrivileges ∧ t.cpiBaselineMem = sClk.cpiBaselineMem ∧
      t.linkedCalleeProgs = sClk.linkedCalleeProgs := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hFN : sF.stackSp.toNat = s.stackSp.toNat - 80 := by
    rw [hFSp, u64_sub_toNat_noWrap (by omega), h40, hClkN]
    omega
  have hFS : WritesOnlyRanges s sF [] := fun x hx _ =>
    (freshContext_frame (by omega) (by omega) prep x fun h => h.elim (by omega) id).trans (hClkHi x hx)
  have hLoop := op7_flatLoop (ctx := sClk.stackSp - 40) (slot := s.slot) (by omega) (by omega)
    (fun x hx => hFS x hx (by simp)) hFlat 8 0 rfl
  have rdF (off : UInt64) (h : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := offsetNat (AccountView.dataPtr pfl) off off.toNat rfl (by omega)
    exact hFS.readU64_eq (by omega) (by omega) (by simp)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tot := AccountView.dataPtr dex + DexOff.totalCapital
  let bal := AccountView.dataPtr dex + DexOff.vaultBalance
  have hcap : cap.toNat = pfl.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  have htot : tot.toNat = dex.toNat + 184 := (offsetNat _ _ 96 rfl (by omega)).trans (by omega)
  have hbal : bal.toNat = dex.toNat + 176 := (offsetNat _ _ 88 rfl (by omega)).trans (by omega)
  let sW1 := sF.writeU64 cap (s.readU64 cap - amount)
  let sW2 := sW1.writeU64 tot (sW1.readU64 tot - amount)
  let sW3 := sW2.writeU64 bal (sW2.readU64 bal - amount)
  have hW1 : WritesOnlyRanges s sW1 [(cap, 8)] :=
    (hFS.trans (WritesOnlyRanges.writeU64 sF cap _ (by omega))).weaken (by simp)
  have hW2 : WritesOnlyRanges s sW2 [(cap, 8), (tot, 8)] :=
    (hW1.trans (WritesOnlyRanges.writeU64 sW1 tot _ (by omega))).weaken (by simp)
  have hW : WritesOnlyRanges s sW3 [(cap, 8), (tot, 8), (bal, 8)] :=
    (hW2.trans (WritesOnlyRanges.writeU64 sW2 bal _ (by omega))).weaken (by simp)
  have rdTot : sW1.readU64 tot = s.readU64 tot :=
    hW1.readU64_eq (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, trivial⟩)
  have rdBal : sW2.readU64 bal = s.readU64 bal :=
    hW2.readU64_eq (by omega) (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  have keep {a sz : UInt64} (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (dD : dex.toNat + 224 ≤ a.toNat ∨ a.toNat + sz.toNat ≤ dex.toNat)
      (dP : pfl.toNat + 1064 ≤ a.toNat ∨ a.toNat + sz.toNat ≤ pfl.toNat) : AccMemUnchanged s sW3 a sz :=
    hW.accMemUnchanged lo
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  have keepDex : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged hDexHi
    (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  obtain ⟨kV, kM, kD, kT, kX, oV, oM, oD, mI, mDec, vS, dS, vM, dM, vA, vN, dN, vB, dB, wV, wD, zV, zM, zD⟩ :=
    acctReads (keep hVaultHi hDisjDV hDisjPV) (keep hMintHi hDisjDM hDisjPM) (keep hDestHi hDisjDD hDisjPD)
      (keep hTokHi hDisjDT hDisjPT) keepDex (by omega) hTokNW hVaultNW hMintNW hDestNW
  have spW : sW3.stackSp.toNat = s.stackSp.toNat - 80 := hFN
  have privW : sW3.callerSlotPrivileges = s.callerSlotPrivileges := hFPriv.trans hClkPriv
  obtain ⟨sCpi, hCpiRun, hCpiV, hCpiD, hCpiFr⟩ := tokenTransferCheckedSigned_succeeds_agave (s := sW3)
    (tagU32 := TAG_DEX_VAULT) (hFCpi.trans (hClkCpi.trans hCpi))
    (hFBase.trans (hClkBase.trans hBase)) (hFLinked.trans (hClkLinked.trans hLinked))
    (fun a ha => ⟨(hSlots a ha).1, (hSlots a ha).2.1, by simpa only [privW] using (hSlots a ha).2.2⟩)
    (by omega) (by omega) (hFAl.trans hClkAl ▸ hTxAlloc) (hFCid.trans hClkCid ▸ hCallerL) hDexHi (by omega)
    hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
    ((op7_callerWritable_eq privW wV).trans hVaultCallerW)
    ((op7_callerWritable_eq privW wD).trans hDestCallerW) (kT.trans hTokId) (oV.trans hVaultOwn) (oM.trans hMintOwn)
    (oD.trans hDestOwn) (zV.trans hVaultSz) (zM.trans hMintSz) (zD.trans hDestSz) (mI.trans hMintInit)
    (mDec.trans hMintDec) (vS.trans hVaultSt) (dS.trans hDestSt) (vM.trans (hVaultMint.trans kM.symm))
    (dM.trans (hDestMint.trans kM.symm)) (vN.trans hVaultNN) (dN.trans hDestNN)
    (op7_delegate_of_unchanged (keep hVaultHi hDisjDV hDisjPV) ⟨hVaultHi, by omega⟩ kV hVaultDelegate)
    (vA.trans (hVaultAuth.trans kV.symm)) (fun h => hDestNeV (kD.symm.trans (h.symm.trans kV)))
    (fun h => hMintNeD (kM.symm.trans (h.trans kD)))
    (fun h => hMintNeV (kM.symm.trans (h.trans kV)))
    hDisjVD hVD hVM hDM (vB.symm ▸ hSplBal) (dB.symm ▸ hSplNoOv)
    (kX.symm ▸ kV.symm ▸ (hFCid.trans hClkCid).symm ▸ hPda) (kV.symm ▸ hPdaOffCurve)
  have hVD := dataPtr_toNat_of_lt (a := vaultPda) (by omega)
  have hTD := dataPtr_toNat_of_lt (a := destTok) (by omega)
  have hV64 := offsetNat vaultPda.dataPtr 64 64 rfl (by omega)
  have hD64 := offsetNat destTok.dataPtr 64 64 rfl (by omega)
  have dexByte (off : UInt64) (fit : off.toNat < 88) :
      sW3.readU8 (dex.dataPtr + off) = s.mem (dex.dataPtr + off) := by
    have := offsetNat dex.dataPtr off off.toNat rfl (by omega)
    exact hW.readU8_eq (by omega)
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, by omega, trivial⟩)
  have hCpiW : WritesOnlyRanges sW3 sCpi [(vaultPda.dataPtr + 64, 8), (destTok.dataPtr + 64, 8)] :=
    fun x hx hOut => hCpiFr x hx (fun h => hOut ⟨_, List.mem_cons_self, h⟩)
      (fun h => hOut ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  have cpiRd (p a sz : UInt64) (dv : a.toNat + sz.toNat ≤ vaultPda.toNat ∨ vaultPda.toNat + 253 ≤ a.toNat)
      (dd : a.toNat + sz.toNat ≤ destTok.toNat ∨ destTok.toNat + 253 ≤ a.toNat) (lo : a.toNat ≤ p.toNat)
      (hi : p.toNat + 8 ≤ a.toNat + sz.toNat) (hs : STACK_MEM_HI.toNat ≤ a.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) :
      sCpi.readU64 p = sW3.readU64 p :=
    hCpiW.readU64_eq (by omega) nw
      (by simpa only [spanDisjointRanges_cons, spanDisjointRanges_nil] using ⟨by omega, by omega, trivial⟩)
  have skip {u : SvmState} {p q v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
      (d : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) : (u.writeU64 p v).readU64 q = u.readU64 q :=
    readU64_writeU64_disjoint_span u p q v hp hq d
  refine ⟨sCpi, ?_, ?_, ?_, ?_, hCpiV.trans (congrArg (· - amount) vB), hCpiD.trans (congrArg (· + amount) dB),
    fun x hx hc ht hb hv hd => (hCpiFr x hx hv hd).trans (hW x hx (by
      simp only [inAnyRange_cons, inAnyRange_nil, or_false, inSpanNat]
      rintro (h | h | h)
      · exact hc h
      · exact ht h
      · exact hb h))⟩
  · unfold Core.VaultOps.handleWithdrawCollateral
    refine bind_step hParse (op7_req (by simp [hIxLen]) ?_)
    refine bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩) ?_
    refine bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩)
      (bind_step ((requireWritable_ok_iff ..).mpr ⟨hPflWr, rfl⟩) ?_)
    refine bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic)) ?_
    refine bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) ?_
    refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩)
      (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) ?_)
    refine bind_step (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault hMintOwn hVaultOwn) ?_
    refine bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)
    rw [hAmtLoad]
    refine op7_req (by simp [hAmtPos]) (bind_step hClkOk ?_)
    refine freshContext_continue prep (bind_step hLoop (op7_ld64 ?_))
    have rCap : sF.readU64 (pfl.dataPtr + PortfolioHeader.capitalOff) = s.readU64 cap := rdF _ (by decide)
    have rLm : sF.readU64 (pfl.dataPtr + PortfolioHeader.totalLockedMmOff) =
        s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := rdF _ (by decide)
    have hRem : (s.readU64 cap - amount).toNat = (s.readU64 cap).toNat - amount.toNat := u64_sub_toNat_noWrap hCapGe
    refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap.symm ▸ hCapGe)) ?_
    rw [rCap]
    refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ hRem.symm ▸ hNoOvTot)) (op7_ld64 ?_))
    refine op7_req (by
      rw [rLm, rdF PortfolioHeader.totalImOff (by decide)]
      simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (hRem ▸ hNoOvTot : _ < 2 ^ 64), hRem] using hImOk) ?_
    have spanT : tot.toNat + 8 ≤ 2 ^ 64 := by omega
    have spanB : bal.toNat + 8 ≤ 2 ^ 64 := by omega
    refine op7_st64 (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.totalCapital amount Err.arithmeticOverflow sW1
      (rdTot.symm ▸ hTotCapGe) spanT).run (bind_step (fwd_subU64AtErr dex.dataPtr DexOff.vaultBalance amount
      Err.arithmeticOverflow sW2 (rdBal.symm ▸ hVaultBalGe) spanB).run (op7_ld8 (op7_ld8 ?_))))
    rw [dexByte _ (by decide), dexByte _ (by decide)]
    exact hCpiRun
  · exact (cpiRd cap pfl (88 + PflOff.size) hDisjPV hDisjPD (by omega) (by omega) hPflHi (by omega)).trans
      ((skip (by omega) (by omega) (by omega)).trans ((skip (by omega) (by omega) (by omega)).trans
        (SvmState.readU64_writeU64_same ..)))
  · rw [cpiRd tot dex (88 + DexOff.size) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdTot]
    exact (skip (by omega) (by omega) (by omega)).trans (SvmState.readU64_writeU64_same ..)
  · rw [cpiRd bal dex (88 + DexOff.size) hDisjDV hDisjDD (by omega) (by omega) hDexHi (by omega), ← rdBal]
    exact SvmState.readU64_writeU64_same ..
end Op7Steps
section Op13
open Percolator.Core.Kernels.Specs
theorem bind_totP {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {P : SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ P u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ P u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
theorem bind_totQ {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {Q : β → SvmState → Prop}
    (a : α) (hf : f s = .ok a t) (hk : ∃ b u, k a t = .ok b u ∧ Q b u) :
    ∃ b u, (f >>= k) s = .ok b u ∧ Q b u := hk.imp fun _ ⟨u, h, hp⟩ => ⟨u, bind_step hf h, hp⟩
set_option hygiene false in
macro "qL " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "qM " R:ident V:term : tactic =>
  `(tactic| refine bind_totQ $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
-- Each generated lemma keeps the public binder order and record-update postcondition.
local macro "ctx_setters " type:ident ptr:ident valid:ident value:ident lift:ident
    "[" fields:ident,* "]" " width " width:ident : command => do
  let mut commands := #[]
  for field in fields.getElems do
    let member := field.getId.toString
    let setter := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("set_" ++ member))
    let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_set_" ++ member))
    let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_set_" ++ type.getId.toString ++ "_" ++ member))
    let (hd, hm, hh, hl) ← match type.getId with
      | `Leg => pure (← `(D), ← `(M), ← `(H), ← `({ L with $field:ident := v }))
      | `Market => pure (← `(D), ← `({ M with $field:ident := v }), ← `(H), ← `(L))
      | _ => pure (← `(D), ← `(M), ← `({ H with $field:ident := v }), ← `(L))
    let position ← if ptr.getId == `lp then `(lp) else if ptr.getId == `m then `(m) else `(p)
    commands := commands.push (← `(command|
      theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
          {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : $width) :
          ∃ s', $setter $position v s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
            Ctx s0 s' d m p lp $hd $hm $hh $hl := by
        obtain ⟨updated, writes⟩ := $reader $position v s _ (f.$valid:ident) rfl
        exact ⟨_, rfl, rfl, c.$lift:ident f (by decide) (by decide) (c.$value:ident ▸ updated) writes⟩))
  return ⟨Lean.mkNullNode commands⟩
ctx_setters Leg lp vl rl wL
  [cachedMm, cachedIm, lastRefreshSlot, lockedMm, entryK, rawBasis, posPnl] width UInt64
ctx_setters Leg lp vl rl wL [bankruptMark, postOracle, side] width UInt8
ctx_setters PortfolioHeader p vp rh wH [totalMm, totalIm, capital] width UInt64
ctx_setters Market m vm rm wM [rawBasisLong, rawBasisShort, adlLong, adlShort, oiLong, oiShort] width UInt64
-- Checked counter updates with the same binder order and postcondition shape as the setters above.
set_option hygiene false in
local macro "ctx_arith " type:ident ptr:ident valid:ident value:ident lift:ident op:ident field:ident : command => do
  let sub := op.getId == `sub
  let pre := op.getId.toString ++ "_"
  let fn := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (pre ++ field.getId.toString))
  let reader := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple ("read_after_" ++ pre ++ field.getId.toString))
  let name := Lean.mkIdent (Lean.Name.mkSimple ("ctx_" ++ pre ++ type.getId.toString ++ "_" ++ field.getId.toString))
  let off := Lean.mkIdent (type.getId ++ Lean.Name.mkSimple (field.getId.toString ++ "Off"))
  let rec ← if type.getId == `Market then `(M) else `(H)
  let (hyp, upd, ok, iff, rd) ← if sub then
      pure (← `(v.toNat ≤ ($rec.$field:ident).toNat), ← `($rec.$field:ident - v), ← `(op17_sub_ok),
        ← `(subU64At_ok_iff), ← `($reader _ _ _ _ _ _ f.$valid:ident hk))
    else
      pure (← `(($rec.$field:ident).toNat + v.toNat < 2 ^ 64), ← `($rec.$field:ident + v), ← `(op17_add_ok),
        ← `(addU64AtErr_ok_iff), ← `($reader _ _ _ _ _ f.$valid:ident hk))
  let (hm, hh) ← if type.getId == `Market then pure (← `({ M with $field:ident := $upd }), ← `(H))
    else pure (← `(M), ← `({ H with $field:ident := $upd }))
  `(command|
    theorem $name {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
        {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (v : UInt64)
        (hv : $hyp) : ∃ r s', $fn $ptr v Err.arithmeticOverflow s = .ok r s' ∧ s'.stackSp = s.stackSp ∧
          Ctx s0 s' d m p lp D $hm $hh L := by
      obtain ⟨r, s', hk⟩ := $ok (err := Err.arithmeticOverflow) (ptr := $ptr) (off := $off) (delta := v) (s := s)
        (by rwa [← c.$value:ident] at hv)
      obtain ⟨rd, -, -, -, w⟩ := $rd
      exact ⟨r, s', hk, (($iff ..).mp hk).2.2.2 ▸ rfl, c.$lift:ident f (by decide) (by decide) (c.$value:ident ▸ rd) w⟩)
ctx_arith PortfolioHeader p vp rh wH sub totalLockedMm
ctx_arith PortfolioHeader p vp rh wH add capital
ctx_arith PortfolioHeader p vp rh wH add totalLockedMm
ctx_arith Market m vm rm wM sub activeLegs
theorem effQ_zero_oi (rawB raw : UInt64) (s : SvmState) : Core.Kernels.effQtyCeil rawB 0 raw s = .ok 0 s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.effQtyCeil, LeanSVM.Math.mulDiv64Ceil, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
set_option hygiene false in
macro "gL " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rl], rfl⟩) ?_)
set_option hygiene false in
macro "gM " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rm], rfl⟩) ?_)
set_option hygiene false in
macro "gH " R:ident V:term : tactic =>
  `(tactic| refine bind_totP $V (($R _ _ _ _).mpr ⟨by rw [c.rh], rfl⟩) ?_)
set_option hygiene false in
/-- One `Ctx` setter step of a `bind_totP` chain, threading the stack-pointer equation `hsp`. -/
local macro "cstep " R:ident V:term:max : tactic => `(tactic| (
  obtain ⟨_, h, sp, c⟩ := $R f c $V
  try dsimp only at c
  replace hsp := sp.trans hsp
  refine bind_totP () h ?_))
open Lean in
local elab "kspec% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Verify.TypedKernelSpecs
  (`Percolator.Core.Kernels.Specs ++ id.getId)))
theorem sync_total {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ s', Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp := by
  have f := pf.leg hi
  refine (fun ⟨(), u, h, sp⟩ => ⟨u, h, sp⟩ : (∃ (b : Unit) (u : SvmState),
    Core.Kernels.syncLegMargins m p i curSlot s = .ok b u ∧ u.stackSp = s.stackSp) → _) ?_
  unfold Core.Kernels.syncLegMargins
  gL Leg.get_cachedMm_ok_iff L.cachedMm
  gL Leg.get_cachedIm_ok_iff L.cachedIm
  gL Leg.get_side_ok_iff L.side
  gL Leg.get_rawBasis_ok_iff L.rawBasis
  obtain ⟨e1, e2⟩ := (kspec% read_mkt_oi) c.rm L.side
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e1.symm, rfl⟩) (bind_totP _ ((loadU64_ok_iff ..).mpr ⟨e2.symm, rfl⟩)
    (bind_totP (t := s) 0 ?_ ?_))
  · unfold Core.Kernels.activeEffQty
    split
    all_goals rcases h0 with h | h | h
    all_goals simp_all [effQ_zero_oi]
  gM Market.get_markPrice_ok_iff M.markPrice
  gM Market.get_minMm_ok_iff M.minMm
  gM Market.get_mmBps_ok_iff M.mmBps
  refine bind_totP 0 rfl ?_
  gM Market.get_imBps_ok_iff M.imBps
  refine bind_totP 0 rfl ?_
  gH PortfolioHeader.get_totalMm_ok_iff H.totalMm
  gH PortfolioHeader.get_totalIm_ok_iff H.totalIm
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (0 < M.minMm)) = true
    then M.minMm else 0) = nM
  have hnM : nM.toNat ≤ M.minMm.toNat := by
    subst hNM
    split
    all_goals simp
  refine bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) (bind_totP _ (checkedAdd64_succeeds _ _ s (by omega)) ?_)
  have hsp : s.stackSp = s.stackSp := rfl
  cstep ctx_set_PortfolioHeader_totalMm _
  cstep ctx_set_PortfolioHeader_totalIm _
  cstep ctx_set_Leg_cachedMm nM
  cstep ctx_set_Leg_cachedIm nM
  cstep ctx_set_Leg_lastRefreshSlot curSlot
  cstep ctx_set_Leg_bankruptMark 0
  gM Market.get_lastOracleSlot_ok_iff M.lastOracleSlot
  cstep ctx_set_Leg_postOracle (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
  gL Leg.get_lockedMm_ok_iff L.lockedMm
  by_cases hA : L.lockedMm > nM
  all_goals simp only [hA, ↓reduceIte]
  · have hsub := u64_sub_toNat (x := L.lockedMm) (y := nM) (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hA))
    cstep ctx_set_Leg_lockedMm nM
    obtain ⟨r1, _, h9, sp9, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show (L.lockedMm - nM).toNat ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, _, h10, sp10, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + (L.lockedMm - nM).toNat < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), _, rfl, sp10.trans (sp9.trans hsp)⟩)
  by_cases hB : nM > L.lockedMm
  all_goals simp only [hB, ↓reduceIte]
  · gH PortfolioHeader.get_capital_ok_iff H.capital
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := by
      subst hTU
      split
      all_goals simp_all [UInt64.lt_iff_toNat_lt, Nat.le_of_lt]
    by_cases hT : tu > 0
    all_goals simp only [hT, ↓reduceIte]
    · cstep ctx_set_PortfolioHeader_capital (H.capital - tu)
      obtain ⟨r1, _, h9, sp9, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + tu.toNat < 2 ^ 64 by omega)
      obtain ⟨_, h10, sp10, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), _, h10, sp10.trans (sp9.trans hsp)⟩
    exact ⟨(), _, rfl, hsp⟩
  exact ⟨(), _, rfl, hsp⟩
theorem _root_.Percolator.Core.Kernels.Specs.Ctx.cc {s0 s : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market}
    {H H' : PortfolioHeader} {L L' : Leg}
    (c : Ctx s0 s d m p lp D M H L) (eD : D = D') (eM : M = M') (eH : H = H') (eL : L = L') :
    Ctx s0 s d m p lp D' M' H' L' := eD ▸ eM ▸ eH ▸ eL ▸ c
theorem effNat_zero {L : Leg} {M : Market} (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨
      (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0) : effNat L M = 0 := by
  unfold effNat
  split
  · rfl
  · simp only [(h0.resolve_left (‹¬ _› <| Or.inl ·)).resolve_left (‹¬ _› <| Or.inr ·)]
    generalize (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) = raw
    by_cases hr : raw = 0
    all_goals simp [hr, UInt64.le_zero_iff]
    omega
private theorem newMargin_le {L : Leg} {M : Market} (bps : UInt64) (he : effNat L M = 0) :
    newMarginNat L M bps ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → newMarginNat L M bps = 0) := by
  simp only [newMarginNat, he, marginAdlFloorNat, ↓reduceIte]
  by_cases hc : (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧ 0 < M.minMm.toNat
  all_goals simp_all
theorem sync_run {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (Core.Kernels.legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (h0 : L.side = SIDE_FLAT ∨ L.rawBasis = 0 ∨ (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ (s' : SvmState) (nM nI : UInt64),
      Core.Kernels.syncLegMargins m p i curSlot s = .ok () s' ∧ s'.stackSp = s.stackSp ∧
      nM.toNat ≤ M.minMm.toNat ∧ nI.toNat ≤ M.minMm.toNat ∧ (L.side = SIDE_FLAT → nM = 0 ∧ nI = 0) ∧
      Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
                 lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  obtain ⟨s', run, spr⟩ := sync_total pf hi curSlot c h0 hMm hIm hlock hcap
  obtain ⟨nM, nI, hnM, hnI, cs, hLF, -⟩ := syncLegMargins_spec pf hi curSlot s s' c.rd c.rm c.rh c.rl hSp run
  have h1 := newMargin_le M.mmBps (effNat_zero h0)
  have h2 := newMargin_le M.imBps (effNat_zero h0)
  exact ⟨s', nM, nI, run, spr, by omega, by omega, fun hf => ⟨UInt64.toNat_inj.mp (hnM.trans (h1.2 hf)),
    UInt64.toNat_inj.mp (hnI.trans (h2.2 hf))⟩, c.trans cs, hLF⟩
private theorem legCloseCap_zeroOi (rawB raw : UInt64) (s : SvmState) :
    Core.Kernels.legCloseCap rawB 0 raw s = .ok 0 s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.legCloseCap, LeanSVM.Math.mulDiv64, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
private theorem deriveAdl_zeroOi (raw : UInt64) (s : SvmState) :
    Core.Kernels.deriveAdlU64 0 raw s = .ok (if raw = 0 then ADL_ONE else 0) s := by
  by_cases h : raw = 0
  all_goals simp [Core.Kernels.deriveAdlU64, LeanSVM.Math.mulDiv64, h, UInt64.le_zero_iff]
  exact bind_step (guard (bne_iff_ne.mpr h)) rfl
def closeM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := if M.rawBasisLong - rawB = 0 then ADL_ONE else 0 }
  else
    { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := if M.rawBasisShort - rawB = 0 then ADL_ONE else 0 }
private theorem closeM_fix (M : Market) (side : UInt8) (rawB : UInt64) :
    (closeM M side rawB).activeLegs = M.activeLegs ∧ (closeM M side rawB).minMm = M.minMm := by
  unfold closeM
  split
  all_goals exact ⟨rfl, rfl⟩
set_option hygiene false in
/-- `closeSingleLegSide` on a side with zero open interest, for either wind-down flag. -/
local macro "close_side " oi:ident raw:ident wOi:ident wRaw:ident wAdl:ident : tactic => `(tactic| (
  unfold Core.Kernels.closeSingleLegSide
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$oi:ident) c.rm.symm, rfl⟩) ?_
  refine bind_totP _ ((loadU64_ok_iff ..).mpr ⟨congrArg (·.$raw:ident) c.rm.symm, rfl⟩) ?_
  cases isWD
  · simp only [Bool.not_false, ↓reduceIte]
    refine bind_totP 0 (by simpa only [hoi] using legCloseCap_zeroOi rawB (M.$raw:ident) s) ?_
    refine bind_totP () (guard (by simp [hoi])) (bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wRaw f c (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP _ (by simpa only [hoi] using deriveAdl_zeroOi (M.$raw:ident - rawB) s1) ?_)
    obtain ⟨s2, h2, sp2, c2⟩ := $wAdl f c1 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s2, h2, sp2.trans sp1, c2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bind_totP _ (checkedSub64_succeeds _ _ _ s hr) ?_
    rw [ite_eq_left (by simp [hoi])]
    refine bind_totP (0 : UInt64) rfl (bind_totP _ (checkedSub64_succeeds _ _ _ s (hoi ▸ Nat.le_refl _)) ?_)
    obtain ⟨s1, h1, sp1, c1⟩ := $wOi f c (M.$oi:ident - 0)
    obtain ⟨s2, h2, sp2, c2⟩ := $wRaw f c1 (M.$raw:ident - rawB)
    refine bind_totP () h1 (bind_totP () h2 (bind_totP _
      (by simpa only [hoi, UInt64.sub_zero] using deriveAdl_zeroOi (M.$raw:ident - rawB) s2) ?_))
    obtain ⟨s3, h3, sp3, c3⟩ := $wAdl f c2 (if M.$raw:ident - rawB = 0 then ADL_ONE else 0)
    exact ⟨(), s3, h3, sp3.trans (sp2.trans sp1), c3.cc rfl (by simp only [UInt64.sub_zero]) rfl rfl⟩))
theorem close_run {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (isWD : Bool)
    (hoi : (if side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ b s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB isWD else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB isWD) s
        = .ok b s' ∧ s'.stackSp = s.stackSp ∧ Ctx s0 s' d m p lp D (closeM M side rawB) H L := by
  by_cases hl : side = SIDE_LONG
  · simp only [hl, closeM, beq_self_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiLong rawBasisLong ctx_set_Market_oiLong ctx_set_Market_rawBasisLong ctx_set_Market_adlLong
  · simp only [hl, closeM, beq_eq_false_iff_ne.mpr hl, Bool.false_eq_true, ↓reduceIte] at hoi hr ⊢
    close_side oiShort rawBasisShort ctx_set_Market_oiShort ctx_set_Market_rawBasisShort ctx_set_Market_adlShort
theorem lockRebal_zero_fst (old cap tlm : UInt64) : (lockRebal old 0 cap tlm).1 = 0 := by
  by_cases h : old = 0
  all_goals simp [lockRebal, h, UInt64.pos_iff_ne_zero]
private theorem settle_pre {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (curSlot : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p
    (Core.Kernels.legPtrAt p i) D M H L) (hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true)
    (hk : L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort)) (hp : L.posPnl = 0) :
    ∃ s', Ctx s0 s' d m p (Core.Kernels.legPtrAt p i) D M H L ∧ s'.stackSp = s.stackSp ∧
      ∀ u, Core.Kernels.syncLegMargins m p i curSlot s' = .ok () u →
        Core.Kernels.settleAndRefreshLeg d m p i curSlot true s = .ok 0 u := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c L.entryK
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 0
  refine ⟨s2, c2.cc rfl rfl rfl (hp ▸ rfl), sp2.trans sp1, fun u hu => ?_⟩
  unfold Core.Kernels.settleAndRefreshLeg
  refine bind_step ((Leg.get_side_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_rawBasis_ok_iff ..).mpr
    ⟨by rw [c.rl], rfl⟩) (bind_step ((Leg.get_posPnl_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_))
  rw [ite_eq_left hc]
  have hld : loadU64 m (if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) s =
      .ok L.entryK s := by
    rw [hk, ← c.rm]
    by_cases hL : L.side = SIDE_LONG
    all_goals simp [hL]
    all_goals rfl
  refine bind_step hld (bind_step ((Leg.get_entryK_ok_iff ..).mpr ⟨by rw [c.rl], rfl⟩) ?_)
  simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte, hp]
  refine bind_step h1 (bind_step (rfl : Core.Kernels.realizeWinnerPnl d m p 0 s1 = .ok 0 s1) ?_)
  exact bind_step h2 (bind_step hu rfl)
theorem tot_back (base n : UInt64) (h : base.toNat + n.toNat < 2 ^ 64) :
    (if base + n ≥ n then base + n - n else 0) = base := by
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (u64_add_toNat_noWrap h ▸ Nat.le_add_left _ _)), UInt64.add_sub_cancel]
def clearDeadIx : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩
theorem op13_clearDeadLeg_constructive (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
    (bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx)
    (distinct : [dexKey, mktKey, pflKey].Nodup) (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (hf : c.accts pflKey = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat) (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO)
    (linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey)
    (live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN)
    (idx : UInt64) (idxLt : idx.toNat < 8) (first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId)
    (target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat) (settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0)
    (zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0) (rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat) (legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat)
    (mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64)
    (lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (op17Metas dexKey mktKey pflKey) [] clearDeadIx pid) = .ok () t ∧
      let post := commitTx c (op17Metas dexKey mktKey pflKey) [] t
      let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧ post.accts pflKey = some f' ∧
        d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧ d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧
        f'.data.size = f.data.size ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧ Market.readBytes m'.data =
          { closeM (Market.readBytes m.data) l.side l.rawBasis with
            activeLegs := (Market.readBytes m.data).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm, totalLockedMm := h.totalLockedMm - l.lockedMm } ∧
        portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg ∧ (∀ j, j < 8 → j ≠ idx.toNat →
          portfolioLayout.readSlotBytes f'.data j = portfolioLayout.readSlotBytes f.data j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  let S := exitSetup (ix := clearDeadIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first
    ⟨target.1, target.2.1, target.2.2.1⟩
  obtain ⟨clk, clock, clockFrame, sp⟩ := clock_sample S.slots
  obtain ⟨pre, -⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have f0 := pf.leg idxLt
  have room : MathSpecs.StackRoom clk 40 := ⟨sp ▸ by decide, sp ▸ by decide⟩
  generalize hL0 : portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize hM0 : Market.readBytes m.data = M0 at *
  generalize hH0 : PortfolioHeader.readBytes f.data = H0 at *
  have hc : (L0.side != SIDE_FLAT && decide (L0.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using target.2.2.2
  obtain ⟨s1, c1, sp1, hset⟩ := settle_pre pf idxLt c.slot c0 hc settled.1 settled.2
  obtain ⟨s2, nM, nI, hsync, sp2, a1, a2, -, c2, ⟨f1, f2⟩⟩ := sync_run pf idxLt c.slot c1
    ⟨sp1 ▸ room.1, sp1 ▸ room.2⟩ (Or.inr (Or.inr zeroOi)) mmFits imFits lockFits capFits
  generalize lockRebal L0.lockedMm nM H0.capital H0.totalLockedMm = R at *
  obtain ⟨_, s3, h3, sp3, c3⟩ := close_run f0 c2 L0.side L0.rawBasis (M0.status == STATUS_WINDDOWN) zeroOi rawFits
  obtain ⟨s4, h4, sp4, c4⟩ := ctx_set_Leg_side f0 c3 SIDE_FLAT
  obtain ⟨s5, h5, sp5, c5⟩ := ctx_set_Leg_rawBasis f0 c4 0
  obtain ⟨_, s6, h6, sp6, c6⟩ := ctx_sub_Market_activeLegs f0 c5 1
    ((closeM_fix M0 L0.side L0.rawBasis).1.symm ▸ legsLeft)
  have e1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have e2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  have sp6' : s6.stackSp = clk.stackSp := sp6.trans (sp5.trans (sp4.trans (sp3.trans (sp2.trans sp1))))
  obtain ⟨s7, nM2, nI2, hsync2, -, -, -, hflat, c7, ⟨g1, g2⟩⟩ := sync_run pf idxLt c.slot c6
    ⟨sp6' ▸ room.1, sp6' ▸ room.2⟩ (Or.inl rfl) (by simpa only [e1, (closeM_fix ..).2] using mmFits)
    (by simpa only [e2, (closeM_fix ..).2] using imFits) (show R.1.toNat ≤ R.2.2.toNat by omega)
    (show R.2.1.toNat + R.2.2.toNat < 2 ^ 64 by omega)
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s8, hfree⟩ := op17_freeLeg_total (S.slots.dataPtr 2) idx s7
  obtain ⟨w8, z8, -, -, hh8, dd8, mm8⟩ := freeLegIfEmpty_spec pf idx idxLt _ s8 hfree
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok () s8 := by
    refine bind_step (dexMarketPortfolio_unpack S.slots rfl rfl rfl) <| checks _ _ <|
      bind_step (fieldRun Market.status pre.rm) <|
      bind_step (guard ((Bool.or_eq_true _ _).mpr (live.imp beq_iff_eq.mpr beq_iff_eq.mpr))) <|
      bind_step clock <| scan _ _ <| bind_step (fieldRun Leg.side c0.rl) <|
      bind_step (fieldRun Leg.rawBasis c0.rl) <| bind_step (guard hc) <| bind_step (hset _ hsync) ?_
    by_cases hb : (L0.side == SIDE_LONG) = true
    all_goals simp only [hb, ↓reduceIte, Bool.false_eq_true] at h3 ⊢
    all_goals exact bind_step h3 (bind_step h4 (bind_step h5 (bind_step h6 (bind_step hsync2 hfree))))
  refine ⟨s8, (route_serialized bounds (by decide)).trans hrun, epi clk s8 clockFrame
    ((op17_wall_of_ctx f0 c7).trans_same (MemStackOr.weaken (fun _ h => Or.inr (Or.inr (Or.inr
      (inFieldSpans_inSpan f0.vl (by decide) h)))) w8)) fun _ _ _ eD eM eH eL eO => ⟨eD.trans (dd8.trans c7.rd), ?_,
        ?_, eL.trans (z8 (c7.rl ▸ ⟨target.1, rfl, rfl, settled.2, lockRebal_zero_fst _ _ _⟩)), eO⟩⟩
  · rw [eM, mm8, c7.rm, (closeM_fix ..).1]
  · rw [eH, hh8, c7.rh]
    simp only [e1, e2, u64_add_0, lockRebal_zero_fst, UInt64.toNat_zero] at g1 g2 ⊢
    congr 1
    all_goals apply UInt64.toNat_inj.mp
    all_goals simp only [UInt64.toNat_add, UInt64.toNat_sub]
    all_goals omega
end Op13
section Op2
open LeanSVM.Math
abbrev zeroMarket' := Market.readBytes ByteArray.empty
private theorem mw {mp : Ptr} {s0 s s' : SvmState} {R : Market} {off w : UInt64} (g : Market → Market)
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (fit : off.toNat + w.toNat ≤ Market.size.toNat)
    (h : Market.read s' mp = g (Market.read s mp) ∧ StructMemWrites mp [⟨off, w⟩] s s') :
    Market.read s' mp = g R ∧ MemStackOr s0 s' (inSpan mp Market.size) :=
  ⟨I.1 ▸ h.1, I.2.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h.2)⟩
private theorem mclock {mp : Ptr} {s0 s s' : SvmState} {R : Market}
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (hsp : s.stackSp = s'.stackSp) (room : StackRoom s' 48) (al : s'.stackSp.toNat % 8 = 0) {sl : UInt64}
    (hsl : s.slot = sl) : ∃ t, Core.Kernels.getClockSlot s = .ok sl t ∧
      Market.read t mp = R ∧ MemStackOr s0 t (inSpan mp Market.size) := by
  obtain ⟨t, hClk, -, -, -, -, -, -, -, hMem⟩ := op7_clock s (hsp ▸ room.1) (hsp ▸ room.2) (hsp ▸ al)
  have hFr : MemStackOr s t (fun _ => False) := fun x hx =>
    hMem x (Nat.le_of_not_gt fun h => hx (Or.inl h))
  exact ⟨t, hsl ▸ hClk, (Market.read_eq_of_memStackOr hv hFr fun _ _ h => h).trans I.1,
    I.2.trans_same (hFr.weaken fun _ h => h.elim)⟩
set_option hygiene false in
local macro "mset " f:ident v:term:max : tactic => do
  let rd := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ f.getId.toString))
  `(tactic| have I := mw (fun r => {r with $f:ident := $v}) I hvm (by decide) ($rd _ $v _ _ hvm rfl))
/-- The checks on a new record succeed on a funded, owned account with zero magic (#392). -/
theorem owned_fresh_funded {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} {size : UInt64} (ha : c.accts (b.key i) = some a) (ho : a.owner = pid)
    (hs : a.data.size = size.toNat) (fit : 4 ≤ size.toNat) (hm : byteArrayReadU32 a.data 0 = 0)
    (funded : a.lamports ≠ 0) :
    (checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr (b.slotPtr i.val) >>= fun _ =>
      AccountView.lamports (b.slotPtr i.val) >>= fun lam =>
      SolanaM.require (lam != 0) Err.accountNotRentExempt) b.sPre = .ok () b.sPre := by
  obtain ⟨sf, ae⟩ : _ ∧ _ := ⟨ConstructiveChainAuto.slotFacts b i.isLt nd, slot_acct b ha⟩
  have mag := sf.readU32 0 (ae ▸ hs ▸ fit)
  rw [UInt64.toNat_zero, ae, hm] at mag
  have lam : AccountView.lamports (b.slotPtr i.val) b.sPre = .ok a.lamports b.sPre := by
    rw [← ae, ← sf.lamports]; rfl
  exact bind_step (fwd_checkOwned _ _ _ _ (sf.owner.trans (ae ▸ ho) |>.trans b.lift_progId.symm)
    (sf.dataLen.trans (by rw [ae, hs, UInt64.ofNat_toNat]))).run (bind_step
    (fwd_checkMagic _ _ _ _ (by simpa only [u64_add_0, TxSlotBundle.dataPtr] using mag)).run
    (bind_step lam (guard (bne_iff_ne.mpr funded))))
def cmMetas (dexKey mktKey mintKey oracleKey : Pubkey) : List TxAccMeta :=
  mkMetas [(dexKey, true), (mktKey, true), (mintKey, false), (oracleKey, false)]
/-- Validity of the CreateMarket parameters, mirroring the handler guards (trade fee 0,
no optional trailing instruction data). -/
def MarketParamsOk (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64) : Prop :=
  0 < minMm ∧ (0 < initPrice ∧ initPrice ≤ MAX_PRICE) ∧ (1 ≤ maxStaleness ∧ maxStaleness ≤ MAX_STALENESS) ∧
  (0 < mmBps ∧ mmBps < imBps ∧ imBps ≤ BPS_DEN) ∧ (liqFeeBps ≤ mmBps ∧ maxMoveBps ≤ 1500) ∧
  (let k5 := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
   let liq := liqFeeBps + (liqFeeBps * k5 + 9999) / 10000
   k5.toNat + liq.toNat < 2 ^ 64 ∧ k5 + liq ≤ mmBps ∧
   mmBps.toNat + maxMoveBps.toNat < 2 ^ 64 ∧ mmBps + maxMoveBps ≤ imBps) ∧ (0 < maxOi ∧ maxOi ≤ MAX_OI) ∧
  (maxOi.toNat * initPrice.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat
theorem op2_initMarket_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0) (funded : m.lamports ≠ 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      let post := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { zeroMarket' with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm, fundingCfg := 0, premiumEwma := PREM_ZERO }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    TxCommitFrame.AgaveConstructiveStep.ofBounds bounds (by simpa [metas, cmMetas, mkMetas] using! distinct)
  have nd (i : Fin 4) : b.nonDup i = true := rfl
  obtain ⟨rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m := ⟨slot_acct b hd, slot_acct b hm⟩
  obtain ⟨wD, wM⟩ : metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true := by
    simp [metas, cmMetas, mkMetas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ixlen := b.ixSlice_len_toNat
  have szLe := Nat.le_of_eq dsize.symm
  have ms := Nat.le_of_eq msize.symm
  have preD := Dex.readBytes_eq_read_pre b (nd 0) szLe
  have omD := owned_magic b (i := ⟨0, by decide⟩) (nd _) hd downer dsize (by decide) dmagic (err := PErr.invalidMagic)
  have omM := owned_fresh_funded b (i := ⟨1, by decide⟩) (nd _) hm mowner msize (by decide) fresh
    funded
  have hvd : SpanValid (b.dataPtr 0) Dex.size := by simpa [dsize] using (b.slot_spanValid (nd 0)).1
  have hvm : SpanValid (b.dataPtr 1) Market.size := by simpa [msize] using (b.slot_spanValid (nd 1)).1
  have hdm := b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) szLe ms
  unfold MarketParamsOk at params
  obtain ⟨-, -, -, -, -, ⟨pA, -, pC, -⟩, -, pN⟩ := id params
  have bsp : b.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨q, s1, runQ, hqv, hSp1, _⟩ := Math.mulDiv64Ceil_succeeds maxOi initPrice POS_SCALE
    b.sPre (by decide) (Nat.lt_of_le_of_lt pN (by decide)) (bsp ▸ by decide)
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack
    (WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q b.sPre s1 (bsp ▸ by decide) (bsp ▸ Nat.le_refl _) runQ)
  have slot1 : s1.slot = b.sPre.slot := SvmMetaPres.slot (SvmMetaPres.mdc _ _ _) runQ
  have hlo1 : 48 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s1.stackSp.toNat % 8 = 0 := by
    rcases hSp1 with h | h
    all_goals rw [h, bsp]
    all_goals decide
  let D := Dex.readBytes (b.acct 0).data
  have rD1 : Dex.read s1 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr hvd frame1 (fun _ _ h => h)).trans preD.symm
  have frD := (frame1.weaken fun _ h => h.elim).trans_same ((Dex.set_nextMarketId_memStackOr_struct _
    (D.nextMarketId + 1) s1 _ hvd rfl).weaken fun _ => WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 0)
      (by decide) (nd 0) (Nat.le_trans szLe (Nat.le_add_right ..)))
  have toDirty {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size)) :
      MemStackOr b.sPre S (b.inDirtyDataSlots [0, 1]) := frD.trans_same (f.weaken fun _ =>
    WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)))
  obtain ⟨rD2, -⟩ := Dex.read_after_set_nextMarketId _ (D.nextMarketId + 1) s1 _ hvd rfl
  rw [rD1] at rD2
  obtain ⟨⟨⟩, s3, zc, sp3, -⟩ := fwd_zeroWords (b.dataPtr 1) 0 (Market.size >>> 3)
    (s1.writeU64 (b.dataPtr 0 + Dex.nextMarketIdOff) (D.nextMarketId + 1)) hvm.2
  obtain ⟨w3, -, -, -, h8, h16, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ Market.size hvm (by decide) zc.run
  have z3 : Market.read s3 (b.dataPtr 1) = zeroMarket' := by
    unfold Market.read zeroMarket' Market.readBytes
    simp (discharger := decide) only [h8, h16, h32, h64, hKey]
    rfl
  have I := mw (fun _ => zeroMarket') ⟨rfl, .refl _ _⟩ hvm (by decide) ⟨z3, w3⟩
  mset magic MAGIC_MARKET
  mset status STATUS_ACTIVE
  mset maxFrontBps 0
  mset marketId D.nextMarketId
  have key {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size))
      (i : Fin 4) : readPubkey S (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots (toDirty f) (nd i))).1
  have c0 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (nd _) (nd _)
    (off := Market.dexOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with dex := dexKey}) I hvm (by decide)
    (key I.2 ⟨0, by decide⟩ ▸ Market.read_after_copy_dex _ _ _ _ hvm c0.1 c0.2 rfl)
  have c3 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (nd _) (nd _)
    (off := Market.oracleAuthOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with oracleAuth := oracleKey}) I hvm (by decide)
    (key I.2 ⟨3, by decide⟩ ▸ Market.read_after_copy_oracleAuth _ _ _ _ hvm c3.1 c3.2 rfl)
  mset markPrice initPrice
  obtain ⟨t11, clk, I⟩ := mclock I hvm sp3 ⟨hlo1.1, hlo1.2.1⟩ hlo1.2.2 (zc.slotEq.trans slot1)
  mset lastOracleSlot b.sPre.slot
  mset maxStaleness maxStaleness
  mset imBps imBps
  mset mmBps mmBps
  mset liqFeeBps liqFeeBps
  mset tradeFeeBps 0
  mset maxMoveBps maxMoveBps
  mset maxOi maxOi
  mset adlLong ADL_ONE
  mset adlShort ADL_ONE
  mset kLong K_ZERO
  mset kShort K_ZERO
  mset minMm minMm
  mset fundingCfg 0
  mset premiumEwma PREM_ZERO
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl (toDirty I.2) (nd 0) hd szLe wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl (toDirty I.2) (nd 1) hm ms wM
  refine ⟨_, ?_, ⟨d', m', hd', hm', dOwn.trans downer, dSz.trans dsize, mOwn.trans mowner, mSz.trans msize,
    dRead.trans ((Dex.read_eq_of_memStackOr hvd I.2 fun _ hx hy => not_inSpan_of_spansDisjoint hdm hy hx).trans
    rD2), mRead.trans I.1⟩, fun key h1 h2 => commitTx_not_writable_eq _ _ _ _ (by
      simp [cmMetas, mkMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])⟩
  have ld {off v : UInt64} (h : byteArrayReadU64 ix off.toNat = v) (fit : off.toNat + 8 ≤ 81 := by decide) :
      loadU64 b.ixSlice.ptr off b.sPre = .ok v b.sPre :=
    (loadU64_ok_iff ..).mpr ⟨((readIxWord b off (Nat.le_trans fit isz)).trans h).symm, rfl⟩
  have nge (k : UInt64) (hk : 113 ≤ k := by decide) : ¬ (b.ixSlice.len ≥ k) := fun h =>
    absurd (UInt64.le_iff_toNat_le.mp (UInt64.le_trans hk h)) (show ¬ 113 ≤ b.ixSlice.len.toNat by omega)
  rw [route_serialized bounds (by omega), op]
  have unpack : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.ixSlice, b.progIdPtr) b.sPre :=
    bind_step (fwd_unpack4 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl
  refine bind_step unpack (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (ixlen ▸ isz)))) ?_)
  simp only [nge 121, nge 123, nge 113, nge 155, nge 187, ↓reduceIte]
  refine bind_step (writable b (i := ⟨0, by decide⟩) (nd _) wD) (bind_step omD ?_)
  refine bind_step (bind_step (writable b (i := ⟨1, by decide⟩) (nd _) wM) omM) ?_
  refine bind_step ((Dex.require_quoteMint_ok_iff ..).mpr ⟨(congrArg Dex.quoteMint preD.symm).trans
    (quote.trans (b.lift_read_keyPtr (i := ⟨2, by decide⟩) (nd _)).symm), rfl⟩) ?_
  iterate 9 refine bind_step (ld ‹byteArrayReadU64 ix _ = _›) ?_
  iterate 13 first
    | refine bind_step (fwd_checkedAdd64 _ _ _ (by first | exact pA | exact pC)).run ?_
    | refine bind_step (guard (by simp [params])) ?_
    | refine bind_step (guard (by decide)) ?_
    | refine bind_step rfl ?_
  refine bind_step runQ (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (hqv ▸ pN)))) ?_)
  refine bind_step (fieldRun Dex.nextMarketId rD1) (bind_step (fwd_checkedAdd64 D.nextMarketId 1 s1 room).run ?_)
  refine bind_step rfl (bind_step zc.run ?_)
  iterate 7 refine bind_step rfl ?_
  exact bind_step clk rfl
theorem op14_windDown_certified (c : Chain) (pid mktKey : Pubkey) (a : ChainAcct)
    (ha : c.accts mktKey = some a) (ho : a.owner = pid) (hs : a.data.size = Market.size.toNat)
    (hm : (Market.readBytes a.data).magic = MAGIC_MARKET) (active : (Market.readBytes a.data).status = STATUS_ACTIVE)
    (stale : (Market.readBytes a.data).lastOracleSlot.toNat +
      (Market.readBytes a.data).maxStaleness.toNat < c.slot.toNat)
    (hB : AgaveTxBounds c (windDownMetas mktKey) [] windDownIx) : let metas := windDownMetas mktKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [] windDownIx pid) = .ok () t ∧
      (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
          (matcherIxGuard : ByteArray → Prop),
        ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
          matcherIxGuard c (commitTx c metas [] t) []) ∧
      (∃ a', (commitTx c metas [] t).accts mktKey = some a' ∧ a'.owner = pid ∧
        a'.data.size = Market.size.toNat ∧ Market.readBytes a'.data = { Market.readBytes a.data with
          status := STATUS_WINDDOWN }) ∧ ∀ key, key ≠ mktKey → (commitTx c metas [] t).accts key = c.accts key := by
  obtain ⟨t, disp, acct, frame⟩ := op14_startWindDown_constructive c pid mktKey a ha ho hs hm active stale hB
  exact ⟨t, disp, fun _ _ _ _ _ => ConstructiveAuto.agaveStep_of_exec hB (by simp) disp, acct, frame⟩
/-- Reachability of the wind-down trigger from an initialized Dex and a preallocated,
zero-magic, program-owned market account: Op 2 (`CreateMarket`) succeeds, a slot advance to any
`ns` strictly past `c.slot + maxStaleness` keeps the accounts, and then the permissionless Op 14
(`StartWindDown`) succeeds on the resulting chain.  Every intermediate chain is an explicit
function of `c` (`commitTx` of the actual entrypoint post-state, then a slot update). -/
theorem dex_to_windDown_reachable
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 m.data 0 = 0) (funded : m.lamports ≠ 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : 81 ≤ ix.size) (isz' : ix.size < 113)
    (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix)
    (ns : UInt64) (hns : c.slot.toNat + maxStaleness.toNat < ns.toNat) :
    let t1 := (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).2
    let c1 := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t1
    let c2 : Chain := { c1 with slot := ns }
    (Core.entrypoint ACC_MEM_LO
      (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid)).1 = 0 ∧
    (∃ m', c2.accts mktKey = some m' ∧ m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
      (Market.readBytes m'.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m'.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m'.data).dex = dexKey ∧
      (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat
        < c2.slot.toNat) ∧
    ∃ t2, Core.entrypoint ACC_MEM_LO (serializeTx c2 (windDownMetas mktKey) [] windDownIx pid) =
        (0, t2) ∧
      ∃ a', (commitTx c2 (windDownMetas mktKey) [] t2).accts mktKey = some a' ∧
        a'.owner = pid ∧ a'.data.size = Market.size.toNat ∧
        (Market.readBytes a'.data).status = STATUS_WINDDOWN ∧
        (Market.readBytes a'.data).dex = dexKey := by
  obtain ⟨t, hdisp, ⟨d', m', hd', hm', _, _, mown, msz, _, mRead⟩, _⟩ :=
    op2_initMarket_constructive c pid dexKey mktKey mintKey oracleKey d m distinct hd hm downer
      mowner dsize msize dmagic fresh funded quote room ix isz isz' op initPrice imBps mmBps liqFeeBps
      maxMoveBps maxOi maxStaleness minMm r1 r9 r17 r25 r33 r41 r49 r65 r73 params bounds
  simp only [TypedChainComposition.entrypoint_of_dispatch_ok hdisp]
  have hlast : (Market.readBytes m'.data).lastOracleSlot.toNat + (Market.readBytes m'.data).maxStaleness.toNat <
      ns.toNat := mRead ▸ hns
  obtain ⟨t2, hdisp2, -, ⟨a', ha', hao, has, hread⟩, -⟩ := op14_windDown_certified
    { commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t with slot := ns } pid mktKey m' hm' mown msz
    (by rw [mRead]) (by rw [mRead]) hlast
    (agaveTxBounds_of_slot_sizes (show 1 ≤ MAX_TX_ACCOUNTS by decide) (by decide) fun _ hk => by
      simp_all +decide [windDownMetas, Chain.acctOrEmpty])
  exact ⟨trivial, ⟨m', hm', mown, msz, by rw [mRead], by rw [mRead], by rw [mRead], hlast⟩, t2,
    TypedChainComposition.entrypoint_of_dispatch_ok hdisp2, a', ha', hao, has, by rw [hread], hread ▸ by rw [mRead]⟩
end Op2
end Percolator.Verify.TypedWindDownTrace
