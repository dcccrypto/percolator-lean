/-
  Percolator.Insurance.Proofs.InsuranceExitPayStub
  Standalone paying-Core CPI handler (`withdrawCorePayCpi`, zero `Percolator.Core` import)
  satisfying the conditional `CoreAccepts` contract and `CpiNoForgePid`, used for standalone
  `WithdrawLiveNV` and `DelayedExitLiveNV` in `InsuranceExitNV` (real `Percolator.Core.dispatch`
  is instantiated separately in `Percolator.Insurance.Proofs.RealCoreExit`).
-/
import Percolator.Insurance.Audit.InsuranceCpi
import LeanSVM.Verify.CpiCommitted
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiCommitted
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### Elementary Memory Word-Write & Disjoint-Readback Lemmas -/

def memWriteU64 (m : Ptr → UInt8) (p v : UInt64) : Ptr → UInt8 := fun x =>
  if p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 then
    (u64ToLeBytes v)[x.toNat - p.toNat]?.getD 0
  else m x

private theorem memWriteU64_outside {m : Ptr → UInt8} {p v x : UInt64}
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
    memWriteU64 m p v x = m x := by
  unfold memWriteU64
  have hF : ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8) := by omega
  simp [hF]

private theorem memReadU64_memWriteU64_self {m : Ptr → UInt8} {p v : UInt64}
    (hNw : p.toNat + 8 < 2 ^ 64) :
    memReadU64 (memWriteU64 m p v) p = v := by
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes]
  have hAt (k : Nat) (hk : k < 8) :
      memWriteU64 m p v (p + UInt64.ofNat k) = (u64ToLeBytes v)[k]?.getD 0 := by
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := by
      rw [UInt64.toNat_add, hKN, Nat.mod_eq_of_lt (by omega)]
    unfold memWriteU64
    rw [hAdd]
    have hIn : p.toNat ≤ p.toNat + k ∧ p.toNat + k < p.toNat + 8 := by omega
    simp [hIn]
  have hBytes : memReadBytes (memWriteU64 m p v) p 8 =
      [memWriteU64 m p v (p + UInt64.ofNat 0), memWriteU64 m p v (p + UInt64.ofNat 1),
       memWriteU64 m p v (p + UInt64.ofNat 2), memWriteU64 m p v (p + UInt64.ofNat 3),
       memWriteU64 m p v (p + UInt64.ofNat 4), memWriteU64 m p v (p + UInt64.ofNat 5),
       memWriteU64 m p v (p + UInt64.ofNat 6), memWriteU64 m p v (p + UInt64.ofNat 7)] := by
    simp only [memReadBytes, UInt64.add_assoc, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add]
  rw [hBytes, hAt 0 (by decide), hAt 1 (by decide), hAt 2 (by decide), hAt 3 (by decide),
    hAt 4 (by decide), hAt 5 (by decide), hAt 6 (by decide), hAt 7 (by decide)]
  simp [u64ToLeBytes]

private theorem memReadU64_memWriteU64_disj {m : Ptr → UInt8} {p q v : UInt64}
    (hQnw : q.toNat + 8 < 2 ^ 64) (hDisj : q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    memReadU64 (memWriteU64 m p v) q = memReadU64 m q := by
  refine word_eq fun k hk => ?_
  have hKN : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hAdd : (q + UInt64.ofNat k).toNat = q.toNat + k := by
    rw [UInt64.toNat_add, hKN, Nat.mod_eq_of_lt (by omega)]
  exact memWriteU64_outside (by omega)

private theorem memEq32Across_of_eq {m1 m2 : Ptr → UInt8} {p : Ptr}
    (hEq : ∀ k : Nat, k < 32 → m2 (p + UInt64.ofNat k) = m1 (p + UInt64.ofNat k)) :
    memEq32Across m1 m2 p p = true := by
  have hW (m : Nat) (hm : m + 8 ≤ 32) :
      memReadU64 m2 (p + UInt64.ofNat m) = memReadU64 m1 (p + UInt64.ofNat m) := by
    refine word_eq fun k hk => ?_
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact hEq (m + k) (by omega)
  have h0 : memReadU64 m2 p = memReadU64 m1 p := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hW 0 (by decide)
  have h8 : memReadU64 m2 (p + 8) = memReadU64 m1 (p + 8) := hW 8 (by decide)
  have h16 : memReadU64 m2 (p + 16) = memReadU64 m1 (p + 16) := hW 16 (by decide)
  have h24 : memReadU64 m2 (p + 24) = memReadU64 m1 (p + 24) := hW 24 (by decide)
  unfold memEq32Across
  rw [h0, h8, h16, h24]
  simp

private theorem memReadU64_of_cpiInfoMatches {mem : Ptr → UInt8} {info : CpiAccountInfo}
    {key : Pubkey} {a : ChainAcct} {off : UInt64}
    (hM : CpiInfoMatches mem info key a) (hFit : off.toNat + 8 ≤ a.data.size)
    (hNw : info.dataPtr.toNat + a.data.size < 2 ^ 64) :
    memReadU64 mem (info.dataPtr + off) = byteArrayReadU64 a.data off.toNat := by
  have hAt (k : Nat) (hk : k < 8) :
      mem (info.dataPtr + off + UInt64.ofNat k) = byteArrayRead a.data (off.toNat + k) := by
    have hKN : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hOffK : off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, hKN, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.add_assoc, hOffK]
    exact hM.2.2.2.2.2.2.2 (off.toNat + k) (by omega)
  have h0 : mem (info.dataPtr + off) = byteArrayRead a.data off.toNat := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, Nat.add_zero] using hAt 0 (by decide)
  have h1 : mem (info.dataPtr + off + 1) = byteArrayRead a.data (off.toNat + 1) := hAt 1 (by decide)
  have h2 : mem (info.dataPtr + off + 2) = byteArrayRead a.data (off.toNat + 2) := hAt 2 (by decide)
  have h3 : mem (info.dataPtr + off + 3) = byteArrayRead a.data (off.toNat + 3) := hAt 3 (by decide)
  have h4 : mem (info.dataPtr + off + 4) = byteArrayRead a.data (off.toNat + 4) := hAt 4 (by decide)
  have h5 : mem (info.dataPtr + off + 4 + 1) = byteArrayRead a.data (off.toNat + 4 + 1) := by
    rw [UInt64.add_assoc, show (4 : UInt64) + 1 = UInt64.ofNat 5 from rfl]
    exact hAt 5 (by decide)
  have h6 : mem (info.dataPtr + off + 4 + 2) = byteArrayRead a.data (off.toNat + 4 + 2) := by
    rw [UInt64.add_assoc, show (4 : UInt64) + 2 = UInt64.ofNat 6 from rfl]
    exact hAt 6 (by decide)
  have h7 : mem (info.dataPtr + off + 4 + 3) = byteArrayRead a.data (off.toNat + 4 + 3) := by
    rw [UInt64.add_assoc, show (4 : UInt64) + 3 = UInt64.ofNat 7 from rfl]
    exact hAt 7 (by decide)
  unfold memReadU64 memReadU32 byteArrayReadU64 byteArrayReadU32
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### Paying Core CPI Stub (`withdrawCorePayCpi`) -/

def withdrawCorePayCpi (corePid : Pubkey) (op : UInt8) (payout : UInt64) : VerifyCpiHandler :=
  fun mem inv =>
    if memReadPubkey mem inv.progKeyPtr == corePid && inv.dataLen == 9 && mem inv.dataPtr == op &&
        memReadU64 mem (inv.dataPtr + 1) == payout && inv.metasLen == 7 then
      match inv.infos with
      | [iDex, iMkt, _, iDest, _, iVault, _] =>
        let cashOff := if op == IxOp.withdrawInsurance then MktOff.insurance else MktOff.buffer
        let totOff := if op == IxOp.withdrawInsurance then DexOff.totalInsurance else DexOff.totalBuffer
        let m1 := memWriteU64 mem (iDest.dataPtr + 64) (memReadU64 mem (iDest.dataPtr + 64) + payout)
        let m2 := memWriteU64 m1 (iVault.dataPtr + 64) (memReadU64 mem (iVault.dataPtr + 64) - payout)
        let m3 := memWriteU64 m2 (iMkt.dataPtr + cashOff) (memReadU64 mem (iMkt.dataPtr + cashOff) - payout)
        let m4 := memWriteU64 m3 (iDex.dataPtr + totOff) (memReadU64 mem (iDex.dataPtr + totOff) - payout)
        let m5 := memWriteU64 m4 (iDex.dataPtr + DexOff.vaultBalance)
          (memReadU64 mem (iDex.dataPtr + DexOff.vaultBalance) - payout)
        (0, m5)
      | _ => (1, mem)
    else (1, mem)

private theorem cpiDataLensValid_of_eq {m1 m2 : Ptr → UInt8} {inv : CpiInvocation}
    {infos : List CpiAccountInfo}
    (h1 : cpiDataLensValid m1 m1 inv infos = true)
    (hEq : ∀ info ∈ infos,
      memReadU64 m2 (info.infoPtr + 16) = memReadU64 m1 (info.infoPtr + 16) ∧
      memReadU64 m2 (info.lamportsPtr + 8) = memReadU64 m1 (info.lamportsPtr + 8)) :
    cpiDataLensValid m1 m2 inv infos = true := by
  unfold cpiDataLensValid at h1 ⊢
  rw [List.all_eq_true] at h1 ⊢
  intro info hMem
  have hi := h1 info hMem
  obtain ⟨hInf, hLam⟩ := hEq info hMem
  by_cases hSkip : (!cpiMetaAllowsWrite m1 inv info || !memEq32 m1 info.ownerPtr inv.progKeyPtr) = true
  · rw [ite_eq_left hSkip]
  · rw [ite_eq_right hSkip] at hi ⊢
    rw [hInf, hLam]
    exact hi

private theorem cpiTotalDataIncrease_of_eq {m1 m2 : Ptr → UInt8} {inv : CpiInvocation}
    {infos : List CpiAccountInfo}
    (hEq : ∀ info ∈ infos, memReadU64 m2 (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease m1 m2 inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiTotalDataIncrease
    have h1 := hEq info List.mem_cons_self
    have hRest := ih (fun x hx => hEq x (List.mem_cons_of_mem _ hx))
    rw [hRest, h1]
    have hNotGt : ¬ (info.dataLen > info.dataLen) := Nat.lt_irrefl _
    simp [hNotGt]

private theorem memWrite5_outside {m : Ptr → UInt8} {p1 p2 p3 p4 p5 v1 v2 v3 v4 v5 x : UInt64}
    (h1 : x.toNat < p1.toNat ∨ p1.toNat + 8 ≤ x.toNat)
    (h2 : x.toNat < p2.toNat ∨ p2.toNat + 8 ≤ x.toNat)
    (h3 : x.toNat < p3.toNat ∨ p3.toNat + 8 ≤ x.toNat)
    (h4 : x.toNat < p4.toNat ∨ p4.toNat + 8 ≤ x.toNat)
    (h5 : x.toNat < p5.toNat ∨ p5.toNat + 8 ≤ x.toNat) :
    memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 m p1 v1) p2 v2) p3 v3) p4 v4) p5 v5 x =
      m x := by
  rw [memWriteU64_outside h5, memWriteU64_outside h4, memWriteU64_outside h3,
    memWriteU64_outside h2, memWriteU64_outside h1]

private theorem slot_write_bounds {mem : Ptr → UInt8} {info : CpiAccountInfo} {off : UInt64}
    (hL : CpiSlotLayout mem info) (hFit : off.toNat + 8 ≤ info.dataLen.toNat) :
    let s := info.keyPtr - 8
    (info.dataPtr + off).toNat = s.toNat + 88 + off.toNat ∧
    s.toNat + 88 ≤ (info.dataPtr + off).toNat ∧
    (info.dataPtr + off).toNat + 8 ≤ s.toNat + 88 + info.dataLen.toNat ∧
    (info.dataPtr + off).toNat + 8 < 2 ^ 64 := by
  obtain ⟨_, hEnd, _, _, _, _, hDat, _⟩ := hL
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD : info.dataPtr.toNat = (info.keyPtr - 8).toNat + 88 := by
    rw [hDat, u64_add_toNat_noWrap (by omega), h88]
  have hA : (info.dataPtr + off).toNat = (info.keyPtr - 8).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD]
  exact ⟨hA, by omega, by omega, by omega⟩

private theorem slot_hdr_disj_data {mem : Ptr → UInt8} {infos : List CpiAccountInfo}
    (hClean : CpiInfosClean mem infos) (i j : Fin infos.length) {off : UInt64}
    (hFit : off.toNat + 8 ≤ infos[j].dataLen.toNat) {x : Ptr}
    (hx : x.toNat < STACK_MEM_HI.toNat ∨
      ((infos[i].keyPtr - 8).toNat ≤ x.toNat ∧ x.toNat < (infos[i].keyPtr - 8).toNat + 88)) :
    x.toNat < (infos[j].dataPtr + off).toNat ∨ (infos[j].dataPtr + off).toNat + 8 ≤ x.toNat := by
  have hLi := hClean.1 infos[i] (List.getElem_mem i.isLt)
  have hLj := hClean.1 infos[j] (List.getElem_mem j.isLt)
  have hW := slot_write_bounds hLj hFit
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLoJ := hLj.1
  rcases hx with hStk | ⟨hx1, hx2⟩
  · left
    omega
  · by_cases hij : i = j
    · subst hij
      left
      omega
    · rcases (hClean.2 i j hij).1 with hL | hR
      · left
        omega
      · right
        omega

private theorem slot_data_disj_ne {mem : Ptr → UInt8} {infos : List CpiAccountInfo}
    (hClean : CpiInfosClean mem infos) {i j : Fin infos.length} (hNe : i ≠ j)
    {off1 off2 : UInt64} (hFit1 : off1.toNat + 8 ≤ infos[i].dataLen.toNat)
    (hFit2 : off2.toNat + 8 ≤ infos[j].dataLen.toNat) :
    (infos[i].dataPtr + off1).toNat + 8 ≤ (infos[j].dataPtr + off2).toNat ∨
    (infos[j].dataPtr + off2).toNat + 8 ≤ (infos[i].dataPtr + off1).toNat := by
  have hW1 := slot_write_bounds (hClean.1 infos[i] (List.getElem_mem i.isLt)) hFit1
  have hW2 := slot_write_bounds (hClean.1 infos[j] (List.getElem_mem j.isLt)) hFit2
  rcases (hClean.2 i j hNe).1 with hL | hR
  · left
    omega
  · right
    omega

/-- `withdrawCorePayCpi` inhabits the full conditional `CoreAccepts` contract! -/
theorem withdrawCorePayCpi_coreAccepts (c : Chain) (pid pool dex mkt dest mint vault core : Pubkey)
    (pay : UInt64) :
    let kind := (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind
    CoreAccepts c pid pool dex mkt dest mint vault core pay
      (withdrawCorePayCpi core (poolWithdrawOp kind) pay) := by
  intro kind
  unfold CoreAccepts
  dsimp only
  intro _ hCorePre mem inv iDex iMkt iPool iDest iMint iVault iTok
    hInfos hMetas _ hClean hProg hDLen hOp hAmt _ hSelfLens _ _ hM3 hM4 hPoolInfo hM5 hMintInfo hM7 hTokInfo _
  let op := poolWithdrawOp kind
  have hOpCond : (op == IxOp.withdrawInsurance) = (kind == 0) := by
    unfold op poolWithdrawOp
    cases hK : (kind == 0)
    · decide
    · decide
  have hCond : (memReadPubkey mem inv.progKeyPtr == core && inv.dataLen == 9 &&
      mem inv.dataPtr == op && memReadU64 mem (inv.dataPtr + 1) == pay && inv.metasLen == 7) = true := by
    simp [hProg, hDLen, hOp, hAmt, hMetas.1, op, kind]
  let cashOff := if kind == 0 then MktOff.insurance else MktOff.buffer
  let totOff := if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer
  let p1 := iDest.dataPtr + 64
  let p2 := iVault.dataPtr + 64
  let p3 := iMkt.dataPtr + cashOff
  let p4 := iDex.dataPtr + totOff
  let p5 := iDex.dataPtr + DexOff.vaultBalance
  let v1 := memReadU64 mem p1 + pay
  let v2 := memReadU64 mem p2 - pay
  let v3 := memReadU64 mem p3 - pay
  let v4 := memReadU64 mem p4 - pay
  let v5 := memReadU64 mem p5 - pay
  let m5 := memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 (memWriteU64 mem p1 v1) p2 v2) p3 v3) p4 v4) p5 v5
  have hRes : withdrawCorePayCpi core op pay mem inv = (0, m5) := by
    unfold withdrawCorePayCpi
    rw [ite_eq_left hCond, hInfos]
    simp only [hOpCond]
    rfl
  obtain ⟨_, _, hDexSz, _, _, _, _, _, _, hMktSz, _, _, _, _, hSpl, _, _⟩ := hCorePre
  have hL3 : iDex.dataLen = Dex.size := by
    rw [hM3.2.2.2.2.1, hDexSz, UInt64.ofNat_toNat]
  have hL4 : iMkt.dataLen = Market.size := by
    rw [hM4.2.2.2.2.1, hMktSz, UInt64.ofNat_toNat]
  have hL5 : iDest.dataLen = 165 := by
    rw [hM5.2.2.2.2.1, hSpl.dstSize]
    rfl
  have hL7 : iVault.dataLen = 165 := by
    rw [hM7.2.2.2.2.1, hSpl.srcSize]
    rfl
  have hFitDst : (64 : UInt64).toNat + 8 ≤ iDest.dataLen.toNat := by
    rw [hL5]
    decide
  have hFitV : (64 : UInt64).toNat + 8 ≤ iVault.dataLen.toNat := by
    rw [hL7]
    decide
  have hFitMkt : cashOff.toNat + 8 ≤ iMkt.dataLen.toNat := by
    rw [hL4]
    dsimp only [cashOff]
    cases (kind == 0)
    · decide
    · decide
  have hFitDexT : totOff.toNat + 8 ≤ iDex.dataLen.toNat := by
    rw [hL3]
    dsimp only [totOff]
    cases (kind == 0)
    · decide
    · decide
  have hFitDexV : DexOff.vaultBalance.toNat + 8 ≤ iDex.dataLen.toNat := by
    rw [hL3]
    decide
  have hW1 := slot_write_bounds (hClean.1 iDest (by simp)) hFitDst
  have hW2 := slot_write_bounds (hClean.1 iVault (by simp)) hFitV
  have hW3 := slot_write_bounds (hClean.1 iMkt (by simp)) hFitMkt
  have hW4 := slot_write_bounds (hClean.1 iDex (by simp)) hFitDexT
  have hW5 := slot_write_bounds (hClean.1 iDex (by simp)) hFitDexV
  have hHdrEq : ∀ (i : Fin 7) (x : Ptr),
      (x.toNat < STACK_MEM_HI.toNat ∨
        (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i].keyPtr - 8).toNat ≤ x.toNat ∧
          x.toNat < ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i].keyPtr - 8).toNat + 88)) →
      m5 x = mem x := fun i x hx =>
    memWrite5_outside
      (slot_hdr_disj_data hClean i ⟨3, by simp⟩ hFitDst hx)
      (slot_hdr_disj_data hClean i ⟨5, by simp⟩ hFitV hx)
      (slot_hdr_disj_data hClean i ⟨1, by simp⟩ hFitMkt hx)
      (slot_hdr_disj_data hClean i ⟨0, by simp⟩ hFitDexT hx)
      (slot_hdr_disj_data hClean i ⟨0, by simp⟩ hFitDexV hx)
  have hInfoEq : ∀ info ∈ [iDex, iMkt, iPool, iDest, iMint, iVault, iTok],
      memReadU64 m5 (info.infoPtr + 16) = memReadU64 mem (info.infoPtr + 16) ∧
      memReadU64 m5 (info.lamportsPtr + 8) = memReadU64 mem (info.lamportsPtr + 8) ∧
      memReadU64 m5 info.lamportsPtr = memReadU64 mem info.lamportsPtr ∧
      memEq32Across m5 mem info.ownerPtr info.ownerPtr = true := by
    intro info hMem
    obtain ⟨idx, hIdx, rfl⟩ := List.mem_iff_getElem.mp hMem
    let i : Fin 7 := ⟨idx, hIdx⟩
    change memReadU64 m5 (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).infoPtr + 16) =
        memReadU64 mem (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).infoPtr + 16) ∧
      memReadU64 m5 (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr + 8) =
        memReadU64 mem (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr + 8) ∧
      memReadU64 m5 ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr =
        memReadU64 mem ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr ∧
      memEq32Across m5 mem ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).ownerPtr
        ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).ownerPtr = true
    have hL := hClean.1 ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]) (List.getElem_mem i.isLt)
    obtain ⟨_, hEnd, _, _, hOwn, hLam, _, hInfHi⟩ := hL
    have hStkNw : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine word_eq fun k hk => ?_
      have hKN : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have hA1 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).infoPtr)
        (b := 16) (by omega)
      have hA2 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).infoPtr + 16)
        (b := UInt64.ofNat k) (by omega)
      exact hHdrEq i _ (.inl (by omega))
    · refine word_eq fun k hk => ?_
      have hKN : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hA0 : ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr.toNat =
          (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).keyPtr - 8).toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by omega), h72]
      have hA1 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr)
        (b := 8) (by omega)
      have hA2 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr + 8)
        (b := UInt64.ofNat k) (by omega)
      exact hHdrEq i _ (.inr ⟨by omega, by omega⟩)
    · refine word_eq fun k hk => ?_
      have hKN : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h72 : (72 : UInt64).toNat = 72 := rfl
      have hA0 : ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr.toNat =
          (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).keyPtr - 8).toNat + 72 := by
        rw [hLam, u64_add_toNat_noWrap (by omega), h72]
      have hA1 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).lamportsPtr)
        (b := UInt64.ofNat k) (by omega)
      exact hHdrEq i _ (.inr ⟨by omega, by omega⟩)
    · refine memEq32Across_of_eq fun k hk => ?_
      have hKN : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hA0 : ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).ownerPtr.toNat =
          (([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).keyPtr - 8).toNat + 40 := by
        rw [hOwn, u64_add_toNat_noWrap (by omega), h40]
      have hA1 := u64_add_toNat_noWrap (a := ([iDex, iMkt, iPool, iDest, iMint, iVault, iTok][i]).ownerPtr)
        (b := UInt64.ofNat k) (by omega)
      exact (hHdrEq i _ (.inr ⟨by omega, by omega⟩)).symm
  have hD12 : p1.toNat + 8 ≤ p2.toNat ∨ p2.toNat + 8 ≤ p1.toNat :=
    slot_data_disj_ne hClean (i := ⟨3, by simp⟩) (j := ⟨5, by simp⟩)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 5 by decide)) hFitDst hFitV
  have hD13 : p1.toNat + 8 ≤ p3.toNat ∨ p3.toNat + 8 ≤ p1.toNat :=
    slot_data_disj_ne hClean (i := ⟨3, by simp⟩) (j := ⟨1, by simp⟩)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 1 by decide)) hFitDst hFitMkt
  have hD14 : p1.toNat + 8 ≤ p4.toNat ∨ p4.toNat + 8 ≤ p1.toNat :=
    slot_data_disj_ne hClean (i := ⟨3, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 0 by decide)) hFitDst hFitDexT
  have hD15 : p1.toNat + 8 ≤ p5.toNat ∨ p5.toNat + 8 ≤ p1.toNat :=
    slot_data_disj_ne hClean (i := ⟨3, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 0 by decide)) hFitDst hFitDexV
  have hD23 : p2.toNat + 8 ≤ p3.toNat ∨ p3.toNat + 8 ≤ p2.toNat :=
    slot_data_disj_ne hClean (i := ⟨5, by simp⟩) (j := ⟨1, by simp⟩)
      (Fin.ne_of_val_ne (show (5 : Nat) ≠ 1 by decide)) hFitV hFitMkt
  have hD24 : p2.toNat + 8 ≤ p4.toNat ∨ p4.toNat + 8 ≤ p2.toNat :=
    slot_data_disj_ne hClean (i := ⟨5, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (5 : Nat) ≠ 0 by decide)) hFitV hFitDexT
  have hD25 : p2.toNat + 8 ≤ p5.toNat ∨ p5.toNat + 8 ≤ p2.toNat :=
    slot_data_disj_ne hClean (i := ⟨5, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (5 : Nat) ≠ 0 by decide)) hFitV hFitDexV
  have hD34 : p3.toNat + 8 ≤ p4.toNat ∨ p4.toNat + 8 ≤ p3.toNat :=
    slot_data_disj_ne hClean (i := ⟨1, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide)) hFitMkt hFitDexT
  have hD35 : p3.toNat + 8 ≤ p5.toNat ∨ p5.toNat + 8 ≤ p3.toNat :=
    slot_data_disj_ne hClean (i := ⟨1, by simp⟩) (j := ⟨0, by simp⟩)
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide)) hFitMkt hFitDexV
  have hD45 : p4.toNat + 8 ≤ p5.toNat ∨ p5.toNat + 8 ≤ p4.toNat := by
    have h4A := hW4.1
    have h5A := hW5.1
    have hOffSep : totOff.toNat + 8 ≤ DexOff.vaultBalance.toNat ∨
        DexOff.vaultBalance.toNat + 8 ≤ totOff.toNat := by
      dsimp only [totOff]
      cases (kind == 0)
      · decide
      · decide
    dsimp only [p4, p5]
    omega
  have hR5 : memReadU64 m5 p5 = v5 := memReadU64_memWriteU64_self hW5.2.2.2
  have hR4 : memReadU64 m5 p4 = v4 := by
    rw [memReadU64_memWriteU64_disj hW4.2.2.2 hD45, memReadU64_memWriteU64_self hW4.2.2.2]
  have hR3 : memReadU64 m5 p3 = v3 := by
    rw [memReadU64_memWriteU64_disj hW3.2.2.2 hD35, memReadU64_memWriteU64_disj hW3.2.2.2 hD34,
      memReadU64_memWriteU64_self hW3.2.2.2]
  have hR2 : memReadU64 m5 p2 = v2 := by
    rw [memReadU64_memWriteU64_disj hW2.2.2.2 hD25, memReadU64_memWriteU64_disj hW2.2.2.2 hD24,
      memReadU64_memWriteU64_disj hW2.2.2.2 hD23, memReadU64_memWriteU64_self hW2.2.2.2]
  have hR1 : memReadU64 m5 p1 = v1 := by
    rw [memReadU64_memWriteU64_disj hW1.2.2.2 hD15, memReadU64_memWriteU64_disj hW1.2.2.2 hD14,
      memReadU64_memWriteU64_disj hW1.2.2.2 hD13, memReadU64_memWriteU64_disj hW1.2.2.2 hD12,
      memReadU64_memWriteU64_self hW1.2.2.2]
  have hV1 : v1 = (c.acctOrEmpty dest).splAmount + pay := by
    dsimp only [v1, p1]
    rw [memReadU64_of_cpiInfoMatches hM5 (by
      rw [hSpl.dstSize]
      decide) (by
      have hL := hClean.1 iDest (by simp)
      have hEnd := hL.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : iDest.dataPtr.toNat = (iDest.keyPtr - 8).toNat + 88 := by
        rw [hL.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hLe : iDest.dataLen.toNat = 165 := by
        rw [hL5]
        rfl
      rw [hSpl.dstSize]
      omega)]
    rfl
  have hV2 : v2 = (c.acctOrEmpty vault).splAmount - pay := by
    dsimp only [v2, p2]
    rw [memReadU64_of_cpiInfoMatches hM7 (by
      rw [hSpl.srcSize]
      decide) (by
      have hL := hClean.1 iVault (by simp)
      have hEnd := hL.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : iVault.dataPtr.toNat = (iVault.keyPtr - 8).toNat + 88 := by
        rw [hL.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hLe : iVault.dataLen.toNat = 165 := by
        rw [hL7]
        rfl
      rw [hSpl.srcSize]
      omega)]
    rfl
  have hV3 : v3 = byteArrayReadU64 (c.acctOrEmpty mkt).data cashOff.toNat - pay := by
    dsimp only [v3, p3]
    rw [memReadU64_of_cpiInfoMatches hM4 (by
      rw [hMktSz, ← hL4]
      exact hFitMkt) (by
      have hL := hClean.1 iMkt (by simp)
      have hEnd := hL.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : iMkt.dataPtr.toNat = (iMkt.keyPtr - 8).toNat + 88 := by
        rw [hL.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hLe : Market.size.toNat = iMkt.dataLen.toNat := by rw [hL4]
      rw [hMktSz]
      omega)]
  have hV4 : v4 = byteArrayReadU64 (c.acctOrEmpty dex).data totOff.toNat - pay := by
    dsimp only [v4, p4]
    rw [memReadU64_of_cpiInfoMatches hM3 (by
      rw [hDexSz, ← hL3]
      exact hFitDexT) (by
      have hL := hClean.1 iDex (by simp)
      have hEnd := hL.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : iDex.dataPtr.toNat = (iDex.keyPtr - 8).toNat + 88 := by
        rw [hL.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hLe : Dex.size.toNat = iDex.dataLen.toNat := by rw [hL3]
      rw [hDexSz]
      omega)]
  have hV5 : v5 = (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - pay := by
    dsimp only [v5, p5]
    rw [memReadU64_of_cpiInfoMatches hM3 (by
      rw [hDexSz, ← hL3]
      exact hFitDexV) (by
      have hL := hClean.1 iDex (by simp)
      have hEnd := hL.2.1
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD : iDex.dataPtr.toNat = (iDex.keyPtr - 8).toNat + 88 := by
        rw [hL.2.2.2.2.2.2.1, u64_add_toNat_noWrap (by omega), h88]
      have hLe : Dex.size.toNat = iDex.dataLen.toNat := by rw [hL3]
      rw [hDexSz]
      omega)]
    rfl
  rw [hRes]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hR5.trans hV5⟩
  · refine cpiDataLensValid_of_eq hSelfLens fun info hm => ?_
    have hm7 : info ∈ [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
      hInfos ▸ cpiActiveInfos_mem hm
    exact ⟨(hInfoEq info hm7).1, (hInfoEq info hm7).2.1⟩
  · unfold cpiCommittedWritebackOk
    dsimp only
    have hLamEq : ∀ info ∈ cpiActiveInfos mem inv, memReadU64 m5 info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
      fun info hm => (hInfoEq info (hInfos ▸ cpiActiveInfos_mem hm)).2.2.1
    have hSumEq : ∀ infos : List CpiAccountInfo,
        (∀ info ∈ infos, memReadU64 m5 info.lamportsPtr = memReadU64 mem info.lamportsPtr) →
        cpiLamportsSumDedup mem m5 inv m5 infos = cpiLamportsSumDedup mem m5 inv mem infos := by
      intro infos hE
      induction infos with
      | nil => rfl
      | cons a rest ih =>
        unfold cpiLamportsSumDedup
        have hR := ih (fun x hx => hE x (List.mem_cons_of_mem _ hx))
        rw [hR, hE a List.mem_cons_self]
    rw [hSumEq _ hLamEq, beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro info hm
    have hm7 : info ∈ [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
      hInfos ▸ cpiActiveInfos_mem hm
    rw [(hInfoEq info hm7).2.2.2]
    simp
  · have hInc0 : cpiTotalDataIncrease mem m5 inv (cpiActiveInfos mem inv) = 0 := by
      refine cpiTotalDataIncrease_of_eq fun info hm => ?_
      have hm7 : info ∈ [iDex, iMkt, iPool, iDest, iMint, iVault, iTok] :=
        hInfos ▸ cpiActiveInfos_mem hm
      rw [(hInfoEq info hm7).1]
      rcases List.mem_cons.mp hm7 with rfl | hm6
      · exact hM3.2.2.2.2.2.1
      · rcases List.mem_cons.mp hm6 with rfl | hm5
        · exact hM4.2.2.2.2.2.1
        · rcases List.mem_cons.mp hm5 with rfl | hm4
          · exact hPoolInfo.2.2.2.1
          · rcases List.mem_cons.mp hm4 with rfl | hm3
            · exact hM5.2.2.2.2.2.1
            · rcases List.mem_cons.mp hm3 with rfl | hm2
              · exact hMintInfo.2.2.2.2.2.1
              · rcases List.mem_cons.mp hm2 with rfl | hm1
                · exact hM7.2.2.2.2.2.1
                · rcases List.mem_cons.mp hm1 with rfl | hNil
                  · exact hTokInfo.2.2.2.2.2.1
                  · cases hNil
    rw [hInc0]
    decide
  · have hE := hInfoEq iDest (by simp)
    exact ⟨hR1.trans hV1, hE.1.trans (hM5.2.2.2.2.2.1.trans hL5),
      hE.2.1.trans (hM5.2.2.2.2.2.2.1.trans hL5), hE.2.2.1.trans hM5.2.2.2.1⟩
  · have hE := hInfoEq iVault (by simp)
    exact ⟨hR2.trans hV2, hE.1.trans (hM7.2.2.2.2.2.1.trans hL7),
      hE.2.1.trans (hM7.2.2.2.2.2.2.1.trans hL7), hE.2.2.1.trans hM7.2.2.2.1⟩
  · have hE := hInfoEq iMkt (by simp)
    exact ⟨hR3.trans hV3, hE.1.trans (hM4.2.2.2.2.2.1.trans hL4),
      hE.2.1.trans (hM4.2.2.2.2.2.2.1.trans hL4), hE.2.2.1.trans hM4.2.2.2.1⟩
  · have hE := hInfoEq iDex (by simp)
    exact ⟨hR4.trans hV4, hE.1.trans (hM3.2.2.2.2.2.1.trans hL3),
      hE.2.1.trans (hM3.2.2.2.2.2.2.1.trans hL3), hE.2.2.1.trans hM3.2.2.2.1⟩

/-- `withdrawCoreCheckCpi` never modifies memory, hence trivially satisfies `CpiNoForgePid`. -/
theorem withdrawCoreCheckCpi_noForge (pid core : Pubkey) (op : UInt8) (pay : UInt64) :
    CpiNoForgePid pid (withdrawCoreCheckCpi core op pay) := by
  intro mem inv info _ _ _ _ _ _ _ hNe
  unfold withdrawCoreCheckCpi
  split
  · exact hNe
  · exact hNe

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
