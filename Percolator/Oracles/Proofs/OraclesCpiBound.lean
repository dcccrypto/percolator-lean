import Percolator.Oracles.Proofs.OraclesCpiFrame
import Percolator.Oracles.Audit.EwmaOracle

/-!
# Percolator.Oracles.Proofs.OraclesCpiBound

Full `UpdateOracle` CPI target / metas / PDA signer seeds + non-market memory-frame
extraction (`oa_invokeOracleUpdate_bound`, `ewo_cpiUpdateOracle_bound`) shared by
`OracleAdapter` and `EwmaOracle`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

private theorem writeU32_tag_bytes (s : SvmState) (p : Ptr) (hNW : p.toNat + 4 ≤ 2 ^ 64) :
    let u := s.writeU32 p TAG_ORAC_AUTH
    u.readU8 (p + 0) = 0x6F ∧ u.readU8 (p + 1) = 0x72 ∧
    u.readU8 (p + 2) = 0x61 ∧ u.readU8 (p + 3) = 0x63 := by
  have hP : ∀ k : UInt64, k.toNat < 4 → (p + k).toNat = p.toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by omega)
  have hNe : ∀ a b : UInt64, a.toNat < 4 → b.toNat < 4 → a.toNat ≠ b.toNat →
      (p + a == p + b) = false := by
    intro a b ha hb hab
    apply beq_false_of_ne
    intro hEq
    have h1 := congrArg UInt64.toNat hEq
    rw [hP a ha, hP b hb] at h1
    omega
  have h21 : p + 2 + 1 = p + 3 := UInt64.toNat_inj.mp (by
    have h2 := hP 2 (by decide)
    have h3 := hP 3 (by decide)
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2n : (2 : UInt64).toNat = 2 := rfl
    have h3n : (3 : UInt64).toNat = 3 := rfl
    rw [u64_add_toNat_noWrap (a := p + 2) (b := 1) (by omega), h2, h1, h2n, h3, h3n])
  dsimp only
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8 SvmState.readU8
  simp only [h21, UInt64.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e3 := hNe 0 3 (by decide) (by decide) (by decide)
    have e2 := hNe 0 2 (by decide) (by decide) (by decide)
    have e1 := hNe 0 1 (by decide) (by decide) (by decide)
    simp only [UInt64.add_zero] at e3 e2 e1
    simp only [e3, e2, e1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    decide
  · have e3 := hNe 1 3 (by decide) (by decide) (by decide)
    have e2 := hNe 1 2 (by decide) (by decide) (by decide)
    simp only [e3, e2, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    decide
  · have e3 := hNe 2 3 (by decide) (by decide) (by decide)
    simp only [e3, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
    decide
  · simp only [beq_self_eq_true, ↓reduceIte]
    decide

private theorem writeOracPdaSeeds_ok {sbuf keyP signersArr : Ptr} {bump : UInt8} {s6 s7 : SvmState}
    (hHi : sbuf.toNat + 72 ≤ ACC_MEM_LO.toNat)
    (hW : writeOracPdaSeeds sbuf keyP bump s6 = .ok signersArr s7) :
    signersArr = sbuf + 56 ∧
    s7.cpiTrace = s6.cpiTrace ∧
    (∀ x : UInt64, x.toNat < sbuf.toNat ∨ sbuf.toNat + 72 ≤ x.toNat → s7.mem x = s6.mem x) ∧
    s7.readU64 (sbuf + 56) = sbuf + 8 ∧
    s7.readU64 (sbuf + 56 + 8) = 3 ∧
    s7.readU64 (sbuf + 8) = sbuf ∧
    s7.readU64 (sbuf + 8 + 8) = 4 ∧
    (∀ i (hi : i < ([0x6F, 0x72, 0x61, 0x63] : List UInt8).length),
      s7.readU8 (sbuf + i.toUInt64) = ([0x6F, 0x72, 0x61, 0x63] : List UInt8)[i]'hi) ∧
    s7.readU64 (sbuf + 8 + 16) = keyP ∧
    s7.readU64 (sbuf + 8 + 24) = 32 ∧
    s7.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧
    s7.readU8 (sbuf + 4) = bump ∧
    s7.readU64 (sbuf + 8 + 40) = 1 := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hA : (sbuf + 8).toNat = sbuf.toNat + 8 :=
    u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  have hB : (sbuf + 56).toNat = sbuf.toNat + 56 :=
    u64_add_toNat_noWrap (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega)
  have hSpan : WritesStackSpan sbuf.toNat (sbuf.toNat + 72) (writeOracPdaSeeds sbuf keyP bump) := by
    unfold writeOracPdaSeeds
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st32 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.pure _
  obtain ⟨hTr, hFr⟩ := hSpan s6 signersArr s7 hW
  have hRestSpan : WritesStackSpan (sbuf.toNat + 4) (sbuf.toNat + 72) (do
      storeU8 sbuf 4 bump
      storeU64 (sbuf + 8) 0 sbuf
      storeU64 (sbuf + 8) 8 4
      storeU64 (sbuf + 8) 16 keyP
      storeU64 (sbuf + 8) 24 32
      storeU64 (sbuf + 8) 32 (sbuf + 4)
      storeU64 (sbuf + 8) 40 1
      storeU64 (sbuf + 56) 0 (sbuf + 8)
      storeU64 (sbuf + 56) 8 3
      return (sbuf + 56)) := by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hSt4 : WritesStackSpan (sbuf.toNat + 4) (sbuf.toNat + 72) (storeU8 sbuf 4 bump) := fun st _ st' h => by
      unfold storeU8 rawStoreU8 at h
      cases h
      refine ⟨rfl, fun x hx => ?_⟩
      have h4p : (sbuf + 4).toNat = sbuf.toNat + 4 := by
        rw [u64_add_toNat_noWrap (by omega), h4]
      unfold SvmState.writeU8
      have hne : (x == sbuf + 4) = false := beq_false_of_ne (fun heq => by
        subst heq
        omega)
      simp [hne]
    exact WritesStackSpan.bind hSt4 fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.pure _
  obtain ⟨_, s6a, hStTag, hRestW⟩ := SymExec.step_bind hW
  have hS6a : s6a = s6.writeU32 sbuf TAG_ORAC_AUTH := by
    unfold storeU32 rawStoreU32 at hStTag
    cases hStTag
    simp [UInt64.add_zero]
  obtain ⟨_, hRestFr⟩ := hRestSpan s6a signersArr s7 hRestW
  obtain ⟨hb0, hb1, hb2, hb3⟩ := writeU32_tag_bytes s6 sbuf (by omega)
  unfold writeOracPdaSeeds at hW
  svm_symexec hW
  refine ⟨hret, hTr, hFr,
    by simpa [UInt64.add_zero] using (by svm_frame_close : s7.readU64 (sbuf + 56 + 0) = sbuf + 8),
    by svm_frame_close,
    by simpa [UInt64.add_zero] using (by svm_frame_close : s7.readU64 (sbuf + 8 + 0) = sbuf),
    by svm_frame_close, ?_, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close⟩
  intro i hi
  have hTagPres : ∀ k : Nat, k < 4 →
      s7.readU8 (sbuf + k.toUInt64) = (s6.writeU32 sbuf TAG_ORAC_AUTH).readU8 (sbuf + k.toUInt64) := by
    intro k hk
    have hkN : (k.toUInt64).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hK : (sbuf + k.toUInt64).toNat = sbuf.toNat + k := by
      rw [u64_add_toNat_noWrap (by omega), hkN]
    exact (hRestFr (sbuf + k.toUInt64) (Or.inl (by omega))).trans (by
      rw [hS6a]
      rfl)
  match i with
  | 0 => exact (hTagPres 0 (by decide)).trans hb0
  | 1 => exact (hTagPres 1 (by decide)).trans hb1
  | 2 => exact (hTagPres 2 (by decide)).trans hb2
  | 3 => exact (hTagPres 3 (by decide)).trans hb3
  | m + 4 =>
    exfalso
    dsimp [List.length] at hi
    omega

private theorem writeEwoPdaSeeds_ok {sbuf keyP signersArr : Ptr} {bump : UInt8} {s6 s7 : SvmState}
    (hHi : sbuf.toNat + 72 ≤ ACC_MEM_LO.toNat)
    (hW : writeEwoPdaSeeds sbuf keyP bump s6 = .ok signersArr s7) :
    signersArr = sbuf + 56 ∧
    s7.cpiTrace = s6.cpiTrace ∧
    (∀ x : UInt64, x.toNat < sbuf.toNat ∨ sbuf.toNat + 72 ≤ x.toNat → s7.mem x = s6.mem x) ∧
    s7.readU64 (sbuf + 56) = sbuf + 8 ∧
    s7.readU64 (sbuf + 56 + 8) = 3 ∧
    s7.readU64 (sbuf + 8) = sbuf ∧
    s7.readU64 (sbuf + 8 + 8) = 3 ∧
    (∀ i (hi : i < ([0x65, 0x77, 0x6F] : List UInt8).length),
      s7.readU8 (sbuf + i.toUInt64) = ([0x65, 0x77, 0x6F] : List UInt8)[i]'hi) ∧
    s7.readU64 (sbuf + 8 + 16) = keyP ∧
    s7.readU64 (sbuf + 8 + 24) = 32 ∧
    s7.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧
    s7.readU8 (sbuf + 4) = bump ∧
    s7.readU64 (sbuf + 8 + 40) = 1 := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hA : (sbuf + 8).toNat = sbuf.toNat + 8 :=
    u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
  have hB : (sbuf + 56).toNat = sbuf.toNat + 56 :=
    u64_add_toNat_noWrap (by
      have : (56 : UInt64).toNat = 56 := rfl
      omega)
  have hSpan : WritesStackSpan sbuf.toNat (sbuf.toNat + 72) (writeEwoPdaSeeds sbuf keyP bump) := by
    unfold writeEwoPdaSeeds
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h4 : (4 : UInt64).toNat = 4 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    exact WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st8 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.bind (WritesStackSpan.st64 _ (by omega) (by omega) (by omega)) fun _ =>
      WritesStackSpan.pure _
  obtain ⟨hTr, hFr⟩ := hSpan s6 signersArr s7 hW
  unfold writeEwoPdaSeeds at hW
  svm_symexec hW
  refine ⟨hret, hTr, hFr,
    by simpa [UInt64.add_zero] using (by svm_frame_close : s7.readU64 (sbuf + 56 + 0) = sbuf + 8),
    by svm_frame_close,
    by simpa [UInt64.add_zero] using (by svm_frame_close : s7.readU64 (sbuf + 8 + 0) = sbuf),
    by svm_frame_close, ?_, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close⟩
  intro i hi
  match i with
  | 0 =>
    simpa [UInt64.add_zero] using (by svm_frame_close : s7.readU8 (sbuf + 0) = 0x65)
  | 1 => svm_frame_close
  | 2 => svm_frame_close
  | m + 3 =>
    exfalso
    dsimp [List.length] at hi
    omega

private theorem updateOracleCpi_post_bound
    {mkt pda percProg seedAcct : AccountView} {buf newP fundE6 : UInt64} {fundSign bump : UInt8}
    {tagBytes : List UInt8} {inv : CpiInvocation} {s s1 s2 s3 s7 u : SvmState}
    (hBufHi : buf.toNat + 280 ≤ ACC_MEM_LO.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaNW : pda.toNat + 40 ≤ 2 ^ 64)
    (hPercAcc : ACC_MEM_LO.toNat ≤ percProg.toNat) (hPercNW : percProg.toNat + 40 ≤ 2 ^ 64)
    (hSeedNW : seedAcct.toNat + 40 ≤ 2 ^ 64)
    (hTagLen : tagBytes.length ≤ 4)
    (hTrU : u.cpiTrace = [inv]) (hInvPK : inv.progKeyPtr = keyPtr percProg)
    (hInvMP : inv.metasPtr = buf + 40) (hInvML : inv.metasLen = 2)
    (hInvDP : inv.dataPtr = buf + 184) (hInvDL : inv.dataLen = 18)
    (hInvSP : inv.seedsPtr = buf + 208 + 56) (hInvSL : inv.seedsLen = 1)
    (hUStack : ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
      ¬ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 96) → u.mem x = s7.mem x)
    (hUKeys : ∀ x : UInt64,
      ((mkt.toNat + 8 ≤ x.toNat ∧ x.toNat < mkt.toNat + 40) ∨
       (percProg.toNat + 8 ≤ x.toNat ∧ x.toNat < percProg.toNat + 40) ∨
       (pda.toNat + 8 ≤ x.toNat ∧ x.toNat < pda.toNat + 40) ∨
       (seedAcct.toNat + 8 ≤ x.toNat ∧ x.toNat < seedAcct.toNat + 40)) →
      u.mem x = s.mem x)
    (hS7M0 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 → s7.mem x = s2.mem x)
    (hS7M1 : ∀ x : UInt64, buf.toNat + 56 ≤ x.toNat → x.toNat < buf.toNat + 72 → s7.mem x = s3.mem x)
    (hS7Pay : ∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → x.toNat < buf.toNat + 202 → s7.mem x = s1.mem x)
    (hOp1 : s1.readU8 (buf + 184) = IxOp.updateOracle)
    (hNP1 : s1.readU64 (buf + 184 + 1) = newP)
    (hFS1 : s1.readU8 (buf + 184 + 9) = fundSign)
    (hFE1 : s1.readU64 (buf + 184 + 10) = fundE6)
    (hM0K : s2.readU64 (buf + 40) = keyPtr mkt)
    (hM0W : s2.readU8 (buf + 40 + 8) = 1) (hM0S : s2.readU8 (buf + 40 + 9) = 0)
    (hM1K : s3.readU64 (buf + 56) = keyPtr pda)
    (hM1W : s3.readU8 (buf + 56 + 8) = 0) (hM1S : s3.readU8 (buf + 56 + 9) = 1)
    (hSdPtr : s7.readU64 (buf + 208 + 56) = buf + 208 + 8)
    (hSdCnt : s7.readU64 (buf + 208 + 56 + 8) = 3)
    (hSd0P : s7.readU64 (buf + 208 + 8) = buf + 208)
    (hSd0L : s7.readU64 (buf + 208 + 8 + 8) = tagBytes.length.toUInt64)
    (hSd0B : ∀ i (hi : i < tagBytes.length), s7.readU8 (buf + 208 + i.toUInt64) = tagBytes[i]'hi)
    (hSd1P : s7.readU64 (buf + 208 + 8 + 16) = keyPtr seedAcct)
    (hSd1L : s7.readU64 (buf + 208 + 8 + 24) = 32)
    (hSd2P : s7.readU64 (buf + 208 + 8 + 32) = buf + 208 + 4)
    (hSd2B : s7.readU8 (buf + 208 + 4) = bump)
    (hSd2L : s7.readU64 (buf + 208 + 8 + 40) = 1) :
    UpdateOracleCpiBound u inv (readPubkey s (keyPtr percProg)) (readPubkey s (keyPtr mkt))
      (readPubkey s (keyPtr pda)) (readPubkey s (keyPtr seedAcct)) tagBytes bump ∧
    u.readU64 (inv.dataPtr + 1) = newP ∧
    u.readU8 (inv.dataPtr + 9) = fundSign ∧
    u.readU64 (inv.dataPtr + 10) = fundE6 := by
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h25 : (25 : UInt64).toNat = 25 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hBOff : ∀ (k : UInt64), k.toNat ≤ 280 → (buf + k).toNat = buf.toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by omega)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hBOff 40 (by decide)
  have hB56 : (buf + 56).toNat = buf.toNat + 56 := hBOff 56 (by decide)
  have hB184 : (buf + 184).toNat = buf.toNat + 184 := hBOff 184 (by decide)
  have hB208 : (buf + 208).toNat = buf.toNat + 208 := hBOff 208 (by decide)
  have hB56Eq : (buf + 40) + 16 = buf + 56 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (a := buf + 40) (b := 16) (by omega), hB40, hB56, h16])
  have hSbuf8 : ((buf + 208) + 8).toNat = buf.toNat + 216 := by
    rw [u64_add_toNat_noWrap (a := buf + 208) (b := 8) (by omega), hB208, h8]
  have hSbuf56 : ((buf + 208) + 56).toNat = buf.toNat + 264 := by
    rw [u64_add_toNat_noWrap (a := buf + 208) (b := 56) (by omega), hB208, h56]
  have hS7U64 : ∀ (p : Ptr) (lo hi : Nat) (st : SvmState),
      lo ≤ p.toNat → p.toNat + 8 ≤ hi → hi ≤ 2 ^ 64 →
      (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → s7.mem x = st.mem x) →
      s7.readU64 p = st.readU64 p := fun p lo hi st hlo hhi hnw hEq =>
    readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hEq x (by omega) (by omega)
  have hU64Stack : ∀ (p : Ptr), p.toNat + 8 ≤ ACC_MEM_LO.toNat →
      (p.toNat + 8 ≤ buf.toNat + 88 ∨ buf.toNat + 96 ≤ p.toNat) →
      u.readU64 p = s7.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hUStack x (by omega) (by omega)
  have hMktKeyPres : readPubkey u (keyPtr mkt) = readPubkey s (keyPtr mkt) :=
    readPubkey_eq_of_inSpanNat (by
      have := keyPtr_toNat_of_lt (a := mkt) (by omega)
      omega) fun x hx => by
      unfold inSpanNat at hx
      have := keyPtr_toNat_of_lt (a := mkt) (by omega)
      exact hUKeys x (Or.inl ⟨by omega, by omega⟩)
  have hPercKeyPres : readPubkey u (keyPtr percProg) = readPubkey s (keyPtr percProg) :=
    readPubkey_eq_of_inSpanNat (by
      have := keyPtr_toNat_of_lt (a := percProg) (by omega)
      omega) fun x hx => by
      unfold inSpanNat at hx
      have := keyPtr_toNat_of_lt (a := percProg) (by omega)
      exact hUKeys x (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hPdaKeyPres : readPubkey u (keyPtr pda) = readPubkey s (keyPtr pda) :=
    readPubkey_eq_of_inSpanNat (by
      have := keyPtr_toNat_of_lt (a := pda) (by omega)
      omega) fun x hx => by
      unfold inSpanNat at hx
      have := keyPtr_toNat_of_lt (a := pda) (by omega)
      exact hUKeys x (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have hSeedKeyPres : readPubkey u (keyPtr seedAcct) = readPubkey s (keyPtr seedAcct) :=
    readPubkey_eq_of_inSpanNat (by
      have := keyPtr_toNat_of_lt (a := seedAcct) (by omega)
      omega) fun x hx => by
      unfold inSpanNat at hx
      have := keyPtr_toNat_of_lt (a := seedAcct) (by omega)
      exact hUKeys x (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  have hM0K_u : u.readU64 (buf + 40) = keyPtr mkt :=
    (hU64Stack (buf + 40) (by omega) (Or.inl (by omega))).trans
      ((hS7U64 (buf + 40) _ _ s2 (by omega) (by omega) (by omega) hS7M0).trans hM0K)
  have hM1K_u : u.readU64 (buf + 40 + 16) = keyPtr pda := by
    rw [hB56Eq]
    exact (hU64Stack (buf + 56) (by omega) (Or.inl (by omega))).trans
      ((hS7U64 (buf + 56) _ _ s3 (by omega) (by omega) (by omega) hS7M1).trans hM1K)
  have hSeedsArr_u : u.readU64 inv.seedsPtr = buf + 208 + 8 := by
    rw [hInvSP]
    exact (hU64Stack (buf + 208 + 56) (by omega) (Or.inr (by omega))).trans hSdPtr
  have hTagPtr_u : u.readU64 (u.readU64 inv.seedsPtr) = buf + 208 := by
    rw [hSeedsArr_u]
    exact (hU64Stack (buf + 208 + 8) (by omega) (Or.inr (by omega))).trans hSd0P
  have hU_m0w : u.readU8 (inv.metasPtr + 8) = 1 := by
    rw [hInvMP]
    have h48 : (buf + 40 + 8).toNat = buf.toNat + 48 := by
      rw [u64_add_toNat_noWrap (a := buf + 40) (b := 8) (by omega), hB40, h8]
    exact (hUStack (buf + 40 + 8) (by omega) (by omega)).trans
      ((hS7M0 (buf + 40 + 8) (by omega) (by omega)).trans hM0W)
  have hU_m0s : u.readU8 (inv.metasPtr + 9) = 0 := by
    rw [hInvMP]
    have h49 : (buf + 40 + 9).toNat = buf.toNat + 49 := by
      rw [u64_add_toNat_noWrap (a := buf + 40) (b := 9) (by omega), hB40, h9]
    exact (hUStack (buf + 40 + 9) (by omega) (by omega)).trans
      ((hS7M0 (buf + 40 + 9) (by omega) (by omega)).trans hM0S)
  have hU_m1w : u.readU8 (inv.metasPtr + 24) = 0 := by
    rw [hInvMP]
    have h64Eq : buf + 40 + 24 = buf + 56 + 8 := UInt64.toNat_inj.mp (by
      rw [u64_add_toNat_noWrap (a := buf + 40) (b := 24) (by omega),
        u64_add_toNat_noWrap (a := buf + 56) (b := 8) (by omega), hB40, hB56, h24, h8])
    have h64 : (buf + 56 + 8).toNat = buf.toNat + 64 := by
      rw [u64_add_toNat_noWrap (a := buf + 56) (b := 8) (by omega), hB56, h8]
    rw [h64Eq]
    exact (hUStack (buf + 56 + 8) (by omega) (by omega)).trans
      ((hS7M1 (buf + 56 + 8) (by omega) (by omega)).trans hM1W)
  have hU_m1s : u.readU8 (inv.metasPtr + 25) = 1 := by
    rw [hInvMP]
    have h65Eq : buf + 40 + 25 = buf + 56 + 9 := UInt64.toNat_inj.mp (by
      rw [u64_add_toNat_noWrap (a := buf + 40) (b := 25) (by omega),
        u64_add_toNat_noWrap (a := buf + 56) (b := 9) (by omega), hB40, hB56, h25, h9])
    have h65 : (buf + 56 + 9).toNat = buf.toNat + 65 := by
      rw [u64_add_toNat_noWrap (a := buf + 56) (b := 9) (by omega), hB56, h9]
    rw [h65Eq]
    exact (hUStack (buf + 56 + 9) (by omega) (by omega)).trans
      ((hS7M1 (buf + 56 + 9) (by omega) (by omega)).trans hM1S)
  have hU_sdCnt : u.readU64 (inv.seedsPtr + 8) = 3 := by
    rw [hInvSP]
    have h272 : (buf + 208 + 56 + 8).toNat = buf.toNat + 272 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 56) (b := 8) (by omega), hSbuf56, h8]
    exact (hU64Stack (buf + 208 + 56 + 8) (by omega) (Or.inr (by omega))).trans hSdCnt
  have hU_sd0L : u.readU64 (u.readU64 inv.seedsPtr + 8) = tagBytes.length.toUInt64 := by
    rw [hSeedsArr_u]
    have h224 : (buf + 208 + 8 + 8).toNat = buf.toNat + 224 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 8) (b := 8) (by omega), hSbuf8, h8]
    exact (hU64Stack (buf + 208 + 8 + 8) (by omega) (Or.inr (by omega))).trans hSd0L
  have hU_sd0B : ∀ i (hi : i < tagBytes.length),
      u.readU8 (u.readU64 (u.readU64 inv.seedsPtr) + i.toUInt64) = tagBytes[i]'hi := by
    intro i hi
    rw [hTagPtr_u]
    have hiN : (i.toUInt64).toNat = i := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hOffI : (buf + 208 + i.toUInt64).toNat = buf.toNat + 208 + i := by
      rw [u64_add_toNat_noWrap (a := buf + 208) (b := i.toUInt64) (by omega), hB208, hiN]
    exact (hUStack (buf + 208 + i.toUInt64) (by omega) (by omega)).trans (hSd0B i hi)
  have hU_sd1K : readPubkey u (u.readU64 (u.readU64 inv.seedsPtr + 16)) =
      readPubkey s (keyPtr seedAcct) := by
    rw [hSeedsArr_u]
    have h232 : (buf + 208 + 8 + 16).toNat = buf.toNat + 232 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 8) (b := 16) (by omega), hSbuf8, h16]
    rw [(hU64Stack (buf + 208 + 8 + 16) (by omega) (Or.inr (by omega))).trans hSd1P]
    exact hSeedKeyPres
  have hU_sd1L : u.readU64 (u.readU64 inv.seedsPtr + 24) = 32 := by
    rw [hSeedsArr_u]
    have h240 : (buf + 208 + 8 + 24).toNat = buf.toNat + 240 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 8) (b := 24) (by omega), hSbuf8, h24]
    exact (hU64Stack (buf + 208 + 8 + 24) (by omega) (Or.inr (by omega))).trans hSd1L
  have hU_sd2B : u.readU8 (u.readU64 (u.readU64 inv.seedsPtr + 32)) = bump := by
    rw [hSeedsArr_u]
    have h248 : (buf + 208 + 8 + 32).toNat = buf.toNat + 248 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 8) (b := 32) (by omega), hSbuf8, h32]
    rw [(hU64Stack (buf + 208 + 8 + 32) (by omega) (Or.inr (by omega))).trans hSd2P]
    have h212 : (buf + 208 + 4).toNat = buf.toNat + 212 := by
      rw [u64_add_toNat_noWrap (a := buf + 208) (b := 4) (by omega), hB208, h4]
    exact (hUStack (buf + 208 + 4) (by omega) (by omega)).trans hSd2B
  have hU_sd2L : u.readU64 (u.readU64 inv.seedsPtr + 40) = 1 := by
    rw [hSeedsArr_u]
    have h256 : (buf + 208 + 8 + 40).toNat = buf.toNat + 256 := by
      rw [u64_add_toNat_noWrap (a := buf + 208 + 8) (b := 40) (by omega), hSbuf8, h40]
    exact (hU64Stack (buf + 208 + 8 + 40) (by omega) (Or.inr (by omega))).trans hSd2L
  have hU_op : u.readU8 inv.dataPtr = IxOp.updateOracle := by
    rw [hInvDP]
    exact (hUStack (buf + 184) (by omega) (by omega)).trans
      ((hS7Pay (buf + 184) (by omega) (by omega)).trans hOp1)
  have hU_np : u.readU64 (inv.dataPtr + 1) = newP := by
    rw [hInvDP]
    have h185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
      rw [u64_add_toNat_noWrap (a := buf + 184) (b := 1) (by omega), hB184, h1]
    exact (hU64Stack (buf + 184 + 1) (by omega) (Or.inr (by omega))).trans
      ((hS7U64 (buf + 184 + 1) _ _ s1 (by omega) (by omega) (by omega) hS7Pay).trans hNP1)
  have hU_fs : u.readU8 (inv.dataPtr + 9) = fundSign := by
    rw [hInvDP]
    have h193 : (buf + 184 + 9).toNat = buf.toNat + 193 := by
      rw [u64_add_toNat_noWrap (a := buf + 184) (b := 9) (by omega), hB184, h9]
    exact (hUStack (buf + 184 + 9) (by omega) (by omega)).trans
      ((hS7Pay (buf + 184 + 9) (by omega) (by omega)).trans hFS1)
  have hU_fe : u.readU64 (inv.dataPtr + 10) = fundE6 := by
    rw [hInvDP]
    have h194 : (buf + 184 + 10).toNat = buf.toNat + 194 := by
      rw [u64_add_toNat_noWrap (a := buf + 184) (b := 10) (by omega), hB184, h10]
    exact (hU64Stack (buf + 184 + 10) (by omega) (Or.inr (by omega))).trans
      ((hS7U64 (buf + 184 + 10) _ _ s1 (by omega) (by omega) (by omega) hS7Pay).trans hFE1)
  exact ⟨⟨hTrU, hInvDL, hInvML, hInvSL, by rw [hInvPK, hPercKeyPres],
      by rw [hInvMP, hM0K_u, hMktKeyPres], hU_m0w, hU_m0s,
      by rw [hInvMP, hM1K_u, hPdaKeyPres], hU_m1w, hU_m1s,
      hU_sdCnt, hU_sd0L, hU_sd0B, hU_sd1K, hU_sd1L, hU_sd2B, hU_sd2L, hU_op⟩,
    hU_np, hU_fs, hU_fe⟩

theorem updateOracleCpi_full_bound
    {mkt pda percProg seedAcct : AccountView} {newP fundE6 : UInt64} {fundSign bump : UInt8}
    {tagBytes : List UInt8} {seedsFn : Ptr → SolanaM Ptr} {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ pda.toNat) (hPdaNW : pda.toNat + 40 ≤ 2 ^ 64)
    (hPercAcc : ACC_MEM_LO.toNat ≤ percProg.toNat) (hPercNW : percProg.toNat + 40 ≤ 2 ^ 64)
    (hSeedAcc : ACC_MEM_LO.toNat ≤ seedAcct.toNat) (hSeedNW : seedAcct.toNat + 40 ≤ 2 ^ 64)
    (hPercDisj : ∀ x : UInt64, percProg.toNat + 8 ≤ x.toNat → x.toNat < percProg.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hPdaDisj : ∀ x : UInt64, pda.toNat + 8 ≤ x.toNat → x.toNat < pda.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hSeedDisj : ∀ x : UInt64, seedAcct.toNat + 8 ≤ x.toNat → x.toNat < seedAcct.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hKeyNe : readPubkey s (keyPtr pda) ≠ readPubkey s (keyPtr mkt))
    (hTagLen : tagBytes.length ≤ 4)
    (hSeedsOk : ∀ s6 signersArr s7,
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s6.mem x = s.mem x) →
      seedsFn ((s.stackSp - 280) + 208) s6 = .ok signersArr s7 →
      let buf := s.stackSp - 280
      let sbuf := buf + 208
      signersArr = sbuf + 56 ∧
      s7.cpiTrace = s6.cpiTrace ∧
      (∀ x : UInt64, x.toNat < buf.toNat + 208 ∨ buf.toNat + 280 ≤ x.toNat → s7.mem x = s6.mem x) ∧
      s7.readU64 (sbuf + 56) = sbuf + 8 ∧
      s7.readU64 (sbuf + 56 + 8) = 3 ∧
      s7.readU64 (sbuf + 8) = sbuf ∧
      s7.readU64 (sbuf + 8 + 8) = tagBytes.length.toUInt64 ∧
      (∀ i (hi : i < tagBytes.length), s7.readU8 (sbuf + i.toUInt64) = tagBytes[i]'hi) ∧
      s7.readU64 (sbuf + 8 + 16) = keyPtr seedAcct ∧
      s7.readU64 (sbuf + 8 + 24) = 32 ∧
      s7.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧
      s7.readU8 (sbuf + 4) = bump ∧
      s7.readU64 (sbuf + 8 + 40) = 1)
    (hOk : (do
      let buf ← stackAlloc 280
      let metas := buf + 40
      let infos := buf + 72
      let data := buf + 184
      let sbuf := buf + 208
      storeU8 data 0 IxOp.updateOracle
      storeU64 data 1 newP
      storeU8 data 9 fundSign
      storeU64 data 10 fundE6
      CPI.writeMeta metas mkt 1 0
      CPI.writeMeta (metas + 16) pda 0 1
      CPI.writeAccountInfo infos mkt
      CPI.writeAccountInfo (infos + 56) pda
      CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 18
      let signersArr ← seedsFn sbuf
      let rc ← sysInvokeSignedC buf infos 2 signersArr 1
      SolanaM.require (rc == 0) rc) s = .ok () u) :
    ∃ inv,
      (∀ post : SvmState,
        post.cpiTrace = u.cpiTrace →
        (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = u.mem x) →
        (∀ x : UInt64,
          ((mkt.toNat + 8 ≤ x.toNat ∧ x.toNat < mkt.toNat + 40) ∨
           (percProg.toNat + 8 ≤ x.toNat ∧ x.toNat < percProg.toNat + 40) ∨
           (pda.toNat + 8 ≤ x.toNat ∧ x.toNat < pda.toNat + 40) ∨
           (seedAcct.toNat + 8 ≤ x.toNat ∧ x.toNat < seedAcct.toNat + 40)) →
          post.mem x = u.mem x) →
        UpdateOracleCpiBound post inv (readPubkey s (keyPtr percProg)) (readPubkey s (keyPtr mkt))
          (readPubkey s (keyPtr pda)) (readPubkey s (keyPtr seedAcct)) tagBytes bump ∧
        post.readU64 (inv.dataPtr + 1) = newP ∧
        post.readU8 (inv.dataPtr + 9) = fundSign ∧
        post.readU64 (inv.dataPtr + 10) = fundE6) ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (mkt.toNat + 40 ≤ x.toNat ∧
           x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
             MAX_PERMITTED_DATA_INCREASE.toNat) →
        u.mem x = s.mem x) := by
  have hBufN0 : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  generalize hBufEq : s.stackSp - 280 = buf at hBufN0 hSeedsOk ⊢
  have hBufN : buf.toNat = s.stackSp.toNat - 280 := hBufN0
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBufHi : buf.toNat + 280 ≤ ACC_MEM_LO.toNat := by omega
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hBOff : ∀ (k : UInt64), k.toNat ≤ 280 → (buf + k).toNat = buf.toNat + k.toNat := fun k hk =>
    u64_add_toNat_noWrap (by omega)
  obtain ⟨b, s0, hAlloc, hOk⟩ := SymExec.step_bind hOk
  have hAlign : ((280 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8) = 280 := rfl
  have hBEq : b = buf ∧ s0 = { s with stackSp := buf } := by
    unfold stackAlloc rawStackAlloc at hAlloc
    simp only [hAlign, hBufEq] at hAlloc
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨hB1, hS01⟩ := hBEq
  subst b
  subst s0
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  have hGrouped : ((do
      storeU8 (buf + 184) 0 IxOp.updateOracle
      storeU64 (buf + 184) 1 newP
      storeU8 (buf + 184) 9 fundSign
      storeU64 (buf + 184) 10 fundE6) >>= fun _ =>
    CPI.writeMeta (buf + 40) mkt 1 0 >>= fun _ =>
    CPI.writeMeta ((buf + 40) + 16) pda 0 1 >>= fun _ =>
    CPI.writeAccountInfo (buf + 72) mkt >>= fun _ =>
    CPI.writeAccountInfo ((buf + 72) + 56) pda >>= fun _ =>
    CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 2 (buf + 184) 18 >>= fun _ =>
    seedsFn (buf + 208) >>= fun signersArr =>
    sysInvokeSignedC buf (buf + 72) 2 signersArr 1 >>= fun rc =>
    SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () u := by
    simpa only [hAssoc] using hOk
  obtain ⟨_, s1, hPay, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨_, s2, hM1, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨_, s3, hM2, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨_, s4, hI1, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨_, s5, hI2, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨_, s6, hIx, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨signersArr, s7, hSd, hGrouped⟩ := SymExec.step_bind hGrouped
  obtain ⟨rc, s8, hCall, hReqRc⟩ := SymExec.step_bind hGrouped
  obtain ⟨hRcB, hS8⟩ := (require_ok_iff ..).mp hReqRc
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB
  subst hS8
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hBOff 40 (by decide)
  have hB56 : (buf + 56).toNat = buf.toNat + 56 := hBOff 56 (by decide)
  have hB72 : (buf + 72).toNat = buf.toNat + 72 := hBOff 72 (by decide)
  have hB128 : (buf + 128).toNat = buf.toNat + 128 := hBOff 128 (by decide)
  have hB184 : (buf + 184).toNat = buf.toNat + 184 := hBOff 184 (by decide)
  have hB208 : (buf + 208).toNat = buf.toNat + 208 := hBOff 208 (by decide)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h9 : (9 : UInt64).toNat = 9 := rfl
  have h10 : (10 : UInt64).toNat = 10 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h25 : (25 : UInt64).toNat = 25 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have hB56Eq : (buf + 40) + 16 = buf + 56 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), hB40, hB56, h16])
  have hB128Eq : (buf + 72) + 56 = buf + 128 := UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), hB72, hB128, h56])
  obtain ⟨hT1, hF1, hOp1, hNP1, hFS1, hFE1⟩ := payload4_ok_and_span (by omega) hPay
  obtain ⟨hT2, hF2, hM0K, hM0W, hM0S⟩ := writeMeta_ok_and_span (by omega) hM1
  rw [hB56Eq] at hM2
  obtain ⟨hT3, hF3, hM1K, hM1W, hM1S⟩ := writeMeta_ok_and_span (by omega) hM2
  obtain ⟨hT4, hF4, hL0, hD0, hP0, hO0⟩ := writeAccountInfo_ok_and_span (by omega) hI1
  rw [hB128Eq] at hI2
  have hI1K := writeAccountInfo_keyPtr (by omega) hI2
  obtain ⟨hT5, hF5, _, _, _, _⟩ := writeAccountInfo_ok_and_span (by omega) hI2
  obtain ⟨hIxK, hIxM⟩ := writeInstruction_key_and_metas (by omega) hIx
  obtain ⟨hT6, hF6, hMl6, hDp6, hDl6⟩ := writeInstruction_ok_and_span (by omega) hIx
  have hS6Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s6.mem x = s.mem x := fun x hx =>
    (hF6 x (Or.inr (by omega))).trans ((hF5 x (Or.inr (by omega))).trans
      ((hF4 x (Or.inr (by omega))).trans ((hF3 x (Or.inr (by omega))).trans
        ((hF2 x (Or.inr (by omega))).trans (hF1 x (Or.inr (by omega)))))))
  obtain ⟨hSgEq, hT7, hF7, hSdPtr, hSdCnt, hSd0P, hSd0L, hSd0B, hSd1P, hSd1L, hSd2P, hSd2B, hSd2L⟩ :=
    hSeedsOk s6 signersArr s7 hS6Acc hSd
  have hTr7 : s7.cpiTrace = [] := by
    rw [hT7, hT6, hT5, hT4, hT3, hT2, hT1]
    exact hTr0
  have hS7Acc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s7.mem x = s.mem x := fun x hx =>
    (hF7 x (Or.inr (by omega))).trans (hS6Acc x hx)
  have hS7ToS6 : ∀ x : UInt64, x.toNat < buf.toNat + 208 → s7.mem x = s6.mem x :=
    fun x hx => hF7 x (Or.inl hx)
  have hS7Ix : ∀ x : UInt64, buf.toNat ≤ x.toNat → x.toNat < buf.toNat + 40 → s7.mem x = s6.mem x :=
    fun x _ h2 => hS7ToS6 x (by omega)
  have hS7M0 : ∀ x : UInt64, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 → s7.mem x = s2.mem x :=
    fun x h1 h2 => (hS7ToS6 x (by omega)).trans ((hF6 x (Or.inr (by omega))).trans
      ((hF5 x (Or.inl (by omega))).trans ((hF4 x (Or.inl (by omega))).trans (hF3 x (Or.inl (by omega))))))
  have hS7M1 : ∀ x : UInt64, buf.toNat + 56 ≤ x.toNat → x.toNat < buf.toNat + 72 → s7.mem x = s3.mem x :=
    fun x h1 h2 => (hS7ToS6 x (by omega)).trans ((hF6 x (Or.inr (by omega))).trans
      ((hF5 x (Or.inl (by omega))).trans (hF4 x (Or.inl (by omega)))))
  have hS7I0 : ∀ x : UInt64, buf.toNat + 72 ≤ x.toNat → x.toNat < buf.toNat + 128 → s7.mem x = s4.mem x :=
    fun x h1 h2 => (hS7ToS6 x (by omega)).trans ((hF6 x (Or.inr (by omega))).trans
      (hF5 x (Or.inl (by omega))))
  have hS7I1 : ∀ x : UInt64, buf.toNat + 128 ≤ x.toNat → x.toNat < buf.toNat + 184 → s7.mem x = s5.mem x :=
    fun x h1 h2 => (hS7ToS6 x (by omega)).trans (hF6 x (Or.inr (by omega)))
  have hS7Pay : ∀ x : UInt64, buf.toNat + 184 ≤ x.toNat → x.toNat < buf.toNat + 202 → s7.mem x = s1.mem x :=
    fun x h1 h2 => (hS7ToS6 x (by omega)).trans ((hF6 x (Or.inr (by omega))).trans
      ((hF5 x (Or.inr (by omega))).trans ((hF4 x (Or.inr (by omega))).trans
        ((hF3 x (Or.inr (by omega))).trans (hF2 x (Or.inr (by omega)))))))
  have hS7U64 : ∀ (p : Ptr) (lo hi : Nat) (st : SvmState),
      lo ≤ p.toNat → p.toNat + 8 ≤ hi → hi ≤ 2 ^ 64 →
      (∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → s7.mem x = st.mem x) →
      s7.readU64 p = st.readU64 p := fun p lo hi st h1 h2 h3 hEq =>
    readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hEq x (by omega) (by omega)
  have hMktDL7 : s7.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) :=
    readU64_eq_of_inSpanNat (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega) fun x hx => by
      unfold inSpanNat at hx
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      have hP80 : (mkt + ABI.accDataLenOffset).toNat = mkt.toNat + 80 := u64_add_toNat_noWrap (by omega)
      exact hS7Acc x (by omega)
  have hS3DL : s3.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) :=
    readU64_eq_of_inSpanNat (by
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [u64_add_toNat_noWrap (by omega)]
      omega) fun x hx => by
      unfold inSpanNat at hx
      have : ABI.accDataLenOffset.toNat = 80 := rfl
      have hP80 : (mkt + ABI.accDataLenOffset).toNat = mkt.toNat + 80 := u64_add_toNat_noWrap (by omega)
      exact (hF3 x (Or.inr (by omega))).trans ((hF2 x (Or.inr (by omega))).trans (hF1 x (Or.inr (by omega))))
  have hKeyNe7 : readPubkey s7 (keyPtr pda) ≠ readPubkey s7 (keyPtr mkt) := by
    have hp1 : readPubkey s7 (keyPtr pda) = readPubkey s (keyPtr pda) :=
      readPubkey_eq_of_inSpanNat (by
        have := keyPtr_toNat_of_lt (a := pda) (by omega)
        omega) fun x hx => by
        unfold inSpanNat at hx
        have := keyPtr_toNat_of_lt (a := pda) (by omega)
        exact hS7Acc x (by omega)
    have hp2 : readPubkey s7 (keyPtr mkt) = readPubkey s (keyPtr mkt) :=
      readPubkey_eq_of_inSpanNat (by
        have := keyPtr_toNat_of_lt (a := mkt) (by omega)
        omega) fun x hx => by
        unfold inSpanNat at hx
        have := keyPtr_toNat_of_lt (a := mkt) (by omega)
        exact hS7Acc x (by omega)
    rw [hp1, hp2]
    exact hKeyNe
  obtain ⟨inv, hTrU, hInvPK, hInvMP, hInvML, hInvDP, hInvDL, hInvSP, hInvSL, hUFrame⟩ :=
    sysInvokeSignedC_updateOracle_frame hBufHi rfl hTr7
      ((hS7U64 buf _ _ s6 (by omega) (by omega) (by omega) hS7Ix).trans hIxK)
      ((hS7U64 (buf + 8) _ _ s6 (by
        rw [hBOff 8 (by decide)]
        omega)
        (by
          rw [hBOff 8 (by decide)]
          omega) (by omega) hS7Ix).trans hIxM)
      ((hS7U64 (buf + 16) _ _ s6 (by
        rw [hBOff 16 (by decide)]
        omega)
        (by
          rw [hBOff 16 (by decide)]
          omega) (by omega) hS7Ix).trans hMl6)
      ((hS7U64 (buf + 24) _ _ s6 (by
        rw [hBOff 24 (by decide)]
        omega)
        (by
          rw [hBOff 24 (by decide)]
          omega) (by omega) hS7Ix).trans hDp6)
      ((hS7U64 (buf + 32) _ _ s6 (by
        rw [hBOff 32 (by decide)]
        omega)
        (by
          rw [hBOff 32 (by decide)]
          omega) (by omega) hS7Ix).trans hDl6)
      ((hS7U64 (buf + 40) _ _ s2 (by omega) (by omega) (by omega) hS7M0).trans hM0K)
      (by
        rw [hB56Eq]
        have hP64 : (buf + 56 + 8).toNat = buf.toNat + 64 := by
          rw [u64_add_toNat_noWrap (by omega), hB56, h8]
        exact (hS7M1 (buf + 56 + 8) (by omega) (by omega)).trans hM1W)
      ((hS7U64 (buf + 72 + 8) _ _ s4
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h8]
          omega)
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h8]
          omega) (by omega) hS7I0).trans hL0)
      (((hS7U64 (buf + 72 + 16) _ _ s4
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h16]
          omega)
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h16]
          omega) (by omega) hS7I0).trans hD0).trans
        (hS3DL.trans hMktDL7.symm))
      ((hS7U64 (buf + 72 + 24) _ _ s4
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h24]
          omega)
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h24]
          omega) (by omega) hS7I0).trans hP0)
      ((hS7U64 (buf + 72 + 32) _ _ s4
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h32]
          omega)
        (by
          rw [u64_add_toNat_noWrap (by omega), hB72, h32]
          omega) (by omega) hS7I0).trans hO0)
      ((hS7U64 (buf + 128) _ _ s5 (by omega) (by omega) (by omega) hS7I1).trans hI1K)
      hMktAcc (hMktDL7 ▸ hMktNW) hKeyNe7 hCall hRc0
  clear hOk hGrouped hCall hPay hM1 hM2 hI1 hI2 hIx hSd hReqRc hSeedsOk hAssoc hBufEq hBufN0 hBufN hSpLo hSpHi hStAcc
  have hUStack : ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat →
      ¬ (buf.toNat + 88 ≤ x.toNat ∧ x.toNat < buf.toNat + 96) →
      u.mem x = s7.mem x := fun x hx hNot =>
    hUFrame x hNot (fun hIn => by omega)
  have hUAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧
         x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
           MAX_PERMITTED_DATA_INCREASE.toNat) →
      u.mem x = s.mem x := fun x hx hNot =>
    (hUFrame x (fun hB => by omega) (hMktDL7 ▸ hNot)).trans (hS7Acc x hx)
  have hUKeys : ∀ x : UInt64,
      ((mkt.toNat + 8 ≤ x.toNat ∧ x.toNat < mkt.toNat + 40) ∨
       (percProg.toNat + 8 ≤ x.toNat ∧ x.toNat < percProg.toNat + 40) ∨
       (pda.toNat + 8 ≤ x.toNat ∧ x.toNat < pda.toNat + 40) ∨
       (seedAcct.toNat + 8 ≤ x.toNat ∧ x.toNat < seedAcct.toNat + 40)) →
      u.mem x = s.mem x := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hUAcc x (by omega) (by omega)
    · exact hUAcc x (by omega) (hPercDisj x h1 h2)
    · exact hUAcc x (by omega) (hPdaDisj x h1 h2)
    · exact hUAcc x (by omega) (hSeedDisj x h1 h2)
  refine ⟨inv, fun post hPTr hPStack hPKeys => ?_, hInvDP, hBufHi, hUAcc⟩
  exact updateOracleCpi_post_bound hBufHi hMktNW hPdaNW hPercAcc hPercNW hSeedNW hTagLen
    (hPTr.trans hTrU) hInvPK hInvMP hInvML hInvDP hInvDL (hInvSP.trans hSgEq) hInvSL
    (fun x hx hNot => (hPStack x hx).trans (hUStack x hx hNot))
    (fun x hx => (hPKeys x hx).trans (hUKeys x hx))
    hS7M0 hS7M1 hS7Pay
    hOp1 hNP1 hFS1 hFE1 hM0K hM0W hM0S hM1K hM1W hM1S
    hSdPtr hSdCnt hSd0P hSd0L hSd0B hSd1P hSd1L hSd2P hSd2B hSd2L

theorem oa_invokeOracleUpdate_bound
    {adp mkt oracPda percProg : AccountView} {newP fundE6 : UInt64} {fundSign : UInt8}
    {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ oracPda.toNat) (hPdaNW : oracPda.toNat + 40 ≤ 2 ^ 64)
    (hPercAcc : ACC_MEM_LO.toNat ≤ percProg.toNat) (hPercNW : percProg.toNat + 40 ≤ 2 ^ 64)
    (hAdpAcc : ACC_MEM_LO.toNat ≤ adp.toNat) (hAdpNW : adp.toNat + 96 ≤ 2 ^ 64)
    (hPercDisj : ∀ x : UInt64, percProg.toNat + 8 ≤ x.toNat → x.toNat < percProg.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hPdaDisj : ∀ x : UInt64, oracPda.toNat + 8 ≤ x.toNat → x.toNat < oracPda.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hAdpDisj : ∀ x : UInt64, adp.toNat + 8 ≤ x.toNat → x.toNat < adp.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hKeyNe : readPubkey s (keyPtr oracPda) ≠ readPubkey s (keyPtr mkt))
    (hOk : invokeOracleUpdate adp mkt oracPda percProg newP fundSign fundE6 s = .ok () u) :
    ∃ inv,
      (∀ post : SvmState,
        post.cpiTrace = u.cpiTrace →
        (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = u.mem x) →
        (∀ x : UInt64,
          ((mkt.toNat + 8 ≤ x.toNat ∧ x.toNat < mkt.toNat + 40) ∨
           (percProg.toNat + 8 ≤ x.toNat ∧ x.toNat < percProg.toNat + 40) ∨
           (oracPda.toNat + 8 ≤ x.toNat ∧ x.toNat < oracPda.toNat + 40) ∨
           (adp.toNat + 8 ≤ x.toNat ∧ x.toNat < adp.toNat + 40)) →
          post.mem x = u.mem x) →
        UpdateOracleCpiBound post inv (readPubkey s (keyPtr percProg)) (readPubkey s (keyPtr mkt))
          (readPubkey s (keyPtr oracPda)) (readPubkey s (keyPtr adp))
          [0x6F, 0x72, 0x61, 0x63] (s.readU8 (dataPtr adp + AdpOff.pdaBump)) ∧
        post.readU64 (inv.dataPtr + 1) = newP ∧
        post.readU8 (inv.dataPtr + 9) = fundSign ∧
        post.readU64 (inv.dataPtr + 10) = fundE6) ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (mkt.toNat + 40 ≤ x.toNat ∧
           x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
             MAX_PERMITTED_DATA_INCREASE.toNat) →
        u.mem x = s.mem x) := by
  have hBufN : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSbuf : ((s.stackSp - 280) + 208).toNat = (s.stackSp - 280).toNat + 208 := by
    have h208 : (208 : UInt64).toNat = 208 := rfl
    rw [u64_add_toNat_noWrap (by omega), h208]
  have hBumpPtr : (dataPtr adp + AdpOff.pdaBump).toNat = adp.toNat + 92 := by
    have hD := dataPtr_toNat_of_lt (a := adp) (by omega)
    have h4 : AdpOff.pdaBump.toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), hD, h4]
  have hSeedsOk : ∀ s6 signersArr s7,
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s6.mem x = s.mem x) →
      (do
        let bump ← loadU8 (dataPtr adp) AdpOff.pdaBump
        writeOracPdaSeeds ((s.stackSp - 280) + 208) (keyPtr adp) bump) s6 = .ok signersArr s7 →
      let buf := s.stackSp - 280
      let sbuf := buf + 208
      signersArr = sbuf + 56 ∧ s7.cpiTrace = s6.cpiTrace ∧
      (∀ x : UInt64, x.toNat < buf.toNat + 208 ∨ buf.toNat + 280 ≤ x.toNat → s7.mem x = s6.mem x) ∧
      s7.readU64 (sbuf + 56) = sbuf + 8 ∧ s7.readU64 (sbuf + 56 + 8) = 3 ∧
      s7.readU64 (sbuf + 8) = sbuf ∧
      s7.readU64 (sbuf + 8 + 8) = ([0x6F, 0x72, 0x61, 0x63] : List UInt8).length.toUInt64 ∧
      (∀ i (hi : i < ([0x6F, 0x72, 0x61, 0x63] : List UInt8).length),
        s7.readU8 (sbuf + i.toUInt64) = ([0x6F, 0x72, 0x61, 0x63] : List UInt8)[i]'hi) ∧
      s7.readU64 (sbuf + 8 + 16) = keyPtr adp ∧ s7.readU64 (sbuf + 8 + 24) = 32 ∧
      s7.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧
      s7.readU8 (sbuf + 4) = s.readU8 (dataPtr adp + AdpOff.pdaBump) ∧
      s7.readU64 (sbuf + 8 + 40) = 1 := by
    intro s6 signersArr s7 hS6Acc hS
    obtain ⟨bump, s6', hLd, hW⟩ := SymExec.step_bind hS
    obtain ⟨rfl, hS6'⟩ := (loadU8_ok_iff ..).mp hLd
    subst s6'
    have hBumpEq : s6.readU8 (dataPtr adp + AdpOff.pdaBump) = s.readU8 (dataPtr adp + AdpOff.pdaBump) :=
      hS6Acc (dataPtr adp + AdpOff.pdaBump) (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      writeOracPdaSeeds_ok (by omega) hW
    exact ⟨h1, h2, fun x hx => h3 x (by omega), h4, h5, h6, h7, h8, h9, h10, h11, h12.trans hBumpEq, h13⟩
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  unfold invokeOracleUpdate at hOk
  exact updateOracleCpi_full_bound
    (seedAcct := adp) (tagBytes := [0x6F, 0x72, 0x61, 0x63])
    (bump := s.readU8 (dataPtr adp + AdpOff.pdaBump))
    (seedsFn := fun sbuf => do
      let bump ← loadU8 (dataPtr adp) AdpOff.pdaBump
      writeOracPdaSeeds sbuf (keyPtr adp) bump)
    hSpLo hSpHi hTr0 hMktAcc hMktNW hPdaAcc hPdaNW hPercAcc hPercNW hAdpAcc (by omega)
    hPercDisj hPdaDisj hAdpDisj hKeyNe (by decide) hSeedsOk (by simpa only [hAssoc] using hOk)

theorem ewo_cpiUpdateOracle_bound
    {cfg mkt ewoPda percProg : AccountView} {nextMark : UInt64} {bump : UInt8}
    {s u : SvmState}
    (hSpLo : 280 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTr0 : s.cpiTrace = [])
    (hMktAcc : ACC_MEM_LO.toNat ≤ mkt.toNat)
    (hMktNW : mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64)
    (hPdaAcc : ACC_MEM_LO.toNat ≤ ewoPda.toNat) (hPdaNW : ewoPda.toNat + 40 ≤ 2 ^ 64)
    (hPercAcc : ACC_MEM_LO.toNat ≤ percProg.toNat) (hPercNW : percProg.toNat + 40 ≤ 2 ^ 64)
    (hCfgAcc : ACC_MEM_LO.toNat ≤ cfg.toNat) (hCfgNW : cfg.toNat + 40 ≤ 2 ^ 64)
    (hPercDisj : ∀ x : UInt64, percProg.toNat + 8 ≤ x.toNat → x.toNat < percProg.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hPdaDisj : ∀ x : UInt64, ewoPda.toNat + 8 ≤ x.toNat → x.toNat < ewoPda.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hCfgDisj : ∀ x : UInt64, cfg.toNat + 8 ≤ x.toNat → x.toNat < cfg.toNat + 40 →
      ¬ (mkt.toNat + 40 ≤ x.toNat ∧ x.toNat < mkt.toNat + 88 +
        (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat))
    (hKeyNe : readPubkey s (keyPtr ewoPda) ≠ readPubkey s (keyPtr mkt))
    (hOk : cpiUpdateOracle cfg mkt ewoPda percProg nextMark bump s = .ok () u) :
    ∃ inv,
      (∀ post : SvmState,
        post.cpiTrace = u.cpiTrace →
        (∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → post.mem x = u.mem x) →
        (∀ x : UInt64,
          ((mkt.toNat + 8 ≤ x.toNat ∧ x.toNat < mkt.toNat + 40) ∨
           (percProg.toNat + 8 ≤ x.toNat ∧ x.toNat < percProg.toNat + 40) ∨
           (ewoPda.toNat + 8 ≤ x.toNat ∧ x.toNat < ewoPda.toNat + 40) ∨
           (cfg.toNat + 8 ≤ x.toNat ∧ x.toNat < cfg.toNat + 40)) →
          post.mem x = u.mem x) →
        UpdateOracleCpiBound post inv (readPubkey s (keyPtr percProg)) (readPubkey s (keyPtr mkt))
          (readPubkey s (keyPtr ewoPda)) (readPubkey s (keyPtr cfg))
          [0x65, 0x77, 0x6F] bump ∧
        post.readU64 (inv.dataPtr + 1) = nextMark ∧
        post.readU8 (inv.dataPtr + 9) = 0 ∧
        post.readU64 (inv.dataPtr + 10) = 0) ∧
      inv.dataPtr = (s.stackSp - 280) + 184 ∧
      (s.stackSp - 280).toNat + 280 ≤ ACC_MEM_LO.toNat ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (mkt.toNat + 40 ≤ x.toNat ∧
           x.toNat < mkt.toNat + 88 + (s.readU64 (mkt + ABI.accDataLenOffset)).toNat +
             MAX_PERMITTED_DATA_INCREASE.toNat) →
        u.mem x = s.mem x) := by
  have hBufN : (s.stackSp - 280).toNat = s.stackSp.toNat - 280 :=
    UInt64.toNat_sub_of_le s.stackSp 280 (UInt64.le_iff_toNat_le.mpr hSpLo)
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAccBound : ACC_MEM_LO.toNat ≤ 2 ^ 64 := by decide
  have hSbuf : ((s.stackSp - 280) + 208).toNat = (s.stackSp - 280).toNat + 208 := by
    have h208 : (208 : UInt64).toNat = 208 := rfl
    rw [u64_add_toNat_noWrap (by omega), h208]
  have hSeedsOk : ∀ s6 signersArr s7,
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s6.mem x = s.mem x) →
      writeEwoPdaSeeds ((s.stackSp - 280) + 208) (keyPtr cfg) bump s6 = .ok signersArr s7 →
      let buf := s.stackSp - 280
      let sbuf := buf + 208
      signersArr = sbuf + 56 ∧ s7.cpiTrace = s6.cpiTrace ∧
      (∀ x : UInt64, x.toNat < buf.toNat + 208 ∨ buf.toNat + 280 ≤ x.toNat → s7.mem x = s6.mem x) ∧
      s7.readU64 (sbuf + 56) = sbuf + 8 ∧ s7.readU64 (sbuf + 56 + 8) = 3 ∧
      s7.readU64 (sbuf + 8) = sbuf ∧
      s7.readU64 (sbuf + 8 + 8) = ([0x65, 0x77, 0x6F] : List UInt8).length.toUInt64 ∧
      (∀ i (hi : i < ([0x65, 0x77, 0x6F] : List UInt8).length),
        s7.readU8 (sbuf + i.toUInt64) = ([0x65, 0x77, 0x6F] : List UInt8)[i]'hi) ∧
      s7.readU64 (sbuf + 8 + 16) = keyPtr cfg ∧ s7.readU64 (sbuf + 8 + 24) = 32 ∧
      s7.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧ s7.readU8 (sbuf + 4) = bump ∧
      s7.readU64 (sbuf + 8 + 40) = 1 := by
    intro s6 signersArr s7 _ hW
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
      writeEwoPdaSeeds_ok (by omega) hW
    exact ⟨h1, h2, fun x hx => h3 x (by omega), h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
      ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
    intro _ _ _ m f g
    funext st
    cases hM : m st with
    | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
    | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
  unfold cpiUpdateOracle at hOk
  exact updateOracleCpi_full_bound
    (seedAcct := cfg) (tagBytes := [0x65, 0x77, 0x6F]) (bump := bump)
    (seedsFn := fun sbuf => writeEwoPdaSeeds sbuf (keyPtr cfg) bump)
    hSpLo hSpHi hTr0 hMktAcc hMktNW hPdaAcc hPdaNW hPercAcc hPercNW hCfgAcc hCfgNW
    hPercDisj hPdaDisj hCfgDisj hKeyNe (by decide) hSeedsOk (by simpa only [hAssoc] using hOk)

end Percolator.Oracles.Proofs
