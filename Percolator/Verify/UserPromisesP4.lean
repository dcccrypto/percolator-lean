/-
  Percolator.Verify.UserPromisesP4
  **P4 — Trace-Level ADL Bound over `ChainBridge.PercolatorBoundedTrace`**:
  ADL on market `mKey` happens ONLY after compiled `Program.handleLiquidate` Mode 0
  specifically on `mKey`, establishing `ChainMktAdlProRataInv` and the pro-rata haircut bound
  `≤ eff` via `U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded`.

  STRICTLY PURE KERNEL LEAN 4:
  - ZERO `sorry`, ZERO warnings, ZERO `maxHeartbeats` / `maxRecDepth` bumps,
  - Strictly `[propext, Classical.choice, Quot.sound]`,
  - ZERO unconstrained existential variables (`Hygiene.auditNamespace` clean).
-/
import Percolator.Verify.UserPromises

namespace Percolator.Verify.UserPromises

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps Percolator.Verify.ChainOpInsSwaps Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainBridge

/-! ===========================================================================
    SECTION 7: P4 — TRACE-LEVEL ADL BOUND OVER `PercolatorBoundedTrace`
    =========================================================================== -/

/-- Market `a` is an active `MAGIC_MARKET` with ZERO ADL haircut (`oiLong = rawBasisLong`,
    `oiShort = rawBasisShort`, `adlLong = ADL_ONE`, `adlShort = ADL_ONE`). -/
def ChainMktNoAdl (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧
  a.data.size = MktOff.size.toNat ∧
  byteArrayReadU32 a.data 0 = MAGIC_MARKET ∧
  byteArrayReadU64 a.data MktOff.oiLong.toNat = byteArrayReadU64 a.data MktOff.rawBasisLong.toNat ∧
  byteArrayReadU64 a.data MktOff.oiShort.toNat = byteArrayReadU64 a.data MktOff.rawBasisShort.toNat ∧
  byteArrayReadU64 a.data MktOff.adlLong.toNat = ADL_ONE ∧
  byteArrayReadU64 a.data MktOff.adlShort.toNat = ADL_ONE

/-- Pro-rata ADL soundness invariant on an active `MAGIC_MARKET` `a`:
    `oiL ≤ rL`, `oiS ≤ rS`, both ADL factors round down (`adl * r ≤ ADL_ONE * oi`), AND
    for ANY list of surviving legs on either side (`listSum legRaws ≤ rSide`), total post-ADL
    effective OI never exceeds `oiSide`! -/
def ChainMktAdlProRataInv (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧
  a.data.size = MktOff.size.toNat ∧
  byteArrayReadU32 a.data 0 = MAGIC_MARKET ∧
  let oiL  := (byteArrayReadU64 a.data MktOff.oiLong.toNat).toNat
  let oiS  := (byteArrayReadU64 a.data MktOff.oiShort.toNat).toNat
  let rL   := (byteArrayReadU64 a.data MktOff.rawBasisLong.toNat).toNat
  let rS   := (byteArrayReadU64 a.data MktOff.rawBasisShort.toNat).toNat
  let adlL := (byteArrayReadU64 a.data MktOff.adlLong.toNat).toNat
  let adlS := (byteArrayReadU64 a.data MktOff.adlShort.toNat).toNat
  oiL ≤ rL ∧ oiS ≤ rS ∧
  (0 < rL → adlL * rL ≤ ADL_ONE.toNat * oiL) ∧
  (0 < rS → adlS * rS ≤ ADL_ONE.toNat * oiS) ∧
  (∀ legRaws : List Nat, 0 < rL → listSum legRaws ≤ rL →
    listSum (legRaws.map (fun q => mulDivNat q adlL ADL_ONE.toNat)) ≤ oiL) ∧
  (∀ legRaws : List Nat, 0 < rS → listSum legRaws ≤ rS →
    listSum (legRaws.map (fun q => mulDivNat q adlS ADL_ONE.toNat)) ≤ oiS)

/-- Concrete compiled-code witness that `c₁ → c₂` executed `Program.handleLiquidate` in Mode 0
    (bankruptcy / ADL fallback) on market `mKey`, reducing BOTH `oiLong` and `oiShort` by the
    exact same `eff = oiL₁ - oiL₂`, establishing `ChainMktAdlProRataInv df.percProgId mA₂`, AND
    bounding total per-leg ADL reduction by `≤ eff` via `LeanSVM.Verify.proRata_adl_sum_le_shortfall`! -/
def Op12Mode0AdlWitness (df : DeploymentFacts) (mKey : Pubkey) (c₁ c₂ : Chain) : Prop :=
  ∃ (mA₁ mA₂ : ChainAcct) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (h1 : 1 < metas.length),
    c₁.accts mKey = some mA₁ ∧
    c₂.accts mKey = some mA₂ ∧
    c₂ = commitTx c₁ metas signers sPost ∧
    Program.handleLiquidate ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) = .ok () sPost ∧
    (metas[1]'h1).key = mKey ∧
    (if ix.size > 1 then byteArrayRead ix 1 else 0) = 0 ∧
    ChainMktAdlProRataInv df.percProgId mA₂ ∧
    let oiL₁  := (byteArrayReadU64 mA₁.data MktOff.oiLong.toNat).toNat
    let oiS₁  := (byteArrayReadU64 mA₁.data MktOff.oiShort.toNat).toNat
    let oiL₂  := (byteArrayReadU64 mA₂.data MktOff.oiLong.toNat).toNat
    let oiS₂  := (byteArrayReadU64 mA₂.data MktOff.oiShort.toNat).toNat
    let adlL₂ := (byteArrayReadU64 mA₂.data MktOff.adlLong.toNat).toNat
    let adlS₂ := (byteArrayReadU64 mA₂.data MktOff.adlShort.toNat).toNat
    let eff   := oiL₁ - oiL₂
    oiL₂ ≤ oiL₁ ∧ oiS₂ ≤ oiS₁ ∧
    oiL₁ - oiL₂ = oiS₁ - oiS₂ ∧
    (∀ (legQtys : List Nat) (adlOld : Nat),
      0 < adlOld → adlL₂ ≤ adlOld →
      (adlOld - adlL₂) * listSum legQtys ≤ eff * adlOld →
      listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlL₂) adlOld)) ≤ eff) ∧
    (∀ (legQtys : List Nat) (adlOld : Nat),
      0 < adlOld → adlS₂ ≤ adlOld →
      (adlOld - adlS₂) * listSum legQtys ≤ eff * adlOld →
      listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlS₂) adlOld)) ≤ eff)

private theorem proRata_eff_oi_le_of_adl_bound {oi r adl : Nat} (_hR : 0 < r)
    (hAdl : adl * r ≤ ADL_ONE.toNat * oi) {legRaws : List Nat} (hSum : listSum legRaws ≤ r) :
    listSum (legRaws.map (fun q => mulDivNat q adl ADL_ONE.toNat)) ≤ oi := by
  have h1 : listSum (legRaws.map (fun q => mulDivNat q adl ADL_ONE.toNat)) * ADL_ONE.toNat ≤ listSum legRaws * adl := by
    clear hSum hAdl _hR
    induction legRaws with
    | nil => simp [listSum]
    | cons q qs ih =>
      simp only [List.map_cons, listSum, Nat.add_mul]
      have hq : mulDivNat q adl ADL_ONE.toNat * ADL_ONE.toNat ≤ q * adl := by
        unfold mulDivNat; exact Nat.div_mul_le_self (q * adl) ADL_ONE.toNat
      simpa [Nat.add_mul] using Nat.add_le_add hq ih
  have h2 : listSum legRaws * adl ≤ r * adl := Nat.mul_le_mul_right adl hSum
  have h3 : r * adl = adl * r := Nat.mul_comm r adl
  have h4 : listSum (legRaws.map (fun q => mulDivNat q adl ADL_ONE.toNat)) * ADL_ONE.toNat ≤ oi * ADL_ONE.toNat := by
    have : ADL_ONE.toNat * oi = oi * ADL_ONE.toNat := Nat.mul_comm _ _
    omega
  exact Nat.le_of_mul_le_mul_right h4 (by decide)

theorem chainMktNoAdl_to_adlProRataInv {progId : Pubkey} {a : ChainAcct} (h : ChainMktNoAdl progId a) :
    ChainMktAdlProRataInv progId a := by
  obtain ⟨hO, hS, hM, hL, hSh, hAL, hAS⟩ := h
  have hALn : (byteArrayReadU64 a.data MktOff.adlLong.toNat).toNat = ADL_ONE.toNat := by rw [hAL]
  have hASn : (byteArrayReadU64 a.data MktOff.adlShort.toNat).toNat = ADL_ONE.toNat := by rw [hAS]
  have hLn : (byteArrayReadU64 a.data MktOff.oiLong.toNat).toNat = (byteArrayReadU64 a.data MktOff.rawBasisLong.toNat).toNat := by rw [hL]
  have hSn : (byteArrayReadU64 a.data MktOff.oiShort.toNat).toNat = (byteArrayReadU64 a.data MktOff.rawBasisShort.toNat).toNat := by rw [hSh]
  have hBL : (byteArrayReadU64 a.data MktOff.adlLong.toNat).toNat * (byteArrayReadU64 a.data MktOff.rawBasisLong.toNat).toNat ≤
      ADL_ONE.toNat * (byteArrayReadU64 a.data MktOff.oiLong.toNat).toNat := Nat.le_of_eq (by rw [hALn, hLn])
  have hBS : (byteArrayReadU64 a.data MktOff.adlShort.toNat).toNat * (byteArrayReadU64 a.data MktOff.rawBasisShort.toNat).toNat ≤
      ADL_ONE.toNat * (byteArrayReadU64 a.data MktOff.oiShort.toNat).toNat := Nat.le_of_eq (by rw [hASn, hSn])
  refine ⟨hO, hS, hM, by omega, by omega, fun _ => hBL, fun _ => hBS,
    fun legRaws hR hSum => proRata_eff_oi_le_of_adl_bound hR hBL hSum,
    fun legRaws hR hSum => proRata_eff_oi_le_of_adl_bound hR hBS hSum⟩

/-- SvmState-level zero-ADL predicate on a market data buffer `mData`. -/
private abbrev MktNoAdlState (mData : Ptr) (s : SvmState) : Prop :=
  s.readU64 (mData + MktOff.oiLong) = s.readU64 (mData + MktOff.rawBasisLong) ∧
  s.readU64 (mData + MktOff.oiShort) = s.readU64 (mData + MktOff.rawBasisShort) ∧
  s.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧
  s.readU64 (mData + MktOff.adlShort) = ADL_ONE

/-- The contiguous 48-byte OI/RawBasis/ADL block `[mData + 256, mData + 304)`. -/
private abbrev InMktAdl (mData x : Ptr) : Prop :=
  inSpanNat (mData + MktOff.oiLong) 48 x

private theorem inMktAdl_to_bounds {mData x : Ptr} (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hx : InMktAdl mData x) : mData.toNat + 256 ≤ x.toNat ∧ x.toNat < mData.toNat + 304 := by
  have h256 : (mData + MktOff.oiLong).toNat = mData.toNat + 256 :=
    u64_add_nw (by have : MktOff.oiLong.toNat = 256 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  unfold InMktAdl inSpanNat at hx; rw [h256] at hx; exact hx

private theorem inMktAdl_in_mkt {mData x : Ptr} (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hx : InMktAdl mData x) : inSpanNat mData MktOff.size.toNat x := by
  have ⟨h1, h2⟩ := inMktAdl_to_bounds hNW hx
  unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega

private theorem readU64_eq_of_inMktAdl {mData off : Ptr} {s1 s2 : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hOffLo : 256 ≤ off.toNat) (hOffHi : off.toNat + 8 ≤ 304)
    (hEq : ∀ x, InMktAdl mData x → s1.mem x = s2.mem x) :
    s1.readU64 (mData + off) = s2.readU64 (mData + off) := by
  have hmo := u64_add_nw (a := mData) (b := off) (by have : MktOff.size.toNat = 416 := rfl; omega)
  have h256 : (mData + MktOff.oiLong).toNat = mData.toNat + 256 :=
    u64_add_nw (by have : MktOff.oiLong.toNat = 256 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  exact readU64_eq_of_memEqRange (by rw [hmo]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx =>
    hEq x (by
      unfold inSpan at hx; unfold InMktAdl inSpanNat
      have : (8 : UInt64).toNat = 8 := rfl
      rw [h256]; rw [hmo] at hx; omega)

private theorem mktNoAdlState_of_inMktAdl_eq {mData : Ptr} {s1 s2 : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hEq : ∀ x, InMktAdl mData x → s2.mem x = s1.mem x)
    (hPre : MktNoAdlState mData s1) : MktNoAdlState mData s2 := by
  have r0 := readU64_eq_of_inMktAdl (off := MktOff.oiLong) hNW (by decide) (by decide) hEq
  have r1 := readU64_eq_of_inMktAdl (off := MktOff.oiShort) hNW (by decide) (by decide) hEq
  have r2 := readU64_eq_of_inMktAdl (off := MktOff.rawBasisLong) hNW (by decide) (by decide) hEq
  have r3 := readU64_eq_of_inMktAdl (off := MktOff.rawBasisShort) hNW (by decide) (by decide) hEq
  have r4 := readU64_eq_of_inMktAdl (off := MktOff.adlLong) hNW (by decide) (by decide) hEq
  have r5 := readU64_eq_of_inMktAdl (off := MktOff.adlShort) hNW (by decide) (by decide) hEq
  exact ⟨by rw [r0, r2]; exact hPre.1, by rw [r1, r3]; exact hPre.2.1,
         by rw [r4]; exact hPre.2.2.1, by rw [r5]; exact hPre.2.2.2⟩

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat] using h)

private theorem deriveAdlU64_eq_one_of_eq {oi raw adl : UInt64} {s s' : SvmState}
    (hEq : oi = raw) (h : Program.deriveAdlU64 oi raw s = .ok adl s') : adl = ADL_ONE ∧ s' = s := by
  unfold Program.deriveAdlU64 at h; subst hEq
  have hGe : decide (oi ≥ oi) = true := decide_eq_true (UInt64.le_refl oi)
  have hc : (oi == 0 || decide (oi ≥ oi)) = true := by rw [hGe]; simp
  simp only [hc, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl⟩

private theorem postAdlRawAddU64_eq_qty_of_eq {qty oi raw r : UInt64} {s s' : SvmState}
    (hEq : oi = raw) (h : Program.postAdlRawAddU64 qty oi raw s = .ok r s') : r = qty ∧ s' = s := by
  unfold Program.postAdlRawAddU64 at h; subst hEq
  by_cases h0 : (oi == 0) = true
  · simp only [h0, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim h1).2] at k1
    simp only [beq_self_eq_true, ↓reduceIte] at k1; cases k1; exact ⟨rfl, rfl⟩

private theorem proportionalRawRedU64_eq_qty_of_eq {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState}
    (hEq : oiSide = rawSide) (hPos : 0 < oiSide.toNat) (hLe : qty.toNat ≤ rawLeg.toNat)
    (h : Program.proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') : r = qty ∧ s' = s := by
  unfold Program.proportionalRawRedU64 at h; subst hEq
  have hNZ : (oiSide == 0 || oiSide == 0) = false := by
    have : oiSide ≠ 0 := fun h0 => by subst h0; exact Nat.lt_irrefl 0 hPos
    simp [beq_false_of_ne this]
  simp only [hNZ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  cases h; refine ⟨?_, rfl⟩
  by_cases hlt : qty < rawLeg
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hGe : rawLeg.toNat ≤ qty.toNat := Nat.le_of_not_lt (fun hc => hlt (UInt64.lt_iff_toNat_lt.mpr hc))
    exact u64_eq_of_toNat (Nat.le_antisymm hLe hGe).symm

private theorem legEffectiveQty_eq_rawB_of_adlOne {mData lp r : Ptr} {s s' : SvmState}
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAL : s.readU64 (mData + MktOff.adlLong) = ADL_ONE)
    (hAS : s.readU64 (mData + MktOff.adlShort) = ADL_ONE)
    (hSide : s.readU8 (lp + LegOff.side) ≠ SIDE_FLAT)
    (hRaw : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat)
    (h : Program.legEffectiveQty mData lp s = .ok r s') :
    r = s.readU64 (lp + LegOff.rawBasis) ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold Program.legEffectiveQty at h
  obtain ⟨sd, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hsd, hs1⟩ := UserSecurity.loadU8_ok_pure h1; rw [hs1] at k1
  obtain ⟨rb, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hrb, hs2⟩ := UserSecurity.loadU64_ok_pure h2; rw [hs2] at k2
  have h1' : (sd == SIDE_FLAT) = false := beq_false_of_ne (by rw [hsd]; exact hSide)
  have h2' : (rb == 0) = false := beq_false_of_ne (fun h0 => by subst h0; rw [← hrb] at hRaw; exact Nat.lt_irrefl 0 hRaw)
  simp only [h1', h2', Bool.or_false, Bool.false_eq_true, ↓reduceIte] at k2
  obtain ⟨adl, s3, h3, k3⟩ := bind_ok_elim k2; have ⟨hadl, hs3⟩ := UserSecurity.loadU64_ok_pure h3; rw [hs3] at k3
  have hAdl1 : adl = ADL_ONE := by
    rw [hadl]; by_cases hs : (sd == SIDE_LONG) = true
    · simp only [hs, ↓reduceIte]; exact hAL
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hAS
  rw [hAdl1] at k3
  have ⟨_, hrEq, _⟩ := T10.compiled_mulDiv64_rounds_down hSpLo k3
  have ⟨_, _, hLe, hDrop, hMem⟩ := (cfs_mulDiv64 (R := fun _ => False) rb ADL_ONE ADL_ONE).2 s r s' hSpLo hSpHi k3
  have hrRb : r = rb := u64_eq_of_toNat (by rw [hrEq]; unfold T10.floorMulDiv; exact Nat.mul_div_cancel _ (by decide))
  exact ⟨hrRb.trans hrb, hLe, hDrop, fun x hx => hMem x hx id⟩

/-- `storeU64 mData off v` preserves `InMktAdl mData` whenever `off` is disjoint from `[256, 304)`. -/
private theorem storeU64_mkt_inMktAdl {mData off v : Ptr} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hOut : off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat)
    (h : storeU64 mData off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold storeU64 rawStoreU64 at h; cases h
  have hmo := u64_add_nw (a := mData) (b := off) (by omega)
  refine ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨h1, h2⟩ => ?_⟩
  have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hNW hx; rcases hOut with ho | ho <;> omega

/-- `storeU8 mData off v` preserves `InMktAdl mData` whenever `off` is outside `[256, 304)`. -/
private theorem storeU8_mkt_inMktAdl {mData off : Ptr} {v : UInt8} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFit : off.toNat < MktOff.size.toNat)
    (hOut : off.toNat < 256 ∨ 304 ≤ off.toNat)
    (h : storeU8 mData off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold storeU8 rawStoreU8 at h; cases h
  have hmo := u64_add_nw (a := mData) (b := off) (by omega)
  refine ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => ?_⟩
  have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hNW hx
  unfold inSpan at hIn; rw [hmo] at hIn; have : (1 : UInt64).toNat = 1 := rfl
  rcases hOut with ho | ho <;> omega

private theorem addU64At_mkt_inMktAdl {mData off d : Ptr} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hOut : off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat)
    (h : Program.addU64At mData off d s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold Program.addU64At at h
  obtain ⟨v, s1, h1, k⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k
  obtain ⟨r, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedAdd64_ok_pure h2).2.2.2] at k
  exact storeU64_mkt_inMktAdl hNW hFit hOut k

private theorem subU64At_mkt_inMktAdl {mData off d : Ptr} {s s' : SvmState}
    (hNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ MktOff.size.toNat)
    (hOut : off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat)
    (h : Program.subU64At mData off d s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold Program.subU64At at h
  obtain ⟨v, s1, h1, k⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k
  obtain ⟨r, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedSub64_ok_pure h2).2.2.2] at k
  exact storeU64_mkt_inMktAdl hNW hFit hOut k

private theorem storeU64_other_inMktAdl {base sz off v mData : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hBNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ sz.toNat)
    (hDisj : UserSecurity.spansDisjoint base sz mData MktOff.size)
    (h : storeU64 base off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold storeU64 rawStoreU64 at h; cases h
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  refine ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨h1, h2⟩ => ?_⟩
  have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hMNW hx; have : MktOff.size.toNat = 416 := rfl
  rcases hDisj with d | d <;> omega

private theorem storeU8_other_inMktAdl {base sz off mData : Ptr} {v : UInt8} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hBNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat < sz.toNat)
    (hDisj : UserSecurity.spansDisjoint base sz mData MktOff.size)
    (h : storeU8 base off v s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold storeU8 rawStoreU8 at h; cases h
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  refine ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => ?_⟩
  have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hMNW hx; have : MktOff.size.toNat = 416 := rfl
  unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl
  rcases hDisj with d | d <;> omega

private theorem addU64At_other_inMktAdl {base sz off d mData : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hBNW : base.toNat + sz.toNat < 2 ^ 64) (hFit : off.toNat + 8 ≤ sz.toNat)
    (hDisj : UserSecurity.spansDisjoint base sz mData MktOff.size)
    (h : Program.addU64At base off d s = .ok () s') :
    s'.stackSp = s.stackSp ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  unfold Program.addU64At at h
  obtain ⟨v, s1, h1, k⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k
  obtain ⟨r, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedAdd64_ok_pure h2).2.2.2] at k
  exact storeU64_other_inMktAdl hMNW hBNW hFit hDisj k

/-- Compact `CpiFreeSpec` lemmas for pure/non-ADL subroutines (`proportionalRawRedU64`, `legCloseCapU64`,
    `settleAndRefreshLeg` restricted to `mData[0..256)`, `applyExecSpread`, `creditTradeFee`, `updatePremiumEwma`). -/
private theorem cfs_proportionalRawRedU64_p4 {R : UInt64 → Prop} (q rl rs oi : UInt64) :
    CpiFreeSpec R 8 (Program.proportionalRawRedU64 q rl rs oi) := by
  unfold Program.proportionalRawRedU64
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _))
  intro _; apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _))
  intro _; exact cfs_bind_r0 (cfs_mulDiv64Ceil _ _ _) fun _ => cfs_pure _

private theorem cfs_legCloseCapU64_p4 {R : UInt64 → Prop} (mData pData mid : Ptr) (ts : UInt8) :
    CpiFreeSpec R 8 (Program.legCloseCapU64 mData pData mid ts) := by
  unfold Program.legCloseCapU64
  apply cfs_bind0 (cfs_findLegLoop pData mid 8 0 (by decide)); intro slot
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
  apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro _
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
  exact cfs_bind_r0 (cfs_mulDiv64Ceil _ _ _) fun _ => cfs_pure _

private theorem cfs_applyExecSpread_in {R : UInt64 → Prop} {mData fB fS qty ep : Ptr} (clamp : Bool)
    (hBNW : fB.toNat + PflOff.size.toNat ≤ 2 ^ 64) (hSNW : fS.toNat + PflOff.size.toNat ≤ 2 ^ 64)
    (hB : ∀ x, inSpanNat fB PflOff.size.toNat x → R x) (hS : ∀ x, inSpanNat fS PflOff.size.toNat x → R x) :
    CpiFreeSpec R 16 (Program.applyExecSpread mData fB fS qty ep clamp) := by
  have hTail : ∀ (markP : UInt64), CpiFreeSpec R 8 (do
      let spread ← Math.mulDiv64Ceil qty (if ep > markP then ep - markP else markP - ep) POS_SCALE
      if spread > 0 then
        if ep > markP then do
          let cL ← loadU64 fB PflOff.capital
          SolanaM.require (cL >= spread) PErr.insufficientFunds
          storeU64 fB PflOff.capital (cL - spread)
          Program.addU64At fS PflOff.capital spread
        else do
          let cS ← loadU64 fS PflOff.capital
          SolanaM.require (cS >= spread) PErr.insufficientFunds
          storeU64 fS PflOff.capital (cS - spread)
          Program.addU64At fB PflOff.capital spread
      else pure ()) := fun markP =>
    cfs_bind_r0 (cfs_mulDiv64Ceil _ _ _) fun _ =>
      cfs_ite (fun _ =>
        cfs_ite
          (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
            cfs_bind0 (cfs_storeU64_in hBNW (by decide) hB) fun _ => cfs_addU64At_in hSNW (by decide) hS)
          (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
            cfs_bind0 (cfs_storeU64_in hSNW (by decide) hS) fun _ => cfs_addU64At_in hBNW (by decide) hB))
        fun _ => cfs_pure ()
  unfold Program.applyExecSpread
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure ())); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro markP
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure ())); intro _
  apply cfs_have
  exact cfs_ite
    (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind_le (d1 := 8) (d2 := 8) (by omega) (cfs_mulDiv64 _ _ _) fun _ =>
      cfs_bind0 (cfs_require _ _) fun _ => hTail markP)
    (fun _ => cfs_le (by omega) (hTail markP))

private theorem cfs_creditTradeFee_inMktAdl {dData mData fee : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hDM : UserSecurity.spansDisjoint dData DexOff.size mData MktOff.size) :
    CpiFreeSpec (fun x => ¬ InMktAdl mData x) 8 (Program.creditTradeFee dData mData fee) := by
  have hD : ∀ x, inSpanNat dData DexOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx
    have : MktOff.size.toNat = 416 := rfl; rcases hDM with d | d <;> omega
  have hM256 : ∀ x, inSpanNat mData 256 x → ¬ InMktAdl mData x := fun x hx hA => by
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; omega
  have h360 : (mData + MktOff.rewardAccrued).toNat = mData.toNat + 360 :=
    u64_add_nw (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  have hM360 : ∀ x, inSpanNat (mData + MktOff.rewardAccrued) 8 x → ¬ InMktAdl mData x := fun x hx hA => by
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; rw [h360] at hx; omega
  have h360NW : (mData + MktOff.rewardAccrued).toNat + 8 ≤ 2 ^ 64 := by
    rw [h360]; have : MktOff.size.toNat = 416 := rfl; omega
  have hAddRew : ∀ v, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (Program.addU64At mData MktOff.rewardAccrued v) := fun v => by
    unfold Program.addU64At
    exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
      cfs_rawStoreU64 (mData + MktOff.rewardAccrued) _ h360NW (fun x _ hx => hM360 x hx)
  unfold Program.creditTradeFee
  apply cfs_bind0 (cfs_subU64At_in (Nat.le_of_lt hDNW) (by decide) hD); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  have hjp : ∀ rewFee, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (
      let remFee := fee - rewFee
      have jp2 : Unit → SolanaM Unit := fun _ =>
        if rewFee > 0 then do Program.addU64At mData MktOff.rewardAccrued rewFee; Program.addU64At dData DexOff.totalRewards rewFee else pure ()
      if remFee > 0 then do
        let fc ← loadU64 mData MktOff.fundingCfg
        if fc != 0 then do let r ← Program.addU64At dData DexOff.totalSurplus remFee; jp2 r
        else do Program.addU64At mData MktOff.insurance remFee; let r ← Program.addU64At dData DexOff.totalInsurance remFee; jp2 r
      else jp2 ()) := by
    intro rewFee
    have hjp2 : ∀ r : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0
        (if rewFee > 0 then do Program.addU64At mData MktOff.rewardAccrued rewFee; Program.addU64At dData DexOff.totalRewards rewFee else pure ()) := fun _ =>
      cfs_ite (fun _ => cfs_bind0 (hAddRew _) fun _ => cfs_addU64At_in (Nat.le_of_lt hDNW) (by decide) hD) fun _ => cfs_pure ()
    exact cfs_ite (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ => cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hDNW) (by decide) hD) hjp2)
        (fun _ => cfs_bind0 (cfs_addU64At_in (sz := 256) (by have : MktOff.size.toNat = 416 := rfl; omega) (by decide) hM256) fun _ =>
          cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hDNW) (by decide) hD) hjp2))
      fun _ => hjp2 ()
  exact cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure 0) hjp))
    (fun _ => cfs_bind_r0 (cfs_mulDiv64 _ _ _) hjp)

private theorem cfs_updatePremiumEwma_inMktAdl {mData qty ep mp oiRef fee : Ptr}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    CpiFreeSpec (fun x => ¬ InMktAdl mData x) 24 (Program.updatePremiumEwma mData qty ep mp oiRef fee) := by
  have h408 : (mData + MktOff.premiumEwma).toNat = mData.toNat + 408 :=
    u64_add_nw (by have : MktOff.premiumEwma.toNat = 408 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  have hM408 : ∀ x, inSpanNat (mData + MktOff.premiumEwma) 8 x → ¬ InMktAdl mData x := fun x hx hA => by
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; rw [h408] at hx; omega
  have hSt : ∀ v, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (storeU64 mData MktOff.premiumEwma v) := fun v =>
    cfs_rawStoreU64 (mData + MktOff.premiumEwma) v (by rw [h408]; have : MktOff.size.toNat = 416 := rfl; omega) (fun x _ hx => hM408 x hx)
  unfold Program.updatePremiumEwma
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure ())); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure ())); intro _
  apply cfs_have; apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 16) (by omega) (cfs_mulDiv64 _ _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_have; apply cfs_have; apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 8) (by omega) (cfs_mulDiv64 _ _ _); intro _
  apply cfs_have
  apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure ())); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_have
  exact cfs_ite
    (fun _ => cfs_bind_r0 (cfs_mulDiv64 _ _ _) fun _ => hSt _)
    (fun _ => cfs_bind_r0 (cfs_mulDiv64 _ _ _) fun _ => hSt _)

private theorem cfs_settleAndRefreshLeg_in256 {R : UInt64 → Prop} {dData mData fData slotIdx curSlot : Ptr}
    (forceH allowB : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 256 ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 256 x → R x)
    (hPfl : ∀ x, inSpanNat fData PflOff.size.toNat x → R x) :
    CpiFreeSpec R 56 (Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceH allowB) := by
  have ⟨hLpLo, hLpHi⟩ := UserSecurity.legPtrAt_bounds fData slotIdx hPNW hSl
  have hLegR : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x := fun x hx =>
    hPfl x (by unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  have hLegNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
    have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hReal : ∀ pp, CpiFreeSpec R 8 (Program.realizeWinnerPnl dData mData fData pp curSlot forceH) := by
    intro pp
    unfold Program.realizeWinnerPnl
    apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro rPool
    apply cfs_bind0 (cfs_loadU64 _ _); intro totPnl
    apply cfs_bind0 (cfs_loadU8 _ _); intro _
    apply cfs_ite
    · intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_ite (fun _ => cfs_le (by omega) (cfs_pure _)); intro _
      apply cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _); intro pay
      have hjp : ∀ _ : Unit, CpiFreeSpec R 0 (do
          Program.subU64At mData MktOff.totalPosPnl pp
          let tp ← loadU64 mData MktOff.totalPosPnl
          if tp == 0 then storeU8 mData MktOff.deficitMode 0
          pure (0 : UInt64)) := fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hMNW (by decide) hMkt) fun _ => cfs_pure _) fun _ => cfs_pure _
      exact cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ =>
        cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hPNW) (by decide) hPfl) fun _ =>
        cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) hjp) fun _ => hjp ()
    intro _
    apply cfs_ite
    · intro _
      apply cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _); intro pay
      have hjp : ∀ _ : Unit, CpiFreeSpec R 0 (do Program.subU64At mData MktOff.totalPosPnl pp; pure (0 : UInt64)) := fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ => cfs_pure _
      exact cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ =>
        cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hPNW) (by decide) hPfl) fun _ =>
        cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) hjp) fun _ => hjp ()
    intro _
    apply cfs_bind0 (cfs_loadU16 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_loadU8 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_ite
    · intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro ins
      apply cfs_bind0 (cfs_loadU64 _ _); intro fronted
      apply cfs_bind0 (cfs_checkedAdd64 _ _); intro nav
      have hjp : ∀ capIns : UInt64, CpiFreeSpec R 0 (
          let availIns := if capIns > fronted then let remCap := capIns - fronted; if remCap < ins then remCap else ins else 0
          Program.realizeFrontedPnl dData mData fData pp rPool totPnl availIns) := fun capIns => by
        unfold Program.realizeFrontedPnl
        apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
        refine cfs_ite (fun _ => ?_) (fun _ => cfs_pure _)
        have hjp2 : ∀ _ : Unit, CpiFreeSpec R 0 (do
            Program.addU64At fData PflOff.capital pp
            Program.addU64At dData DexOff.totalCapital pp
            Program.subU64At mData MktOff.totalPosPnl pp
            pure (0 : UInt64)) := fun _ =>
          cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hPNW) (by decide) hPfl) fun _ =>
          cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ => cfs_pure _
        let fromR := if pp < rPool then pp else rPool
        let fromIns := pp - fromR
        have hjp1 : ∀ _ : Unit, CpiFreeSpec R 0 (
            if fromIns > 0 then do
              Program.subU64At mData MktOff.insurance fromIns
              Program.subU64At dData DexOff.totalInsurance fromIns
              Program.addU64At mData MktOff.insFronted fromIns
              Program.addU64At fData PflOff.capital pp
              Program.addU64At dData DexOff.totalCapital pp
              Program.subU64At mData MktOff.totalPosPnl pp
              pure (0 : UInt64)
            else do
              Program.addU64At fData PflOff.capital pp
              Program.addU64At dData DexOff.totalCapital pp
              Program.subU64At mData MktOff.totalPosPnl pp
              pure (0 : UInt64)) := fun _ =>
          cfs_ite (fun _ =>
            cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
            cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ =>
            cfs_bind0 (cfs_addU64At_in hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()
        exact cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()
      exact cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure nav) hjp))
        (fun _ => cfs_bind_r0 (cfs_mulDiv64 _ _ _) hjp)
    · intro _; exact cfs_le (by omega) (cfs_pure _)
  have hFw : ∀ pp loss, CpiFreeSpec R 0 (Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotIdx) pp loss allowB) := by
    intro pp loss
    unfold Program.settleFirewallLoss
    have hWo : ∀ sf, CpiFreeSpec R 0 (Program.writeOffShortfall mData sf allowB) := fun sf => by
      unfold Program.writeOffShortfall
      apply cfs_ite (fun _ => cfs_pure _); intro _
      apply cfs_ite (fun _ => cfs_fail _); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro fronted
      let wo := if sf < fronted then sf else fronted
      let remSf := sf - wo
      have hjpw : ∀ _ : Unit, CpiFreeSpec R 0 (if remSf > 0 then do storeU8 mData MktOff.deficitMode 1; pure remSf else pure remSf) := fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hMNW (by decide) hMkt) fun _ => cfs_pure _) fun _ => cfs_pure _
      exact cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) hjpw) fun _ => hjpw ()
    have hCr : ∀ capDeb, CpiFreeSpec R 0 (Program.creditMarketFromLoser dData mData capDeb) := fun capDeb => by
      unfold Program.creditMarketFromLoser
      apply cfs_bind0 (cfs_loadU64 _ _); intro fronted
      let repay := if capDeb < fronted then capDeb else fronted
      let toR := capDeb - repay
      have hjpc : ∀ _ : Unit, CpiFreeSpec R 0 (if toR > 0 then do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR else pure ()) := fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_addU64At_in hMNW (by decide) hMkt) fun _ => cfs_addU64At_in hDNW (by decide) hDex) fun _ => cfs_pure ()
      exact cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_addU64At_in hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) hjpc) fun _ => hjpc ()
    let pnlBurned := if loss < pp then loss else pp
    let posPnl1 := pp - pnlBurned
    let rem1 := loss - pnlBurned
    have hjp1 : ∀ _ : Unit, CpiFreeSpec R 0 (do
        let freeCap ← loadU64 fData PflOff.capital
        let freeDeb := if rem1 < freeCap then rem1 else freeCap
        if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb)
        let rem2 := rem1 - freeDeb
        let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then do storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowB
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
        pure (posPnl1, sf)) := fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun freeCap =>
      let freeDeb := if rem1 < freeCap then rem1 else freeCap
      let rem2 := rem1 - freeDeb
      have hjp2 : ∀ _ : Unit, CpiFreeSpec R 0 (do
          let legLock ← loadU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm
          let lockDeb := if rem2 < legLock then rem2 else legLock
          if lockDeb > 0 then do storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - lockDeb); Program.subU64At fData PflOff.totalLockedMm lockDeb
          let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowB
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
          pure (posPnl1, sf)) := fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun legLock =>
        let lockDeb := if rem2 < legLock then rem2 else legLock
        let capDeb := freeDeb + lockDeb
        have hjp3 : ∀ _ : Unit, CpiFreeSpec R 0 (do
            let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowB
            if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
            pure (posPnl1, sf)) := fun _ =>
          cfs_bind0 (hWo _) fun sf =>
          cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ => cfs_bind0 (hCr _) fun _ => cfs_pure _) fun _ => cfs_pure _
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU64_in hLegNW (by decide) hLegR) fun _ => cfs_bind0 (cfs_subU64At_in (Nat.le_of_lt hPNW) (by decide) hPfl) hjp3) fun _ => hjp3 ()
      cfs_ite (fun _ => cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hPNW) (by decide) hPfl) hjp2) fun _ => hjp2 ()
    exact cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in hMNW (by decide) hMkt) hjp1) fun _ => hjp1 ()
  unfold Program.settleAndRefreshLeg
  apply cfs_bind0 (cfs_loadU8 _ _); intro side
  apply cfs_bind0 (cfs_loadU64 _ _); intro rawB
  apply cfs_bind0 (cfs_loadU64 _ _); intro posPnl0
  have hjp : ∀ (_ : Unit) (p sf : UInt64), CpiFreeSpec R 48 (do
      let p' ← Program.realizeWinnerPnl dData mData fData p curSlot forceH
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl p'
      Program.syncLegMargins mData fData slotIdx curSlot
      pure sf) := fun _ p sf =>
    cfs_bind_le (d1 := 8) (d2 := 40) (by omega) (hReal p) fun _ =>
    cfs_bind0 (cfs_storeU64_in hLegNW (by decide) hLegR) fun _ =>
    cfs_bind_r0 (cfs_syncLegMargins_in hPNW hSl hPfl) fun _ => cfs_pure _
  exact cfs_ite (fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun kSide => cfs_bind0 (cfs_loadU64 _ _) fun entryK =>
    have hjp2 : ∀ (_ : Unit) (p sf : UInt64), CpiFreeSpec R 48 (do
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.entryK kSide
        let p' ← Program.realizeWinnerPnl dData mData fData p curSlot forceH
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.posPnl p'
        Program.syncLegMargins mData fData slotIdx curSlot
        pure sf) := fun _ p sf =>
      cfs_bind0 (cfs_storeU64_in hLegNW (by decide) hLegR) fun _ => hjp () p sf
    cfs_ite (fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64Sat _ _ _) fun _ =>
      cfs_bind0 (by
        unfold Program.creditSatGain
        apply cfs_bind0 (cfs_loadU64 _ _); intro _
        exact cfs_bind0 (cfs_storeU64_in hMNW (by decide) hMkt) fun _ => cfs_pure _) fun p' =>
      hjp2 () p' 0)
    (fun _ => cfs_ite (fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64CeilSat _ _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun prevF =>
      cfs_bind0 (hFw _ _) fun ⟨pp', sf'⟩ =>
      cfs_bind0 (cfs_loadU64 _ _) fun curF =>
      cfs_ite (fun _ => cfs_bind0 (cfs_storeU64_in hMNW (by decide) hMkt) fun _ => hjp2 () pp' sf') fun _ => hjp2 () pp' sf')
      fun _ => cfs_le (by omega) (hjp2 () posPnl0 0)))
    (fun _ => cfs_le (by omega) (hjp () posPnl0 0))

private theorem settleAndRefreshLeg_inMktAdl {dData mData fData slotIdx curSlot sf : Ptr}
    {forceH allowB : Bool} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout1 dData mData fData) (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 56 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.settleAndRefreshLeg dData mData fData slotIdx curSlot forceH allowB s = .ok sf s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 56 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have hC := cfs_settleAndRefreshLeg_in256 (R := fun x => ¬ InMktAdl mData x) (dData := dData) (mData := mData)
    (fData := fData) (slotIdx := slotIdx) (curSlot := curSlot) forceH allowB
    (Nat.le_of_lt hL.dHi) (by have := hL.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL.pHi hSl
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hL.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL.dm with d | d <;> omega)
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hL.mHi hA; unfold inSpanNat at hx; omega)
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hL.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL.mp with d | d <;> omega)
  have ⟨_, _, hLe', hDrop', hM⟩ := hC.2 s sf s' hSpLo hSpHi h
  exact ⟨hDrop', hLe', fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL.mHi hx; have := hL.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem syncLegMargins_inMktAdl {mData fData slotIdx curSlot : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : UserSecurity.spansDisjoint mData MktOff.size fData PflOff.size)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat) (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.syncLegMargins mData fData slotIdx curSlot s = .ok () s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 40 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have hC := cfs_syncLegMargins_in (R := fun x => ¬ InMktAdl mData x) (mData := mData) (curSlot := curSlot) hPNW hSl
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hDisj with d | d <;> omega)
  have ⟨_, _, hLe', hDrop', hM⟩ := hC.2 s () s' hSpLo hSpHi h
  exact ⟨hDrop', hLe', fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem freeLegIfEmpty_inMktAdl {mData fData slotIdx : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : UserSecurity.spansDisjoint mData MktOff.size fData PflOff.size)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.freeLegIfEmpty fData slotIdx s = .ok () s') :
    s'.stackSp.toNat = s.stackSp.toNat ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have hC := cfs_freeLegIfEmpty_in (R := fun x => ¬ InMktAdl mData x) hPNW hSl
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hDisj with d | d <;> omega)
  have ⟨_, _, hLe', hDrop', hM⟩ := hC.2 s () s' (Nat.zero_le _) hSpHi h
  exact ⟨by omega, fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem applyExecSpread_inMktAdl {mData fB fS qty ep : Ptr} {clamp : Bool} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hBNW : fB.toNat + PflOff.size.toNat < 2 ^ 64) (hSNW : fS.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDB : UserSecurity.spansDisjoint mData MktOff.size fB PflOff.size)
    (hDS : UserSecurity.spansDisjoint mData MktOff.size fS PflOff.size)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.applyExecSpread mData fB fS qty ep clamp s = .ok () s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 16 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have hC := cfs_applyExecSpread_in (R := fun x => ¬ InMktAdl mData x) (mData := mData) (qty := qty) (ep := ep) clamp
    (Nat.le_of_lt hBNW) (Nat.le_of_lt hSNW)
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hDB with d | d <;> omega)
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hDS with d | d <;> omega)
  have ⟨_, _, hLe', hDrop', hM⟩ := hC.2 s () s' hSpLo hSpHi h
  exact ⟨hDrop', hLe', fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem creditTradeFee_inMktAdl {dData mData fee : Ptr} {s s' : SvmState}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hDM : UserSecurity.spansDisjoint dData DexOff.size mData MktOff.size)
    (hSpLo : 8 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.creditTradeFee dData mData fee s = .ok () s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 8 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have ⟨_, _, hLe', hDrop', hM⟩ := (cfs_creditTradeFee_inMktAdl hDNW hMNW hDM).2 s () s' hSpLo hSpHi h
  exact ⟨hDrop', hLe', fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem updatePremiumEwma_inMktAdl {mData qty ep mp oiRef fee : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hSpLo : 24 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.updatePremiumEwma mData qty ep mp oiRef fee s = .ok () s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 24 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have ⟨_, _, hLe', hDrop', hM⟩ := (cfs_updatePremiumEwma_inMktAdl hMNW).2 s () s' hSpLo hSpHi h
  exact ⟨hDrop', hLe', fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

private theorem findOrAllocLegSlot_inMktAdl {mData fData mk mid slotIdx : Ptr} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hMLo : UserSecurity.ACC_MEM_LO.toNat ≤ mData.toNat)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hDisj : UserSecurity.spansDisjoint mData MktOff.size fData PflOff.size)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.findOrAllocLegSlot fData mk mid s = .ok slotIdx s') :
    slotIdx.toNat < MAX_LEGS.toNat ∧ s'.stackSp.toNat = s.stackSp.toNat ∧ ∀ x, InMktAdl mData x → s'.mem x = s.mem x := by
  have hC := cfs_findOrAllocLegSlot_in (R := fun x => ¬ InMktAdl mData x) (mktKey := mk) (mid := mid) hPNW
    (fun x hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hDisj with d | d <;> omega)
  have ⟨_, _, hLe', hDrop', hM⟩ := hC.2 s slotIdx s' (Nat.zero_le _) hSpHi h
  have hSl : slotIdx.toNat < MAX_LEGS.toNat := by
    unfold Program.findOrAllocLegSlot at h
    obtain ⟨f, s1, h1, k⟩ := bind_ok_elim h; rw [UserSecurity.findLegLoop_ok_pure _ _ _ h1] at k
    by_cases hf : f < MAX_LEGS
    · simp only [hf, ↓reduceIte] at k
      obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h2).1] at k
      cases k; exact UInt64.lt_iff_toNat_lt.mp hf
    · simp only [hf, ↓reduceIte] at k
      obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h2).2] at k
      obtain ⟨e, s3, h3, k⟩ := bind_ok_elim k; rw [UserSecurity.findEmptySlotLoop_ok_pure _ _ h3] at k
      obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨heB, hs4⟩ := UserSecurity.require_ok_elim h4; rw [hs4] at k
      have hELt : e.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true heB)
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      cases k; exact hELt
  exact ⟨hSl, by omega, fun x hx => hM x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun hN => hN hx)⟩

/-- Helper: 6-field OI/RawBasis/ADL store block preserves `MktNoAdlState mData` whenever `oiL' = rL'` and `oiS' = rS'`. -/
private theorem mkt_write6_noAdl {mData oiL' oiS' rL' rS' : Ptr} {u0 u6 : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) (hEL : oiL' = rL') (hES : oiS' = rS')
    (hw : (do
      storeU64 mData MktOff.oiLong oiL'
      storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'
      storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')) u0 = .ok () u6) :
    u6.stackSp = u0.stackSp ∧ MktNoAdlState mData u6 := by
  obtain ⟨_, v1, hv1, kw⟩ := bind_ok_elim hw; unfold storeU64 rawStoreU64 at hv1; cases hv1
  obtain ⟨_, v2, hv2, kw⟩ := bind_ok_elim kw; unfold storeU64 rawStoreU64 at hv2; cases hv2
  obtain ⟨_, v3, hv3, kw⟩ := bind_ok_elim kw; unfold storeU64 rawStoreU64 at hv3; cases hv3
  obtain ⟨_, v4, hv4, kw⟩ := bind_ok_elim kw; unfold storeU64 rawStoreU64 at hv4; cases hv4
  obtain ⟨adlL, v4a, hv4a, kw⟩ := bind_ok_elim kw; have ⟨hAL1, hsv4a⟩ := deriveAdlU64_eq_one_of_eq hEL hv4a; subst hsv4a
  obtain ⟨_, v5, hv5, kw⟩ := bind_ok_elim kw; unfold storeU64 rawStoreU64 at hv5; cases hv5
  obtain ⟨adlS, v5a, hv5a, kw⟩ := bind_ok_elim kw; have ⟨hAS1, hsv5a⟩ := deriveAdlU64_eq_one_of_eq hES hv5a; subst hsv5a
  unfold storeU64 rawStoreU64 at kw; cases kw
  have hDisj : ∀ o1 o2 : Ptr, o1.toNat + 8 ≤ MktOff.size.toNat → o2.toNat + 8 ≤ MktOff.size.toNat →
      o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat →
      ∀ (st : SvmState) (val : Ptr), (st.writeU64 (mData + o2) val).readU64 (mData + o1) = st.readU64 (mData + o1) := fun o1 o2 f1 f2 hd st val => by
    have hm1 := u64_add_nw (a := mData) (b := o1) (by omega)
    have hm2 := u64_add_nw (a := mData) (b := o2) (by omega)
    exact UserSecurity.readU64_writeU64_disjoint_pure st (mData + o2) (mData + o1) val (by omega) (by omega) (by rcases hd with h | h <;> omega)
  have hSame : ∀ o : Ptr, ∀ (st : SvmState) (val : Ptr), (st.writeU64 (mData + o) val).readU64 (mData + o) = val := fun o st val =>
    UserSecurity.readU64_writeU64_same_pure st (mData + o) val
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [hDisj MktOff.oiLong MktOff.adlShort (by decide) (by decide) (by decide),
        hDisj MktOff.oiLong MktOff.adlLong (by decide) (by decide) (by decide),
        hDisj MktOff.oiLong MktOff.rawBasisShort (by decide) (by decide) (by decide),
        hDisj MktOff.oiLong MktOff.rawBasisLong (by decide) (by decide) (by decide),
        hDisj MktOff.oiLong MktOff.oiShort (by decide) (by decide) (by decide),
        hSame MktOff.oiLong,
        hDisj MktOff.rawBasisLong MktOff.adlShort (by decide) (by decide) (by decide),
        hDisj MktOff.rawBasisLong MktOff.adlLong (by decide) (by decide) (by decide),
        hDisj MktOff.rawBasisLong MktOff.rawBasisShort (by decide) (by decide) (by decide),
        hSame MktOff.rawBasisLong]
    exact hEL
  · rw [hDisj MktOff.oiShort MktOff.adlShort (by decide) (by decide) (by decide),
        hDisj MktOff.oiShort MktOff.adlLong (by decide) (by decide) (by decide),
        hDisj MktOff.oiShort MktOff.rawBasisShort (by decide) (by decide) (by decide),
        hDisj MktOff.oiShort MktOff.rawBasisLong (by decide) (by decide) (by decide),
        hSame MktOff.oiShort,
        hDisj MktOff.rawBasisShort MktOff.adlShort (by decide) (by decide) (by decide),
        hDisj MktOff.rawBasisShort MktOff.adlLong (by decide) (by decide) (by decide),
        hSame MktOff.rawBasisShort]
    exact hES
  · rw [hDisj MktOff.adlLong MktOff.adlShort (by decide) (by decide) (by decide),
        hSame MktOff.adlLong]; exact hAL1
  · rw [hSame MktOff.adlShort]; exact hAS1

/-- **Compiled `tradeCore` preserves `MktNoAdlState mData` across ALL modes (`0`, `1`, `2`, `3`)!** -/
private theorem tradeCore_preserves_mktNoAdl {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSpLo : 840 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPre : MktNoAdlState mData s)
    (h : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := by
  have hL1L := hL.l1; have hL1S := hL.l2
  have hPureM : ∀ {u1 u2 : SvmState}, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) →
      ∀ x, InMktAdl mData x → u2.mem x = u1.mem x := fun hEq x hx =>
    hEq x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL1L.mHi hx; have := hL1L.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)
  unfold Program.tradeCore at h
  obtain ⟨mktKeyPtr, a0, ha0, k⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure ha0).2] at k
  obtain ⟨mode, a1, ha1, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure ha1).2] at k
  obtain ⟨allowW, a2, ha2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure ha2).2] at k
  obtain ⟨qty, a3, ha3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha3).2] at k
  obtain ⟨execPrice, a4, ha4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha4).2] at k
  obtain ⟨freshCtx, a5, ha5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha5).2] at k
  obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ha6).2] at k
  obtain ⟨st, a7, ha7, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure ha7).2] at k
  obtain ⟨curSlot, a8, ha8, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp8Le, hSp8Lo, hM8⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot a8 (by omega) hSpHi ha8
  have hPre8 : MktNoAdlState mData a8 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (hPureM (fun x hx => hM8 x hx id)) hPre
  obtain ⟨mid, a9, ha9, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha9).2] at k
  have hLog : ∀ (u : SvmState), (do let x ← loadU64 mData MktOff.markPrice; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
      s'.stackSp = u.stackSp ∧ s'.mem = u.mem := fun u hu => by
    obtain ⟨_, aL1, hL1, kL2⟩ := bind_ok_elim hu; rw [(UserSecurity.loadU64_ok_pure hL1).2] at kL2
    unfold log64 at kL2; cases kL2; exact ⟨rfl, rfl⟩
  by_cases hm0 : (mode == 0) = true
  · simp only [hm0, ↓reduceIte] at k
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb1).2] at k
    obtain ⟨_, b1a, hb1a, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure hb1a).2] at k
    obtain ⟨_, b1b, hb1b, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb1b).2] at k
    obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨_, _, hSp2Le, hSp2Lo, hM2⟩ := (cfs_checkOracleFresh (R := fun _ => False) _ _).2 a8 () b2 (by omega) (by omega) hb2
    obtain ⟨slotL, b3, hb3, k⟩ := bind_ok_elim k; have ⟨hSlL, hSp3, hM3⟩ := findOrAllocLegSlot_inMktAdl hL1L.mHi hL1L.mLo hL1L.pHi hL1L.mp (by omega) hb3
    obtain ⟨slotS, b4, hb4, k⟩ := bind_ok_elim k; have ⟨hSlS, hSp4, hM4⟩ := findOrAllocLegSlot_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1S.mp (by omega) hb4
    obtain ⟨sL, b5, hb5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure hb5).2] at k
    obtain ⟨sS, b6, hb6, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure hb6).2] at k
    obtain ⟨_, b7, hb7, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb7).2] at k
    obtain ⟨_, b7b, hb7b, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb7b).2] at k
    obtain ⟨_, b8, hb8, k⟩ := bind_ok_elim k; have ⟨hSpB8Lo, hSpB8Le, hMB8⟩ := settleAndRefreshLeg_inMktAdl hL1L hSlL (by omega) (by omega) hb8
    obtain ⟨_, b9, hb9, k⟩ := bind_ok_elim k; have ⟨hSpB9Lo, hSpB9Le, hMB9⟩ := settleAndRefreshLeg_inMktAdl hL1S hSlS (by omega) (by omega) hb9
    obtain ⟨_, b10, hb10, k⟩ := bind_ok_elim k; have ⟨hSpB10Lo, hSpB10Le, hMB10⟩ := applyExecSpread_inMktAdl hL1L.mHi hL1L.mLo hL1L.pHi hL1S.pHi hL1L.mp hL1S.mp (by omega) (by omega) hb10
    have hPre10 : MktNoAdlState mData b10 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (hMB10 x hx).trans ((hMB9 x hx).trans ((hMB8 x hx).trans ((hM4 x hx).trans ((hM3 x hx).trans (hPureM (fun y hy => hM2 y hy id) x hx)))))) hPre8
    obtain ⟨oiL, c1, hc1, k⟩ := bind_ok_elim k; have ⟨hOiL, hsc1⟩ := UserSecurity.loadU64_ok_pure hc1; rw [hsc1] at k
    obtain ⟨oiS, c2, hc2, k⟩ := bind_ok_elim k; have ⟨hOiS, hsc2⟩ := UserSecurity.loadU64_ok_pure hc2; rw [hsc2] at k
    obtain ⟨rL, c3, hc3, k⟩ := bind_ok_elim k; have ⟨hRL, hsc3⟩ := UserSecurity.loadU64_ok_pure hc3; rw [hsc3] at k
    obtain ⟨rS, c4, hc4, k⟩ := bind_ok_elim k; have ⟨hRS, hsc4⟩ := UserSecurity.loadU64_ok_pure hc4; rw [hsc4] at k
    obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hc5).2] at k
    obtain ⟨oiL', c6, hc6, k⟩ := bind_ok_elim k; have ⟨_, _, hOiL', hsc6⟩ := UserSecurity.checkedAdd64_ok_pure hc6; rw [hsc6] at k
    obtain ⟨oiS', c7, hc7, k⟩ := bind_ok_elim k; have ⟨_, _, hOiS', hsc7⟩ := UserSecurity.checkedAdd64_ok_pure hc7; rw [hsc7] at k
    obtain ⟨_, c8, hc8, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hc8).2] at k
    obtain ⟨_, c9, hc9, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hc9).2] at k
    obtain ⟨_, c10, hc10, k⟩ := bind_ok_elim k; have ⟨_, _, hSpC10Le, hSpC10Lo, _⟩ := (cfs_mulDiv64Ceil (R := fun _ => False) _ _ _).2 b10 _ c10 (by omega) (by omega) hc10
    obtain ⟨_, c11, hc11, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hc11).2] at k
    obtain ⟨rawAddL, c12, hc12, k⟩ := bind_ok_elim k; have ⟨hRawL, hsc12⟩ := postAdlRawAddU64_eq_qty_of_eq (hOiL.trans (hPre10.1.trans hRL.symm)) hc12; rw [hsc12] at k
    obtain ⟨rawAddS, c13, hc13, k⟩ := bind_ok_elim k; have ⟨hRawS, hsc13⟩ := postAdlRawAddU64_eq_qty_of_eq (hOiS.trans (hPre10.2.1.trans hRS.symm)) hc13; rw [hsc13] at k
    obtain ⟨rL', c14, hc14, k⟩ := bind_ok_elim k; have ⟨_, _, hRL', hsc14⟩ := UserSecurity.checkedAdd64_ok_pure hc14; rw [hsc14] at k
    obtain ⟨rS', c15, hc15, k⟩ := bind_ok_elim k; have ⟨_, _, hRS', hsc15⟩ := UserSecurity.checkedAdd64_ok_pure hc15; rw [hsc15] at k
    obtain ⟨_, c16, hc16, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hc16).2] at k
    obtain ⟨_, c17, hc17, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hc17).2] at k
    obtain ⟨fee, c18, hc18, k⟩ := bind_ok_elim k; have ⟨_, _, hSpC18Le, hSpC18Lo, _⟩ := (cfs_computeMarginReq (R := fun _ => False) _ _ _).2 c10 fee c18 (by omega) (by omega) hc18
    have hEqL' : oiL' = rL' := u64_eq_of_toNat (by rw [hOiL', hRL', hRawL, hOiL, hPre10.1, ← hRL])
    have hEqS' : oiS' = rS' := u64_eq_of_toNat (by rw [hOiS', hRS', hRawS, hOiS, hPre10.2.1, ← hRS])
    have hLpLNW : (Program.legPtrAt fLData slotL).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fLData slotL hL1L.pHi hSlL; have := hL1L.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpSNW : (Program.legPtrAt fSData slotS).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fSData slotS hL1S.pHi hSlS; have := hL1S.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpLDisj : UserSecurity.spansDisjoint (Program.legPtrAt fLData slotL) PflOff.legStride mData MktOff.size := by
      have := UserSecurity.legPtrAt_bounds fLData slotL hL1L.pHi hSlL; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
      exact hL1L.mp.elim (fun d => Or.inr (by omega)) (fun d => Or.inl (by omega))
    have hLpSDisj : UserSecurity.spansDisjoint (Program.legPtrAt fSData slotS) PflOff.legStride mData MktOff.size := by
      have := UserSecurity.legPtrAt_bounds fSData slotS hL1S.pHi hSlS; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
      exact hL1S.mp.elim (fun d => Or.inr (by omega)) (fun d => Or.inl (by omega))
    have hTail0 : ∀ (u : SvmState), c18.stackSp.toNat ≤ u.stackSp.toNat + 32 → u.stackSp.toNat ≤ c18.stackSp.toNat →
        (do
          Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
          storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun u hLo hHi ku => by
      obtain ⟨_, c22, hc22, ku⟩ := bind_ok_elim ku; have ⟨hSpC22, _⟩ := addU64At_other_inMktAdl hL1L.mHi hLpLNW (by decide) hLpLDisj hc22
      obtain ⟨_, c23, hc23, ku⟩ := bind_ok_elim ku; have ⟨hSpC23, _⟩ := addU64At_other_inMktAdl hL1L.mHi hLpSNW (by decide) hLpSDisj hc23
      obtain ⟨_, w1, hw1, ku⟩ := bind_ok_elim ku
      obtain ⟨_, w2, hw2, ku⟩ := bind_ok_elim ku
      obtain ⟨_, w3, hw3, ku⟩ := bind_ok_elim ku
      obtain ⟨_, w4, hw4, ku⟩ := bind_ok_elim ku
      obtain ⟨adL, w5a, hw5a, ku⟩ := bind_ok_elim ku
      obtain ⟨_, w5, hw5, ku⟩ := bind_ok_elim ku
      obtain ⟨adS, w6a, hw6a, ku⟩ := bind_ok_elim ku
      obtain ⟨_, c24, hw6, ku⟩ := bind_ok_elim ku
      have ⟨hSpC24, hNoAdl24⟩ : c24.stackSp = c23.stackSp ∧ MktNoAdlState mData c24 := by
        have hW6 : (do storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
                       storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
                       storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
                       storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')) c23 = .ok () c24 := by
          dsimp only [Bind.bind, SolanaM.bind]
          rw [hw1]; dsimp only; rw [hw2]; dsimp only; rw [hw3]; dsimp only; rw [hw4]; dsimp only
          rw [hw5a]; dsimp only; rw [hw5]; dsimp only; rw [hw6a]; dsimp only; exact hw6
        exact mkt_write6_noAdl hL1L.mHi hEqL' hEqS' hW6
      have hC24N : c24.stackSp.toNat = u.stackSp.toNat := by rw [hSpC24, hSpC23, hSpC22]
      obtain ⟨_, c25, hc25, ku⟩ := bind_ok_elim ku; have ⟨hSp25Lo, hSp25Le, hMC25⟩ := syncLegMargins_inMktAdl hL1L.mHi hL1L.mLo hL1L.pHi hL1L.mp hSlL (by omega) (by omega) hc25
      obtain ⟨_, c26, hc26, ku⟩ := bind_ok_elim ku; have ⟨hSp26Lo, hSp26Le, hMC26⟩ := syncLegMargins_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1S.mp hSlS (by omega) (by omega) hc26
      obtain ⟨_, c27, hc27, ku⟩ := bind_ok_elim ku; have ⟨_, _, hSp27Le, hSp27Lo, hMC27⟩ := (cfs_requirePortfolioIm (R := fun _ => False) _ _ _).2 c26 () c27 (by omega) (by omega) hc27
      obtain ⟨_, c28, hc28, ku⟩ := bind_ok_elim ku; have ⟨_, _, hSp28Le, hSp28Lo, hMC28⟩ := (cfs_requirePortfolioIm (R := fun _ => False) _ _ _).2 c27 () c28 (by omega) (by omega) hc28
      have ⟨hSpL, hMemL⟩ := hLog c28 ku
      exact ⟨by rw [hSpL]; omega, by rw [hSpL]; omega, mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => by rw [hMemL]; exact (hPureM (fun y hy => hMC28 y hy id) x hx).trans ((hPureM (fun y hy => hMC27 y hy id) x hx).trans ((hMC26 x hx).trans (hMC25 x hx)))) hNoAdl24⟩
    have hAfterSL : ∀ (u : SvmState), c18.stackSp.toNat ≤ u.stackSp.toNat + 32 → u.stackSp.toNat ≤ c18.stackSp.toNat →
        (if sS == SIDE_FLAT then do
            storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
            Program.addU64At mData MktOff.activeLegs 1
            Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
            Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
            storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.syncLegMargins mData fLData slotL curSlot
            Program.syncLegMargins mData fSData slotS curSlot
            Program.requirePortfolioIm fLData freshCtx curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            let x ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x
          else do
            Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
            Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
            storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
            storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
            storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
            storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            Program.syncLegMargins mData fLData slotL curSlot
            Program.syncLegMargins mData fSData slotS curSlot
            Program.requirePortfolioIm fLData freshCtx curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            let x ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun u hLo hHi ku => by
      by_cases hSs : (sS == SIDE_FLAT) = true
      · simp only [hSs, ↓reduceIte] at ku
        obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim ku; unfold storeU8 rawStoreU8 at hd1; cases hd1
        obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; rw [(UserSecurity.loadU64_ok_pure hd2).2] at kd
        obtain ⟨_, d3, hd3, kd⟩ := bind_ok_elim kd; unfold storeU64 rawStoreU64 at hd3; cases hd3
        obtain ⟨_, d4, hd4, kd⟩ := bind_ok_elim kd; have hsd4 := (addU64At_mkt_inMktAdl hL1L.mHi (by decide) (by decide) hd4).1
        exact hTail0 d4 (by rw [hsd4]; exact hLo) (by rw [hsd4]; exact hHi) kd
      · simp only [hSs, Bool.false_eq_true, ↓reduceIte] at ku; exact hTail0 u hLo hHi ku
    have hAfterFee : ∀ (u : SvmState), c18.stackSp.toNat ≤ u.stackSp.toNat + 32 → u.stackSp.toNat ≤ c18.stackSp.toNat →
        (do
          if sL == SIDE_FLAT then do
            storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG
            storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong)
            Program.addU64At mData MktOff.activeLegs 1
          if sS == SIDE_FLAT then do
            storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT
            storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort)
            Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL
          Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
          storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun u hLo hHi ku => by
      by_cases hSl : (sL == SIDE_FLAT) = true
      · simp only [hSl, ↓reduceIte] at ku
        obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim ku; unfold storeU8 rawStoreU8 at hd1; cases hd1
        obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; rw [(UserSecurity.loadU64_ok_pure hd2).2] at kd
        obtain ⟨_, d3, hd3, kd⟩ := bind_ok_elim kd; unfold storeU64 rawStoreU64 at hd3; cases hd3
        obtain ⟨_, d4, hd4, kd⟩ := bind_ok_elim kd; have hsd4 := (addU64At_mkt_inMktAdl hL1L.mHi (by decide) (by decide) hd4).1
        exact hAfterSL d4 (by rw [hsd4]; exact hLo) (by rw [hsd4]; exact hHi) kd
      · simp only [hSl, Bool.false_eq_true, ↓reduceIte] at ku; exact hAfterSL u hLo hHi ku
    by_cases hFee : fee > 0
    · simp only [hFee, ↓reduceIte] at k
      obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hd1).2] at kd
      obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; rw [(UserSecurity.loadU64_ok_pure hd2).2] at kd
      obtain ⟨_, d3, hd3, kd⟩ := bind_ok_elim kd; rw [(UserSecurity.require_ok_elim hd3).2] at kd
      obtain ⟨_, d4, hd4, kd⟩ := bind_ok_elim kd; unfold storeU64 rawStoreU64 at hd4; cases hd4
      obtain ⟨_, d5, hd5, kd⟩ := bind_ok_elim kd; unfold storeU64 rawStoreU64 at hd5; cases hd5
      obtain ⟨_, d6, hd6, kd⟩ := bind_ok_elim kd; rw [(UserSecurity.checkedAdd64_ok_pure hd6).2.2.2] at kd
      obtain ⟨_, d7, hd7, kd⟩ := bind_ok_elim kd; have ⟨sd7Lo, sd7Le, _⟩ := creditTradeFee_inMktAdl hL1L.dHi hL1L.mHi hL1L.mLo hL1L.dm (by show 8 ≤ c18.stackSp.toNat; omega) (by show c18.stackSp.toNat ≤ STACK_MEM_HI.toNat; omega) hd7
      obtain ⟨_, d8, hd8, kd⟩ := bind_ok_elim kd; have ⟨sd8Lo, sd8Le, _⟩ := updatePremiumEwma_inMktAdl hL1L.mHi hL1L.mLo (by change c18.stackSp.toNat ≤ d7.stackSp.toNat + 8 at sd7Lo; change d7.stackSp.toNat ≤ c18.stackSp.toNat at sd7Le; omega) (by change d7.stackSp.toNat ≤ c18.stackSp.toNat at sd7Le; omega) hd8
      exact hAfterFee d8 (by change c18.stackSp.toNat ≤ d7.stackSp.toNat + 8 at sd7Lo; omega) (by change d7.stackSp.toNat ≤ c18.stackSp.toNat at sd7Le; omega) kd
    · simp only [hFee, ↓reduceIte] at k
      exact hAfterFee c18 (by omega) (Nat.le_refl _) k
  simp only [hm0, Bool.false_eq_true, ↓reduceIte] at k
  by_cases hm1 : (mode == 1) = true
  · simp only [hm1, ↓reduceIte] at k
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb1).2] at k
    obtain ⟨slotL, b2, hb2, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ hb2] at k
    obtain ⟨slotS, b3, hb3, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ hb3] at k
    obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k; have ⟨hSlB, hsb4⟩ := UserSecurity.require_ok_elim hb4; rw [hsb4] at k
    have hSlL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlB).1)
    have hSlS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlB).2)
    obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure hb5).1] at k
    obtain ⟨_, b6, hb6, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure hb6).1] at k
    obtain ⟨_, b7, hb7, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure hb7).2] at k
    obtain ⟨_, b8, hb8, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure hb8).2] at k
    obtain ⟨_, b9, hb9, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb9).2] at k
    obtain ⟨_, b10, hb10, k⟩ := bind_ok_elim k; have ⟨hSpB10Lo, hSpB10Le, hMB10⟩ := settleAndRefreshLeg_inMktAdl hL1L hSlL (by omega) (by omega) hb10
    obtain ⟨_, b11, hb11, k⟩ := bind_ok_elim k; have ⟨hSpB11Lo, hSpB11Le, hMB11⟩ := settleAndRefreshLeg_inMktAdl hL1S hSlS (by omega) (by omega) hb11
    have hPre11 : MktNoAdlState mData b11 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (hMB11 x hx).trans (hMB10 x hx)) hPre8
    obtain ⟨oiL, c1, hc1, k⟩ := bind_ok_elim k; have ⟨hOiL, hsc1⟩ := UserSecurity.loadU64_ok_pure hc1; rw [hsc1] at k
    obtain ⟨oiS, c2, hc2, k⟩ := bind_ok_elim k; have ⟨hOiS, hsc2⟩ := UserSecurity.loadU64_ok_pure hc2; rw [hsc2] at k
    obtain ⟨rLegL, c3, hc3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hc3).2] at k
    obtain ⟨rLegS, c4, hc4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hc4).2] at k
    obtain ⟨rMktL, c5, hc5, k⟩ := bind_ok_elim k; have ⟨hRL, hsc5⟩ := UserSecurity.loadU64_ok_pure hc5; rw [hsc5] at k
    obtain ⟨rMktS, c6, hc6, k⟩ := bind_ok_elim k; have ⟨hRS, hsc6⟩ := UserSecurity.loadU64_ok_pure hc6; rw [hsc6] at k
    obtain ⟨_, c7, hc7, k⟩ := bind_ok_elim k; have ⟨hReq7, hsc7⟩ := UserSecurity.require_ok_elim hc7; rw [hsc7] at k
    have hEqL : oiL = rMktL := hOiL.trans (hPre11.1.trans hRL.symm)
    have hEqS : oiS = rMktS := hOiS.trans (hPre11.2.1.trans hRS.symm)
    have hPosRL : 0 < rMktL.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq7
      exact UInt64.lt_iff_toNat_lt.mp hReq7.1.2
    have hPosRS : 0 < rMktS.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq7
      exact UInt64.lt_iff_toNat_lt.mp hReq7.2
    rw [hEqL] at k; simp only [beq_self_eq_true, ↓reduceIte] at k
    obtain ⟨capL, c8, hc8, k⟩ := bind_ok_elim k; cases hc8
    rw [hEqS] at k; simp only [beq_self_eq_true, ↓reduceIte] at k
    obtain ⟨capS, c9, hc9, k⟩ := bind_ok_elim k; cases hc9
    obtain ⟨_, c10, hc10, k⟩ := bind_ok_elim k; have ⟨hReq10, hsc10⟩ := UserSecurity.require_ok_elim hc10; rw [hsc10] at k
    have hQtyLeL : qty.toNat ≤ rLegL.toNat := by
      have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hReq10).1)
      by_cases hlt : rLegL < rMktL
      · simp only [hlt, ↓reduceIte] at h1; exact h1
      · simp only [hlt, ↓reduceIte] at h1; have : rMktL.toNat ≤ rLegL.toNat := Nat.le_of_not_lt (fun hc => hlt (UInt64.lt_iff_toNat_lt.mpr hc)); omega
    have hQtyLeS : qty.toNat ≤ rLegS.toNat := by
      have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hReq10).2)
      by_cases hlt : rLegS < rMktS
      · simp only [hlt, ↓reduceIte] at h1; exact h1
      · simp only [hlt, ↓reduceIte] at h1; have : rMktS.toNat ≤ rLegS.toNat := Nat.le_of_not_lt (fun hc => hlt (UInt64.lt_iff_toNat_lt.mpr hc)); omega
    obtain ⟨redL, c11, hc11, k⟩ := bind_ok_elim k
    have ⟨hRedL, hsc11⟩ := proportionalRawRedU64_eq_qty_of_eq rfl hPosRL hQtyLeL hc11; rw [hsc11] at k
    obtain ⟨redS, c12, hc12, k⟩ := bind_ok_elim k
    have ⟨hRedS, hsc12⟩ := proportionalRawRedU64_eq_qty_of_eq rfl hPosRS hQtyLeS hc12; rw [hsc12] at k
    obtain ⟨_, c13, hc13, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hc13).2] at k
    obtain ⟨_, c14, hc14, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hc14).2] at k
    have hEqL' : rMktL - qty = rMktL - redL := by rw [hRedL]
    have hEqS' : rMktS - qty = rMktS - redS := by rw [hRedS]
    obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k
    obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k
    obtain ⟨_, w3, hw3, k⟩ := bind_ok_elim k
    obtain ⟨_, w4, hw4, k⟩ := bind_ok_elim k
    obtain ⟨adL, w5a, hw5a, k⟩ := bind_ok_elim k
    obtain ⟨_, w5, hw5, k⟩ := bind_ok_elim k
    obtain ⟨adS, w6a, hw6a, k⟩ := bind_ok_elim k
    obtain ⟨_, c15, hw6, k⟩ := bind_ok_elim k
    have ⟨hSpC15, hNoAdl15⟩ : c15.stackSp = b11.stackSp ∧ MktNoAdlState mData c15 := by
      have hW6 : (do storeU64 mData MktOff.oiLong (rMktL - qty); storeU64 mData MktOff.oiShort (rMktS - qty)
                     storeU64 mData MktOff.rawBasisLong (rMktL - redL); storeU64 mData MktOff.rawBasisShort (rMktS - redS)
                     storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 (rMktL - qty) (rMktL - redL))
                     storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 (rMktS - qty) (rMktS - redS))) b11 = .ok () c15 := by
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hw1]; dsimp only; rw [hw2]; dsimp only; rw [hw3]; dsimp only; rw [hw4]; dsimp only
        rw [hw5a]; dsimp only; rw [hw5]; dsimp only; rw [hw6a]; dsimp only; exact hw6
      exact mkt_write6_noAdl hL1L.mHi hEqL' hEqS' hW6
    have hLpLNW : (Program.legPtrAt fLData slotL).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fLData slotL hL1L.pHi hSlL; have := hL1L.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpSNW : (Program.legPtrAt fSData slotS).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fSData slotS hL1S.pHi hSlS; have := hL1S.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpLDisj : UserSecurity.spansDisjoint (Program.legPtrAt fLData slotL) PflOff.legStride mData MktOff.size := by
      have := UserSecurity.legPtrAt_bounds fLData slotL hL1L.pHi hSlL; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
      exact hL1L.mp.elim (fun d => Or.inr (by omega)) (fun d => Or.inl (by omega))
    have hLpSDisj : UserSecurity.spansDisjoint (Program.legPtrAt fSData slotS) PflOff.legStride mData MktOff.size := by
      have := UserSecurity.legPtrAt_bounds fSData slotS hL1S.pHi hSlS; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl
      exact hL1S.mp.elim (fun d => Or.inr (by omega)) (fun d => Or.inl (by omega))
    obtain ⟨_, c16, hc16, k⟩ := bind_ok_elim k; have ⟨hSp16, hM16⟩ := storeU64_other_inMktAdl hL1L.mHi hLpLNW (by decide) hLpLDisj hc16
    obtain ⟨_, c17, hc17, k⟩ := bind_ok_elim k; have ⟨hSp17, hM17⟩ := storeU64_other_inMktAdl hL1L.mHi hLpSNW (by decide) hLpSDisj hc17
    have hM17Pre : MktNoAdlState mData c17 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (hM17 x hx).trans (hM16 x hx)) hNoAdl15
    have hTail1 : ∀ (u : SvmState), u.stackSp = c17.stackSp → MktNoAdlState mData u →
        (do
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.applyExecSpread mData fSData fLData qty execPrice (allowW == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
            else Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotL
          Program.freeLegIfEmpty fSData slotS
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun u hSpU hNoU ku => by
      have hUN : u.stackSp.toNat = b11.stackSp.toNat := by rw [hSpU, hSp17, hSp16, hSpC15]
      obtain ⟨_, c20, hc20, ku⟩ := bind_ok_elim ku; have ⟨hSp20Lo, hSp20Le, hM20⟩ := syncLegMargins_inMktAdl hL1L.mHi hL1L.mLo hL1L.pHi hL1L.mp hSlL (by omega) (by omega) hc20
      obtain ⟨_, c21, hc21, ku⟩ := bind_ok_elim ku; have ⟨hSp21Lo, hSp21Le, hM21⟩ := syncLegMargins_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1S.mp hSlS (by omega) (by omega) hc21
      obtain ⟨_, c22, hc22, ku⟩ := bind_ok_elim ku; have ⟨hSp22Lo, hSp22Le, hM22⟩ := applyExecSpread_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1L.pHi hL1S.mp hL1L.mp (by omega) (by omega) hc22
      obtain ⟨markP, c23, hc23, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU64_ok_pure hc23).2] at ku
      have hNo22 : MktNoAdlState mData c22 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (hM22 x hx).trans ((hM21 x hx).trans (hM20 x hx))) hNoU
      have hEnd1 : ∀ (v : SvmState), c22.stackSp.toNat ≤ v.stackSp.toNat + 192 → v.stackSp.toNat ≤ c22.stackSp.toNat → MktNoAdlState mData v →
          (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS; let x ← loadU64 mData MktOff.markPrice; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) v = .ok () s' →
          s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun v hvLo hvHi hNoV kv => by
        obtain ⟨_, c25, hc25, kv⟩ := bind_ok_elim kv; have ⟨hSp25, hM25⟩ := freeLegIfEmpty_inMktAdl hL1L.mHi hL1L.mLo hL1L.pHi hL1L.mp hSlL (by omega) hc25
        obtain ⟨_, c26, hc26, kv⟩ := bind_ok_elim kv; have ⟨hSp26, hM26⟩ := freeLegIfEmpty_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1S.mp hSlS (by omega) hc26
        have ⟨hSpL, hMemL⟩ := hLog c26 kv
        exact ⟨by rw [hSpL, hSp26, hSp25]; omega, by rw [hSpL, hSp26, hSp25]; omega, mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => by rw [hMemL]; exact (hM26 x hx).trans (hM25 x hx)) hNoV⟩
      by_cases hEp : (execPrice != 0 && execPrice != markP) = true
      · simp only [hEp, ↓reduceIte] at ku
        by_cases hGt : execPrice > markP
        · simp only [hGt, ↓reduceIte] at ku
          obtain ⟨_, c24, hc24, ku⟩ := bind_ok_elim ku
          have ⟨_, _, hle, hlo, hm⟩ := (cfs_requirePortfolioIm (R := fun _ => False) _ _ _).2 c22 () c24 (by omega) (by omega) hc24
          exact hEnd1 c24 (by omega) hle (mktNoAdlState_of_inMktAdl_eq hL1L.mHi (hPureM (fun x hx => hm x hx id)) hNo22) ku
        · simp only [hGt, ↓reduceIte] at ku
          obtain ⟨_, c24, hc24, ku⟩ := bind_ok_elim ku
          have ⟨_, _, hle, hlo, hm⟩ := (cfs_requirePortfolioIm (R := fun _ => False) _ _ _).2 c22 () c24 (by omega) (by omega) hc24
          exact hEnd1 c24 (by omega) hle (mktNoAdlState_of_inMktAdl_eq hL1L.mHi (hPureM (fun x hx => hm x hx id)) hNo22) ku
      · simp only [hEp, Bool.false_eq_true, ↓reduceIte] at ku
        exact hEnd1 c22 (by omega) (Nat.le_refl _) hNo22 ku
    have hAfterRL : ∀ (u : SvmState), u.stackSp = c17.stackSp → MktNoAdlState mData u →
        (do
          if rLegS - redS == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slotL curSlot
          Program.syncLegMargins mData fSData slotS curSlot
          Program.applyExecSpread mData fSData fLData qty execPrice (allowW == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then
            if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot
            else Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotL
          Program.freeLegIfEmpty fSData slotS
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun u hSpU hNoU ku => by
      by_cases hRS0 : (rLegS - redS == 0) = true
      · simp only [hRS0, ↓reduceIte] at ku
        obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim ku; have ⟨sd1, md1⟩ := storeU8_other_inMktAdl hL1L.mHi hLpSNW (by decide) hLpSDisj hd1
        obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; have ⟨sd2, md2⟩ := subU64At_mkt_inMktAdl hL1L.mHi (by decide) (by decide) hd2
        exact hTail1 d2 (by rw [sd2, sd1, hSpU]) (mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (md2 x hx).trans (md1 x hx)) hNoU) kd
      · simp only [hRS0, Bool.false_eq_true, ↓reduceIte] at ku; exact hTail1 u hSpU hNoU ku
    by_cases hRL0 : (rLegL - redL == 0) = true
    · simp only [hRL0, ↓reduceIte] at k
      obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim k; have ⟨sd1, md1⟩ := storeU8_other_inMktAdl hL1L.mHi hLpLNW (by decide) hLpLDisj hd1
      obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; have ⟨sd2, md2⟩ := subU64At_mkt_inMktAdl hL1L.mHi (by decide) (by decide) hd2
      exact hAfterRL d2 (by rw [sd2, sd1]) (mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (md2 x hx).trans (md1 x hx)) hM17Pre) kd
    · simp only [hRL0, Bool.false_eq_true, ↓reduceIte] at k; exact hAfterRL c17 rfl hM17Pre k
  simp only [hm1, Bool.false_eq_true, ↓reduceIte] at k
  by_cases hm23 : (mode == 2 || mode == 3) = true
  · simp only [hm23, ↓reduceIte] at k
    have hD : ∀ x, inSpanNat dData DexOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1L.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL1L.dm with d | d <;> omega
    have hM256 : ∀ x, inSpanNat mData 256 x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1L.mHi hA; unfold inSpanNat at hx; omega
    have hPL : ∀ x, inSpanNat fLData PflOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1L.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL1L.mp with d | d <;> omega
    have hPS : ∀ x, inSpanNat fSData PflOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1L.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL1S.mp with d | d <;> omega
    have h336 : (mData + MktOff.activeLegs).toNat = mData.toNat + 336 := u64_add_nw (by have := hL1L.mHi; have : MktOff.activeLegs.toNat = 336 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    have hM336 : ∀ x, inSpanNat (mData + MktOff.activeLegs) 8 x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1L.mHi hA; unfold inSpanNat at hx; rw [h336] at hx; omega
    have hSubAct : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (Program.subU64At mData MktOff.activeLegs 1) := by
      unfold Program.subU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
        cfs_rawStoreU64 _ _ (by rw [h336]; have := hL1L.mHi; have : MktOff.size.toNat = 416 := rfl; omega) (fun x _ hx => hM336 x hx)
    have hAddAct : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (Program.addU64At mData MktOff.activeLegs 1) := by
      unfold Program.addU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
        cfs_rawStoreU64 _ _ (by rw [h336]; have := hL1L.mHi; have : MktOff.size.toNat = 416 := rfl; omega) (fun x _ hx => hM336 x hx)
    have hM23AfterFresh : ∀ (u : SvmState), a8.stackSp.toNat ≤ u.stackSp.toNat + 8 → u.stackSp.toNat ≤ a8.stackSp.toNat →
        (∀ x, InMktAdl mData x → u.mem x = a8.mem x) →
        (do
          let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
          let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
          let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
          SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
          let slotSell ← Program.findLegLoop fLData mid 0
          SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
          let lpSell := Program.legPtrAt fLData slotSell
          Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
          SolanaM.require ((← loadU8 lpSell LegOff.side) == targetSide) PErr.invalidSide
          let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
          let lpBuy := Program.legPtrAt fSData slotBuy
          let sBuy ← loadU8 lpBuy LegOff.side
          SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
          let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
          let rSell ← loadU64 lpSell LegOff.rawBasis
          SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
          let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
          SolanaM.require (qty <= capSell) PErr.invalidParams
          let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
          SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
          let rSell' := rSell - rawXfer
          storeU64 lpSell LegOff.rawBasis rSell'
          if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slotSell curSlot
          if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice
          let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee
            Program.updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then do
            storeU8 lpBuy LegOff.side targetSide
            storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
            Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At lpBuy LegOff.rawBasis rawXfer
          Program.syncLegMargins mData fSData slotBuy curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then
            let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
            if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotSell
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) u = .ok () s' →
        s.stackSp.toNat - 840 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := fun b2 hSpB2Lo hSpB2Le hMB2 kb => by
      obtain ⟨oiSide, b3, hb3, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.loadU64_ok_pure hb3).2] at kb
      obtain ⟨rMktSide, b4, hb4, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.loadU64_ok_pure hb4).2] at kb
      obtain ⟨_, b5, hb5, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.require_ok_elim hb5).2] at kb
      obtain ⟨slotSell, b6, hb6, kb⟩ := bind_ok_elim kb; rw [UserSecurity.findLegLoop_ok_pure _ _ _ hb6] at kb
      obtain ⟨_, b7, hb7, kb⟩ := bind_ok_elim kb; have ⟨hSlB, hsb7⟩ := UserSecurity.require_ok_elim hb7; rw [hsb7] at kb
      have hSlSell : slotSell.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
      obtain ⟨_, b8, hb8, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.requireKeyEq_ok_pure hb8).1] at kb
      obtain ⟨_, b9, hb9, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.loadU8_ok_pure hb9).2] at kb
      obtain ⟨_, b10, hb10, kb⟩ := bind_ok_elim kb; rw [(UserSecurity.require_ok_elim hb10).2] at kb
      obtain ⟨slotBuy, b11, hb11, kb⟩ := bind_ok_elim kb; have ⟨hSlBuy, hSpB11, hMB11⟩ := findOrAllocLegSlot_inMktAdl hL1L.mHi hL1L.mLo hL1S.pHi hL1S.mp (by omega) hb11
      have hLpSellNW : (Program.legPtrAt fLData slotSell).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
        have := UserSecurity.legPtrAt_bounds fLData slotSell hL1L.pHi hSlSell; have := hL1L.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hLpBuyNW : (Program.legPtrAt fSData slotBuy).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
        have := UserSecurity.legPtrAt_bounds fSData slotBuy hL1S.pHi hSlBuy; have := hL1S.pHi; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hLpSellR : ∀ x, inSpanNat (Program.legPtrAt fLData slotSell) PflOff.legStride.toNat x → ¬ InMktAdl mData x := fun x hx =>
        hPL x (by have := UserSecurity.legPtrAt_bounds fLData slotSell hL1L.pHi hSlSell; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      have hLpBuyR : ∀ x, inSpanNat (Program.legPtrAt fSData slotBuy) PflOff.legStride.toNat x → ¬ InMktAdl mData x := fun x hx =>
        hPS x (by have := UserSecurity.legPtrAt_bounds fSData slotBuy hL1S.pHi hSlBuy; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      have hTailCfs : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 768 (do
          let lpSell := Program.legPtrAt fLData slotSell
          let lpBuy := Program.legPtrAt fSData slotBuy
          let targetSide := if mode == 2 then SIDE_LONG else SIDE_SHORT
          let sBuy ← loadU8 lpBuy LegOff.side
          SolanaM.require (sBuy == SIDE_FLAT || sBuy == targetSide) PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
          let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
          let rSell ← loadU64 lpSell LegOff.rawBasis
          SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
          let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
          SolanaM.require (qty <= capSell) PErr.invalidParams
          let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
          SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
          let rSell' := rSell - rawXfer
          storeU64 lpSell LegOff.rawBasis rSell'
          if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slotSell curSlot
          if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice
          let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then do
            let cBuy ← loadU64 fSData PflOff.capital
            SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee)
            Program.creditTradeFee dData mData fee
            Program.updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then do
            storeU8 lpBuy LegOff.side targetSide
            storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
            Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At lpBuy LegOff.rawBasis rawXfer
          Program.syncLegMargins mData fSData slotBuy curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then
            let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
            if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotSell
          let x ← loadU64 mData MktOff.markPrice
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := by
        apply cfs_bind0 (cfs_loadU8 _ _); intro sBuy
        apply cfs_bind0 (cfs_require _ _); intro _
        apply cfs_bind_le (d1 := 56) (d2 := 712) (by omega)
          (cfs_settleAndRefreshLeg_in256 false false (Nat.le_of_lt hL1L.dHi) (by have := hL1L.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL1L.pHi hSlSell hD hM256 hPL); intro _
        apply cfs_bind_le (d1 := 56) (d2 := 656) (by omega)
          (cfs_settleAndRefreshLeg_in256 false false (Nat.le_of_lt hL1S.dHi) (by have := hL1S.mHi; have : MktOff.size.toNat = 416 := rfl; omega) hL1S.pHi hSlBuy hD hM256 hPS); intro _
        apply cfs_bind0 (cfs_loadU64 _ _); intro rSell
        apply cfs_bind0 (cfs_require _ _); intro _
        have hAfterCap : ∀ capSell : UInt64, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 648 (do
            SolanaM.require (qty <= capSell) PErr.invalidParams
            let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
            SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
            let rSell' := rSell - rawXfer
            storeU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis rSell'
            if rSell' == 0 then do storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
            Program.syncLegMargins mData fLData slotSell curSlot
            if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice
            let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
            if fee > 0 then do
              let cBuy ← loadU64 fSData PflOff.capital
              SolanaM.require (cBuy >= fee) PErr.insufficientFunds
              storeU64 fSData PflOff.capital (cBuy - fee)
              Program.creditTradeFee dData mData fee
              Program.updatePremiumEwma mData qty execPrice markP oiSide fee
            if sBuy == SIDE_FLAT then do
              storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
              storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
              Program.addU64At mData MktOff.activeLegs 1
            Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
            Program.syncLegMargins mData fSData slotBuy curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then
              let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
              if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
            Program.freeLegIfEmpty fLData slotSell
            let x ← loadU64 mData MktOff.markPrice
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun capSell => by
          apply cfs_bind0 (cfs_require _ _); intro _
          apply cfs_bind_le (d1 := 8) (d2 := 640) (by omega) (cfs_proportionalRawRedU64_p4 _ _ _ _); intro rawXfer
          apply cfs_bind0 (cfs_require _ _); intro _
          apply cfs_bind0 (cfs_storeU64_in hLpSellNW (by decide) hLpSellR); intro _
          have hAfterSell0 : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 640 (do
              Program.syncLegMargins mData fLData slotSell curSlot
              if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
              let markP ← loadU64 mData MktOff.markPrice
              let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
              if fee > 0 then do
                let cBuy ← loadU64 fSData PflOff.capital
                SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee)
                Program.creditTradeFee dData mData fee
                Program.updatePremiumEwma mData qty execPrice markP oiSide fee
              if sBuy == SIDE_FLAT then do
                storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then
                let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              let x ← loadU64 mData MktOff.markPrice
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun _ => by
            apply cfs_bind_le (d1 := 40) (d2 := 600) (by omega) (cfs_syncLegMargins_in hL1L.pHi hSlSell hPL); intro _
            have hAfterSp : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 584 (do
                let markP ← loadU64 mData MktOff.markPrice
                let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
                if fee > 0 then do
                  let cBuy ← loadU64 fSData PflOff.capital
                  SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee)
                  Program.creditTradeFee dData mData fee
                  Program.updatePremiumEwma mData qty execPrice markP oiSide fee
                if sBuy == SIDE_FLAT then do
                  storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                  storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                  Program.addU64At mData MktOff.activeLegs 1
                Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                Program.syncLegMargins mData fSData slotBuy curSlot
                Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell
                let x ← loadU64 mData MktOff.markPrice
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun _ => by
              apply cfs_bind0 (cfs_loadU64 _ _); intro markP
              apply cfs_bind0 (cfs_loadU64 _ _); intro _
              apply cfs_bind_le (d1 := 16) (d2 := 568) (by omega) (cfs_computeMarginReq _ _ _); intro fee
              have hAfterSBuy : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 536 (do
                  Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                  Program.syncLegMargins mData fSData slotBuy curSlot
                  Program.requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != markP then
                    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                    if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                  Program.freeLegIfEmpty fLData slotSell
                  let x ← loadU64 mData MktOff.markPrice
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun _ => by
                apply cfs_bind0 (cfs_addU64At_in hLpBuyNW (by decide) hLpBuyR); intro _
                apply cfs_bind_le (d1 := 40) (d2 := 496) (by omega) (cfs_syncLegMargins_in hL1S.pHi hSlBuy hPS); intro _
                apply cfs_bind_le (d1 := 192) (d2 := 304) (by omega) (cfs_requirePortfolioIm _ _ _); intro _
                have hEnd : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (do
                    Program.freeLegIfEmpty fLData slotSell
                    let x ← loadU64 mData MktOff.markPrice
                    log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun _ =>
                  cfs_bind0 (cfs_freeLegIfEmpty_in hL1L.pHi hSlSell hPL) fun _ =>
                  cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
                exact cfs_ite (fun _ => cfs_ite (fun _ => cfs_bind_le (d1 := 192) (d2 := 0) (by omega) (cfs_requirePortfolioIm _ _ _) hEnd) fun _ => cfs_le (by omega) (hEnd ())) fun _ => cfs_le (by omega) (hEnd ())
              have hAfterFee : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 536 (do
                  if sBuy == SIDE_FLAT then do
                    storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                    storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                    Program.addU64At mData MktOff.activeLegs 1
                  Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer
                  Program.syncLegMargins mData fSData slotBuy curSlot
                  Program.requirePortfolioIm fSData freshCtx curSlot
                  if execPrice != 0 && execPrice != markP then
                    let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                    if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                  Program.freeLegIfEmpty fLData slotSell
                  let x ← loadU64 mData MktOff.markPrice
                  log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice x) := fun _ =>
                cfs_ite (fun _ =>
                  cfs_bind0 (cfs_storeU8_in hLpBuyNW (by decide) hLpBuyR) fun _ =>
                  cfs_bind0 (cfs_loadU64 _ _) fun _ =>
                  cfs_bind0 (cfs_storeU64_in hLpBuyNW (by decide) hLpBuyR) fun _ =>
                  cfs_bind0 hAddAct hAfterSBuy) fun _ => hAfterSBuy ()
              exact cfs_ite (fun _ =>
                cfs_bind0 (cfs_loadU64 _ _) fun _ =>
                cfs_bind0 (cfs_require _ _) fun _ =>
                cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hL1S.pHi) (by decide) hPS) fun _ =>
                cfs_bind_le (d1 := 8) (d2 := 560) (by omega) (cfs_creditTradeFee_inMktAdl hL1L.dHi hL1L.mHi hL1L.dm) fun _ =>
                cfs_bind_le (d1 := 24) (d2 := 536) (by omega) (cfs_updatePremiumEwma_inMktAdl hL1L.mHi) hAfterFee)
                fun _ => cfs_le (by omega) (hAfterFee ())
            exact cfs_ite (fun _ => cfs_bind_le (d1 := 16) (d2 := 584) (by omega) (cfs_applyExecSpread_in true (Nat.le_of_lt hL1S.pHi) (Nat.le_of_lt hL1L.pHi) hPS hPL) hAfterSp)
              fun _ => cfs_bind_le (d1 := 16) (d2 := 584) (by omega) (cfs_applyExecSpread_in true (Nat.le_of_lt hL1L.pHi) (Nat.le_of_lt hL1S.pHi) hPL hPS) hAfterSp
          exact cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpSellNW (by decide) hLpSellR) fun _ => cfs_bind0 hSubAct hAfterSell0) fun _ => hAfterSell0 ()
        exact cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAfterCap))
          fun _ => cfs_bind_le (d1 := 8) (d2 := 648) (by omega) (cfs_mulDiv64Ceil _ _ _) fun _ => cfs_bind0 (cfs_pure _) hAfterCap
      have ⟨_, _, hle, hlo, hm⟩ := hTailCfs.2 b11 () s' (by omega) (by omega) kb
      exact ⟨by omega, by omega, mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx =>
        (hm x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL1L.mHi hx; have := hL1L.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun h => h hx)).trans ((hMB11 x hx).trans (hMB2 x hx))) hPre8⟩
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb1).2] at k
    by_cases hStAct : (st == STATUS_ACTIVE) = true
    · simp only [hStAct, ↓reduceIte] at k
      obtain ⟨_, b2, hb2, kb⟩ := bind_ok_elim k
      have ⟨_, _, hle, hlo, hm⟩ := (cfs_checkOracleFresh (R := fun _ => False) _ _).2 a8 () b2 (by omega) (by omega) hb2
      exact hM23AfterFresh b2 (by omega) hle (hPureM (fun x hx => hm x hx id)) kb
    · simp only [hStAct, Bool.false_eq_true, ↓reduceIte] at k
      exact hM23AfterFresh a8 (by omega) (Nat.le_refl _) (fun _ _ => rfl) k
  · simp only [hm23, Bool.false_eq_true, ↓reduceIte] at k
    obtain ⟨_, _, hF, _⟩ := bind_ok_elim k; cases hF

/-- **Compiled `tradeNettedCore` preserves `MktNoAdlState mData` (chains `tradeCore` modes 1, 2/3, 0)!** -/
private theorem tradeNettedCore_preserves_mktNoAdl {dData mData fBData fSData argsPtr : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fBData fSData)
    (hSpLo : 2800 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPre : MktNoAdlState mData s)
    (h : Program.tradeNettedCore dData mData fBData fSData argsPtr s = .ok () s') :
    s.stackSp.toNat ≤ s'.stackSp.toNat + 2800 ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MktNoAdlState mData s' := by
  have hMHi := hL.l1.mHi; have hMLo := hL.l1.mLo
  have hPureM : ∀ {u1 u2 : SvmState}, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) →
      ∀ x, InMktAdl mData x → u2.mem x = u1.mem x := fun hEq x hx =>
    hEq x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMHi hx; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)
  have hSt64 : ∀ {base off v : Ptr} {u1 u2 : SvmState}, base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ ∀ x, InMktAdl mData x → u2.mem x = u1.mem x := fun {base off v _ _} hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) fun ⟨_, h2⟩ => by
      have ⟨hx1, _⟩ := inMktAdl_to_bounds hMHi hx; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : UserSecurity.ACC_MEM_LO.toNat = 0x400000000 := rfl; omega⟩
  have hSt8 : ∀ {base off : Ptr} {v : UInt8} {u1 u2 : SvmState}, base.toNat + off.toNat < STACK_MEM_HI.toNat →
      storeU8 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ ∀ x, InMktAdl mData x → u2.mem x = u1.mem x := fun {base off v _ _} hHi hu => by
    unfold storeU8 rawStoreU8 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by
      unfold inSpan at hIn; rw [hbo] at hIn; have ⟨hx1, _⟩ := inMktAdl_to_bounds hMHi hx
      have : (1 : UInt64).toNat = 1 := rfl; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : UserSecurity.ACC_MEM_LO.toNat = 0x400000000 := rfl; omega⟩
  have hAlign40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  unfold Program.tradeNettedCore at h
  obtain ⟨_, a0, ha0, k⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure ha0).2] at k
  obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure ha1).2] at k
  obtain ⟨qty, a2, ha2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha2).2] at k
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha3).2] at k
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha4).2] at k
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ha5).2] at k
  obtain ⟨mid, a6, ha6, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha6).2] at k
  obtain ⟨closeB, a7, ha7, k⟩ := bind_ok_elim k; have ⟨_, _, hSp7Le, hSp7Lo, hM7⟩ := (cfs_legCloseCapU64_p4 (R := fun _ => False) _ _ _ _).2 s closeB a7 (by omega) hSpHi ha7
  obtain ⟨closeS, a8, ha8, k⟩ := bind_ok_elim k; have ⟨_, _, hSp8Le, hSp8Lo, hM8⟩ := (cfs_legCloseCapU64_p4 (R := fun _ => False) _ _ _ _).2 a7 closeS a8 (by omega) (by omega) ha8
  obtain ⟨subArgs, a9, ha9, k⟩ := bind_ok_elim k
  have ⟨hSubEq, hSp9, hM9⟩ : subArgs = a8.stackSp - 40 ∧ a9.stackSp = a8.stackSp - 40 ∧ a9.mem = a8.mem := by
    unfold stackAlloc rawStackAlloc at ha9; cases ha9; rw [hAlign40]; exact ⟨rfl, rfl, rfl⟩
  have hSubN : subArgs.toNat = a8.stackSp.toNat - 40 := by
    rw [hSubEq, UInt64.toNat_sub_of_le (a := a8.stackSp) (b := 40) (UInt64.le_iff_toNat_le.mpr (by have : (40 : UInt64).toNat = 40 := rfl; omega))]; rfl
  have hA9SpN : a9.stackSp.toNat = a8.stackSp.toNat - 40 := by rw [hSp9, ← hSubEq, hSubN]
  obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨hSpB1, hMB1⟩ := hSt64 (by have : (0 : UInt64).toNat = 0 := rfl; omega) hb1
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨hSpB2, hMB2⟩ := hSt64 (by have : (24 : UInt64).toNat = 24 := rfl; omega) hb2
  obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨hSpB3, hMB3⟩ := hSt64 (by have : (32 : UInt64).toNat = 32 := rfl; omega) hb3
  have hPreB3 : MktNoAdlState mData b3 := mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (hMB3 x hx).trans ((hMB2 x hx).trans ((hMB1 x hx).trans (by rw [hM9]; exact (hPureM (fun y hy => hM8 y hy id) x hx).trans (hPureM (fun y hy => hM7 y hy id) x hx))))) hPre
  have hB3SpN : b3.stackSp.toNat = a8.stackSp.toNat - 40 := by rw [hSpB3, hSpB2, hSpB1, hA9SpN]
  have hStep3 : ∀ (rem2 : UInt64) (u : SvmState), 840 ≤ u.stackSp.toNat → u.stackSp.toNat ≤ STACK_MEM_HI.toNat → MktNoAdlState mData u →
      (if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fBData fSData subArgs else pure ()) u = .ok () s' →
      u.stackSp.toNat ≤ s'.stackSp.toNat + 840 ∧ s'.stackSp.toNat ≤ u.stackSp.toNat ∧ MktNoAdlState mData s' := fun rem2 u hLo hHi hNo hu => by
    rcases ite_ok_elim hu with ⟨_, hf⟩ | ⟨_, hnf⟩
    · obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim hf; have ⟨sd1, md1⟩ := hSt64 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hd1
      obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; have ⟨sd2, md2⟩ := hSt64 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hd2
      have hD2Sp : d2.stackSp.toNat = u.stackSp.toNat := by rw [sd2, sd1]
      have ⟨hL3, hU3, hNo3⟩ := tradeCore_preserves_mktNoAdl hL (by omega) (by omega) (mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (md2 x hx).trans (md1 x hx)) hNo) kd
      exact ⟨by omega, by omega, hNo3⟩
    · cases hnf; exact ⟨by omega, Nat.le_refl _, hNo⟩
  have hStep2 : ∀ (rem1 : UInt64) (u : SvmState), 1800 ≤ u.stackSp.toNat → u.stackSp.toNat ≤ STACK_MEM_HI.toNat → MktNoAdlState mData u →
      (if rem1 > 0 then do
          let remS ← Program.legCloseCapU64 mData fSData mid SIDE_LONG
          let remB ← Program.legCloseCapU64 mData fBData mid SIDE_SHORT
          if remS > 0 then
            let cHo := if rem1 < remS then rem1 else remS
            do storeU64 subArgs 8 2; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fSData fBData subArgs
               if rem1 - cHo > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 (rem1 - cHo); Program.tradeCore dData mData fBData fSData subArgs else pure ()
          else if remB > 0 then
            let cHo := if rem1 < remB then rem1 else remB
            do storeU64 subArgs 8 3; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fBData fSData subArgs
               if rem1 - cHo > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 (rem1 - cHo); Program.tradeCore dData mData fBData fSData subArgs else pure ()
          else if rem1 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem1; Program.tradeCore dData mData fBData fSData subArgs else pure ()
        else if rem1 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem1; Program.tradeCore dData mData fBData fSData subArgs else pure ()) u = .ok () s' →
      u.stackSp.toNat ≤ s'.stackSp.toNat + 1800 ∧ s'.stackSp.toNat ≤ u.stackSp.toNat ∧ MktNoAdlState mData s' := fun rem1 u hLo hHi hNo hu => by
    rcases ite_ok_elim hu with ⟨_, hf⟩ | ⟨_, hnf⟩
    · obtain ⟨_, c1, hc1, kc⟩ := bind_ok_elim hf; have ⟨_, _, sc1Le, sc1Lo, mc1⟩ := (cfs_legCloseCapU64_p4 (R := fun _ => False) _ _ _ _).2 u _ c1 (by omega) hHi hc1
      obtain ⟨_, c2, hc2, kc⟩ := bind_ok_elim kc; have ⟨_, _, sc2Le, sc2Lo, mc2⟩ := (cfs_legCloseCapU64_p4 (R := fun _ => False) _ _ _ _).2 c1 _ c2 (by omega) (by omega) hc2
      have hNoC2 : MktNoAdlState mData c2 := mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (hPureM (fun y hy => mc2 y hy id) x hx).trans (hPureM (fun y hy => mc1 y hy id) x hx)) hNo
      rcases ite_ok_elim kc with ⟨_, hS⟩ | ⟨_, hNS⟩
      · obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim hS; have ⟨sd1, md1⟩ := hSt64 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hd1
        obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; have ⟨sd2, md2⟩ := hSt64 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hd2
        have hD2Sp : d2.stackSp.toNat = c2.stackSp.toNat := by rw [sd2, sd1]
        obtain ⟨_, d3, hd3, kd⟩ := bind_ok_elim kd; have ⟨sd3Lo, sd3Le, hNoD3⟩ := tradeCore_preserves_mktNoAdl hL.swap (by omega) (by omega) (mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (md2 x hx).trans (md1 x hx)) hNoC2) hd3
        have ⟨hL3, hU3, hNo3⟩ := hStep3 _ d3 (by omega) (by omega) hNoD3 kd
        exact ⟨by omega, by omega, hNo3⟩
      · rcases ite_ok_elim hNS with ⟨_, hB⟩ | ⟨_, hNB⟩
        · obtain ⟨_, d1, hd1, kd⟩ := bind_ok_elim hB; have ⟨sd1, md1⟩ := hSt64 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hd1
          obtain ⟨_, d2, hd2, kd⟩ := bind_ok_elim kd; have ⟨sd2, md2⟩ := hSt64 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hd2
          have hD2Sp : d2.stackSp.toNat = c2.stackSp.toNat := by rw [sd2, sd1]
          obtain ⟨_, d3, hd3, kd⟩ := bind_ok_elim kd; have ⟨sd3Lo, sd3Le, hNoD3⟩ := tradeCore_preserves_mktNoAdl hL (by omega) (by omega) (mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (md2 x hx).trans (md1 x hx)) hNoC2) hd3
          have ⟨hL3, hU3, hNo3⟩ := hStep3 _ d3 (by omega) (by omega) hNoD3 kd
          exact ⟨by omega, by omega, hNo3⟩
        · have ⟨hL3, hU3, hNo3⟩ := hStep3 _ c2 (by omega) (by omega) hNoC2 hNB
          exact ⟨by omega, by omega, hNo3⟩
    · have ⟨hL3, hU3, hNo3⟩ := hStep3 _ u (by omega) hHi hNo hnf
      exact ⟨by omega, by omega, hNo3⟩
  let cPair := if closeB < closeS then closeB else closeS
  let cBoth := if qty < cPair then qty else cPair
  by_cases hcb : cBoth > 0
  · simp only [cBoth, cPair] at hcb
    simp only [hcb, ↓reduceIte] at k
    obtain ⟨_, c1, hc1, kc⟩ := bind_ok_elim k; have ⟨sc1, mc1⟩ := hSt64 (by have : (8 : UInt64).toNat = 8 := rfl; omega) hc1
    obtain ⟨_, c2, hc2, kc⟩ := bind_ok_elim kc; have ⟨sc2, mc2⟩ := hSt8 (by have : (9 : UInt64).toNat = 9 := rfl; omega) hc2
    obtain ⟨_, c3, hc3, kc⟩ := bind_ok_elim kc; have ⟨sc3, mc3⟩ := hSt64 (by have : (16 : UInt64).toNat = 16 := rfl; omega) hc3
    have hC3Sp : c3.stackSp.toNat = b3.stackSp.toNat := by rw [sc3, sc2, sc1]
    obtain ⟨_, c4, hc4, kc⟩ := bind_ok_elim kc
    have ⟨sc4Lo, sc4Le, hNo4⟩ := tradeCore_preserves_mktNoAdl hL.swap (by omega) (by omega) (mktNoAdlState_of_inMktAdl_eq hMHi (fun x hx => (mc3 x hx).trans ((mc2 x hx).trans (mc1 x hx))) hPreB3) hc4
    have ⟨hL2, hU2, hNo2⟩ := hStep2 _ c4 (by omega) (by omega) hNo4 kc
    exact ⟨by omega, by omega, hNo2⟩
  · simp only [cBoth, cPair] at hcb
    simp only [hcb, ↓reduceIte] at k
    have ⟨hL2, hU2, hNo2⟩ := hStep2 _ b3 (by omega) (by omega) hPreB3 k
    exact ⟨by omega, by omega, hNo2⟩

/-! ### P4 Chain/Slot Bridge & Per-Opcode `MktNoAdlState` Proofs -/

private theorem mktNoAdlState_of_pre_slot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = mKey)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let sPre := serializeTx c metas signers ix progId
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    sPre.readU32 (AccountView.dataPtr p) = MAGIC_MARKET ∧ MktNoAdlState (AccountView.dataPtr p) sPre := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hU32 : ∀ (off : UInt64), off.toNat + 4 ≤ MktOff.size.toNat →
      (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      byteArrayReadU32 mA.data off.toNat := fun off hoff => by
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hI.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hAdd0 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by omega)
    have hb : ∀ k : Nat, k < 4 →
        (serializeTx c metas signers ix progId).mem ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) + UInt64.ofNat k) =
        byteArrayRead mA.data (off.toNat + k) := fun k hk => by
      have hEqP : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) + UInt64.ofNat k =
          AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off.toNat + k) := by
        apply u64_eq_of_toNat
        rw [u64_add_ofNat_toNat_noWrap (by rw [hAdd0]; omega), hAdd0, u64_add_ofNat_toNat_noWrap (by omega)]; omega
      rw [hEqP]; have := hI.2.2.2.2.2.2.2.2.2 (off.toNat + k) (by rw [hOr, hNoAdl.2.1]; omega); rwa [hOr] at this
    unfold SvmState.readU32 byteArrayReadU32
    have h0 := hb 0 (by decide); rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, Nat.add_zero] at h0
    have h1 := hb 1 (by decide); rw [show UInt64.ofNat 1 = (1 : UInt64) from rfl] at h1
    have h2 := hb 2 (by decide); rw [show UInt64.ofNat 2 = (2 : UInt64) from rfl] at h2
    have h3 := hb 3 (by decide); rw [show UInt64.ofNat 3 = (3 : UInt64) from rfl] at h3
    dsimp only; rw [h0, h1, h2, h3]
  have hB8 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) =
      byteArrayReadU64 mA.data off.toNat := fun off hoff => by
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
    have hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hI.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hAdd4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) + 4 =
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + (off + 4) := by
      apply u64_eq_of_toNat
      have h0 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off) (by omega)
      have h4 := u64_add_nw (a := off) (b := 4) (by have : MktOff.size.toNat = 416 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
      rw [u64_add_nw (by rw [h0]; have : (4 : UInt64).toNat = 4 := rfl; omega), h0,
          u64_add_nw (by rw [h4]; have : (4 : UInt64).toNat = 4 := rfl; omega), h4]; omega
    have hOff4 : (off + 4).toNat = off.toNat + 4 := u64_add_nw (a := off) (b := 4) (by have : MktOff.size.toNat = 416 := rfl; have : (4 : UInt64).toNat = 4 := rfl; omega)
    unfold SvmState.readU64 byteArrayReadU64; dsimp only
    rw [hU32 off (by omega), hAdd4, hU32 (off + 4) (by rw [hOff4]; omega), hOff4]
  have hMag : (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_MARKET := by
    have := hU32 0 (by decide); rw [u64_add_0] at this; exact this.trans hNoAdl.2.2.1
  refine ⟨hMag, ?_, ?_, ?_, ?_⟩
  · rw [hB8 MktOff.oiLong (by decide), hB8 MktOff.rawBasisLong (by decide)]; exact hNoAdl.2.2.2.1
  · rw [hB8 MktOff.oiShort (by decide), hB8 MktOff.rawBasisShort (by decide)]; exact hNoAdl.2.2.2.2.1
  · rw [hB8 MktOff.adlLong (by decide)]; exact hNoAdl.2.2.2.2.2.1
  · rw [hB8 MktOff.adlShort (by decide)]; exact hNoAdl.2.2.2.2.2.2

private theorem commitTx_mktNoAdl_or_closed_of_pres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hPres : Z1BirthParams.DispatchSlotPres c metas signers ix progId sPost)
    (hSlot : ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      sPost.readU32 (AccountView.dataPtr p) = MAGIC_MARKET →
      MktNoAdlState (AccountView.dataPtr p) sPost) :
    ∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧
      (ChainMktNoAdl progId mA' ∨ Z1BirthParams.ChainIsClosedMarket progId mA') := by
  by_cases hWrt : metaIsWritable metas mKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have ⟨hO, hL, hCase⟩ := hPres.mktBirthOrClose j hj hnd (by rw [hOr]; exact hNoAdl.1) (by rw [hOr]; exact hNoAdl.2.1) (by rw [hOr]; exact hNoAdl.2.2.1)
    obtain ⟨a', hA', hOwn', hSz', _, _, _, hU32', hU64', _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost mKey mA hB hOld j hj hkj hnd hWrt hO hL
    have hMagRd : byteArrayReadU32 a'.data 0 = sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
      simpa [u64_add_0] using hU32' 0 (by rw [hNoAdl.2.1]; decide)
    rcases hCase with hBirth | ⟨_, hClosed⟩
    · have hMagPre := (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).1
      have hMagPost : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_MARKET := by
        unfold SvmState.readU32 at hMagPre ⊢
        have h0 := hBirth 0 (by decide) (Or.inl (by decide))
        have h1 := hBirth 1 (by decide) (Or.inl (by decide))
        have h2 := hBirth 2 (by decide) (Or.inl (by decide))
        have h3 := hBirth 3 (by decide) (Or.inl (by decide))
        rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h0
        rw [show UInt64.ofNat 1 = (1 : UInt64) from rfl] at h1
        rw [show UInt64.ofNat 2 = (2 : UInt64) from rfl] at h2
        rw [show UInt64.ofNat 3 = (3 : UInt64) from rfl] at h3
        dsimp only; rw [h0, h1, h2, h3]; exact hMagPre
      have hNoPost := hSlot j hj hnd hkj hMagPost
      have hRd64 : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
          byteArrayReadU64 a'.data off.toNat =
          sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) := fun off hoff => by
        simpa [UInt64.ofNat_toNat] using hU64' off.toNat (by rw [hNoAdl.2.1]; omega)
      exact ⟨a', hA', Or.inl ⟨hOwn'.trans hNoAdl.1, hSz'.trans hNoAdl.2.1, hMagRd.trans hMagPost,
        by rw [hRd64 MktOff.oiLong (by decide), hRd64 MktOff.rawBasisLong (by decide)]; exact hNoPost.1,
        by rw [hRd64 MktOff.oiShort (by decide), hRd64 MktOff.rawBasisShort (by decide)]; exact hNoPost.2.1,
        by rw [hRd64 MktOff.adlLong (by decide)]; exact hNoPost.2.2.1,
        by rw [hRd64 MktOff.adlShort (by decide)]; exact hNoPost.2.2.2⟩⟩
    · exact ⟨a', hA', Or.inr ⟨hOwn'.trans hNoAdl.1, hSz'.trans hNoAdl.2.1, hMagRd.trans hClosed⟩⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨mA, by rw [hRO, hOld], Or.inl hNoAdl⟩

private theorem cfs_sweepResolvedDust_in256 {R : UInt64 → Prop} {dData mData : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 256 ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 256 x → R x) :
    CpiFreeSpec R 0 (Program.sweepResolvedDust dData mData) := by
  unfold Program.sweepResolvedDust
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  refine cfs_ite (fun _ => ?_) (fun _ => cfs_pure ())
  apply cfs_bind0 (cfs_loadU64 _ _); intro dust
  have hAfterDust : ∀ _ : Unit, CpiFreeSpec R 0 (do
      if (← loadU8 mData MktOff.status) == STATUS_RESOLVED then do
        storeU64 mData MktOff.insFronted 0
        if (← loadU64 mData MktOff.totalInsShares) == 0 then do
          let orphanIns ← loadU64 mData MktOff.insurance
          if orphanIns > 0 then do
            storeU64 mData MktOff.insurance 0
            Program.subU64At dData DexOff.totalInsurance orphanIns
            Program.addU64At dData DexOff.totalSurplus orphanIns) := fun _ =>
    cfs_bind0 (cfs_loadU8 _ _) fun _ =>
    cfs_ite (fun _ =>
      cfs_bind0 (cfs_storeU64_in hMNW (by decide) hMkt) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ =>
          cfs_addU64At_in hDNW (by decide) hDex) fun _ => cfs_pure ()) fun _ => cfs_pure ()) fun _ => cfs_pure ()
  exact cfs_ite (fun _ =>
    cfs_bind0 (cfs_storeU64_in hMNW (by decide) hMkt) fun _ =>
    cfs_bind0 (cfs_subU64At_in hDNW (by decide) hDex) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_ite (fun _ => cfs_bind0 (cfs_addU64At_in hMNW (by decide) hMkt) fun _ => cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) hAfterDust)
      (fun _ => cfs_bind0 (cfs_addU64At_in hDNW (by decide) hDex) hAfterDust)) fun _ => hAfterDust ()

private theorem cfs_computeBuiltInFunding_pure {R : UInt64 → Prop} (cfg curPrem oldP rem dt : UInt64) :
    CpiFreeSpec R 64 (Program.computeBuiltInFunding cfg curPrem oldP rem dt) := by
  unfold Program.computeBuiltInFunding
  let baseIntE6  := cfg &&& 0xFFFF
  let deadbandE6 := (cfg >>> 16) &&& 0xFFFF
  let maxFundE6  := ((cfg >>> 32) &&& 0xFFFF) * 100
  let decaySlots := (cfg >>> 48) &&& 0xFFFF
  let cur := if curPrem == 0 then PREM_ZERO else curPrem
  let baseBiased := PREM_ZERO + baseIntE6
  let rateBiased :=
    if baseBiased >= cur then
      let d := baseBiased - cur
      cur + (if d < deadbandE6 then d else deadbandE6)
    else
      let d := cur - baseBiased
      cur - (if d < deadbandE6 then d else deadbandE6)
  let rawSign : UInt8 := if rateBiased >= PREM_ZERO then 0 else 1
  let rateMagRaw := if rateBiased >= PREM_ZERO then rateBiased - PREM_ZERO else PREM_ZERO - rateBiased
  let rateMagE6 := if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6
  let premDt := if decaySlots == 0 || dt < decaySlots then dt else decaySlots
  let tailDt := dt - premDt
  let baseDb := if baseIntE6 < deadbandE6 then baseIntE6 else deadbandE6
  let zeroPremRateE6 := if baseDb < maxFundE6 then baseDb else maxFundE6
  let premAcc := rateMagE6 * premDt
  let baseAcc := zeroPremRateE6 * tailDt
  let fSign : UInt8 := if rawSign == 0 || baseAcc > premAcc then 0 else 1
  have hAfterRaw : ∀ rawFundE6 : UInt64, CpiFreeSpec R 56 (do
      let fundE6 := if rawFundE6 < rem then rawFundE6 else rem
      let nextPrem ←
        if decaySlots == 0 || dt >= decaySlots then pure PREM_ZERO
        else do
          let keep := decaySlots - dt
          if cur >= PREM_ZERO then do
            let dec ← Math.mulDiv64 (cur - PREM_ZERO) keep decaySlots
            pure (PREM_ZERO + dec)
          else do
            let dec ← Math.mulDiv64 (PREM_ZERO - cur) keep decaySlots
            pure (PREM_ZERO - dec)
      return (fSign, fundE6, nextPrem)) := fun rawFundE6 =>
    let fundE6 := if rawFundE6 < rem then rawFundE6 else rem
    have hAfterNext : ∀ nextPrem : UInt64, CpiFreeSpec R 0 (pure (fSign, fundE6, nextPrem)) := fun _ => cfs_pure _
    cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAfterNext)) fun _ =>
      cfs_ite
        (fun _ => cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) fun _ => cfs_bind0 (cfs_pure _) hAfterNext)
        (fun _ => cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) fun _ => cfs_bind0 (cfs_pure _) hAfterNext)
  exact cfs_ite
    (fun _ => cfs_bind_le (d1 := 0) (d2 := 56) (by omega) (cfs_pure _) hAfterRaw)
    (fun _ => cfs_bind_le (d1 := 8) (d2 := 56) (by omega) (cfs_mulDiv64 _ _ _) hAfterRaw)

private theorem p4_not_data_of_hdr {s : SvmState} {input : Ptr} {n : UInt64} {acc0 a b : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {sz : Nat} {len : UInt64}
    (hWf : TxSlotsWellFormed s input) (h0 : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker)
    (hLen : s.readU64 (b + ABI.accDataLenOffset) = len) (hsz : sz ≤ len.toNat)
    {x : UInt64} (hx : inSpanNat a 88 x) : ¬ inSpanNat (AccountView.dataPtr b) sz x := fun hd => by
  have ⟨_, hAHi⟩ := (hWf n acc0 ix progId h0).1 a ha nda
  have ⟨_, hBHi⟩ := (hWf n acc0 ix progId h0).1 b hb ndb
  have hBD := ChainOpSplSwaps.dataPtr_toNat (a := b) (by omega)
  unfold inSpanNat at hx hd; rw [hBD] at hd
  by_cases hEq : a = b
  · subst hEq; omega
  · have hD := ((hWf n acc0 ix progId h0).2 a b ha hb nda ndb hEq).2
    rw [hLen] at hD; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hD with d | d <;> omega

private theorem p4_not_inSpanNat_253_of_ne_acc {s : SvmState} {input : Ptr} {n : UInt64} {acc0 a b : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hWf : TxSlotsWellFormed s input) (h0 : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
    (ha : UserSecurity.AccInTx n acc0 s a) (hb : UserSecurity.AccInTx n acc0 s b)
    (nda : s.mem a = ABI.nonDupMarker) (ndb : s.mem b = ABI.nonDupMarker) (hne : a ≠ b)
    {x : UInt64} (hx : inSpanNat a 88 x) : ¬ inSpanNat b 253 x := fun hbIn => by
  have hD := ((hWf n acc0 ix progId h0).2 a b ha hb nda ndb hne).2
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  unfold inSpanNat at hx hbIn; rcases hD with d | d <;> omega

private theorem p4_nextCursor_eq_of_hdr_agree {a b : AccountView} {s1 s2 : SvmState}
    (hHi : a.toNat + 88 ≤ 2 ^ 64) (hNd : s2.mem a = ABI.nonDupMarker)
    (hAgr : ∀ x, inSpanNat a 88 x → s1.mem x = s2.mem x)
    (hNc : AccountView.nextCursor a s1 = .ok b s1) :
    AccountView.nextCursor a s2 = .ok b s2 := by
  have hDupEq : s1.mem a = s2.mem a := hAgr a ⟨Nat.le_refl _, by omega⟩
  have h80 := u64_add_nw (a := a) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hLenEq : s1.readU64 (a + ABI.accDataLenOffset) = s2.readU64 (a + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun y hy =>
      hAgr y (by unfold inSpan at hy; rw [h80] at hy; unfold inSpanNat; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hCond1 : (s1.readU8 a == ABI.nonDupMarker) = true := by change (s1.mem a == ABI.nonDupMarker) = true; rw [hDupEq, hNd]; rfl
  have hCond2 : (s2.readU8 a == ABI.nonDupMarker) = true := by change (s2.mem a == ABI.nonDupMarker) = true; rw [hNd]; rfl
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hNc ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure, hCond1, hCond2, ↓reduceIte, hLenEq] at hNc ⊢; cases hNc; rfl

private theorem p4_cursorReachableN_unique {acc0 : AccountView} {s : SvmState} :
    ∀ {d : Nat} {a b : AccountView},
      UserSecurity.CursorReachableN acc0 s d a → UserSecurity.CursorReachableN acc0 s d b → a = b := by
  intro d; induction d with
  | zero => intro a b h1 h2; cases h1; cases h2; rfl
  | succ d' ih =>
    intro a b h1 h2; cases h1 with
    | next h1' hn1 =>
      cases h2 with
      | next h2' hn2 =>
        have heq := ih h1' h2'; subst heq; rw [hn1] at hn2; cases hn2; rfl

private theorem p4_slot_lo_any {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := by
  have hOffLe : ∀ (specs : List SerializedAccSpec) (k : Nat), k < specs.length → accOffsetNat specs k ≤ totalAccsBytes specs := by
    intro specs; induction specs with
    | nil => intro _ h; cases h
    | cons _ rest ih => intro k hk; cases k with | zero => exact Nat.zero_le _ | succ k' => exact Nat.add_le_add_left (ih k' (Nat.lt_of_succ_lt_succ hk)) _
  have hLe := hOffLe (txAccSpecs c metas signers) j (by rw [txAccSpecs_length]; exact hj)
  have hNoW := hB.2.2; unfold accPtr
  have h1 := u64_add_nw (a := ACC_MEM_LO) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := ACC_MEM_LO + 8) (k := accOffsetNat (txAccSpecs c metas signers) j) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; omega)
  omega

private theorem p4_slot_disj_any_of_ne {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 8 ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∨
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hD := hv.slots_disjoint (i := i) (j := j) (by rw [txAccSpecs_length]; exact hi) (by rw [txAccSpecs_length]; exact hj) hne
  have hSj := hv.slotsValid j (by rw [txAccSpecs_length]; exact hj); unfold ValidAccSlot at hSj; simp only [hndj, Bool.false_eq_true, ↓reduceIte] at hSj
  have hBndJ := accStride_bounds _ hSj.2.2.2.2.2.2.2.2
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hSzEq : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    have hEq := congrArg UInt64.toNat (hSj.2.2.2.2.2.2.2.1.symm.trans hIj.2.2.2.2.2.2.1)
    have hSm := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hEq; exact hEq
  have hStrJ : 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).stride.toNat := by
    unfold SerializedAccSpec.stride; simp only [hndj, Bool.false_eq_true, ↓reduceIte]; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hStrI : 8 ≤ ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).stride.toNat := by
    have hSi := hv.slotsValid i (by rw [txAccSpecs_length]; exact hi); unfold ValidAccSlot at hSi
    cases hdi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup with
    | true => unfold SerializedAccSpec.stride; simp [hdi]
    | false =>
      simp only [hdi, Bool.false_eq_true, ↓reduceIte] at hSi
      have hBndI := accStride_bounds _ hSi.2.2.2.2.2.2.2.2
      unfold SerializedAccSpec.stride; simp only [hdi, Bool.false_eq_true, ↓reduceIte]; omega
  rcases hD with d | d
  · left; omega
  · right; omega

/-- Op 4 (`handleUpdateOracle`) NEVER writes `InMktAdl` (`[mData + 256, mData + 304)`) of ANY market! -/
private theorem p4_op4_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  unfold Program.handleUpdateOracle at hCall
  obtain ⟨⟨mkt, auth, ixS, pid⟩, s0, hP2, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict2_ok_pure hP2; rw [hs0] at hP2 k
  obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h2).1] at k
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h3] at k
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨hs4, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k
  have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  have hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  let R4 : UInt64 → Prop := fun x => inSpanNat mData MktOff.size.toNat x ∧ ¬ InMktAdl mData x
  have hMOff : ∀ (off : UInt64) (w : Nat), off.toNat + w ≤ MktOff.size.toNat → (off.toNat + w ≤ 256 ∨ 304 ≤ off.toNat) →
      ∀ x, inSpanNat (mData + off) w x → R4 x := fun off w hw hOut x hx => by
    have hmo := u64_add_nw (a := mData) (b := off) (by omega)
    unfold inSpanNat at hx; rw [hmo] at hx
    refine ⟨⟨by omega, by omega⟩, fun hA => ?_⟩
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hMNW hA; omega
  have hSt64 : ∀ (off v : UInt64), off.toNat + 8 ≤ MktOff.size.toNat → (off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat) →
      CpiFreeSpec R4 0 (storeU64 mData off v) := fun off v hw hOut =>
    cfs_rawStoreU64 (mData + off) v (by rw [u64_add_nw (by omega)]; omega) (fun x _ hx => hMOff off 8 hw hOut x hx)
  have hSt8 : ∀ (off : UInt64) (v : UInt8), off.toNat + 1 ≤ MktOff.size.toNat → (off.toNat + 1 ≤ 256 ∨ 304 ≤ off.toNat) →
      CpiFreeSpec R4 0 (storeU8 mData off v) := fun off v hw hOut =>
    cfs_rawStoreU8 (mData + off) v (fun _ => hMOff off 1 hw hOut (mData + off) (by unfold inSpanNat; exact ⟨Nat.le_refl _, by omega⟩))
  have hAdd64 : ∀ (off v : UInt64), off.toNat + 8 ≤ MktOff.size.toNat → (off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat) →
      CpiFreeSpec R4 0 (Program.addU64At mData off v) := fun off v hw hOut => by
    unfold Program.addU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => hSt64 off _ hw hOut
  have hSub64 : ∀ (off v : UInt64), off.toNat + 8 ≤ MktOff.size.toNat → (off.toNat + 8 ≤ 256 ∨ 304 ≤ off.toNat) →
      CpiFreeSpec R4 0 (Program.subU64At mData off v) := fun off v hw hOut => by
    unfold Program.subU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ => hSt64 off _ hw hOut
  have hBody : CpiFreeSpec R4 256 (do
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) PErr.invalidStatus
      Program.requireKeyEq (AccountView.keyPtr auth) (mData + MktOff.oracleAuth) PErr.unauthorized
      let curSlot ← Program.getClockSlot
      let lastSlot ← loadU64 mData MktOff.lastOracleSlot
      SolanaM.require (curSlot > lastSlot) PErr.oracleSameSlot
      let newPrice ← loadU64 ixS.ptr 1; let fundSign ← loadU8 ixS.ptr 9; let fundE6 ← loadU64 ixS.ptr 10
      SolanaM.require (newPrice > 0 && newPrice <= MAX_PRICE) PErr.invalidParams
      let oldPrice ← loadU64 mData MktOff.markPrice
      let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
      let mut effFundSign : UInt8 := 0; let mut effFundE6 : UInt64 := 0
      if isEmpty then
        SolanaM.require (fundE6 == 0) PErr.oracleClamp
        storeU64 mData MktOff.lastRampSlot 0; storeU64 mData MktOff.insFronted 0
        if (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 mData MktOff.premiumEwma PREM_ZERO
      else
        let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
        let effMaxMove := if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
        let maxAllowed ← Math.mulDiv64 oldPrice effMaxMove BPS_DEN
        let fundingCfg ← loadU64 mData MktOff.fundingCfg
        if fundingCfg != 0 then
          SolanaM.require (fundE6 == 0) PErr.invalidParams; SolanaM.require (diff <= maxAllowed) PErr.oracleClamp
          let remBudget := maxAllowed - diff; let dtRaw := curSlot - lastSlot
          let maxStale ← loadU64 mData MktOff.maxStaleness; let dt := if dtRaw < maxStale then dtRaw else maxStale
          let curPrem ← loadU64 mData MktOff.premiumEwma
          let (fs, fe, nextPrem) ← Program.computeBuiltInFunding fundingCfg curPrem oldPrice remBudget dt
          storeU64 mData MktOff.premiumEwma nextPrem; effFundSign := fs; effFundE6 := fe
        else
          SolanaM.require ((← checkedAdd64 diff fundE6) <= maxAllowed) PErr.oracleClamp
          effFundSign := fundSign; effFundE6 := fundE6
        let rampThresh := maxAllowed >>> 1
        if maxAllowed > 0 && diff >= rampThresh then storeU64 mData MktOff.lastRampSlot curSlot
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
      if newPrice > oldPrice then
        Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
        let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
        Program.subU64At mData MktOff.kShort dkS
      else if oldPrice > newPrice then
        let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
        Program.subU64At mData MktOff.kLong dkL
        Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
      if effFundE6 > 0 then
        if effFundSign == 0 then
          let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
        else
          let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
          Program.subU64At mData MktOff.kShort dkS
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
      storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) := by
    apply cfs_bind0 (cfs_loadU8 _ _); intro _
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_requireKeyEq _ _ _); intro _
    apply cfs_bind_le (d1 := 40) (d2 := 216) (by omega) cfs_getClockSlot; intro curSlot
    apply cfs_bind0 (cfs_loadU64 _ _); intro lastSlot
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro newPrice
    apply cfs_bind0 (cfs_loadU8 _ _); intro fundSign
    apply cfs_bind0 (cfs_loadU64 _ _); intro fundE6
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro oldPrice
    let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
    apply cfs_bind0 (cfs_loadU64 _ _); intro oiL
    apply cfs_bind0 (cfs_loadU64 _ _); intro oiS
    apply cfs_bind0 (cfs_loadU64 _ _); intro rL
    apply cfs_bind0 (cfs_loadU64 _ _); intro rS
    have hAfterEmpty : ∀ (_ : Unit) (eSign : UInt8) (eFund : UInt64), CpiFreeSpec R4 120 (do
        let maxOiCur := if oiL > oiS then oiL else oiS
        if maxOiCur > 0 then do
          let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
          SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
        let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
        if newPrice > oldPrice then do
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
          let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
          Program.subU64At mData MktOff.kShort dkS
        else if oldPrice > newPrice then do
          let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
        if eFund > 0 then
          if eSign == 0 then do
            let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
          else do
            let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
            Program.subU64At mData MktOff.kShort dkS
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun _ eSign eFund => by
      have hEnd : ∀ _ : Unit, CpiFreeSpec R4 0 (do
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun _ =>
        cfs_bind0 (hSt64 MktOff.markPrice newPrice (by decide) (Or.inl (by decide))) fun _ =>
        cfs_bind0 (hSt64 MktOff.lastOracleSlot curSlot (by decide) (Or.inl (by decide))) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
      have hAfterNot : ∀ _ : Unit, CpiFreeSpec R4 112 (do
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then do
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
            Program.subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then do
            let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
          if eFund > 0 then
            if eSign == 0 then do
              let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
            else do
              let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
              Program.subU64At mData MktOff.kShort dkS
              Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun _ => by
        apply cfs_bind0 (cfs_loadU64 _ _); intro adlL
        apply cfs_bind0 (cfs_loadU64 _ _); intro adlS
        have hAfterPrice : ∀ _ : Unit, CpiFreeSpec R4 40 (do
            if eFund > 0 then
              if eSign == 0 then do
                let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
              else do
                let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
                Program.subU64At mData MktOff.kShort dkS
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun _ =>
          cfs_ite (fun _ => cfs_ite
            (fun _ =>
              have hAfterDkL : ∀ dkL : UInt64, CpiFreeSpec R4 16 (do Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE); storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot; log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun dkL =>
                cfs_bind0 (hSub64 MktOff.kLong dkL (by decide) (Or.inr (by decide))) fun _ =>
                cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) fun _ => cfs_bind0 (hAdd64 MktOff.kShort _ (by decide) (Or.inr (by decide))) hEnd
              cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAfterDkL)) (fun _ => cfs_bind_le (d1 := 8) (d2 := 16) (by omega) (cfs_mulDiv64Ceil _ _ _) hAfterDkL))
            (fun _ =>
              have hAfterDkS : ∀ dkS : UInt64, CpiFreeSpec R4 16 (do Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE); storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot; log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun dkS =>
                cfs_bind0 (hSub64 MktOff.kShort dkS (by decide) (Or.inr (by decide))) fun _ =>
                cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) fun _ => cfs_bind0 (hAdd64 MktOff.kLong _ (by decide) (Or.inr (by decide))) hEnd
              cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAfterDkS)) (fun _ => cfs_bind_le (d1 := 8) (d2 := 16) (by omega) (cfs_mulDiv64Ceil _ _ _) hAfterDkS)))
            fun _ => cfs_le (by omega) (hEnd ())
        exact cfs_ite (fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 64) (by omega) (cfs_mulDiv64 _ _ _) fun _ =>
          cfs_bind0 (hAdd64 MktOff.kLong _ (by decide) (Or.inr (by decide))) fun _ =>
          have hAD : ∀ dkS : UInt64, CpiFreeSpec R4 40 (do
              Program.subU64At mData MktOff.kShort dkS
              if eFund > 0 then
                if eSign == 0 then
                  let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
                  Program.subU64At mData MktOff.kLong dkL
                  Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
                  Program.subU64At mData MktOff.kShort dkS
                  Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun dkS =>
            cfs_bind0 (hSub64 MktOff.kShort dkS (by decide) (Or.inr (by decide))) hAfterPrice
          cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAD)) (fun _ => cfs_bind_le (d1 := 8) (d2 := 40) (by omega) (cfs_mulDiv64Ceil _ _ _) hAD))
          fun _ => cfs_ite (fun _ =>
            have hAD : ∀ dkL : UInt64, CpiFreeSpec R4 56 (do
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
                if eFund > 0 then
                  if eSign == 0 then
                    let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
                    Program.subU64At mData MktOff.kLong dkL
                    Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
                  else
                    let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
                    Program.subU64At mData MktOff.kShort dkS
                    Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
                storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
                log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun dkL =>
              cfs_bind0 (hSub64 MktOff.kLong dkL (by decide) (Or.inr (by decide))) fun _ =>
              cfs_bind_le (d1 := 8) (d2 := 40) (by omega) (cfs_mulDiv64 _ _ _) fun _ => cfs_bind0 (hAdd64 MktOff.kShort _ (by decide) (Or.inr (by decide))) hAfterPrice
            cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAD)) (fun _ => cfs_bind_le (d1 := 8) (d2 := 56) (by omega) (cfs_mulDiv64Ceil _ _ _) hAD))
            fun _ => cfs_le (by omega) (hAfterPrice ())
      exact cfs_ite (fun _ => cfs_bind_le (d1 := 8) (d2 := 112) (by omega) (cfs_mulDiv64Ceil _ _ _) fun _ => cfs_bind0 (cfs_require _ _) hAfterNot)
        fun _ => cfs_le (by omega) (hAfterNot ())
    exact cfs_ite (fun _ =>
      cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (hSt64 MktOff.lastRampSlot 0 (by decide) (Or.inl (by decide))) fun _ =>
      cfs_bind0 (hSt64 MktOff.insFronted 0 (by decide) (Or.inl (by decide))) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ => cfs_bind0 (hSt8 MktOff.deficitMode 0 (by decide) (Or.inl (by decide))) fun _ => cfs_bind0 (hSt64 MktOff.premiumEwma PREM_ZERO (by decide) (Or.inr (by decide))) fun _ => cfs_le (by omega) (hAfterEmpty () 0 0))
        (fun _ => cfs_bind0 (hSt64 MktOff.premiumEwma PREM_ZERO (by decide) (Or.inr (by decide))) fun _ => cfs_le (by omega) (hAfterEmpty () 0 0)))
      fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 208) (by omega) (cfs_mulDiv64 _ _ _) fun maxAllowed =>
      cfs_bind0 (cfs_loadU64 _ _) fun fundingCfg =>
      have hAfterCfg : ∀ (_ : Unit) (eSign : UInt8) (eFund : UInt64), CpiFreeSpec R4 120 (do
          let rampThresh := maxAllowed >>> 1
          if maxAllowed > 0 && diff >= rampThresh then storeU64 mData MktOff.lastRampSlot curSlot
          let maxOiCur := if oiL > oiS then oiL else oiS
          if maxOiCur > 0 then do let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then do
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
            let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
            Program.subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then do
            let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
          if eFund > 0 then
            if eSign == 0 then do
              let dkL ← if rL == 0 then pure eFund else Math.mulDiv64Ceil oiL eFund rL
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS eFund ADL_ONE)
            else do
              let dkS ← if rS == 0 then pure eFund else Math.mulDiv64Ceil oiS eFund rS
              Program.subU64At mData MktOff.kShort dkS
              Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL eFund ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice eSign.toUInt64 eFund) := fun _ eSign eFund =>
        cfs_ite (fun _ => cfs_bind0 (hSt64 MktOff.lastRampSlot curSlot (by decide) (Or.inl (by decide))) fun _ => hAfterEmpty () eSign eFund) fun _ => hAfterEmpty () eSign eFund
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
        cfs_bind_le (d1 := 64) (d2 := 120) (by omega) (cfs_computeBuiltInFunding_pure _ _ _ _ _) fun r =>
        cfs_bind0 (hSt64 MktOff.premiumEwma r.2.2 (by decide) (Or.inr (by decide))) fun _ => hAfterCfg () r.1 r.2.1)
        fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ => cfs_le (by omega) (hAfterCfg () fundSign fundE6)
  have ⟨_, _, _, _, hMem⟩ := hBody.2 sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
  intro j hj hnd hkj x hx
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by
    have ⟨h1, _⟩ := inMktAdl_to_bounds hJNW hx
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have := hIj.1; omega
  refine hMem x hxLo fun hR4 => ?_
  by_cases hEq : j = jm
  · subst hEq; exact hR4.2 hx
  · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM
      (by have := inMktAdl_in_mkt hJNW hx; unfold inSpanNat at this ⊢; rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)] at this; rw [hOr, hNoAdl.2.1]; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
      (by rw [hMSz]; omega) hR4.1

/-- Helper for Op 8 (`handleDepositInsurance`) non-donate path after insurance record initialization. -/
private theorem p4_op8_after_init
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {n amount totSh ins : UInt64} {dec : UInt8}
    {lp mint tokP : AccountView} {ixS : LeanSVM.ByteSlice} {pid : Ptr}
    {jd jm jr jlt jv : Nat} {u sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjr : jr < metas.length)
    (hjlt : jlt < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false)
    (hndLT : ((txAccSpecs c metas signers)[jlt]'(by rw [txAccSpecs_length]; exact hjlt)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hP0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd, ixS, pid) (serializeTx c metas signers ix progId))
    (hRD : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
    (hRM : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
    (hRR : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr))
    (hRLp : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) lp)
    (hRLT : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt))
    (hRMint : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) mint)
    (hRV : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv))
    (hRT : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (serializeTx c metas signers ix progId) tokP)
    (ndD : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) = ABI.nonDupMarker)
    (ndM : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) = ABI.nonDupMarker)
    (ndR : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr) = ABI.nonDupMarker)
    (ndLp : (serializeTx c metas signers ix progId).mem lp = ABI.nonDupMarker)
    (ndLT : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) = ABI.nonDupMarker)
    (ndMint : (serializeTx c metas signers ix progId).mem mint = ABI.nonDupMarker)
    (ndV : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) = ABI.nonDupMarker)
    (ndT : (serializeTx c metas signers ix progId).mem tokP = ABI.nonDupMarker)
    (hDLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + ABI.accDataLenOffset) = DexOff.size)
    (hMLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + ABI.accDataLenOffset) = MktOff.size)
    (hRLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr + ABI.accDataLenOffset) = InsOff.size)
    (hTokId : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr tokP) = splTokenProgId)
    (hCpiU : u.cpiHandler = defaultCpiHandler)
    (hSpULo : 1024 ≤ u.stackSp.toNat) (hSpUHi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMemU : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
         inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x ∨
         inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x) →
      u.mem x = (serializeTx c metas signers ix progId).mem x)
    (ku : (do
        let minted ← if totSh == 0 then do SolanaM.require (amount >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amount
                     else do SolanaM.require (ins > 0) PErr.nonzeroState; Math.mulDiv64 amount totSh ins
        SolanaM.require (minted > 0) PErr.invalidParams
        LeanSVM.CPI.tokenTransferChecked tokP (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) mint (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) lp amount dec
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance amount
        if totSh == 0 && ins > 0 then Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares ins
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares minted
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares minted
        let curSlot ← Program.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.lastDepositBucket curBucket.toUInt32) u = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length) (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen
  have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
  have ⟨_, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ ixS pid hP0).1 _ hRM ndM
  have ⟨_, hRHi⟩ := (hWf n _ ixS pid hP0).1 _ hRR ndR
  have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hRNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hRLen] at hRHi; omega
  let R8 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  have hOwnM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).owner = progId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.1
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = mKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnM j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  have hInMkt : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := fun j hj hnd hkj x hx => by
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have := hIj.1; rw [hSzM j hj hkj]; exact ⟨by omega, by unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega⟩
  have hNotM256 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x := fun j hj hnd hkj x hx h256 => by
    by_cases hEq : j = jm
    · subst hEq; have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
        rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have ⟨h1, _⟩ := inMktAdl_to_bounds hJNW hx; unfold inSpanNat at h256; omega
    · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM (hInMkt j hj hnd hkj x hx).2 (by rw [hMSz]; decide) h256
  have hAfterMinted : ∀ (minted : UInt64) (v : SvmState), v.cpiHandler = defaultCpiHandler → 1000 ≤ v.stackSp.toNat → v.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R8 x → v.mem x = sPre.mem x) →
      (do
        SolanaM.require (minted > 0) PErr.invalidParams
        LeanSVM.CPI.tokenTransferChecked tokP (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) mint (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) lp amount dec
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance amount
        if totSh == 0 && ins > 0 then Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares ins
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares minted
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares minted
        let curSlot ← Program.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.lastDepositBucket curBucket.toUInt32) v = .ok () sPost →
      ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = sPre.mem x := fun minted v hCpiV hSpVLo hSpVHi hMemV kv => by
    obtain ⟨_, _, hm1, kv⟩ := bind_ok_elim kv; rw [(UserSecurity.require_ok_elim hm1).2] at kv
    obtain ⟨_, sT, hT, kv⟩ := bind_ok_elim kv
    have hNotHdr : ∀ (a : AccountView), UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre a → sPre.mem a = ABI.nonDupMarker →
        ∀ x, inSpanNat a 88 x → ¬ R8 x := fun a ha nda x hx h => by
      rcases h with hd | hm | hr
      · exact p4_not_data_of_hdr hWf hP0 ha hRD nda ndD hDLen (Nat.le_refl _) hx hd
      · exact p4_not_data_of_hdr hWf hP0 ha hRM nda ndM hMLen (by decide) hx hm
      · exact p4_not_data_of_hdr hWf hP0 ha hRR nda ndR hRLen (Nat.le_refl _) hx hr
    have ⟨hTLo, hTHi⟩ := (hWf n _ ixS pid hP0).1 tokP hRT ndT
    have ⟨hLTLo, hLTHi⟩ := (hWf n _ ixS pid hP0).1 _ hRLT ndLT
    have ⟨hMintLo, hMintHi⟩ := (hWf n _ ixS pid hP0).1 mint hRMint ndMint
    have ⟨hVLo, hVHi⟩ := (hWf n _ ixS pid hP0).1 _ hRV ndV
    have ⟨hLpLo, hLpHi⟩ := (hWf n _ ixS pid hP0).1 lp hRLp ndLp
    have hTokIdV : LeanSVM.Verify.readPubkey v (AccountView.keyPtr tokP) = splTokenProgId := by
      rw [ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s2 := sPre)
        (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega)
        (fun x hxLo hx => hMemV x hxLo (hNotHdr tokP hRT ndT x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.keyPtr_toNat (by omega)] at hx; omega)))]; exact hTokId
    have ⟨_, _, hSpTEq, hLTOv, hVOv, _, _, hTFr, _, _⟩ := ChainSplLaws.defaultCpi_tokenTransferChecked_general_ok tokP _ mint _ lp amount dec v sT hCpiV (by omega) hSpVHi
      hTLo (by omega) hLTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
      hMintLo (by omega) hVLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) hLpLo (by omega) hTokIdV hT
    have hLTO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId := by
      rw [← hLTOv]; exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := v) (s2 := sPre)
        (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega)
        (fun x hxLo hx => hMemV x hxLo (hNotHdr _ hRLT ndLT x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)] at hx; omega)))).symm
    have hVO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId := by
      rw [← hVOv]; exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := v) (s2 := sPre)
        (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega)
        (fun x hxLo hx => hMemV x hxLo (hNotHdr _ hRV ndV x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)] at hx; omega)))).symm
    have hSuf : CpiFreeSpec R8 40 (do
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance amount
        if totSh == 0 && ins > 0 then Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares ins
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares minted
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares minted
        let curSlot ← Program.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.lastDepositBucket curBucket.toUInt32) :=
      cfs_bind0 (cfs_addU64At_in hDNW (by decide) (fun _ h => Or.inl h)) fun _ =>
      cfs_bind0 (cfs_addU64At_in hDNW (by decide) (fun _ h => Or.inl h)) fun _ =>
      cfs_bind0 (cfs_addU64At_in hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      have hRest : ∀ _ : Unit, CpiFreeSpec R8 40 (do
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares minted
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares minted
          let curSlot ← Program.getClockSlot
          let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.lastDepositBucket curBucket.toUInt32) := fun _ =>
        cfs_bind0 (cfs_addU64At_in hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
        cfs_bind0 (cfs_addU64At_in hRNW (by decide) (fun _ h => Or.inr (Or.inr h))) fun _ =>
        cfs_bind_r0 cfs_getClockSlot fun _ =>
        cfs_rawStoreU32 _ _ (by have := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) (b := InsOff.lastDepositBucket) (by have : InsOff.lastDepositBucket.toNat = 4 := rfl; have : InsOff.size.toNat = 88 := rfl; omega); rw [this]; have : InsOff.lastDepositBucket.toNat = 4 := rfl; have : InsOff.size.toNat = 88 := rfl; omega)
          (fun x _ hx => Or.inr (Or.inr (by have := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) (b := InsOff.lastDepositBucket) (by have : InsOff.lastDepositBucket.toNat = 4 := rfl; have : InsOff.size.toNat = 88 := rfl; omega); unfold inSpanNat at hx ⊢; rw [this] at hx; have : InsOff.lastDepositBucket.toNat = 4 := rfl; have : InsOff.size.toNat = 88 := rfl; omega)))
      cfs_ite (fun _ => cfs_bind0 (cfs_addU64At_in hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))) hRest) fun _ => hRest ()
    have hSpTNat : sT.stackSp.toNat = v.stackSp.toNat - 376 := by
      rw [hSpTEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (376 : UInt64).toNat = 376 := rfl; omega))]; rfl
    have ⟨_, _, _, _, hSM⟩ := hSuf.2 sT () sPost (by omega) (by omega) kv
    intro j hj hnd hkj x hx
    have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hNR8 : ¬ R8 x := fun hr => by
      rcases hr with hd | hm | hrr
      · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
      · exact hNotM256 j hj hnd hkj x hx hm
      · exact not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega) hrr
    exact (hSM x hxLo hNR8).trans ((hTFr x hxLo
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplSlot j jlt hj hjlt hndLT hkj hLTO) hnd hndLT hxIn (by omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))).trans (hMemV x hxLo hNR8))
  rcases ite_ok_elim ku with ⟨_, hm⟩ | ⟨_, hm⟩
  · obtain ⟨_, _, hm1, hm⟩ := bind_ok_elim hm; rw [(UserSecurity.require_ok_elim hm1).2] at hm
    obtain ⟨minted, _, hm2, ku'⟩ := bind_ok_elim hm; cases hm2
    exact hAfterMinted amount u hCpiU (by omega) hSpUHi hMemU ku'
  · obtain ⟨_, _, hm1, hm⟩ := bind_ok_elim hm; rw [(UserSecurity.require_ok_elim hm1).2] at hm
    obtain ⟨minted, v, hm2, ku'⟩ := bind_ok_elim hm
    have ⟨hCpiV, _, hle, hlo, hmv⟩ := (cfs_mulDiv64 (R := fun _ => False) _ _ _).2 u minted v (by omega) hSpUHi hm2
    exact hAfterMinted minted v (hCpiV.trans hCpiU) (by omega) (by omega) (fun x hx hnr => (hmv x hx id).trans (hMemU x hx hnr)) ku'

/-- Op 8 (`handleDepositInsurance`) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op8_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  have hOwnM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).owner = progId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.1
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = mKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnM j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  unfold Program.handleDepositInsurance at hCall
  obtain ⟨⟨dex, mkt, rec, lp, lpTok, mint, vp, tokP, ixS, pid⟩, s0, hP8, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parse8_ok_pure hP8; rw [hs0] at hP8 k
  obtain ⟨n, hP0, _, hRD, hRM, hRR, hRLp, hRLT, hRMint, hRV, hRT⟩ := UserSecurity.parse8_reach hP8
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; have ⟨ndD, hs1⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h1; rw [hs1] at k
  obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; have ⟨ndM, hs2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h2; rw [hs2] at k
  obtain ⟨_, _, h3, k⟩ := bind_ok_elim k; have ⟨ndLp, hs3⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h3; rw [hs3] at k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; have ⟨ndLT, hs4⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; rw [hs4] at k
  obtain ⟨_, _, h5, k⟩ := bind_ok_elim k; have ⟨ndMint, hs5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; rw [hs5] at k
  obtain ⟨_, _, h6, k⟩ := bind_ok_elim k; have ⟨ndV, hs6⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h6; rw [hs6] at k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; have ⟨ndT, hs7⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h7; rw [hs7] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h8).2] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h9).1] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h10] at k
  obtain ⟨_, _, h11, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h11] at k
  obtain ⟨_, _, h12, k⟩ := bind_ok_elim k; have ⟨hs12, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; rw [hs12] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; have ⟨hs13, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h13; rw [hs13] at k
  obtain ⟨_, _, h14, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h14).1] at k
  obtain ⟨_, _, h15, k⟩ := bind_ok_elim k; have ⟨hs15, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h15; rw [hs15] at k
  obtain ⟨_, _, h16, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.requireKeyNe_ok h16).1] at k
  obtain ⟨_, _, h17, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h17).2] at k
  obtain ⟨_, _, h18, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h18).2] at k
  obtain ⟨amount, _, h19, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h19).2] at k
  obtain ⟨_, _, h20, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h20).2] at k
  have ⟨donate, k⟩ : ∃ donate : UInt8,
      (do
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        if donate != 0 then
          LeanSVM.CPI.tokenTransferChecked tokP lpTok mint vp lp amount dec
          Program.addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount
          Program.addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amount
          Program.addU64At (AccountView.dataPtr mkt) MktOff.insurance amount
        else
          let totSh ← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares
          let ins ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
          let isEmpty := (← loadU64 (AccountView.dataPtr mkt) MktOff.oiLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.oiShort) == 0 &&
                         (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0
          let fronted ← if isEmpty then pure 0 else loadU64 (AccountView.dataPtr mkt) MktOff.insFronted
          SolanaM.require (fronted == 0) PErr.nonzeroState
          Program.requireNonDup rec; Program.requireWritable rec
          Program.requireKeyEq (AccountView.ownerPtr rec) pid Err.illegalOwner
          SolanaM.require ((← AccountView.dataLen rec) == InsOff.size) Err.invalidAccountData
          let rData := AccountView.dataPtr rec; let mid ← loadU64 (AccountView.dataPtr mkt) MktOff.marketId
          if (← loadU32 rData InsOff.magic) == 0 then
            Program.zeroWordsLoop rData 0 (InsOff.size >>> 3); storeU32 rData InsOff.magic MAGIC_INSURANCE
            storeU64 rData InsOff.marketId mid; pubkeyCopy (rData + InsOff.owner) (AccountView.keyPtr lp)
            pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr mkt)
          else
            SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq (AccountView.keyPtr lp) (rData + InsOff.owner) PErr.ownerMismatch
            Program.requireKeyEq (AccountView.keyPtr mkt) (rData + InsOff.market) PErr.marketMismatch
            SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
          let minted ← if totSh == 0 then do SolanaM.require (amount >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amount
                       else do SolanaM.require (ins > 0) PErr.nonzeroState; Math.mulDiv64 amount totSh ins
          SolanaM.require (minted > 0) PErr.invalidParams
          LeanSVM.CPI.tokenTransferChecked tokP lpTok mint vp lp amount dec
          Program.addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amount
          Program.addU64At (AccountView.dataPtr dex) DexOff.totalInsurance amount
          Program.addU64At (AccountView.dataPtr mkt) MktOff.insurance amount
          if totSh == 0 && ins > 0 then Program.addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares ins
          Program.addU64At (AccountView.dataPtr mkt) MktOff.totalInsShares minted
          Program.addU64At rData InsOff.shares minted
          let curSlot ← Program.getClockSlot
          let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) sPre = .ok () sPost := by
    rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
    · obtain ⟨v, s21, hf, k'⟩ := bind_ok_elim hBr; rw [(UserSecurity.loadU8_ok_pure hf).2] at k'; exact ⟨v, k'⟩
    · obtain ⟨_, s21, hf, k'⟩ := bind_ok_elim hBr; cases hf; exact ⟨0, k'⟩
  obtain ⟨dec, _, h22, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h22).2] at k
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have ⟨hDLo, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
  have ⟨hMLo, hMHi⟩ := (hWf n _ ixS pid hP0).1 _ hRM ndM
  have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hInMkt : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := fun j hj hnd hkj x hx => by
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have := hIj.1; rw [hSzM j hj hkj]; exact ⟨by omega, by unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega⟩
  have hNotM256 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x := fun j hj hnd hkj x hx h256 => by
    by_cases hEq : j = jm
    · subst hEq; have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
        rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have ⟨h1, _⟩ := inMktAdl_to_bounds hJNW hx; unfold inSpanNat at h256; omega
    · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM (hInMkt j hj hnd hkj x hx).2 (by rw [hMSz]; decide) h256
  by_cases hDon : (donate != 0) = true
  · simp only [hDon, ↓reduceIte] at k
    obtain ⟨_, sT, hT, k⟩ := bind_ok_elim k
    have ⟨hTLo, hTHi⟩ := (hWf n _ ixS pid hP0).1 tokP hRT ndT
    have ⟨hLTLo, hLTHi⟩ := (hWf n _ ixS pid hP0).1 _ hRLT ndLT
    have ⟨hMintLo, hMintHi⟩ := (hWf n _ ixS pid hP0).1 mint hRMint ndMint
    have ⟨hVLo, hVHi⟩ := (hWf n _ ixS pid hP0).1 _ hRV ndV
    have ⟨hLpLo, hLpHi⟩ := (hWf n _ ixS pid hP0).1 lp hRLp ndLp
    have ⟨_, _, hSpTEq, hLTO, hVO, _, _, hTFr, _, _⟩ := ChainSplLaws.defaultCpi_tokenTransferChecked_general_ok tokP _ mint _ lp amount dec sPre sT
      hRes.2.2.1 (by rw [hRes.1]; omega) (by rw [hRes.1]; exact Nat.le_refl _)
      hTLo (by omega) hLTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
      hMintLo (by omega) hVLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) hLpLo (by omega) hTokId hT
    have hSuf : CpiFreeSpec (fun x => inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x) 0 (do
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance amount
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance amount) :=
      cfs_bind0 (cfs_addU64At_in hDNW (by decide) (fun _ h => Or.inl h)) fun _ =>
      cfs_bind0 (cfs_addU64At_in hDNW (by decide) (fun _ h => Or.inl h)) fun _ =>
      cfs_addU64At_in hMNW256 (by decide) (fun _ h => Or.inr h)
    have hSpTHi : sT.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hSpTEq, hRes.1, u64_sub_nw (by have : (376 : UInt64).toNat = 376 := rfl; omega)]; omega
    have ⟨_, _, _, _, hSM⟩ := hSuf.2 sT () sPost (Nat.zero_le _) hSpTHi k
    intro j hj hnd hkj x hx
    have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hND := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
    exact (hSM x hxLo (fun hr => hr.elim hND (hNotM256 j hj hnd hkj x hx))).trans
      (hTFr x hxLo (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplSlot j jlt hj hjlt hndLT hkj hLTO) hnd hndLT hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega)))
  · simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k
    obtain ⟨totSh, _, ha1, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha1).2] at k
    obtain ⟨ins, _, ha2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha2).2] at k
    obtain ⟨_, _, ha3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha3).2] at k
    obtain ⟨_, _, ha4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha4).2] at k
    obtain ⟨_, _, ha5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha5).2] at k
    obtain ⟨_, _, ha6, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha6).2] at k
    have ⟨fronted, k⟩ : ∃ fronted : UInt64,
        (do
          SolanaM.require (fronted == 0) PErr.nonzeroState
          Program.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr); Program.requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)
          Program.requireKeyEq (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) pid Err.illegalOwner
          SolanaM.require ((← AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) == InsOff.size) Err.invalidAccountData
          let rData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr); let mid ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.marketId
          if (← loadU32 rData InsOff.magic) == 0 then
            Program.zeroWordsLoop rData 0 (InsOff.size >>> 3); storeU32 rData InsOff.magic MAGIC_INSURANCE
            storeU64 rData InsOff.marketId mid; pubkeyCopy (rData + InsOff.owner) (AccountView.keyPtr lp)
            pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
          else
            SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq (AccountView.keyPtr lp) (rData + InsOff.owner) PErr.ownerMismatch
            Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (rData + InsOff.market) PErr.marketMismatch
            SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
          let minted ← if totSh == 0 then do SolanaM.require (amount >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; pure amount
                       else do SolanaM.require (ins > 0) PErr.nonzeroState; Math.mulDiv64 amount totSh ins
          SolanaM.require (minted > 0) PErr.invalidParams
          LeanSVM.CPI.tokenTransferChecked tokP (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) mint (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) lp amount dec
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance amount
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance amount
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance amount
          if totSh == 0 && ins > 0 then Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares ins
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares minted
          Program.addU64At rData InsOff.shares minted
          let curSlot ← Program.getClockSlot
          let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) sPre = .ok () sPost := by
      rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
      · obtain ⟨_, s7, hf, k'⟩ := bind_ok_elim hBr; cases hf; exact ⟨0, k'⟩
      · obtain ⟨v, s7, hf, k'⟩ := bind_ok_elim hBr; rw [(UserSecurity.loadU64_ok_pure hf).2] at k'; exact ⟨v, k'⟩
    obtain ⟨_, _, ha8, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ha8).2] at k
    obtain ⟨_, _, ha9, k⟩ := bind_ok_elim k; have ⟨ndR, hsa9⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha9; rw [hsa9] at k
    obtain ⟨_, _, ha10, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ha10] at k
    obtain ⟨_, _, ha11, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha11).1] at k
    obtain ⟨_, _, ha12, k⟩ := bind_ok_elim k; have ⟨hRLen', hsa12⟩ := UserSecurity.loadU64_ok_pure ha12; rw [hsa12] at k
    obtain ⟨_, _, ha13, k⟩ := bind_ok_elim k; have ⟨hRLenB, hsa13⟩ := UserSecurity.require_ok_elim ha13; rw [hsa13] at k
    have hRLen : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr + ABI.accDataLenOffset) = InsOff.size := by
      have := beq_iff_eq.mp hRLenB; rwa [← hRLen']
    have hndR := hndRFn ndR
    have ⟨_, hRHi⟩ := (hWf n _ ixS pid hP0).1 _ hRR ndR
    have hRNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hRLen] at hRHi; omega
    obtain ⟨mid, _, ha14, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha14).2] at k
    obtain ⟨rMag, _, ha15, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU32_ok_pure ha15).2] at k
    let R8 : UInt64 → Prop := fun x =>
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x ∨
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x
    by_cases hM0 : (rMag == 0) = true
    · simp only [hM0, ↓reduceIte] at k
      have hRNWLt : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)).toNat + InsOff.size.toNat < 2 ^ 64 := by
        rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hRLen] at hRHi; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      obtain ⟨_, i1, hi1, k⟩ := bind_ok_elim k
      obtain ⟨_, i2, hi2, k⟩ := bind_ok_elim k
      obtain ⟨_, i3, hi3, k⟩ := bind_ok_elim k
      obtain ⟨_, i4, hi4, k⟩ := bind_ok_elim k
      obtain ⟨_, u, hi5, k⟩ := bind_ok_elim k
      have ⟨c1, _, le1, lo1, m1⟩ := (ChainOpSwap.cfs_zeroWordsLoop_in (R := R8) (sz := InsOff.size.toNat) hRNWLt (fun _ h => Or.inr (Or.inr h)) 11 0 (InsOff.size >>> 3) (by decide) (by decide)).2 sPre () i1 (Nat.zero_le _) (by rw [hRes.1]; exact Nat.le_refl _) hi1
      have ⟨c2, _, le2, lo2, m2⟩ := (cfs_storeU32_in (R := R8) (sz := InsOff.size.toNat) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 i1 () i2 (Nat.zero_le _) (by rw [hRes.1] at le1; exact le1) hi2
      have ⟨c3, _, le3, lo3, m3⟩ := (cfs_storeU64_in (R := R8) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 i2 () i3 (Nat.zero_le _) (by rw [hRes.1] at le1; omega) hi3
      have ⟨c4, _, le4, lo4, m4⟩ := (cfs_pubkeyCopy_in (R := R8) (sz := InsOff.size.toNat) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 i3 () i4 (Nat.zero_le _) (by rw [hRes.1] at le1; omega) hi4
      have ⟨c5, _, le5, lo5, m5⟩ := (cfs_pubkeyCopy_in (R := R8) (sz := InsOff.size.toNat) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 i4 () u (Nat.zero_le _) (by rw [hRes.1] at le1; omega) hi5
      exact p4_op8_after_init hB hNeSpl hOld hNoAdl hjd hjm hjr hjlt hjv hndD hndM hndR hndLT hndV hP0 hRD hRM hRR hRLp hRLT hRMint hRV hRT ndD ndM ndR ndLp ndLT ndMint ndV ndT hDLen hMLen hRLen hTokId
        (c5.trans (c4.trans (c3.trans (c2.trans (c1.trans hRes.2.2.1))))) (by rw [hRes.1] at lo1; omega) (by rw [hRes.1] at le1; omega)
        (fun x hx hnr => (m5 x hx hnr).trans ((m4 x hx hnr).trans ((m3 x hx hnr).trans ((m2 x hx hnr).trans (m1 x hx hnr))))) k
    · simp only [hM0, Bool.false_eq_true, ↓reduceIte] at k
      obtain ⟨_, _, hb1, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU32_ok_pure hb1).2] at k
      obtain ⟨_, _, hb2, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb2).2] at k
      obtain ⟨_, _, hb3, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure hb3).1] at k
      obtain ⟨_, _, hb4, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure hb4).1] at k
      obtain ⟨_, _, hb5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure hb5).2] at k
      obtain ⟨_, _, hb6, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim hb6).2] at k
      exact p4_op8_after_init hB hNeSpl hOld hNoAdl hjd hjm hjr hjlt hjv hndD hndM hndR hndLT hndV hP0 hRD hRM hRR hRLp hRLT hRMint hRV hRT ndD ndM ndR ndLp ndLT ndMint ndV ndT hDLen hMLen hRLen hTokId
        hRes.2.2.1 (by rw [hRes.1]; omega) (by rw [hRes.1]; exact Nat.le_refl _) (fun _ _ _ => rfl) k

/-- Op 9 (`handleWithdrawInsurance`) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op9_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  have hOwnM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).owner = progId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.1
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = mKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnM j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  unfold Program.handleWithdrawInsurance at hCall
  obtain ⟨⟨dex, mkt, rec, lp, dTok, mint, vp, tokP, ixS, pid⟩, _, hP8, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict8_ok_pure hP8; rw [hs0] at hP8 k
  have ⟨ndD, ndM, ndR, _, ndDT, ndMint, ndV, ndT⟩ := ChainLift.parseStrict8_nonDup hP8
  obtain ⟨n, hP0, hRD, hRM, hRR, _, hRDT, hRMint, hRV, hRT⟩ := UserSecurity.parseStrict8_reach hP8
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h2).1] at k
  obtain ⟨_, _, h3, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h3] at k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h4] at k
  obtain ⟨_, _, h5, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h5] at k
  obtain ⟨_, _, h6, k⟩ := bind_ok_elim k; have ⟨hs6, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; have ⟨hs7, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; rw [hs7] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; have ⟨hs8, _, hRLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; rw [hs8] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h9).1] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h10).1] at k
  obtain ⟨_, _, h11, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h11).1] at k
  obtain ⟨_, _, h12, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h12).2] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h13).2] at k
  obtain ⟨_, _, h14, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h14).2] at k
  obtain ⟨_, _, h15, k⟩ := bind_ok_elim k; have ⟨hs15, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h15; rw [hs15] at k
  obtain ⟨_, _, h16, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.requireKeyNe_ok h16).1] at k
  obtain ⟨ins, _, h17, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h17).2] at k
  obtain ⟨_, _, h18, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h18).2] at k
  obtain ⟨_, _, h19, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h19).2] at k
  obtain ⟨oiL, _, h20, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h20).2] at k
  obtain ⟨oiS, _, h21, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h21).2] at k
  obtain ⟨rBL, _, h22, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h22).2] at k
  obtain ⟨rBS, _, h23, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h23).2] at k
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
  obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
  have ⟨_, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ ixS pid hP0).1 _ hRM ndM
  have ⟨_, hRHi⟩ := (hWf n _ ixS pid hP0).1 _ hRR ndR
  have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hRNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)).toNat + InsOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hRLen] at hRHi; omega
  let R9 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x
  have hAfterCool : ∀ (u : SvmState), u.cpiHandler = defaultCpiHandler → 1024 ≤ u.stackSp.toNat → u.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = sPre.mem x) →
      (do
        let burnShares ← loadU64 ixS.ptr 1; SolanaM.require (burnShares > 0) PErr.invalidParams
        let curSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares
        let totSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares
        SolanaM.require (curSh <= totSh) PErr.nonzeroState; SolanaM.require (curSh >= burnShares) PErr.insufficientFunds
        let payout ← Math.mulDiv64 burnShares ins totSh
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.shares (curSh - burnShares)
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.totalInsShares burnShares
        if payout > 0 then do
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.insurance payout
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.totalInsurance payout
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBalance payout
          let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokP (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) mint (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) payout dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) bump) u = .ok () sPost →
      ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = sPre.mem x := fun u hCpiU hSpULo hSpUHi hMemU ku => by
    obtain ⟨burnSh, _, k1, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU64_ok_pure k1).2] at ku
    obtain ⟨_, _, k2, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.require_ok_elim k2).2] at ku
    obtain ⟨curSh, _, k3, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU64_ok_pure k3).2] at ku
    obtain ⟨totSh, _, k4, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU64_ok_pure k4).2] at ku
    obtain ⟨_, _, k5, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.require_ok_elim k5).2] at ku
    obtain ⟨_, _, k6, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.require_ok_elim k6).2] at ku
    obtain ⟨payout, u1, k7, ku⟩ := bind_ok_elim ku
    have ⟨hCpi1, _, hle1, hlo1, hm1⟩ := (cfs_mulDiv64 (R := fun _ => False) _ _ _).2 u payout u1 (by omega) hSpUHi k7
    obtain ⟨_, u2, k8, ku⟩ := bind_ok_elim ku
    have ⟨hCpi2, _, hle2, hlo2, hm2⟩ := (cfs_storeU64_in (R := R9) hRNW (by decide) (fun _ h => Or.inr (Or.inr h))).2 u1 () u2 (by omega) (by omega) k8
    obtain ⟨_, u3, k9, ku⟩ := bind_ok_elim ku
    have ⟨hCpi3, _, hle3, hlo3, hm3⟩ := (cfs_subU64At_in (R := R9) hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))).2 u2 () u3 (by omega) (by omega) k9
    have hMem3 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → u3.mem x = sPre.mem x := fun x hx hnr =>
      (hm3 x hx hnr).trans ((hm2 x hx hnr).trans ((hm1 x hx id).trans (hMemU x hx)))
    have hInMkt : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        ACC_MEM_LO.toNat ≤ x.toNat ∧ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x ∧ ¬ R9 x := fun j hj hnd hkj x hx => by
      have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
      have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
        rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
      have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
        rw [hSzM j hj hkj]; unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega
      refine ⟨by have := hIj.1; omega, hxIn, fun hr => ?_⟩
      rcases hr with hd | hm | hrr
      · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
      · by_cases hEq : j = jm
        · subst hEq; unfold inSpanNat at hm; omega
        · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; decide) hm
      · exact not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega) hrr
    by_cases hPos : payout > 0
    · simp only [hPos, ↓reduceIte] at ku
      obtain ⟨_, u4, m1, ku⟩ := bind_ok_elim ku; have ⟨hC4, _, hl4, ho4, hm4⟩ := (cfs_subU64At_in (R := R9) hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))).2 u3 () u4 (by omega) (by omega) m1
      obtain ⟨_, u5, m2, ku⟩ := bind_ok_elim ku; have ⟨hC5, _, hl5, ho5, hm5⟩ := (cfs_subU64At_in (R := R9) hDNW (by decide) (fun _ h => Or.inl h)).2 u4 () u5 (by omega) (by omega) m2
      obtain ⟨_, u6, m3, ku⟩ := bind_ok_elim ku; have ⟨hC6, _, hl6, ho6, hm6⟩ := (cfs_subU64At_in (R := R9) hDNW (by decide) (fun _ h => Or.inl h)).2 u5 () u6 (by omega) (by omega) m3
      obtain ⟨dec, _, m4, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU8_ok_pure m4).2] at ku
      obtain ⟨bump, _, m5, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU8_ok_pure m5).2] at ku
      have hMem6 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R9 x → u6.mem x = sPre.mem x := fun x hx hnr =>
        (hm6 x hx hnr).trans ((hm5 x hx hnr).trans ((hm4 x hx hnr).trans (hMem3 x hx hnr)))
      have hNotHdr : ∀ (a : AccountView), UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre a → sPre.mem a = ABI.nonDupMarker →
          ∀ x, inSpanNat a 88 x → ¬ R9 x := fun a ha nda x hx h => by
        rcases h with hd | hm | hr
        · exact p4_not_data_of_hdr hWf hP0 ha hRD nda ndD hDLen (Nat.le_refl _) hx hd
        · exact p4_not_data_of_hdr hWf hP0 ha hRM nda ndM hMLen (by decide) hx hm
        · exact p4_not_data_of_hdr hWf hP0 ha hRR nda ndR hRLen (Nat.le_refl _) hx hr
      have ⟨hTLo, hTHi⟩ := (hWf n _ ixS pid hP0).1 tokP hRT ndT
      have ⟨hVLo, hVHi⟩ := (hWf n _ ixS pid hP0).1 _ hRV ndV
      have ⟨hDTLo, hDTHi⟩ := (hWf n _ ixS pid hP0).1 _ hRDT ndDT
      have ⟨hDLo, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
      have hTokId6 : LeanSVM.Verify.readPubkey u6 (AccountView.keyPtr tokP) = splTokenProgId := by
        rw [ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s2 := sPre)
          (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega)
          (fun x hxLo hx => hMem6 x hxLo (hNotHdr tokP hRT ndT x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.keyPtr_toNat (by omega)] at hx; omega)))]; exact hTokId
      have ⟨hMintLo, hMintHi⟩ : ACC_MEM_LO.toNat ≤ mint.toNat ∧ mint.toNat + 88 ≤ 2 ^ 64 := by
        have ⟨a, b⟩ := (hWf n _ ixS pid hP0).1 mint hRMint ndMint; exact ⟨a, by omega⟩
      have hKsLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat := by
        rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
      have hKsHi : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + 32 ≤ 2 ^ 64 := by
        rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega
      have ⟨_, _, _, hVO6, hDTO6, _, hTFr, _, _⟩ := ChainSplLaws.defaultCpi_tokenTransferCheckedSigned_general_ok tokP _ mint _ _ payout dec TAG_DEX_VAULT _ bump u6 sPost
        (hC6.trans (hC5.trans (hC4.trans (hCpi3.trans (hCpi2.trans (hCpi1.trans hCpiU)))))) (by omega) (by omega)
        hTLo (by omega) hVLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
        hMintLo hMintHi hDTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
        hVLo (by omega) hKsLo hKsHi hTokId6 ku
      have hVO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId := by
        rw [← hVO6]; exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := u6) (s2 := sPre)
          (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega)
          (fun x hxLo hx => hMem6 x hxLo (hNotHdr _ hRV ndV x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)] at hx; omega)))).symm
      have hDTO : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId := by
        rw [← hDTO6]; exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := u6) (s2 := sPre)
          (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)]; omega)
          (fun x hxLo hx => hMem6 x hxLo (hNotHdr _ hRDT ndDT x (by unfold inSpanNat at hx ⊢; rw [ChainOpSplSwaps.ownerPtr_toNat (by omega)] at hx; omega)))).symm
      intro j hj hnd hkj x hx
      have ⟨hxLo, hxIn, hNR9⟩ := hInMkt j hj hnd hkj x hx
      exact (hTFr x hxLo
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))).trans (hMem6 x hxLo hNR9)
    · simp only [hPos, ↓reduceIte] at ku; cases ku
      intro j hj hnd hkj x hx
      have ⟨hxLo, _, hNR9⟩ := hInMkt j hj hnd hkj x hx
      exact hMem3 x hxLo hNR9
  let isEmpty := oiL == 0 && oiS == 0 && rBL == 0 && rBS == 0
  by_cases hNE : (!isEmpty) = true
  · simp only [isEmpty] at hNE; simp only [hNE, ↓reduceIte] at k
    obtain ⟨_, _, c1, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure c1).2] at k
    obtain ⟨_, _, c2, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c2).2] at k
    obtain ⟨_, _, c3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure c3).2] at k
    obtain ⟨_, _, c4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure c4).2] at k
    obtain ⟨_, _, c5, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c5).2] at k
    obtain ⟨_, u, c6, k⟩ := bind_ok_elim k
    have ⟨hCpiU, _, hle, hlo, hmu⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre _ u (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) c6
    obtain ⟨_, _, c7, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU32_ok_pure c7).2] at k
    obtain ⟨_, _, c8, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c8).2] at k
    exact hAfterCool u (hCpiU.trans hRes.2.2.1) (by rw [hRes.1] at hlo; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) (by rw [hRes.1] at hle; exact hle) (fun x hx => hmu x hx id) k
  · simp only [isEmpty] at hNE; simp only [hNE, Bool.false_eq_true, ↓reduceIte] at k
    exact hAfterCool sPre hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) (fun _ _ => rfl) k

/-- Op 10 (`handleRefreshLeg`) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op10_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleRefreshLeg ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleRefreshLeg at hCall
  obtain ⟨⟨n, dex, ixS, pid⟩, _, hP0, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseIxOnly_ok_pure hP0; rw [hs0] at hP0 k
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; have ⟨hn3B, hs1⟩ := UserSecurity.require_ok_elim h1; rw [hs1] at k
  have hn3 : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn3B)
  obtain ⟨mkt, _, h2, k⟩ := bind_ok_elim k; have hs2 := UserSecurity.nextCursor_ok_pure h2; rw [hs2] at h2 k
  obtain ⟨pfl, _, h3, k⟩ := bind_ok_elim k; have hs3 := UserSecurity.nextCursor_ok_pure h3; rw [hs3] at h3 k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; have ⟨ndD, hs4⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; rw [hs4] at k
  obtain ⟨_, _, h5, k⟩ := bind_ok_elim k; have ⟨ndM, hs5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; rw [hs5] at k
  obtain ⟨_, _, h6, k⟩ := bind_ok_elim k; have ⟨ndP, hs6⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h6; rw [hs6] at k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h7] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h8] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h9] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; have ⟨hs10, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; rw [hs10] at k
  obtain ⟨_, _, h11, k⟩ := bind_ok_elim k; have ⟨hs11, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h11; rw [hs11] at k
  obtain ⟨_, _, h12, k⟩ := bind_ok_elim k; have ⟨hs12, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; rw [hs12] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h13).1] at k
  obtain ⟨_, _, h14, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h14).1] at k
  obtain ⟨_, _, h15, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h15).2] at k
  obtain ⟨_, _, h16, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h16).2] at k
  obtain ⟨curSlot, sClk, h17, k⟩ := bind_ok_elim k
  have ⟨_, _, hSpCLe, hSpCLo, hMClk⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre curSlot sClk (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) h17
  obtain ⟨mid, _, h18, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h18).2] at k
  obtain ⟨sl, _, h19, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ h19] at k
  obtain ⟨_, _, h20, k⟩ := bind_ok_elim k; have ⟨hSlB, hs20⟩ := UserSecurity.require_ok_elim h20; rw [hs20] at k
  have hSlLt : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, _, h21, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h21).1] at k
  have ⟨optFlag, k⟩ : ∃ optFlag : UInt8,
      (if (optFlag == 2) = true then do
        let lp := Program.legPtrAt (AccountView.dataPtr pfl) sl
        let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK; SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr pfl) PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot
      else do
        let forceHaircut := optFlag != 0
        if forceHaircut then
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor pfl
          Program.requireNonDup owner
          Program.requireSigner owner
          Program.requireKeyEq (AccountView.keyPtr owner) (AccountView.dataPtr pfl + PflOff.owner) PErr.ownerMismatch
          let rawB ← loadU64 (Program.legPtrAt (AccountView.dataPtr pfl) sl) LegOff.rawBasis
          SolanaM.require (rawB == 0) PErr.nonzeroState
        let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) sl curSlot forceHaircut false
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) sl) sClk = .ok () sPost := by
    rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
    · obtain ⟨f, sOpt, hf, k'⟩ := bind_ok_elim hBr; rw [(UserSecurity.loadU8_ok_pure hf).2] at k'; exact ⟨f, k'⟩
    · obtain ⟨_, sOpt, hf, k'⟩ := bind_ok_elim hBr; cases hf; exact ⟨0, k'⟩
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, .zero⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, .next .zero h2⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
  have ⟨_, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ ixS pid hP0).1 _ hRM ndM
  have ⟨_, hPHi⟩ := (hWf n _ ixS pid hP0).1 _ hRP ndP
  have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let R10 : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 256 x ∨
    inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.size.toNat x
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hPostR10 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R10 x → sPost.mem x = sClk.mem x := by
    by_cases hF2 : (optFlag == 2) = true
    · simp only [hF2, ↓reduceIte] at k
      have hLpNW : (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
        have := UserSecurity.legPtrAt_bounds _ sl hPNW hSlLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hLpR : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl) PflOff.legStride.toNat x → R10 x := fun x hx =>
        Or.inr (Or.inr (by have := UserSecurity.legPtrAt_bounds _ sl hPNW hSlLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
      have hC : CpiFreeSpec R10 16 (do
          let lp := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl
          let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
          SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
          let kSide ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
          let entryK ← loadU64 lp LegOff.entryK; SolanaM.require (entryK > kSide) PErr.positionHealthy
          let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
          let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) PflOff.capital)
          let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
          SolanaM.require (loss > availTot) PErr.positionHealthy
          storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot) :=
        cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64CeilSat _ _ _) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_bind0 (cfs_storeU8_in hLpNW (by decide) hLpR) fun _ => cfs_storeU64_in hLpNW (by decide) hLpR
      exact (hC.2 sClk () sPost (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) k).2.2.2.2
    · simp only [hF2, Bool.false_eq_true, ↓reduceIte] at k
      have hTail : CpiFreeSpec R10 56 (do
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl curSlot (optFlag != 0) false
          Program.freeLegIfEmpty (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl) :=
        cfs_bind_r0 (cfs_settleAndRefreshLeg_in256 (optFlag != 0) false hDNW hMNW256 hPNW hSlLt (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))) fun _ =>
          cfs_freeLegIfEmpty_in hPNW hSlLt (fun _ h => Or.inr (Or.inr h))
      by_cases hFH : (optFlag != 0) = true
      · simp only [hFH, ↓reduceIte] at k
        obtain ⟨_, _, b1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim b1).2] at k
        obtain ⟨_, _, b2, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure b2] at k
        obtain ⟨_, _, b3, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok b3).2] at k
        obtain ⟨_, _, b4, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure b4).1] at k
        obtain ⟨_, _, b5, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure b5).1] at k
        obtain ⟨_, _, b6, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure b6).2] at k
        obtain ⟨_, _, b7, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim b7).2] at k
        exact (hTail.2 sClk () sPost (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) (by simpa [hFH] using k)).2.2.2.2
      · simp only [hFH, Bool.false_eq_true, ↓reduceIte] at k
        exact (hTail.2 sClk () sPost (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) (by simpa [hFH] using k)).2.2.2.2
  intro j hj hnd hkj x hx
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; omega
  have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
    rw [hSzM j hj hkj]; unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega
  have hNR10 : ¬ R10 x := fun hr => by
    rcases hr with hd | hm | hp
    · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
    · by_cases hEq : j = jm
      · subst hEq; unfold inSpanNat at hm; omega
      · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; decide) hm
    · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) hp
  exact (hPostR10 x hxLo hNR10).trans (hMClk x hxLo id)

/-- Op 11 (`handleTrade`) preserves `MktNoAdlState` for EVERY active `progId`-owned market (both `j = jm` and `j ≠ jm`)! -/
private theorem p4_op11_mktNoAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleTrade at hCall
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix0, pid⟩, _, hP6, k⟩ := bind_ok_elim hCall
  have hs0 := UserSecurity.parse6_ok_pure hP6; rw [hs0] at hP6 k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; have ⟨ndD, hs7⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h7; rw [hs7] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; have ⟨ndM, hs8⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h8; rw [hs8] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; have ⟨ndL, hs9⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h9; rw [hs9] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok h10).2] at k
  obtain ⟨_, _, h11, k⟩ := bind_ok_elim k; have ⟨ndS, hs11⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h11; rw [hs11] at k
  obtain ⟨ownerS, _, h12, k⟩ := bind_ok_elim k; rw [(UserSecurity.resolveDup_ok_pure h12).1] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h13).2] at k
  obtain ⟨_, _, h14, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h14).1] at k
  obtain ⟨_, _, h15, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h15).1] at k
  obtain ⟨_, _, h16, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h16] at k
  obtain ⟨_, _, h17, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h17] at k
  obtain ⟨_, _, h18, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h18] at k
  obtain ⟨_, _, h19, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h19] at k
  obtain ⟨_, _, h20, k⟩ := bind_ok_elim k; have ⟨hs20, hLNeSK⟩ := ChainOpSplSwaps.requireKeyNe_ok h20; rw [hs20] at k
  obtain ⟨_, _, h21, k⟩ := bind_ok_elim k; have ⟨hs21, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h21; rw [hs21] at k
  obtain ⟨_, _, h22, k⟩ := bind_ok_elim k; have ⟨hs22, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h22; rw [hs22] at k
  obtain ⟨_, _, h23, k⟩ := bind_ok_elim k; have ⟨hs23, _, hLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h23; rw [hs23] at k
  obtain ⟨_, _, h24, k⟩ := bind_ok_elim k; have ⟨hs24, _, hSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h24; rw [hs24] at k
  obtain ⟨_, _, h25, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h25).1] at k
  obtain ⟨_, _, h26, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h26).1] at k
  obtain ⟨_, _, h27, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h27).1] at k
  obtain ⟨_, _, h28, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h28).1] at k
  obtain ⟨_, _, h29, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h29).1] at k
  obtain ⟨mode, _, h30, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h30).2] at k
  obtain ⟨qty, _, h31, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h31).2] at k
  have ⟨execP, k⟩ : ∃ execP : UInt64,
      (do
        SolanaM.require (execP <= MAX_PRICE) PErr.invalidParams
        let nAccs ← numAccounts ACC_MEM_LO
        let trailCnt := if nAccs > 6 then nAccs - 6 else 0
        let trailStart ← if trailCnt > 0 then AccountView.nextCursor ownerSRaw else pure 0
        let mktArr ← stackAlloc 8; storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trailStart; storeU64 freshCtx 32 trailCnt
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr mkt); storeU64 args 8 mode.toUInt64; storeU8 args 9 1
        storeU64 args 16 qty; storeU64 args 24 execP; storeU64 args 32 freshCtx
        if mode == 4 then Program.tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
        else Program.tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args) sPre = .ok () sPost := by
    rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
    · obtain ⟨ep, s26, h26, k'⟩ := bind_ok_elim hBr; rw [(UserSecurity.loadU64_ok_pure h26).2] at k'; exact ⟨ep, k'⟩
    · obtain ⟨_, s26, h26, k'⟩ := bind_ok_elim hBr; cases h26; exact ⟨0, k'⟩
  obtain ⟨_, _, h32a, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h32a).2] at k
  obtain ⟨nAcc, _, h32b, k⟩ := bind_ok_elim k; unfold numAccounts at h32b; rw [(UserSecurity.rawLoadU64_ok_pure h32b).2] at k
  have ⟨trStart, k⟩ : ∃ trStart : Ptr,
      (do
        let mktArr ← stackAlloc 8; storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 1
        storeU64 freshCtx 24 trStart; storeU64 freshCtx 32 (if nAcc > 6 then nAcc - 6 else 0)
        let args ← stackAlloc 40
        storeU64 args 0 (AccountView.keyPtr mkt); storeU64 args 8 mode.toUInt64; storeU8 args 9 1
        storeU64 args 16 qty; storeU64 args 24 execP; storeU64 args 32 freshCtx
        if mode == 4 then Program.tradeNettedCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args
        else Program.tradeCore (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) args) sPre = .ok () sPost := by
    rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
    · obtain ⟨ts, s29, h29, k'⟩ := bind_ok_elim hBr; rw [UserSecurity.nextCursor_ok_pure h29] at k'; exact ⟨ts, k'⟩
    · obtain ⟨_, s29, h29, k'⟩ := bind_ok_elim hBr; cases h29; exact ⟨0, k'⟩
  obtain ⟨n, hP0, hRD, hRM, hRL, _, hRS, _⟩ := UserSecurity.parse6_reach hP6
  have hSt64 : ∀ {base off v : Ptr} {u1 u2 : SvmState}, base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x := fun {base off v _ _} hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) fun ⟨_, h2⟩ => by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega⟩
  have hSt8 : ∀ {base off : Ptr} {v : UInt8} {u1 u2 : SvmState}, base.toNat + off.toNat < STACK_MEM_HI.toNat →
      storeU8 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x := fun {base off v _ _} hHi hu => by
    unfold storeU8 rawStoreU8 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
    exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega⟩
  obtain ⟨mktArr, a1, ha1, k⟩ := bind_ok_elim k
  have ⟨hA1E, hA1Sp, hA1M⟩ : mktArr = STACK_MEM_HI - 8 ∧ a1.stackSp = STACK_MEM_HI - 8 ∧ a1.mem = sPre.mem := by unfold stackAlloc rawStackAlloc at ha1; cases ha1; rw [hRes.1]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨hA2Sp, hA2M⟩ := hSt64 (by rw [hA1E]; decide) ha2
  obtain ⟨freshCtx, a3, ha3, k⟩ := bind_ok_elim k
  have ⟨hA3E, hA3Sp, hA3M⟩ : freshCtx = STACK_MEM_HI - 48 ∧ a3.stackSp = STACK_MEM_HI - 48 ∧ a3.mem = a2.mem := by unfold stackAlloc rawStackAlloc at ha3; cases ha3; rw [hA2Sp, hA1Sp]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨hb1S, hb1M⟩ := hSt64 (by rw [hA3E]; decide) hb1
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨hb2S, hb2M⟩ := hSt64 (by rw [hA3E]; decide) hb2
  obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨hb3S, hb3M⟩ := hSt64 (by rw [hA3E]; decide) hb3
  obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k; have ⟨hb4S, hb4M⟩ := hSt64 (by rw [hA3E]; decide) hb4
  obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k; have ⟨hb5S, hb5M⟩ := hSt64 (by rw [hA3E]; decide) hb5
  obtain ⟨args, c0, hc0, k⟩ := bind_ok_elim k
  have ⟨hC0E, hC0Sp, hC0M⟩ : args = STACK_MEM_HI - 88 ∧ c0.stackSp = STACK_MEM_HI - 88 ∧ c0.mem = b5.mem := by unfold stackAlloc rawStackAlloc at hc0; cases hc0; rw [hb5S, hb4S, hb3S, hb2S, hb1S, hA3Sp]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, d1, hd1, k⟩ := bind_ok_elim k; have ⟨hd1S, hd1M⟩ := hSt64 (by rw [hC0E]; decide) hd1
  obtain ⟨_, d2, hd2, k⟩ := bind_ok_elim k; have ⟨hd2S, hd2M⟩ := hSt64 (by rw [hC0E]; decide) hd2
  obtain ⟨_, d3, hd3, k⟩ := bind_ok_elim k; have ⟨hd3S, hd3M⟩ := hSt8 (by rw [hC0E]; decide) hd3
  obtain ⟨_, d4, hd4, k⟩ := bind_ok_elim k; have ⟨hd4S, hd4M⟩ := hSt64 (by rw [hC0E]; decide) hd4
  obtain ⟨_, d5, hd5, k⟩ := bind_ok_elim k; have ⟨hd5S, hd5M⟩ := hSt64 (by rw [hC0E]; decide) hd5
  obtain ⟨_, d6, hd6, k⟩ := bind_ok_elim k; have ⟨hd6S, hd6M⟩ := hSt64 (by rw [hC0E]; decide) hd6
  have hD6Sp : d6.stackSp = STACK_MEM_HI - 88 := by rw [hd6S, hd5S, hd4S, hd3S, hd2S, hd1S, hC0Sp]
  have hD6Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → d6.mem x = sPre.mem x := fun x hx =>
    (hd6M x hx).trans ((hd5M x hx).trans ((hd4M x hx).trans ((hd3M x hx).trans ((hd2M x hx).trans ((hd1M x hx).trans (by rw [hC0M]; exact (hb5M x hx).trans ((hb4M x hx).trans ((hb3M x hx).trans ((hb2M x hx).trans ((hb1M x hx).trans (by rw [hA3M]; exact (hA2M x hx).trans (by rw [hA1M]))))))))))))
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRL
  obtain ⟨js, hjs, rfl, _, hndSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndS := hndSFn ndS
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hLSz := slot_size_of_readU64 hB hjl hndL hLLen; have hSSz := slot_size_of_readU64 hB hjs hndS hSLen
  have hL2 : UserSecurity.ValidLayout2 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) :=
    validLayout2_of_slots c metas signers ix progId hB hjd hjm hjl hjs hndD hndM hndL hndS
      (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
      (fun h => by subst h; rw [hDSz] at hLSz; exact absurd hLSz (by decide))
      (fun h => by subst h; rw [hDSz] at hSSz; exact absurd hSSz (by decide))
      (fun h => by subst h; rw [hMSz] at hLSz; exact absurd hLSz (by decide))
      (fun h => by subst h; rw [hMSz] at hSSz; exact absurd hSSz (by decide))
      (fun h => by subst h; exact hLNeSK rfl)
      (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hLSz.symm) (Nat.le_of_eq hSSz.symm)
  intro j hj hnd hkj
  have hPreJ := (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
  by_cases hEq : j = jm
  · subst hEq
    have hPreD6 : MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) d6 :=
      mktNoAdlState_of_inMktAdl_eq hL2.l1.mHi (fun x hx => hD6Acc x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL2.l1.mHi hx; have := hL2.l1.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega)) hPreJ
    by_cases hM4 : (mode == 4) = true
    · simp only [hM4, ↓reduceIte] at k
      exact (tradeNettedCore_preserves_mktNoAdl hL2 (by rw [hD6Sp]; decide) (by rw [hD6Sp]; decide) hPreD6 k).2.2
    · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at k
      exact (tradeCore_preserves_mktNoAdl hL2 (by rw [hD6Sp]; decide) (by rw [hD6Sp]; decide) hPreD6 k).2.2
  · have hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl)) PflOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) PflOff.size.toNat x →
        sPost.mem x = d6.mem x := by
      by_cases hM4 : (mode == 4) = true
      · simp only [hM4, ↓reduceIte] at k; exact (tradeNettedCore_frame_outside hL2 (by rw [hD6Sp]; decide) (by rw [hD6Sp]; decide) k).1
      · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at k; exact (tradeCore_frame_outside hL2 (by rw [hD6Sp]; decide) (by rw [hD6Sp]; decide) k).1
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    refine mktNoAdlState_of_inMktAdl_eq hJNW (fun x hx => ?_) hPreJ
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
    have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
      rw [hSzM j hj hkj]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
    exact (hOut x hxLo
      (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjl (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hLSz; exact absurd hLSz (by decide)) hnd hndL hxIn (by rw [hLSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjs (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hSSz; exact absurd hSSz (by decide)) hnd hndS hxIn (by rw [hSSz]; omega))).trans (hD6Acc x hxLo)

/-- Op 13 (`handleClearDeadLeg`) CANNOT execute on a `MktNoAdlState` market (`oiSide = rawBasisSide = 0 < rawB`),
    and never touches any other market! -/
private theorem p4_op13_mktNoAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleClearDeadLeg ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleClearDeadLeg at hCall
  obtain ⟨⟨dex, mkt, pfl, _, _⟩, _, hP3, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict3_ok_pure hP3; rw [hs0] at hP3 k
  have ⟨ndD, ndM, ndP⟩ := ChainLift.parseStrict3_nonDup hP3
  obtain ⟨_, hP0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  obtain ⟨_, _, c1, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure c1] at k
  obtain ⟨_, _, c2, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure c2] at k
  obtain ⟨_, _, c3, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure c3] at k
  obtain ⟨_, _, c4, k⟩ := bind_ok_elim k; have ⟨hsc4, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure c4; rw [hsc4] at k
  obtain ⟨_, _, c5, k⟩ := bind_ok_elim k; have ⟨hsc5, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure c5; rw [hsc5] at k
  obtain ⟨_, _, c6, k⟩ := bind_ok_elim k; have ⟨hsc6, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure c6; rw [hsc6] at k
  obtain ⟨_, _, c7, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure c7).1] at k
  obtain ⟨_, _, c8, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure c8).1] at k
  obtain ⟨_, _, c9, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure c9).2] at k
  obtain ⟨_, _, c10, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c10).2] at k
  obtain ⟨curSlot, sClk, c11, k⟩ := bind_ok_elim k
  have ⟨_, _, hSpCLe, hSpCLo, hMClk⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre curSlot sClk (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) c11
  obtain ⟨mid, _, c12, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure c12).2] at k
  obtain ⟨sl, _, c13, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ c13] at k
  obtain ⟨_, _, c14, k⟩ := bind_ok_elim k; have ⟨hSlB, hsc14⟩ := UserSecurity.require_ok_elim c14; rw [hsc14] at k
  have hSlLt : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, _, c15, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure c15).1] at k
  obtain ⟨side, _, c16, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure c16).2] at k
  obtain ⟨rawB, _, c17, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure c17).2] at k
  obtain ⟨_, _, c18, k⟩ := bind_ok_elim k; have ⟨hRawPosB, hsc18⟩ := UserSecurity.require_ok_elim c18; rw [hsc18] at k
  have hRawPos : 0 < rawB.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hRawPosB).2)
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
  have hL1 := validLayout1_of_slots c metas signers ix progId hB hjd hjm hjp hndD hndM hndP
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide))
    (fun h => by subst h; rw [hMSz] at hPSz; exact absurd hPSz (by decide))
    (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hPSz.symm)
  obtain ⟨_, sRef, c19, k⟩ := bind_ok_elim k
  have ⟨hSpRLo, hSpRLe, hMRef⟩ := settleAndRefreshLeg_inMktAdl hL1 hSlLt (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) c19
  intro j hj hnd hkj
  have hPreJ := (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
  by_cases hEq : j = jm
  · exfalso; subst hEq
    have hNoRef : MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sRef :=
      mktNoAdlState_of_inMktAdl_eq hL1.mHi (fun x hx => (hMRef x hx).trans (hMClk x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL1.mHi hx; have := hL1.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) id)) hPreJ
    by_cases hSideL : (side == SIDE_LONG) = true
    · simp only [hSideL, ↓reduceIte] at k
      obtain ⟨oiL, _, d1, k⟩ := bind_ok_elim k; have ⟨hOiL, hsd1⟩ := UserSecurity.loadU64_ok_pure d1; rw [hsd1] at k
      obtain ⟨_, _, d2, k⟩ := bind_ok_elim k; have ⟨hOi0, hsd2⟩ := UserSecurity.require_ok_elim d2; rw [hsd2] at k
      obtain ⟨rL, _, d3, k⟩ := bind_ok_elim k; have ⟨hRL, hsd3⟩ := UserSecurity.loadU64_ok_pure d3; rw [hsd3] at k
      obtain ⟨_, _, d4, _⟩ := bind_ok_elim k; have ⟨_, hLe, _, _⟩ := UserSecurity.checkedSub64_ok_pure d4
      have hRL0 : rL = 0 := hRL.trans (hNoRef.1.symm.trans (hOiL.symm.trans (beq_iff_eq.mp hOi0)))
      rw [hRL0] at hLe; have : (0 : UInt64).toNat = 0 := rfl; omega
    · simp only [hSideL, Bool.false_eq_true, ↓reduceIte] at k
      obtain ⟨oiS, _, d1, k⟩ := bind_ok_elim k; have ⟨hOiS, hsd1⟩ := UserSecurity.loadU64_ok_pure d1; rw [hsd1] at k
      obtain ⟨_, _, d2, k⟩ := bind_ok_elim k; have ⟨hOi0, hsd2⟩ := UserSecurity.require_ok_elim d2; rw [hsd2] at k
      obtain ⟨rS, _, d3, k⟩ := bind_ok_elim k; have ⟨hRS, hsd3⟩ := UserSecurity.loadU64_ok_pure d3; rw [hsd3] at k
      obtain ⟨_, _, d4, _⟩ := bind_ok_elim k; have ⟨_, hLe, _, _⟩ := UserSecurity.checkedSub64_ok_pure d4
      have hRS0 : rS = 0 := hRS.trans (hNoRef.2.1.symm.trans (hOiS.symm.trans (beq_iff_eq.mp hOi0)))
      rw [hRS0] at hLe; have : (0 : UInt64).toNat = 0 := rfl; omega
  · let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
    have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL1.mHi
    have hPHi' : fData.toNat + PflOff.size.toNat < 2 ^ 64 := hL1.pHi
    have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    let R13 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨ inSpanNat fData PflOff.size.toNat x
    have hMRefOut := (cfs_settleAndRefreshLeg_in256 (R := R13) (dData := dData) (mData := mData) (fData := fData) (slotIdx := sl) (curSlot := curSlot) false true (Nat.le_of_lt hL1.dHi) (by have : MktOff.size.toNat = 416 := rfl; omega) hPHi' hSlLt (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl (by unfold inSpanNat at h ⊢; have : MktOff.size.toNat = 416 := rfl; omega))) (fun _ h => Or.inr (Or.inr h))).2 sClk _ sRef (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) c19
    have hLpNW : (Program.legPtrAt fData sl).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fData sl hPHi' hSlLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpR : ∀ x, inSpanNat (Program.legPtrAt fData sl) PflOff.legStride.toNat x → R13 x := fun x hx =>
      Or.inr (Or.inr (by have := UserSecurity.legPtrAt_bounds fData sl hPHi' hSlLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
    have hTail13 : ∀ _ : Unit, CpiFreeSpec R13 64 (do
        storeU8 (Program.legPtrAt fData sl) LegOff.side SIDE_FLAT
        storeU64 (Program.legPtrAt fData sl) LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData sl curSlot
        Program.freeLegIfEmpty fData sl
        if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0) := fun _ =>
      cfs_bind0 (cfs_storeU8_in hLpNW (by decide) hLpR) fun _ =>
      cfs_bind0 (cfs_storeU64_in hLpNW (by decide) hLpR) fun _ =>
      cfs_bind0 (cfs_subU64At_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind_le (d1 := 40) (d2 := 24) (by omega) (cfs_syncLegMargins_in hPHi' hSlLt (fun _ h => Or.inr (Or.inr h))) fun _ =>
      cfs_bind0 (cfs_freeLegIfEmpty_in hPHi' hSlLt (fun _ h => Or.inr (Or.inr h))) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_ite (fun _ => cfs_le (by omega) (cfs_storeU8_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h)))) (fun _ => cfs_le (by omega) (cfs_pure ()))
    have hC13 : CpiFreeSpec R13 72 (do
        if side == SIDE_LONG then do
          let oiL ← loadU64 mData MktOff.oiLong; SolanaM.require (oiL == 0) PErr.nonzeroOi
          let rL ← loadU64 mData MktOff.rawBasisLong; let rL' ← checkedSub64 rL rawB
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 0 rL')
        else do
          let oiS ← loadU64 mData MktOff.oiShort; SolanaM.require (oiS == 0) PErr.nonzeroOi
          let rS ← loadU64 mData MktOff.rawBasisShort; let rS' ← checkedSub64 rS rawB
          storeU64 mData MktOff.rawBasisShort rS'; storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 0 rS')
        storeU8 (Program.legPtrAt fData sl) LegOff.side SIDE_FLAT
        storeU64 (Program.legPtrAt fData sl) LegOff.rawBasis 0
        Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData sl curSlot
        Program.freeLegIfEmpty fData sl
        if (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then
          storeU8 mData MktOff.deficitMode 0) :=
      cfs_ite
        (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
          cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 64) (by omega) (cfs_deriveAdlU64 _ _) fun _ => cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) hTail13)
        (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
          cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 64) (by omega) (cfs_deriveAdlU64 _ _) fun _ => cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) hTail13)
    have hMPost := (hC13.2 sRef () sPost (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; omega) k).2.2.2.2
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    refine mktNoAdlState_of_inMktAdl_eq hJNW (fun x hx => ?_) hPreJ
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
    have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
      rw [hSzM j hj hkj]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
    have hNR13 : ¬ R13 x := fun hr => by
      rcases hr with hd | hm | hp
      · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
      · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) hm
      · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) hp
    exact (hMPost x hxLo hNR13).trans ((hMRefOut.2.2.2.2 x hxLo hNR13).trans (hMClk x hxLo id))

/-- Op 15 (`handleForceClosePair`) preserves `MktNoAdlState` for EVERY active `progId`-owned market! -/
private theorem p4_op15_mktNoAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleForceClosePair ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleForceClosePair at hCall
  obtain ⟨⟨dex, mkt, pflL, pflS, _, pid⟩, _, hP4, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict4_ok_pure hP4; rw [hs0] at hP4 k
  have ⟨ndD, ndM, ndL, ndS⟩ := ChainLift.parseStrict4_nonDup hP4
  obtain ⟨n, hP0, hRD, hRM, hRL, hRS⟩ := UserSecurity.parseStrict4_reach hP4
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h1] at k
  obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h2] at k
  obtain ⟨_, _, h3, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h3] at k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h4] at k
  obtain ⟨_, _, h5, k⟩ := bind_ok_elim k; have ⟨hs5, hLNeSK⟩ := ChainOpSplSwaps.requireKeyNe_ok h5; rw [hs5] at k
  obtain ⟨_, _, h6, k⟩ := bind_ok_elim k; have ⟨hs6, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; have ⟨hs7, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; rw [hs7] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; have ⟨hs8, _, hLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; rw [hs8] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; have ⟨hs9, _, hSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h9; rw [hs9] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h10).1] at k
  obtain ⟨_, _, h11, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h11).1] at k
  obtain ⟨_, _, h12, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h12).1] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h13).2] at k
  obtain ⟨_, _, h14, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h14).2] at k
  obtain ⟨curSlot, sClk, h15, k⟩ := bind_ok_elim k
  have ⟨_, _, hSpCLe, hSpCLo, hMClk⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre curSlot sClk (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) h15
  obtain ⟨_, _, h16, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h16).2] at k
  obtain ⟨_, _, h17, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h17).2] at k
  obtain ⟨_, _, h18, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedAdd64_ok_pure h18).2.2.2] at k
  obtain ⟨_, _, h19, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h19).2] at k
  obtain ⟨mid, _, h20, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h20).2] at k
  obtain ⟨slL, _, h21, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ h21] at k
  obtain ⟨slS, _, h22, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ h22] at k
  obtain ⟨_, _, h23, k⟩ := bind_ok_elim k; have ⟨hSlB, hs23⟩ := UserSecurity.require_ok_elim h23; rw [hs23] at k
  have hSlL : slL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlB).1)
  have hSlS : slS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hSlB).2)
  obtain ⟨_, _, h24, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h24).1] at k
  obtain ⟨_, _, h25, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h25).1] at k
  obtain ⟨_, _, h26, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h26).2] at k
  obtain ⟨_, _, h27, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h27).2] at k
  obtain ⟨_, _, h28, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h28).2] at k
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRL
  obtain ⟨js, hjs, rfl, _, hndSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndS := hndSFn ndS
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hLSz := slot_size_of_readU64 hB hjl hndL hLLen; have hSSz := slot_size_of_readU64 hB hjs hndS hSLen
  have hL2 := validLayout2_of_slots c metas signers ix progId hB hjd hjm hjl hjs hndD hndM hndL hndS
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hLSz; exact absurd hLSz (by decide))
    (fun h => by subst h; rw [hDSz] at hSSz; exact absurd hSSz (by decide))
    (fun h => by subst h; rw [hMSz] at hLSz; exact absurd hLSz (by decide))
    (fun h => by subst h; rw [hMSz] at hSSz; exact absurd hSSz (by decide))
    (fun h => by subst h; exact hLNeSK rfl)
    (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hLSz.symm) (Nat.le_of_eq hSSz.symm)
  intro j hj hnd hkj
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hPreJ := (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
  by_cases hEq : j = jm
  · subst hEq
    have hL1L := hL2.l1; have hL1S := hL2.l2
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
    let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl)
    let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨hSp1Lo, hSp1Le, hM1⟩ := settleAndRefreshLeg_inMktAdl hL1L hSlL (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) hb1
    obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨hSp2Lo, hSp2Le, hM2⟩ := settleAndRefreshLeg_inMktAdl hL1S hSlS (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; omega) hb2
    have hNo2 : MktNoAdlState mData b2 := mktNoAdlState_of_inMktAdl_eq hL1L.mHi (fun x hx => (hM2 x hx).trans ((hM1 x hx).trans (hMClk x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hL1L.mHi hx; have := hL1L.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) id))) hPreJ
    obtain ⟨rLegL, _, c1, k⟩ := bind_ok_elim k; have ⟨hRLegL, hsc1⟩ := UserSecurity.loadU64_ok_pure c1; rw [hsc1] at k
    obtain ⟨rLegS, _, c2, k⟩ := bind_ok_elim k; have ⟨hRLegS, hsc2⟩ := UserSecurity.loadU64_ok_pure c2; rw [hsc2] at k
    obtain ⟨_, _, c3, k⟩ := bind_ok_elim k; have ⟨hRPosB, hsc3⟩ := UserSecurity.require_ok_elim c3; rw [hsc3] at k
    have hRLPos : 0 < rLegL.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hRPosB).1)
    have hRSPos : 0 < rLegS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hRPosB).2)
    have hLegEffLe : ∀ {lp e : Ptr} {w w' : SvmState},
        8 ≤ w.stackSp.toNat → w.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        MktNoAdlState mData w →
        0 < (w.readU64 (lp + LegOff.rawBasis)).toNat →
        Program.legEffectiveQty mData lp w = .ok e w' →
        (if e == 0 then (1 : UInt64) else e).toNat ≤ (w.readU64 (lp + LegOff.rawBasis)).toNat ∧
        w'.stackSp.toNat ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ w'.stackSp.toNat + 8 ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w'.mem x = w.mem x := fun {lp e w w'} hlo hhi hNo hPos hEff => by
      by_cases hSide : w.readU8 (lp + LegOff.side) = SIDE_FLAT
      · unfold Program.legEffectiveQty at hEff
        obtain ⟨sd, _, h1, k1⟩ := bind_ok_elim hEff; have ⟨hsd, hs1⟩ := UserSecurity.loadU8_ok_pure h1; rw [hs1] at k1
        obtain ⟨rb, _, h2, k2⟩ := bind_ok_elim k1; have ⟨_, hs2⟩ := UserSecurity.loadU64_ok_pure h2; rw [hs2] at k2
        have hsdF : (sd == SIDE_FLAT) = true := beq_iff_eq.mpr (hsd.trans hSide)
        simp only [hsdF, Bool.true_or, ↓reduceIte] at k2; cases k2
        exact ⟨by simp; omega, Nat.le_refl _, by omega, fun _ _ => rfl⟩
      · have ⟨heq, hle, hdrop, hmem⟩ := legEffectiveQty_eq_rawB_of_adlOne hlo hhi hNo.2.2.1 hNo.2.2.2 hSide hPos hEff
        have hne0 : (e == 0) = false := beq_false_of_ne (fun h0 => by rw [h0] at heq; rw [← heq] at hPos; exact Nat.lt_irrefl 0 hPos)
        exact ⟨by rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [heq]; exact Nat.le_refl _, hle, hdrop, hmem⟩
    have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL1L.mHi
    have hMLo' : ACC_MEM_LO.toNat ≤ mData.toNat := hL1L.mLo
    have hPLHi' : fLData.toNat + PflOff.size.toNat < 2 ^ 64 := hL1L.pHi
    have hPSHi' : fSData.toNat + PflOff.size.toNat < 2 ^ 64 := hL1S.pHi
    have hPSLo' : ACC_MEM_LO.toNat ≤ fSData.toNat := hL1S.pLo
    have hMpL' : mData.toNat + MktOff.size.toNat ≤ fLData.toNat ∨ fLData.toNat + PflOff.size.toNat ≤ mData.toNat := hL1L.mp
    have hMpS' : mData.toNat + MktOff.size.toNat ≤ fSData.toNat ∨ fSData.toNat + PflOff.size.toNat ≤ mData.toNat := hL1S.mp
    obtain ⟨eL0, b3, c4, k⟩ := bind_ok_elim k
    have ⟨hEffLLe, hSp3Le, hSp3Drop, hM3⟩ := hLegEffLe (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; omega) hNo2 (by rw [← hRLegL]; exact hRLPos) c4
    have hNo3 : MktNoAdlState mData b3 := mktNoAdlState_of_inMktAdl_eq hMHi' (fun x hx => hM3 x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMHi' hx; omega)) hNo2
    have hRLegS3 : b3.readU64 (Program.legPtrAt fSData slS + LegOff.rawBasis) = rLegS := by
      have hNW := UserSecurity.legPtrAt_bounds fSData slS hPSHi' hSlS
      have hB48 := u64_add_nw (a := Program.legPtrAt fSData slS) (b := LegOff.rawBasis) (by have : LegOff.rawBasis.toNat = 48 := rfl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      exact (readU64_eq_of_memEqRange (by rw [hB48]; have : LegOff.rawBasis.toNat = 48 := rfl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (fun x hx => hM3 x (by unfold inSpan at hx; rw [hB48] at hx; omega))).trans hRLegS.symm
    obtain ⟨eS0, b4, c5, k⟩ := bind_ok_elim k
    have ⟨hEffSLe, hSp4Le, hSp4Drop, hM4⟩ := hLegEffLe (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; omega) hNo3 (by rw [hRLegS3]; exact hRSPos) c5
    have hNo4 : MktNoAdlState mData b4 := mktNoAdlState_of_inMktAdl_eq hMHi' (fun x hx => hM4 x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMHi' hx; omega)) hNo3
    obtain ⟨oiL, _, c6, k⟩ := bind_ok_elim k; have ⟨hOiL, hsc6⟩ := UserSecurity.loadU64_ok_pure c6; rw [hsc6] at k
    obtain ⟨oiS, _, c7, k⟩ := bind_ok_elim k; have ⟨hOiS, hsc7⟩ := UserSecurity.loadU64_ok_pure c7; rw [hsc7] at k
    obtain ⟨_, _, c8, k⟩ := bind_ok_elim k; have ⟨hQPosB, hsc8⟩ := UserSecurity.require_ok_elim c8; rw [hsc8] at k
    obtain ⟨rMktL, _, c9, k⟩ := bind_ok_elim k; have ⟨hRMktL, hsc9⟩ := UserSecurity.loadU64_ok_pure c9; rw [hsc9] at k
    obtain ⟨rMktS, _, c10, k⟩ := bind_ok_elim k; have ⟨hRMktS, hsc10⟩ := UserSecurity.loadU64_ok_pure c10; rw [hsc10] at k
    have hEqL : oiL = rMktL := hOiL.trans (hNo4.1.trans hRMktL.symm)
    have hEqS : oiS = rMktS := hOiS.trans (hNo4.2.1.trans hRMktS.symm)
    let effL := if eL0 == 0 then 1 else eL0
    let effS := if eS0 == 0 then 1 else eS0
    let q1 := if effL < effS then effL else effS
    let q2 := if oiL < oiS then oiL else oiS
    let q := if q1 < q2 then q1 else q2
    have hEffL : effL.toNat ≤ rLegL.toNat := by dsimp only [effL]; rwa [hRLegL]
    have hEffS : effS.toNat ≤ rLegS.toNat := by dsimp only [effS]; rwa [← hRLegS3]
    have hQPos : 0 < q.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQPosB)
    have hQLe : q.toNat ≤ rLegL.toNat ∧ q.toNat ≤ rLegS.toNat ∧ q.toNat ≤ oiL.toNat ∧ q.toNat ≤ oiS.toNat := by
      have h1 : q.toNat ≤ q1.toNat ∧ q.toNat ≤ q2.toNat := by
        by_cases h : q1 < q2
        · simp only [q, h, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
        · simp only [q, h, ↓reduceIte]; have : q2.toNat ≤ q1.toNat := Nat.le_of_not_lt (fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)); exact ⟨this, Nat.le_refl _⟩
      have h2 : q1.toNat ≤ effL.toNat ∧ q1.toNat ≤ effS.toNat := by
        by_cases h : effL < effS
        · simp only [q1, h, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
        · simp only [q1, h, ↓reduceIte]; have : effS.toNat ≤ effL.toNat := Nat.le_of_not_lt (fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)); exact ⟨this, Nat.le_refl _⟩
      have h3 : q2.toNat ≤ oiL.toNat ∧ q2.toNat ≤ oiS.toNat := by
        by_cases h : oiL < oiS
        · simp only [q2, h, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
        · simp only [q2, h, ↓reduceIte]; have : oiS.toNat ≤ oiL.toNat := Nat.le_of_not_lt (fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)); exact ⟨this, Nat.le_refl _⟩
      omega
    obtain ⟨redL, _, c11, k⟩ := bind_ok_elim k
    have ⟨hRedL, hsc11⟩ := proportionalRawRedU64_eq_qty_of_eq hEqL (by omega) hQLe.1 c11; rw [hsc11] at k
    obtain ⟨redS, _, c12, k⟩ := bind_ok_elim k
    have ⟨hRedS, hsc12⟩ := proportionalRawRedU64_eq_qty_of_eq hEqS (by omega) hQLe.2.1 c12; rw [hsc12] at k
    obtain ⟨_, _, c13, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c13).2] at k
    obtain ⟨_, _, c14, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim c14).2] at k
    obtain ⟨_, w1, hw1, k⟩ := bind_ok_elim k; obtain ⟨_, w2, hw2, k⟩ := bind_ok_elim k
    obtain ⟨_, w3, hw3, k⟩ := bind_ok_elim k; obtain ⟨_, w4, hw4, k⟩ := bind_ok_elim k
    obtain ⟨_, w5a, hw5a, k⟩ := bind_ok_elim k; obtain ⟨_, w5, hw5, k⟩ := bind_ok_elim k
    obtain ⟨_, w6a, hw6a, k⟩ := bind_ok_elim k; obtain ⟨_, b5, hw6, k⟩ := bind_ok_elim k
    have ⟨hSp5, hNo5⟩ : b5.stackSp = b4.stackSp ∧ MktNoAdlState mData b5 := by
      have hW6 : (do storeU64 mData MktOff.oiLong (oiL - q); storeU64 mData MktOff.oiShort (oiS - q)
                     storeU64 mData MktOff.rawBasisLong (rMktL - redL); storeU64 mData MktOff.rawBasisShort (rMktS - redS)
                     storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 (oiL - q) (rMktL - redL))
                     storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 (oiS - q) (rMktS - redS))) b4 = .ok () b5 := by
        change ((storeU64 mData MktOff.oiLong (oiL - q) >>= fun _ => storeU64 mData MktOff.oiShort (oiS - q) >>= fun _ =>
          storeU64 mData MktOff.rawBasisLong (rMktL - redL) >>= fun _ => storeU64 mData MktOff.rawBasisShort (rMktS - redS) >>= fun _ =>
          Program.deriveAdlU64 (oiL - q) (rMktL - redL) >>= fun a => storeU64 mData MktOff.adlLong a >>= fun _ =>
          Program.deriveAdlU64 (oiS - q) (rMktS - redS) >>= fun b => storeU64 mData MktOff.adlShort b) b4) = .ok () b5
        dsimp only [Bind.bind, SolanaM.bind]
        rw [hw1]; dsimp only; rw [hw2]; dsimp only; rw [hw3]; dsimp only; rw [hw4]; dsimp only
        rw [hw5a]; dsimp only; rw [hw5]; dsimp only; rw [hw6a]; dsimp only; exact hw6
      exact mkt_write6_noAdl hMHi' (by rw [hEqL, hRedL]) (by rw [hEqS, hRedS]) hW6
    have hPL : ∀ x, inSpanNat fLData PflOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hMHi' hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hMpL' with d | d <;> omega
    have hPS : ∀ x, inSpanNat fSData PflOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hMHi' hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hMpS' with d | d <;> omega
    have hLpLNW : (Program.legPtrAt fLData slL).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fLData slL hPLHi' hSlL; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpSNW : (Program.legPtrAt fSData slS).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fSData slS hPSHi' hSlS; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpLR : ∀ x, inSpanNat (Program.legPtrAt fLData slL) PflOff.legStride.toNat x → ¬ InMktAdl mData x := fun x hx =>
      hPL x (by have := UserSecurity.legPtrAt_bounds fLData slL hPLHi' hSlL; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hLpSR : ∀ x, inSpanNat (Program.legPtrAt fSData slS) PflOff.legStride.toNat x → ¬ InMktAdl mData x := fun x hx =>
      hPS x (by have := UserSecurity.legPtrAt_bounds fSData slS hPSHi' hSlS; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have h336 : (mData + MktOff.activeLegs).toNat = mData.toNat + 336 := u64_add_nw (by have : MktOff.activeLegs.toNat = 336 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    have hSubAct : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (Program.subU64At mData MktOff.activeLegs 1) := by
      unfold Program.subU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
        cfs_rawStoreU64 _ _ (by rw [h336]; have : MktOff.size.toNat = 416 := rfl; omega)
          (fun x _ hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hMHi' hA; unfold inSpanNat at hx; rw [h336] at hx; omega)
    have hM256 : ∀ x, inSpanNat mData 256 x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hMHi' hA; unfold inSpanNat at hx; omega
    have hTailCfs : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 80 (do
        storeU64 (Program.legPtrAt fLData slL) LegOff.rawBasis (rLegL - redL)
        storeU64 (Program.legPtrAt fSData slS) LegOff.rawBasis (rLegS - redS)
        if rLegL - redL == 0 then do storeU8 (Program.legPtrAt fLData slL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        if rLegS - redS == 0 then do storeU8 (Program.legPtrAt fSData slS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
        Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
        if rMktL - redL == 0 && rMktS - redS == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        log64 EvtTag.forceClose mid q (oiL - q) curSlot) := by
      apply cfs_bind0 (cfs_storeU64_in hLpLNW (by decide) hLpLR); intro _
      apply cfs_bind0 (cfs_storeU64_in hLpSNW (by decide) hLpSR); intro _
      have hAfterS : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 80 (do
          Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
          Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
          if rMktL - redL == 0 && rMktS - redS == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
          log64 EvtTag.forceClose mid q (oiL - q) curSlot) := fun _ =>
        cfs_bind_le (d1 := 40) (d2 := 40) (by omega) (cfs_syncLegMargins_in hPLHi' hSlL hPL) fun _ =>
        cfs_bind_le (d1 := 40) (d2 := 0) (by omega) (cfs_syncLegMargins_in hPSHi' hSlS hPS) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPLHi' hSlL hPL) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPSHi' hSlS hPS) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (by have : MktOff.size.toNat = 416 := rfl; omega) (by decide) hM256) fun _ => cfs_log64 _ _ _ _ _)
          fun _ => cfs_log64 _ _ _ _ _
      have hAfterL : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 80 (do
          if rLegS - redS == 0 then do storeU8 (Program.legPtrAt fSData slS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
          Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
          if rMktL - redL == 0 && rMktS - redS == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
          log64 EvtTag.forceClose mid q (oiL - q) curSlot) := fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpSNW (by decide) hLpSR) fun _ => cfs_bind0 hSubAct hAfterS) fun _ => hAfterS ()
      exact cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpLNW (by decide) hLpLR) fun _ => cfs_bind0 hSubAct hAfterL) fun _ => hAfterL ()
    have ⟨_, _, _, _, hMT⟩ := hTailCfs.2 b5 () sPost (by rw [hSp5]; rw [hRes.1] at hSpCLo; omega) (by rw [hSp5]; rw [hRes.1] at hSpCLe; omega) k
    exact mktNoAdlState_of_inMktAdl_eq hMHi' (fun x hx => hMT x (by have ⟨h1, _⟩ := inMktAdl_to_bounds hMHi' hx; omega) (fun h => h hx)) hNo5
  · let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
    let fLData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl)
    let fSData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)
    have hDHi' : dData.toNat + DexOff.size.toNat < 2 ^ 64 := hL2.l1.dHi
    have hMHi' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL2.l1.mHi
    have hPLHi' : fLData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l1.pHi
    have hPSHi' : fSData.toNat + PflOff.size.toNat < 2 ^ 64 := hL2.l2.pHi
    let R15 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨ inSpanNat fLData PflOff.size.toNat x ∨ inSpanNat fSData PflOff.size.toNat x
    have hM256 : ∀ x, inSpanNat mData 256 x → R15 x := fun _ h => Or.inr (Or.inl (by unfold inSpanNat at h ⊢; have : MktOff.size.toNat = 416 := rfl; omega))
    have hLpLNW : (Program.legPtrAt fLData slL).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by have := UserSecurity.legPtrAt_bounds fLData slL hPLHi' hSlL; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpSNW : (Program.legPtrAt fSData slS).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by have := UserSecurity.legPtrAt_bounds fSData slS hPSHi' hSlS; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpLR : ∀ x, inSpanNat (Program.legPtrAt fLData slL) PflOff.legStride.toNat x → R15 x := fun _ h => Or.inr (Or.inr (Or.inl (by have := UserSecurity.legPtrAt_bounds fLData slL hPLHi' hSlL; unfold inSpanNat at h ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
    have hLpSR : ∀ x, inSpanNat (Program.legPtrAt fSData slS) PflOff.legStride.toNat x → R15 x := fun _ h => Or.inr (Or.inr (Or.inr (by have := UserSecurity.legPtrAt_bounds fSData slS hPSHi' hSlS; unfold inSpanNat at h ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
    have hC15 : CpiFreeSpec R15 320 (do
        let _ ← Program.settleAndRefreshLeg dData mData fLData slL curSlot false true
        let _ ← Program.settleAndRefreshLeg dData mData fSData slS curSlot false true
        let rLegL ← loadU64 (Program.legPtrAt fLData slL) LegOff.rawBasis
        let rLegS ← loadU64 (Program.legPtrAt fSData slS) LegOff.rawBasis
        SolanaM.require (rLegL > 0 && rLegS > 0) PErr.invalidParams
        let eL0 ← Program.legEffectiveQty mData (Program.legPtrAt fLData slL)
        let eS0 ← Program.legEffectiveQty mData (Program.legPtrAt fSData slS)
        let effL := if eL0 == 0 then 1 else eL0; let effS := if eS0 == 0 then 1 else eS0
        let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
        let q1 := if effL < effS then effL else effS; let q2 := if oiL < oiS then oiL else oiS
        let q := if q1 < q2 then q1 else q2
        SolanaM.require (q > 0) PErr.nonzeroOi
        let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
        let redL ← Program.proportionalRawRedU64 q rLegL rMktL oiL
        let redS ← Program.proportionalRawRedU64 q rLegS rMktS oiS
        SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
        let oiL' := oiL - q; let oiS' := oiS - q
        let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
        SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL')
        storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
        let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
        storeU64 (Program.legPtrAt fLData slL) LegOff.rawBasis rLegL'
        storeU64 (Program.legPtrAt fSData slS) LegOff.rawBasis rLegS'
        if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
        Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
        if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        log64 EvtTag.forceClose mid q oiL' curSlot) :=
      cfs_bind_le (d1 := 56) (d2 := 264) (by omega) (cfs_settleAndRefreshLeg_in256 false true (Nat.le_of_lt hDHi') (by have : MktOff.size.toNat = 416 := rfl; omega) hPLHi' hSlL (fun _ h => Or.inl h) hM256 (fun _ h => Or.inr (Or.inr (Or.inl h)))) fun _ =>
      cfs_bind_le (d1 := 56) (d2 := 208) (by omega) (cfs_settleAndRefreshLeg_in256 false true (Nat.le_of_lt hDHi') (by have : MktOff.size.toNat = 416 := rfl; omega) hPSHi' hSlS (fun _ h => Or.inl h) hM256 (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun rLegL => cfs_bind0 (cfs_loadU64 _ _) fun rLegS => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 200) (by omega) (cfs_legEffectiveQty _ _) fun eL0 =>
      cfs_bind_le (d1 := 8) (d2 := 192) (by omega) (cfs_legEffectiveQty _ _) fun eS0 =>
      cfs_bind0 (cfs_loadU64 _ _) fun oiL => cfs_bind0 (cfs_loadU64 _ _) fun oiS => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun rMktL => cfs_bind0 (cfs_loadU64 _ _) fun rMktS =>
      cfs_bind_le (d1 := 8) (d2 := 184) (by omega) (cfs_proportionalRawRedU64 _ _ _ _) fun redL =>
      cfs_bind_le (d1 := 8) (d2 := 176) (by omega) (cfs_proportionalRawRedU64 _ _ _ _) fun redS =>
      cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 168) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind_le (d1 := 8) (d2 := 160) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind0 (cfs_storeU64_in hLpLNW (by decide) hLpLR) fun _ =>
      cfs_bind0 (cfs_storeU64_in hLpSNW (by decide) hLpSR) fun _ =>
      let effL := if eL0 == 0 then 1 else eL0; let effS := if eS0 == 0 then 1 else eS0
      let q1 := if effL < effS then effL else effS; let q2 := if oiL < oiS then oiL else oiS
      let q := if q1 < q2 then q1 else q2
      let oiL' := oiL - q; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      have hEnd : ∀ _ : Unit, CpiFreeSpec R15 160 (do
          Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
          Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
          if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
          log64 EvtTag.forceClose mid q oiL' curSlot) := fun _ =>
        cfs_bind_le (d1 := 40) (d2 := 120) (by omega) (cfs_syncLegMargins_in hPLHi' hSlL (fun _ h => Or.inr (Or.inr (Or.inl h)))) fun _ =>
        cfs_bind_le (d1 := 40) (d2 := 80) (by omega) (cfs_syncLegMargins_in hPSHi' hSlS (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPLHi' hSlL (fun _ h => Or.inr (Or.inr (Or.inl h)))) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPSHi' hSlS (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ =>
        have hLog : ∀ _ : Unit, CpiFreeSpec R15 0 (log64 EvtTag.forceClose mid q oiL' curSlot) := fun _ => cfs_log64 _ _ _ _ _
        cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_storeU8_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) hLog)) (fun _ => cfs_le (by omega) (hLog ()))
      have hAfterRemL : ∀ _ : Unit, CpiFreeSpec R15 160 (do
          if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slL curSlot; Program.syncLegMargins mData fSData slS curSlot
          Program.freeLegIfEmpty fLData slL; Program.freeLegIfEmpty fSData slS
          if rMktL' == 0 && rMktS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
          log64 EvtTag.forceClose mid q oiL' curSlot) := fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpSNW (by decide) hLpSR) fun _ => cfs_bind0 (cfs_subU64At_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) hEnd) fun _ => hEnd ()
      cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpLNW (by decide) hLpLR) fun _ => cfs_bind0 (cfs_subU64At_in (Nat.le_of_lt hMHi') (by decide) (fun _ h => Or.inr (Or.inl h))) hAfterRemL) fun _ => hAfterRemL ()
    have hMPost := (hC15.2 sClk () sPost (by rw [hRes.1] at hSpCLo; omega) (by rw [hRes.1] at hSpCLe; exact hSpCLe) k).2.2.2.2
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    refine mktNoAdlState_of_inMktAdl_eq hJNW (fun x hx => ?_) hPreJ
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
    have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
      rw [hSzM j hj hkj]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
    have hNR15 : ¬ R15 x := fun hr => by
      rcases hr with hd | hm | hl | hs
      · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
      · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) hm
      · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjl (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hLSz; exact absurd hLSz (by decide)) hnd hndL hxIn (by rw [hLSz]; omega) hl
      · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjs (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hSSz; exact absurd hSSz (by decide)) hnd hndS hxIn (by rw [hSSz]; omega) hs
    exact (hMPost x hxLo hNR15).trans (hMClk x hxLo id)

/-- Op 16 (`handleResolveMarket`) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op16_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleResolveMarket at hCall
  obtain ⟨⟨dex, mkt, _, pid⟩, _, hP2, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict2_ok_pure hP2; rw [hs0] at hP2 k
  have ⟨ndD, ndM⟩ := ChainLift.parseStrict2_nonDup hP2
  obtain ⟨n, hP0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h1] at k
  obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h2] at k
  obtain ⟨_, _, h3, k⟩ := bind_ok_elim k; have ⟨hs3, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h3; rw [hs3] at k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; have ⟨hs4, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  have hndD := hndDFn ndD; have hndM := hndMFn ndM
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have ⟨_, hDHi⟩ := (hWf n _ _ pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ _ pid hP0).1 _ hRM ndM
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  have hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; omega
  let R16 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ (inSpanNat mData MktOff.size.toNat x ∧ ¬ InMktAdl mData x)
  have hM256 : ∀ x, inSpanNat mData 256 x → R16 x := fun x hx => Or.inr ⟨by unfold inSpanNat at hx ⊢; have : MktOff.size.toNat = 416 := rfl; omega, fun hA => by have ⟨h1, _⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; omega⟩
  have hMOff : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat → 304 ≤ off.toNat → ∀ x, inSpanNat (mData + off) 8 x → R16 x := fun off hw ho x hx =>
    have hmo := u64_add_nw (a := mData) (b := off) (by omega)
    Or.inr ⟨by unfold inSpanNat at hx ⊢; rw [hmo] at hx; omega, fun hA => by have ⟨_, h2⟩ := inMktAdl_to_bounds hMNW hA; unfold inSpanNat at hx; rw [hmo] at hx; omega⟩
  have hCfs : CpiFreeSpec R16 0 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (mData + MktOff.dex) PErr.dexMismatch
      SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_WINDDOWN) PErr.invalidStatus
      SolanaM.require ((← loadU64 mData MktOff.oiLong) == 0 && (← loadU64 mData MktOff.oiShort) == 0 &&
                       (← loadU64 mData MktOff.rawBasisLong) == 0 && (← loadU64 mData MktOff.rawBasisShort) == 0 &&
                       (← loadU64 mData MktOff.activeLegs) == 0) PErr.nonzeroOi
      let rPool ← loadU64 mData MktOff.realizedPool; let totPnl ← loadU64 mData MktOff.totalPosPnl
      let resNum := if rPool < totPnl then rPool else totPnl
      storeU64 mData MktOff.resolvedNum resNum; storeU64 mData MktOff.resolvedDen totPnl
      storeU8 mData MktOff.status STATUS_RESOLVED
      Program.sweepResolvedDust dData mData
      log64 EvtTag.resolve (← loadU64 mData MktOff.marketId) resNum totPnl 0) :=
    cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ => cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_bind0 (cfs_rawStoreU64 _ _ (by rw [u64_add_nw (by have : MktOff.resolvedNum.toNat = 320 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]; have : MktOff.resolvedNum.toNat = 320 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) (fun x _ hx => hMOff MktOff.resolvedNum (by decide) (by decide) x hx)) fun _ =>
    cfs_bind0 (cfs_rawStoreU64 _ _ (by rw [u64_add_nw (by have : MktOff.resolvedDen.toNat = 328 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)]; have : MktOff.resolvedDen.toNat = 328 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) (fun x _ hx => hMOff MktOff.resolvedDen (by decide) (by decide) x hx)) fun _ =>
    cfs_bind0 (cfs_storeU8_in (by have : MktOff.size.toNat = 416 := rfl; omega) (by decide) hM256) fun _ =>
    cfs_bind0 (cfs_sweepResolvedDust_in256 hDNW (by have : MktOff.size.toNat = 416 := rfl; omega) (fun _ h => Or.inl h) hM256) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  have ⟨_, _, _, _, hMem⟩ := hCfs.2 sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
  intro j hj hnd hkj x hx
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
  have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
    rw [hSzM j hj hkj]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
  refine hMem x hxLo fun hr => hr.elim
    (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
    fun ⟨hm, hna⟩ => by
      by_cases hEq : j = jm
      · subst hEq; exact hna hx
      · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) hm

/-- Op 17 (`handleClaimResolved`) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op17_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hCall : Program.handleClaimResolved ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  unfold Program.handleClaimResolved at hCall
  obtain ⟨⟨dex, mkt, pfl, _, pid⟩, _, hP3, k⟩ := bind_ok_elim hCall; have hs0 := UserSecurity.parseStrict3_ok_pure hP3; rw [hs0] at hP3 k
  have ⟨ndD, ndM, ndP⟩ := ChainLift.parseStrict3_nonDup hP3
  obtain ⟨n, hP0, _, _, hRD, hRM, hRP⟩ := UserSecurity.parseStrict3_reach hP3
  obtain ⟨_, _, h1, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h1] at k
  obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h2] at k
  obtain ⟨_, _, h3, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h3] at k
  obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; have ⟨hs4, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; rw [hs4] at k
  obtain ⟨_, _, h5, k⟩ := bind_ok_elim k; have ⟨hs5, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; rw [hs5] at k
  obtain ⟨_, _, h6, k⟩ := bind_ok_elim k; have ⟨hs6, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; rw [hs6] at k
  obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h7).1] at k
  obtain ⟨_, _, h8, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure h8).1] at k
  obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h9).2] at k
  obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h10).2] at k
  obtain ⟨mid, _, h11, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h11).2] at k
  obtain ⟨sl, _, h12, k⟩ := bind_ok_elim k; rw [UserSecurity.findLegLoop_ok_pure _ _ _ h12] at k
  obtain ⟨_, _, h13, k⟩ := bind_ok_elim k; have ⟨hSlB, hs13⟩ := UserSecurity.require_ok_elim h13; rw [hs13] at k
  have hSlLt : sl.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
  have ⟨_, hDHi⟩ := (hWf n _ _ pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ _ pid hP0).1 _ hRM ndM
  have ⟨_, hPHi⟩ := (hWf n _ _ pid hP0).1 _ hRP ndP
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
  have hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : mData.toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let R17 : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 256 x ∨ inSpanNat fData PflOff.size.toNat x
  have hLpNW : (Program.legPtrAt fData sl).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
    have := UserSecurity.legPtrAt_bounds fData sl hPNW hSlLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLpR : ∀ x, inSpanNat (Program.legPtrAt fData sl) PflOff.legStride.toNat x → R17 x := fun x hx =>
    Or.inr (Or.inr (by have := UserSecurity.legPtrAt_bounds fData sl hPNW hSlLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
  have hCfs : CpiFreeSpec R17 16 (do
      Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (Program.legPtrAt fData sl + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 (Program.legPtrAt fData sl) LegOff.side) == SIDE_FLAT && (← loadU64 (Program.legPtrAt fData sl) LegOff.rawBasis) == 0) PErr.nonzeroOi
      let posPnl ← loadU64 (Program.legPtrAt fData sl) LegOff.posPnl
      let resNum ← loadU64 mData MktOff.resolvedNum; let resDen ← loadU64 mData MktOff.resolvedDen
      let pay ← if resDen == 0 || posPnl == 0 then pure 0 else Math.mulDiv64 posPnl resNum resDen
      if pay > 0 then do
        Program.subU64At mData MktOff.realizedPool pay; Program.subU64At dData DexOff.totalResidual pay
        Program.addU64At fData PflOff.capital pay; Program.addU64At dData DexOff.totalCapital pay
      if posPnl > 0 then Program.subU64At mData MktOff.totalPosPnl posPnl
      storeU64 (Program.legPtrAt fData sl) LegOff.posPnl 0
      Program.freeLegIfEmpty fData sl; Program.sweepResolvedDust dData mData) := by
    apply cfs_bind0 (cfs_requireKeyEq _ _ _); intro _
    apply cfs_bind0 (cfs_loadU8 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro posPnl
    apply cfs_bind0 (cfs_loadU64 _ _); intro resNum
    apply cfs_bind0 (cfs_loadU64 _ _); intro resDen
    have hAfterPay : ∀ pay : UInt64, CpiFreeSpec R17 0 (do
        if pay > 0 then do
          Program.subU64At mData MktOff.realizedPool pay; Program.subU64At dData DexOff.totalResidual pay
          Program.addU64At fData PflOff.capital pay; Program.addU64At dData DexOff.totalCapital pay
        if posPnl > 0 then Program.subU64At mData MktOff.totalPosPnl posPnl
        storeU64 (Program.legPtrAt fData sl) LegOff.posPnl 0
        Program.freeLegIfEmpty fData sl; Program.sweepResolvedDust dData mData) := fun pay =>
      have hEnd : ∀ _ : Unit, CpiFreeSpec R17 0 (do
          storeU64 (Program.legPtrAt fData sl) LegOff.posPnl 0
          Program.freeLegIfEmpty fData sl; Program.sweepResolvedDust dData mData) := fun _ =>
        cfs_bind0 (cfs_storeU64_in hLpNW (by decide) hLpR) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPNW hSlLt (fun _ h => Or.inr (Or.inr h))) fun _ =>
        cfs_sweepResolvedDust_in256 hDNW hMNW256 (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h))
      have hAfterP : ∀ _ : Unit, CpiFreeSpec R17 0 (do
          if posPnl > 0 then Program.subU64At mData MktOff.totalPosPnl posPnl
          storeU64 (Program.legPtrAt fData sl) LegOff.posPnl 0
          Program.freeLegIfEmpty fData sl; Program.sweepResolvedDust dData mData) := fun _ =>
        cfs_ite (fun _ => cfs_bind0 (cfs_subU64At_in hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))) hEnd) fun _ => hEnd ()
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in hMNW256 (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
        cfs_bind0 (cfs_subU64At_in hDNW (by decide) (fun _ h => Or.inl h)) fun _ =>
        cfs_bind0 (cfs_addU64At_in (Nat.le_of_lt hPNW) (by decide) (fun _ h => Or.inr (Or.inr h))) fun _ =>
        cfs_bind0 (cfs_addU64At_in hDNW (by decide) (fun _ h => Or.inl h)) hAfterP) fun _ => hAfterP ()
    exact cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hAfterPay))
      fun _ => cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) hAfterPay
  have ⟨_, _, _, _, hMem⟩ := hCfs.2 sPre () sPost (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
  intro j hj hnd hkj x hx
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
  have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
    rw [hSzM j hj hkj]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
  refine hMem x hxLo fun hr => by
    rcases hr with hd | hm | hp
    · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
    · by_cases hEq : j = jm
      · subst hEq; dsimp only [mData] at hm; unfold inSpanNat at hm; omega
      · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; decide) hm
    · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) hp

private theorem p4_op12_trail_elim {n tokP : Ptr} {mode : UInt8} {s s' : SvmState}
    {jp : (Ptr × UInt64) → SolanaM Unit}
    (h : (if (mode == 1) = true then do
        SolanaM.require (n >= 9) Err.notEnoughAccountKeys
        let lpTmp ← AccountView.nextCursor tokP
        let loTmp ← AccountView.nextCursor lpTmp
        let tc : UInt64 := if n > 9 then n - 9 else 0
        let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
        let x ← pure (ts, tc)
        jp x
      else do
        let tc : UInt64 := if n > 7 then n - 7 else 0
        let ts ← if tc > 0 then AccountView.nextCursor tokP else pure 0
        let x ← pure (ts, tc)
        jp x) s = .ok () s') :
    ∃ ts tc : Ptr, jp (ts, tc) s = .ok () s' := by
  by_cases hm : (mode == 1) = true
  · simp only [hm, ↓reduceIte] at h
    obtain ⟨_, a1, ha1, h⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim ha1).2] at h
    obtain ⟨lpTmp, a2, ha2, h⟩ := bind_ok_elim h; rw [UserSecurity.nextCursor_ok_pure ha2] at h
    obtain ⟨loTmp, a3, ha3, h⟩ := bind_ok_elim h; rw [UserSecurity.nextCursor_ok_pure ha3] at h
    by_cases htc : (if n > 9 then n - 9 else 0) > 0
    · simp only [htc, ↓reduceIte] at h
      obtain ⟨ts, a4, ha4, h⟩ := bind_ok_elim h; rw [UserSecurity.nextCursor_ok_pure ha4] at h
      obtain ⟨⟨_, _⟩, a5, ha5, h⟩ := bind_ok_elim h; cases ha5
      exact ⟨ts, _, h⟩
    · simp only [htc, ↓reduceIte] at h
      obtain ⟨ts, a4, ha4, h⟩ := bind_ok_elim h; cases ha4
      obtain ⟨⟨_, _⟩, a5, ha5, h⟩ := bind_ok_elim h; cases ha5
      exact ⟨0, _, h⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
    by_cases htc : (if n > 7 then n - 7 else 0) > 0
    · simp only [htc, ↓reduceIte] at h
      obtain ⟨ts, a4, ha4, h⟩ := bind_ok_elim h; rw [UserSecurity.nextCursor_ok_pure ha4] at h
      obtain ⟨⟨_, _⟩, a5, ha5, h⟩ := bind_ok_elim h; cases ha5
      exact ⟨ts, _, h⟩
    · simp only [htc, ↓reduceIte] at h
      obtain ⟨ts, a4, ha4, h⟩ := bind_ok_elim h; cases ha4
      obtain ⟨⟨_, _⟩, a5, ha5, h⟩ := bind_ok_elim h; cases ha5
      exact ⟨0, _, h⟩

private theorem p4_op12_remRaw_elim {R : UInt64 → Prop} {mData remRaw adlSide markP availCap liqFee posPnl : UInt64}
    {q15 s' : SvmState} {k : SolanaM Unit}
    (hSpLo : 32 ≤ q15.stackSp.toNat) (hSpHi : q15.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      if remRaw > 0 then do
        let minMm ← loadU64 mData MktOff.minMm
        let mmBps ← loadU64 mData MktOff.mmBps
        let remEff ← Math.mulDiv64 remRaw adlSide ADL_ONE
        let remMm ← Program.computeMarginWithFloor remEff markP mmBps minMm
        let postAvail := availCap - liqFee
        let postEq ← checkedAdd64 postAvail posPnl
        SolanaM.require (remEff > 0 && postAvail > 0 && postEq >= remMm && remMm >= minMm) PErr.invalidParams
      k) q15 = .ok () s') :
    ∃ q16 : SvmState, q16.cpiHandler = q15.cpiHandler ∧ q16.stackSp.toNat ≤ q15.stackSp.toNat ∧
      q15.stackSp.toNat ≤ q16.stackSp.toNat + 32 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → q16.mem x = q15.mem x) ∧ k q16 = .ok () s' := by
  by_cases hR : remRaw > 0
  · simp only [hR, ↓reduceIte] at h
    obtain ⟨_, r1, hr1, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure hr1).2] at h
    obtain ⟨_, r2, hr2, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure hr2).2] at h
    obtain ⟨remEff, r3, hr3, h⟩ := bind_ok_elim h
    have ⟨cr3, _, ler3, drr3, mr3⟩ := (cfs_mulDiv64 (R := R) remRaw adlSide ADL_ONE).2 q15 remEff r3 (by omega) hSpHi hr3
    obtain ⟨remMm, r4, hr4, h⟩ := bind_ok_elim h
    have ⟨cr4, _, ler4, drr4, mr4⟩ := (cfs_computeMarginWithFloor (R := R) remEff markP _ _).2 r3 remMm r4 (by omega) (by omega) hr4
    obtain ⟨_, r5, hr5, h⟩ := bind_ok_elim h; rw [(UserSecurity.checkedAdd64_ok_pure hr5).2.2.2] at h
    obtain ⟨_, r6, hr6, hk⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim hr6).2] at hk
    exact ⟨r4, cr4.trans cr3, by omega, by omega, fun x hx hN => (mr4 x hx hN).trans (mr3 x hx hN), hk⟩
  · simp only [hR, ↓reduceIte] at h
    exact ⟨q15, rfl, Nat.le_refl _, by omega, fun _ _ _ => rfl, h⟩

private theorem p4_op12_liqFee_elim {R : UInt64 → Prop}
    {dex vp mint liqTok tokP fData dData slotIdx freeCap legLock liqFee : UInt64}
    {sPre q16 s' : SvmState} {k : SolanaM Unit}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hP : ∀ x, inSpanNat fData PflOff.size.toNat x → R x)
    (hCpi : q16.cpiHandler = defaultCpiHandler)
    (hSpLo : 2500 ≤ q16.stackSp.toNat) (hSpHi : q16.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMemQ16 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → q16.mem x = sPre.mem x)
    (hTLo : ACC_MEM_LO.toNat ≤ tokP.toNat) (hTHi : tokP.toNat + 88 + (sPre.readU64 (tokP + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hVLo : ACC_MEM_LO.toNat ≤ vp.toNat) (hVHi : vp.toNat + 88 + (sPre.readU64 (vp + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 + (sPre.readU64 (mint + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hLTLo : ACC_MEM_LO.toNat ≤ liqTok.toNat) (hLTHi : liqTok.toNat + 88 + (sPre.readU64 (liqTok + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hDLo : ACC_MEM_LO.toNat ≤ dex.toNat) (hDHi : dex.toNat + 88 + (sPre.readU64 (dex + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64)
    (hTokId : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr tokP) = splTokenProgId)
    (hNotRHdr : ∀ a, (a = tokP ∨ a = vp ∨ a = liqTok) → ∀ x, inSpanNat a 88 x → ¬ R x)
    (h : (do
      if liqFee > 0 then do
        let feeFree := if liqFee < freeCap then liqFee else freeCap
        let feeLock := liqFee - feeFree
        if feeFree > 0 then storeU64 fData PflOff.capital (freeCap - feeFree)
        if feeLock > 0 then do
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - feeLock)
          Program.subU64At fData PflOff.totalLockedMm feeLock
        Program.subU64At dData DexOff.totalCapital liqFee
        Program.subU64At dData DexOff.vaultBalance liqFee
        let dec ← loadU8 dData DexOff.decimals
        let bump ← loadU8 dData DexOff.vaultBump
        LeanSVM.CPI.tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
      k) q16 = .ok () s') :
    ∃ sMid : SvmState,
      1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → sMid.mem x = sPre.mem x) ∨
       (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = sPre.mem x)) ∧
      k sMid = .ok () s' := by
  by_cases hPos : liqFee > 0
  · simp only [hPos, ↓reduceIte] at h
    have hLgNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds fData slotIdx hPNW hSl; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hL : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x := fun x hx =>
      hP x (by have := UserSecurity.legPtrAt_bounds fData slotIdx hPNW hSl; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hCommon : ∀ u2 : SvmState, u2.cpiHandler = defaultCpiHandler → 2500 ≤ u2.stackSp.toNat → u2.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → u2.mem x = sPre.mem x) →
        (do
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          k) u2 = .ok () s' →
        ∃ sMid : SvmState, 1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
          ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → sMid.mem x = sPre.mem x) ∨
           (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId ∧
            LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId ∧
            ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = sPre.mem x)) ∧
          k sMid = .ok () s' := fun u2 cu2 lo2 hi2 mu2 hc => by
      obtain ⟨_, u3, hu3, hc⟩ := bind_ok_elim hc
      have ⟨cu3, _, leu3, dru3, mu3⟩ := (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (R := R) hD).2 u2 () u3 (Nat.zero_le _) hi2 hu3
      obtain ⟨_, u4, hu4, hc⟩ := bind_ok_elim hc
      have ⟨cu4, _, leu4, dru4, mu4⟩ := (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (R := R) hD).2 u3 () u4 (Nat.zero_le _) (by omega) hu4
      obtain ⟨dec, u5, hu5, hc⟩ := bind_ok_elim hc; rw [(UserSecurity.loadU8_ok_pure hu5).2] at hc
      obtain ⟨bump, u6, hu6, hc⟩ := bind_ok_elim hc; rw [(UserSecurity.loadU8_ok_pure hu6).2] at hc
      obtain ⟨_, sMid, hCpiCall, hk⟩ := bind_ok_elim hc
      have hU4Mem : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → u4.mem x = sPre.mem x := fun x hx hN =>
        (mu4 x hx hN).trans ((mu3 x hx hN).trans (mu2 x hx hN))
      have hU4Tok : LeanSVM.Verify.readPubkey u4 (AccountView.keyPtr tokP) = splTokenProgId := by
        rw [← hTokId]; have hK := ChainOpSplSwaps.keyPtr_toNat (a := tokP) (by omega)
        exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := u4) (s2 := sPre) (by rw [hK]; omega) (by rw [hK]; omega)
          fun x _ hx => hU4Mem x (by unfold inSpanNat at hx; rw [hK] at hx; omega) (hNotRHdr tokP (Or.inl rfl) x ⟨by unfold inSpanNat at hx; rw [hK] at hx; omega, by unfold inSpanNat at hx; rw [hK] at hx; omega⟩)
      have hCpiRes := ChainSplLaws.defaultCpi_tokenTransferCheckedSigned_general_ok tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT
        (AccountView.keyPtr dex) bump u4 sMid (cu4.trans (cu3.trans cu2)) (by omega) (by omega)
        hTLo (by omega) hVLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
        hMintLo (by omega) hLTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
        hVLo (by omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) hU4Tok hCpiCall
      have hVpOwn : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId := by
        rw [← hCpiRes.2.2.2.1]; have hO := ChainOpSplSwaps.ownerPtr_toNat (a := vp) (by omega)
        exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := u4) (s2 := sPre) (by rw [hO]; omega) (by rw [hO]; omega)
          fun x _ hx => hU4Mem x (by unfold inSpanNat at hx; rw [hO] at hx; omega) (hNotRHdr vp (Or.inr (Or.inl rfl)) x ⟨by unfold inSpanNat at hx; rw [hO] at hx; omega, by unfold inSpanNat at hx; rw [hO] at hx; omega⟩)).symm
      have hLTOwn : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId := by
        rw [← hCpiRes.2.2.2.2.1]; have hO := ChainOpSplSwaps.ownerPtr_toNat (a := liqTok) (by omega)
        exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := u4) (s2 := sPre) (by rw [hO]; omega) (by rw [hO]; omega)
          fun x _ hx => hU4Mem x (by unfold inSpanNat at hx; rw [hO] at hx; omega) (hNotRHdr liqTok (Or.inr (Or.inr rfl)) x ⟨by unfold inSpanNat at hx; rw [hO] at hx; omega, by unfold inSpanNat at hx; rw [hO] at hx; omega⟩)).symm
      have hMidSp : sMid.stackSp.toNat = u4.stackSp.toNat - 448 := by
        rw [hCpiRes.2.2.1, u64_sub_nw (by have : (448 : UInt64).toNat = 448 := rfl; omega)]; rfl
      exact ⟨sMid, by omega, by omega,
        Or.inr ⟨hVpOwn, hLTOwn, fun x hx hNR hNV hNLT => (hCpiRes.2.2.2.2.2.2.1 x hx hNV hNLT).trans (hU4Mem x hx hNR)⟩, hk⟩
    have hAfterFree : ∀ u1 : SvmState, u1.cpiHandler = defaultCpiHandler → 2500 ≤ u1.stackSp.toNat → u1.stackSp.toNat ≤ STACK_MEM_HI.toNat →
        (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → u1.mem x = sPre.mem x) →
        (do
          if liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0 then do
            storeU64 (Program.legPtrAt fData slotIdx) LegOff.lockedMm (legLock - (liqFee - (if liqFee < freeCap then liqFee else freeCap)))
            Program.subU64At fData PflOff.totalLockedMm (liqFee - (if liqFee < freeCap then liqFee else freeCap))
          Program.subU64At dData DexOff.totalCapital liqFee
          Program.subU64At dData DexOff.vaultBalance liqFee
          let dec ← loadU8 dData DexOff.decimals
          let bump ← loadU8 dData DexOff.vaultBump
          LeanSVM.CPI.tokenTransferCheckedSigned tokP vp mint liqTok vp liqFee dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
          k) u1 = .ok () s' →
        ∃ sMid : SvmState, 1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
          ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → sMid.mem x = sPre.mem x) ∨
           (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId ∧
            LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId ∧
            ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = sPre.mem x)) ∧
          k sMid = .ok () s' := fun u1 cu1 lo1 hi1 mu1 hf => by
      by_cases hfl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
      · simp only [hfl, ↓reduceIte] at hf
        obtain ⟨_, v1, hv1, hf⟩ := bind_ok_elim hf
        have ⟨cv1, _, lev1, drv1, mv1⟩ := (cfs_storeU64_in (sz := PflOff.legStride.toNat) hLgNW (by decide) (R := R) hL).2 u1 () v1 (Nat.zero_le _) hi1 hv1
        obtain ⟨_, u2, hv2, hf⟩ := bind_ok_elim hf
        have ⟨cv2, _, lev2, drv2, mv2⟩ := (cfs_subU64At_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) (R := R) hP).2 v1 () u2 (Nat.zero_le _) (by omega) hv2
        exact hCommon u2 (cv2.trans (cv1.trans cu1)) (by omega) (by omega) (fun x hx hN => (mv2 x hx hN).trans ((mv1 x hx hN).trans (mu1 x hx hN))) hf
      · simp only [hfl, ↓reduceIte] at hf
        exact hCommon u1 cu1 lo1 hi1 mu1 hf
    by_cases hff : (if liqFee < freeCap then liqFee else freeCap) > 0
    · simp only [hff, ↓reduceIte] at h
      obtain ⟨_, u1, hu1, h⟩ := bind_ok_elim h
      have ⟨cu1, _, leu1, dru1, mu1⟩ := (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) (R := R) hP).2 q16 () u1 (Nat.zero_le _) hSpHi hu1
      exact hAfterFree u1 (cu1.trans hCpi) (by omega) (by omega) (fun x hx hN => (mu1 x hx hN).trans (hMemQ16 x hx hN)) h
    · simp only [hff, ↓reduceIte] at h
      exact hAfterFree q16 hCpi hSpLo hSpHi hMemQ16 h
  · simp only [hPos, ↓reduceIte] at h
    exact ⟨q16, by omega, hSpHi, Or.inl hMemQ16, h⟩

/-- Shared Op 12 (`handleLiquidate`) Phase 1+2 peel whose market write-footprint is strictly
    `[0, 256)` (`R12a`), leaving ALL of `InMktAdl` (`[256, 304)`) completely untouched through
    `settleAndRefreshLeg`, `checkAllLegsFreshLoop`, `remRaw > 0`, and `liqFee > 0`! -/
private theorem p4_op12_phase12_in256
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    let sPre := serializeTx c metas signers ix progId
    ∃ (n : UInt64) (dex mkt pfl liqTok _mint vp tokP : AccountView) (ixS : LeanSVM.ByteSlice) (pid : Ptr)
      (freshCtx slotIdx curSlot mid rawClose remRaw liqFee shortfall : UInt64) (mode side : UInt8) (sMid : SvmState),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
      let R12a : UInt64 → Prop := fun x =>
        inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 256 x ∨ inSpanNat fData PflOff.size.toNat x
      Input.parseIxOnly ACC_MEM_LO sPre = .ok (n, dex, ixS, pid) sPre ∧
      7 ≤ n.toNat ∧
      UserSecurity.CursorReachableN dex sPre 0 dex ∧ UserSecurity.CursorReachableN dex sPre 1 mkt ∧
      UserSecurity.CursorReachableN dex sPre 2 pfl ∧ UserSecurity.CursorReachableN dex sPre 3 liqTok ∧
      UserSecurity.CursorReachableN dex sPre 5 vp ∧ UserSecurity.CursorReachableN dex sPre 6 tokP ∧
      sPre.mem dex = ABI.nonDupMarker ∧ sPre.mem mkt = ABI.nonDupMarker ∧ sPre.mem pfl = ABI.nonDupMarker ∧
      sPre.mem liqTok = ABI.nonDupMarker ∧ sPre.mem vp = ABI.nonDupMarker ∧ sPre.mem tokP = ABI.nonDupMarker ∧
      sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      sPre.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      sPre.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      mode = (if ix.size > 1 then byteArrayRead ix 1 else 0) ∧
      sPre.mem (mkt + ABI.accIsWritableOffset) ≠ 0 ∧
      sPre.readU8 (mData + MktOff.status) = STATUS_ACTIVE ∧
      1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ a, UserSecurity.AccInTx n dex sPre a → sPre.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R12a x) ∧
      ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12a x → sMid.mem x = sPre.mem x) ∨
       (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12a x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = sPre.mem x)) ∧
      (do
        if mode == 1 then do
          SolanaM.require (shortfall == 0) PErr.insufficientMargin; SolanaM.require (n >= 9) Err.notEnoughAccountKeys
          let liqPfl ← AccountView.nextCursor tokP; let liqOwner ← AccountView.nextCursor liqPfl
          Program.requireNonDup liqPfl; Program.requireNonDup liqOwner; Program.requireSigner liqOwner; Program.requireWritable liqPfl
          Program.requireKeyNe (AccountView.keyPtr pfl) (AccountView.keyPtr liqPfl) PErr.aliasedAccounts
          Program.checkOwnedMagic liqPfl pid PflOff.size MAGIC_PORTFOLIO
          let lData := AccountView.dataPtr liqPfl
          Program.requireKeyEq (AccountView.keyPtr dex) (lData + PflOff.dex) PErr.dexMismatch
          Program.requireKeyEq (AccountView.keyPtr liqOwner) (lData + PflOff.owner) PErr.ownerMismatch
          let oiSide ← loadU64 mData (if side == SIDE_LONG then MktOff.oiLong else MktOff.oiShort)
          SolanaM.require (oiSide > 0) PErr.adlHaircutActive
          let liqSlot ← Program.findOrAllocLegSlot lData (AccountView.keyPtr mkt) mid; let liqLp := Program.legPtrAt lData liqSlot
          let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
          if liqSide == SIDE_FLAT then do
            storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At liqLp LegOff.rawBasis rawClose; Program.syncLegMargins mData lData liqSlot curSlot; Program.requirePortfolioIm lData freshCtx curSlot
        else do
          let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
          let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
          let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
          let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then eff := minOi
          let oiL' := oiL - eff; let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) sMid = .ok () sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAl8 : (((8 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 8 := by decide
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ixS, pid⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨hn7B, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨liqTok, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4
  obtain ⟨mint, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨tokP, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨ndD, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨ndM, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨ndP, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨ndLT, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨ndMint, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨ndV, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨ndT, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h14; subst s14
  obtain ⟨mode, s15, h15, k⟩ := bind_ok_elim k
  have ⟨hModeEq, hs15⟩ : mode = (if ix.size > 1 then byteArrayRead ix 1 else 0) ∧ s15 = sPre := by
    have hVal := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2)
    have h0' := h0; rw [hVal] at h0'; cases h0'
    have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
    unfold Program.loadOptU8 at h15
    rcases ite_ok_elim h15 with ⟨hGe, hLd⟩ | ⟨hNG, hRet⟩
    · have hgt : 1 < ix.size := by have := UInt64.lt_iff_toNat_lt.mp hGe; rw [hIxN] at this; exact this
      have ⟨hv, hs⟩ := UserSecurity.loadU8_ok_pure hLd
      have hb := serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 1) hgt
      simp only [hgt, ↓reduceIte]; exact ⟨hv.trans hb, hs⟩
    · have hngt : ¬ (1 < ix.size) := fun hgt => hNG (UInt64.lt_iff_toNat_lt.mpr (by rw [hIxN]; exact hgt))
      cases hRet; simp only [gt_iff_lt, hngt, ↓reduceIte]; exact ⟨trivial, rfl⟩
  subst hs15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨reqQty, s17, h17, k⟩ := bind_ok_elim k
  have hs17 : s17 = sPre := by unfold Program.loadOptU64 at h17; rcases ite_ok_elim h17 with ⟨_, h⟩ | ⟨_, h⟩; exact (UserSecurity.loadU64_ok_pure h).2; cases h; rfl
  subst hs17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k
  have hMktWr : sPre.mem (mkt + ABI.accIsWritableOffset) ≠ 0 := by
    unfold Program.requireWritable AccountView.isWritable rawLoadU8 at h19
    obtain ⟨w, _, hw, hreq⟩ := bind_ok_elim h19; cases hw
    exact bne_iff_ne.mp (UserSecurity.require_ok_elim hreq).1
  have _ := UserSecurity.requireWritable_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h22; subst s22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h23; subst s23
  obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h24; subst s24
  obtain ⟨_, s25, h25, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h25; subst s25
  obtain ⟨_, s26, h26, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h26; subst s26
  obtain ⟨_, s27, h27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainOpSplSwaps.requireKeyNe_ok h27; subst s27
  obtain ⟨stV, s28, h28, k⟩ := bind_ok_elim k; have ⟨hstV, _⟩ := UserSecurity.loadU8_ok_pure h28; subst s28
  obtain ⟨_, s29, h29, k⟩ := bind_ok_elim k; have ⟨hstAct, _⟩ := UserSecurity.require_ok_elim h29; subst s29
  have hMktSt : sPre.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE :=
    hstV.symm.trans (beq_iff_eq.mp hstAct)
  have hn7 : 7 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn7B)
  have hCR0 : UserSecurity.CursorReachableN dex sPre 0 dex := .zero
  have hCR1 : UserSecurity.CursorReachableN dex sPre 1 mkt := .next hCR0 h2
  have hCR2 : UserSecurity.CursorReachableN dex sPre 2 pfl := .next hCR1 h3
  have hCR3 : UserSecurity.CursorReachableN dex sPre 3 liqTok := .next hCR2 h4
  have hCR4 : UserSecurity.CursorReachableN dex sPre 4 mint := .next hCR3 h5
  have hCR5 : UserSecurity.CursorReachableN dex sPre 5 vp := .next hCR4 h6
  have hCR6 : UserSecurity.CursorReachableN dex sPre 6 tokP := .next hCR5 h7
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, hCR0⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, hCR1⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, hCR2⟩
  have hRLT : UserSecurity.AccInTx n dex sPre liqTok := ⟨3, by omega, hCR3⟩
  have hRMint : UserSecurity.AccInTx n dex sPre mint := ⟨4, by omega, hCR4⟩
  have hRV : UserSecurity.AccInTx n dex sPre vp := ⟨5, by omega, hCR5⟩
  have hRT : UserSecurity.AccInTx n dex sPre tokP := ⟨6, by omega, hCR6⟩
  have ⟨hDLo, hDHi⟩ := (hWf n dex ixS pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ixS pid h0).1 mkt hRM ndM
  have ⟨hPLo, hPHi⟩ := (hWf n dex ixS pid h0).1 pfl hRP ndP; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ixS pid h0).1 liqTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ixS pid h0).1 mint hRMint ndMint; have ⟨hVLo, hVHi⟩ := (hWf n dex ixS pid h0).1 vp hRV ndV
  have ⟨hTLo, hTHi⟩ := (hWf n dex ixS pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW256 : (AccountView.dataPtr mkt).toNat + 256 ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  obtain ⟨curSlot, p1, hp1, kp1⟩ := bind_ok_elim k
  have ⟨c1, _, le1, dr1, m1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre curSlot p1 (by rw [hRes.1]; omega) (by rw [hRes.1]; exact Nat.le_refl _) hp1
  obtain ⟨_, p2, hp2, kp2⟩ := bind_ok_elim kp1
  have hp2Eq : p2 = p1 := by
    unfold Program.checkOracleFresh at hp2
    obtain ⟨_, t1, ht1, hp2⟩ := bind_ok_elim hp2; rw [(UserSecurity.loadU64_ok_pure ht1).2] at hp2
    obtain ⟨_, t2, ht2, hp2⟩ := bind_ok_elim hp2; rw [(UserSecurity.loadU64_ok_pure ht2).2] at hp2
    exact (UserSecurity.require_ok_elim hp2).2
  subst p2
  obtain ⟨mid, p3, hp3, kp3⟩ := bind_ok_elim kp2; rw [(UserSecurity.loadU64_ok_pure hp3).2] at kp3
  obtain ⟨slotIdx, p4, hp4, kp4⟩ := bind_ok_elim kp3; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ hp4; subst p4
  obtain ⟨_, p5, hp5, kp5⟩ := bind_ok_elim kp4; have ⟨hLtB, hsp5⟩ := UserSecurity.require_ok_elim hp5; rw [hsp5] at kp5
  have hLt8 : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLtB)
  obtain ⟨_, p6, hp6, kp6⟩ := bind_ok_elim kp5; rw [(UserSecurity.requireKeyEq_ok_pure hp6).1] at kp6
  obtain ⟨side, p7, hp7, kp7⟩ := bind_ok_elim kp6; rw [(UserSecurity.loadU8_ok_pure hp7).2] at kp7
  obtain ⟨rawB, p8, hp8, kp8⟩ := bind_ok_elim kp7; rw [(UserSecurity.loadU64_ok_pure hp8).2] at kp8
  obtain ⟨_, p9, hp9, kp9⟩ := bind_ok_elim kp8; rw [(UserSecurity.require_ok_elim hp9).2] at kp9
  let R12a : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 256 x ∨ inSpanNat fData PflOff.size.toNat x
  obtain ⟨shortfall, p10, hp10, kp10⟩ := bind_ok_elim kp9
  have ⟨c10, _, le10, dr10, m10⟩ := (cfs_settleAndRefreshLeg_in256 (R := R12a) false true hDNW hMNW256 hPNW hLt8
    (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))).2
    p1 shortfall p10 (by rw [hRes.1] at dr1; omega) (by rw [hRes.1] at le1; omega) hp10
  obtain ⟨freeCap, p11, hp11, kp11⟩ := bind_ok_elim kp10; rw [(UserSecurity.loadU64_ok_pure hp11).2] at kp11
  obtain ⟨legLock, p12, hp12, kp12⟩ := bind_ok_elim kp11; rw [(UserSecurity.loadU64_ok_pure hp12).2] at kp12
  obtain ⟨legMm, p13, hp13, kp13⟩ := bind_ok_elim kp12; rw [(UserSecurity.loadU64_ok_pure hp13).2] at kp13
  obtain ⟨posPnl, p14, hp14, kp14⟩ := bind_ok_elim kp13; rw [(UserSecurity.loadU64_ok_pure hp14).2] at kp14
  obtain ⟨mktArr, p15, hp15, kp15⟩ := bind_ok_elim kp14
  have hP10Sp : 32000 ≤ p10.stackSp.toNat ∧ p10.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hRes.1; rw [this] at dr1 le1; omega
  have ⟨c15, le15, dr15, hMa8, m15⟩ : p15.cpiHandler = p10.cpiHandler ∧ p15.stackSp.toNat ≤ p10.stackSp.toNat ∧ p10.stackSp.toNat ≤ p15.stackSp.toNat + 8 ∧ mktArr.toNat + 8 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p15.mem x = p10.mem x) := by
    unfold stackAlloc rawStackAlloc at hp15; cases hp15
    have hSub := u64_sub_nw (a := p10.stackSp) (b := (8 + 7) &&& 18446744073709551608) (by rw [hAl8]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAl8]; omega, by dsimp only; rw [hSub, hAl8]; omega, by rw [hSub, hAl8]; omega, fun _ _ => rfl⟩
  obtain ⟨_, p16, hp16, kp16⟩ := bind_ok_elim kp15
  have ⟨c16, _, le16, dr16, m16⟩ := (cfs_storeU64_stack (R := R12a) (base := mktArr) (off := 0) (v := mkt) (by have : (0 : UInt64).toNat = 0 := rfl; omega)).2 p15 () p16 (Nat.zero_le _) (by omega) hp16
  obtain ⟨trailStart, trailCnt, kp17⟩ := p4_op12_trail_elim kp16
  obtain ⟨freshCtx, p18, hp18, kp18⟩ := bind_ok_elim kp17
  have hP16Sp : 31000 ≤ p16.stackSp.toNat ∧ p16.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨c18, le18, dr18, hFc40, m18⟩ : p18.cpiHandler = p16.cpiHandler ∧ p18.stackSp.toNat ≤ p16.stackSp.toNat ∧ p16.stackSp.toNat ≤ p18.stackSp.toNat + 40 ∧ freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p18.mem x = p16.mem x) := by
    unfold stackAlloc rawStackAlloc at hp18; cases hp18
    have hSub := u64_sub_nw (a := p16.stackSp) (b := (40 + 7) &&& 18446744073709551608) (by rw [hAl40]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAl40]; omega, by dsimp only; rw [hSub, hAl40]; omega, by rw [hSub, hAl40]; omega, fun _ _ => rfl⟩
  have hStFc : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → CpiFreeSpec R12a 0 (storeU64 freshCtx off v) := fun off v ho => cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by omega)
  obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim kp18; have ⟨cq1, _, leq1, drq1, mq1⟩ := (hStFc 0 _ (by decide)).2 p18 () q1 (Nat.zero_le _) (by omega) hq1
  obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨cq2, _, leq2, drq2, mq2⟩ := (hStFc 8 _ (by decide)).2 q1 () q2 (Nat.zero_le _) (by omega) hq2
  obtain ⟨_, q3, hq3, kq3⟩ := bind_ok_elim kq2; have ⟨cq3, _, leq3, drq3, mq3⟩ := (hStFc 16 _ (by decide)).2 q2 () q3 (Nat.zero_le _) (by omega) hq3
  obtain ⟨_, q4, hq4, kq4⟩ := bind_ok_elim kq3; have ⟨cq4, _, leq4, drq4, mq4⟩ := (hStFc 24 _ (by decide)).2 q3 () q4 (Nat.zero_le _) (by omega) hq4
  obtain ⟨_, q5, hq5, kq5⟩ := bind_ok_elim kq4; have ⟨cq5, _, leq5, drq5, mq5⟩ := (hStFc 32 _ (by decide)).2 q4 () q5 (Nat.zero_le _) (by omega) hq5
  obtain ⟨_, q6, hq6, kq6⟩ := bind_ok_elim kq5
  have hQ5Sp : 30000 ≤ q5.stackSp.toNat ∧ q5.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨cq6, _, leq6, drq6, mq6⟩ := (cfs_checkAllLegsFreshLoop (R := R12a) fData freshCtx curSlot false 8 0 (by decide)).2 q5 () q6 (by omega) hQ5Sp.2 hq6
  obtain ⟨availCap, q7, hq7, kq7⟩ := bind_ok_elim kq6; rw [(UserSecurity.checkedAdd64_ok_pure hq7).2.2.2] at kq7
  obtain ⟨eq, q8, hq8, kq8⟩ := bind_ok_elim kq7; rw [(UserSecurity.checkedAdd64_ok_pure hq8).2.2.2] at kq8
  obtain ⟨_, q9, hq9, kq9⟩ := bind_ok_elim kq8; rw [(UserSecurity.require_ok_elim hq9).2] at kq9
  obtain ⟨markP, q10, hq10, kq10⟩ := bind_ok_elim kq9; rw [(UserSecurity.loadU64_ok_pure hq10).2] at kq10
  obtain ⟨adlSide, q11, hq11, kq11⟩ := bind_ok_elim kq10; rw [(UserSecurity.loadU64_ok_pure hq11).2] at kq11
  obtain ⟨closeEff, q12, hq12, kq12⟩ := bind_ok_elim kq11
  have hQ6Sp : 29000 ≤ q6.stackSp.toNat ∧ q6.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨cq12, _, leq12, drq12, mq12⟩ := (cfs_mulDiv64 (R := R12a) _ adlSide ADL_ONE).2 q6 closeEff q12 (by omega) hQ6Sp.2 hq12
  obtain ⟨notional, q13, hq13, kq13⟩ := bind_ok_elim kq12
  have ⟨cq13, _, leq13, drq13, mq13⟩ := (cfs_mulDiv64Ceil (R := R12a) closeEff markP POS_SCALE).2 q12 notional q13 (by omega) (by omega) hq13
  obtain ⟨liqBps, q14, hq14, kq14⟩ := bind_ok_elim kq13; rw [(UserSecurity.loadU64_ok_pure hq14).2] at kq14
  obtain ⟨maxFee, q15, hq15, kq15⟩ := bind_ok_elim kq14
  have ⟨cq15, _, leq15, drq15, mq15⟩ := (cfs_mulDiv64 (R := R12a) notional liqBps BPS_DEN).2 q13 maxFee q15 (by omega) (by omega) hq15
  let rawClose : UInt64 := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw : UInt64 := rawB - rawClose
  let deficit : UInt64 := if legMm > eq then legMm - eq else 0
  let feeFloor : UInt64 := maxFee >>> 2
  let targetFee : UInt64 := if shortfall > 0 then maxFee else
    let g := if deficit > feeFloor then deficit else feeFloor
    if g < maxFee then g else maxFee
  let liqFee : UInt64 := if targetFee < availCap then targetFee else availCap
  obtain ⟨q16, cq16, leq16, drq16, mq16, kq16⟩ := p4_op12_remRaw_elim (R := R12a) (remRaw := remRaw) (liqFee := liqFee) (by omega) (by omega) kq15
  have hMemQ16 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12a x → q16.mem x = sPre.mem x := fun x hx hN =>
    (mq16 x hx hN).trans ((mq15 x hx hN).trans ((mq13 x hx hN).trans ((mq12 x hx hN).trans ((mq6 x hx hN).trans
      ((mq5 x hx hN).trans ((mq4 x hx hN).trans ((mq3 x hx hN).trans ((mq2 x hx hN).trans ((mq1 x hx hN).trans
        ((m18 x hx).trans ((m16 x hx hN).trans ((m15 x hx).trans ((m10 x hx hN).trans (m1 x hx id))))))))))))))
  have hCpiQ16 : q16.cpiHandler = defaultCpiHandler :=
    cq16.trans (cq15.trans (cq13.trans (cq12.trans (cq6.trans (cq5.trans (cq4.trans (cq3.trans (cq2.trans (cq1.trans (c18.trans (c16.trans (c15.trans (c10.trans (c1.trans hRes.2.2.1))))))))))))))
  have hNotR12aHdr : ∀ a, UserSecurity.AccInTx n dex sPre a → sPre.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R12a x := fun a hIn hNd x hx hr => by
    rcases hr with hd | hm | hp
    · exact p4_not_data_of_hdr hWf h0 hIn hRD hNd ndD hDLen (Nat.le_refl _) hx hd
    · exact p4_not_data_of_hdr hWf h0 hIn hRM hNd ndM hMLen (by decide) hx hm
    · exact p4_not_data_of_hdr hWf h0 hIn hRP hNd ndP hPLen (Nat.le_refl _) hx hp
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨sMid, hSpMLo, hSpMHi, hMidCase, kPost⟩ :=
    p4_op12_liqFee_elim (R := R12a) (liqFee := liqFee) hDNW hPNW hLt8
      (fun _ => Or.inl) (fun _ h => Or.inr (Or.inr h))
      hCpiQ16 (by omega) (by omega) hMemQ16
      hTLo (by omega) hVLo (by omega) hMintLo (by omega) hLTLo (by omega) hDLo (by omega)
      hTokId (fun a ha => by rcases ha with rfl | rfl | rfl; exact hNotR12aHdr _ hRT ndT; exact hNotR12aHdr _ hRV ndV; exact hNotR12aHdr _ hRLT ndLT) kq16
  exact ⟨n, dex, mkt, pfl, liqTok, mint, vp, tokP, ixS, pid, freshCtx, slotIdx, curSlot, mid, rawClose, remRaw, liqFee, shortfall, mode, side, sMid,
    h0, hn7, hCR0, hCR1, hCR2, hCR3, hCR5, hCR6, ndD, ndM, ndP, ndLT, ndV, ndT, hDLen, hMLen, hPLen, hLt8,
    hModeEq, hMktWr, hMktSt, hSpMLo, hSpMHi, hNotR12aHdr, hMidCase, kPost⟩

/-- Op 12 (`handleLiquidate`) Mode 1 (takeover) NEVER writes `InMktAdl` (`[256, 304)`) of ANY active `progId`-owned market! -/
private theorem p4_op12_mode1_inMktAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hMode1 : (if ix.size > 1 then byteArrayRead ix 1 else 0) = 1)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨n, dex, mkt, pfl, liqTok, _, vp, tokP, ixS, pid, freshCtx, sl, curSlot, mid, rawClose, remRaw, liqFee, sf, mode, side, u,
    hP0, hn7, hCR0, hCR1, hCR2, hCR3, hCR5, hCR6, ndD, ndM, ndP, ndLT, ndV, ndT, hDLen, hMLen, hPLen, hSlLt,
    hModeEq, _, _, hSpULo, hSpUHi, hNotHdr, hMemU, ku⟩ := p4_op12_phase12_in256 hB hCall
  have hMo1 : mode = 1 := hModeEq.trans hMode1
  simp only [hMo1, beq_self_eq_true, ↓reduceIte] at ku
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, hCR0⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, hCR1⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, hCR2⟩
  have hRLT : UserSecurity.AccInTx n dex sPre liqTok := ⟨3, by omega, hCR3⟩
  have hRV : UserSecurity.AccInTx n dex sPre vp := ⟨5, by omega, hCR5⟩
  have hRT : UserSecurity.AccInTx n dex sPre tokP := ⟨6, by omega, hCR6⟩
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
  obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
  obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
  have ⟨_, hDHi⟩ := (hWf n _ ixS pid hP0).1 _ hRD ndD
  have ⟨_, hMHi⟩ := (hWf n _ ixS pid hP0).1 _ hRM ndM
  have ⟨_, hPHi⟩ := (hWf n _ ixS pid hP0).1 _ hRP ndP
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)
  let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)
  have hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; omega
  have hMNW256 : mData.toNat + 256 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
  have hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let R12a : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 256 x ∨ inSpanNat fData PflOff.size.toNat x
  obtain ⟨_, _, a1, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.require_ok_elim a1).2] at ku
  obtain ⟨_, _, a2, ku⟩ := bind_ok_elim ku; have ⟨hn9B, hsa2⟩ := UserSecurity.require_ok_elim a2; rw [hsa2] at ku
  have hn9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9B)
  obtain ⟨liqPfl, _, a3, ku⟩ := bind_ok_elim ku; have hsa3 := UserSecurity.nextCursor_ok_pure a3; rw [hsa3] at a3 ku
  obtain ⟨liqOwner, _, a4, ku⟩ := bind_ok_elim ku; have hsa4 := UserSecurity.nextCursor_ok_pure a4; rw [hsa4] at a4 ku
  obtain ⟨_, _, a5, ku⟩ := bind_ok_elim ku; have ⟨ndLPu, hsa5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok a5; rw [hsa5] at ku
  obtain ⟨_, _, a6, ku⟩ := bind_ok_elim ku; rw [(ChainOpSplSwaps.perc_requireNonDup_ok a6).2] at ku
  obtain ⟨_, _, a7, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.requireSigner_ok_pure a7).1] at ku
  obtain ⟨_, _, a8, ku⟩ := bind_ok_elim ku; rw [UserSecurity.requireWritable_ok_pure a8] at ku
  obtain ⟨_, _, a9, ku⟩ := bind_ok_elim ku; rw [(ChainOpSplSwaps.requireKeyNe_ok a9).1] at ku
  obtain ⟨_, _, a10, ku⟩ := bind_ok_elim ku; have ⟨hsa10, _, hLPLenU, _⟩ := UserSecurity.checkOwnedMagic_ok_pure a10; rw [hsa10] at ku
  obtain ⟨_, _, a11, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.requireKeyEq_ok_pure a11).1] at ku
  obtain ⟨_, _, a12, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.requireKeyEq_ok_pure a12).1] at ku
  obtain ⟨_, _, a13, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.loadU64_ok_pure a13).2] at ku
  obtain ⟨_, _, a14, ku⟩ := bind_ok_elim ku; rw [(UserSecurity.require_ok_elim a14).2] at ku
  have hTNeV : tokP ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv :=
    cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR6 hCR5
  have hTNeLT : tokP ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt :=
    cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR6 hCR3
  have ⟨hTLo, hTHi⟩ := (hWf n _ ixS pid hP0).1 tokP hRT ndT
  have hMemTokU : ∀ x, inSpanNat tokP 88 x → u.mem x = sPre.mem x := fun x hx => by
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
    rcases hMemU with hA | ⟨_, _, hB'⟩
    · exact hA x hxLo (hNotHdr tokP hRT ndT x hx)
    · exact hB' x hxLo (hNotHdr tokP hRT ndT x hx)
        (p4_not_inSpanNat_253_of_ne_acc hWf hP0 hRT hRV ndT ndV hTNeV hx)
        (p4_not_inSpanNat_253_of_ne_acc hWf hP0 hRT hRLT ndT ndLT hTNeLT hx)
  have hN7 : AccountView.nextCursor tokP sPre = .ok liqPfl sPre :=
    p4_nextCursor_eq_of_hdr_agree (by omega) ndT hMemTokU a3
  have hCR7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 7 liqPfl :=
    .next hCR6 hN7
  have hRLP : UserSecurity.AccInTx n (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre liqPfl :=
    ⟨7, by omega, hCR7⟩
  have hLPNeV : liqPfl ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv :=
    cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR7 hCR5
  have hLPNeLT : liqPfl ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt :=
    cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR7 hCR3
  obtain ⟨jlp, hjlp, rfl, _, hndLPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLP
  have hLPInPre : sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) = ABI.nonDupMarker :=
    Classical.byContradiction fun hDup => by
      have hxLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp).toNat := p4_slot_lo_any hB hjlp
      have hU0 : u.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) = sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) := by
        have hNotIn : ∀ (j2 : Nat) (hj2 : j2 < metas.length) (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false),
            jlp ≠ j2 → ∀ sz2, sz2 ≤ (c.acctOrEmpty (metas[j2]'hj2).key).data.size + 10240 →
            ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2) (88 + sz2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) := fun j2 hj2 hnd2 hne sz2 hsz2 hIn => by
          have hDisj := p4_slot_disj_any_of_ne (progId := progId) hB hjlp hj2 hne hnd2
          unfold inSpanNat at hIn; rcases hDisj with d | d <;> omega
        have hNeD : jlp ≠ jd := fun h => by subst h; exact hDup ndD
        have hNeM : jlp ≠ jm := fun h => by subst h; exact hDup ndM
        have hNeP : jlp ≠ jp := fun h => by subst h; exact hDup ndP
        have hNeV : jlp ≠ jv := fun h => by subst h; exact hLPNeV rfl
        have hNeLT : jlp ≠ jlt := fun h => by subst h; exact hLPNeLT rfl
        have hNR : ¬ R12a (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) := fun hr => by
          rcases hr with hd | hm | hp
          · dsimp only [dData] at hd; exact hNotIn jd hjd hndD hNeD DexOff.size.toNat (by rw [hDSz]; omega) (by have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by have := (serializeTx_slot_info c metas signers ix progId hB hjd hndD).2.1; omega); unfold inSpanNat at hd ⊢; omega)
          · dsimp only [mData] at hm; exact hNotIn jm hjm hndM hNeM 256 (by rw [hMSz]; decide) (by have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by have := (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.1; omega); unfold inSpanNat at hm ⊢; omega)
          · dsimp only [fData] at hp; exact hNotIn jp hjp hndP hNeP PflOff.size.toNat (by rw [hPSz]; omega) (by have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) (by have := (serializeTx_slot_info c metas signers ix progId hB hjp hndP).2.1; omega); unfold inSpanNat at hp ⊢; omega)
        rcases hMemU with hA | ⟨_, _, hB'⟩
        · exact hA _ hxLo hNR
        · exact hB' _ hxLo hNR
            (fun hv => hNotIn jv hjv hndV hNeV 165 (by omega) (by unfold inSpanNat at hv ⊢; omega))
            (fun hl => hNotIn jlt hjlt hndLT hNeLT 165 (by omega) (by unfold inSpanNat at hl ⊢; omega))
      exact hDup (hU0.symm.trans ndLPu)
  have hndLP := hndLPFn hLPInPre
  have hLPLen : sPre.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp + ABI.accDataLenOffset) = PflOff.size := by
    have ⟨hLPLo, hLPHi⟩ := (hWf n _ ixS pid hP0).1 _ hRLP hLPInPre
    have hHdrLP : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp) 88 x → u.mem x = sPre.mem x := fun x hx => by
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
      rcases hMemU with hA | ⟨_, _, hB'⟩
      · exact hA x hxLo (hNotHdr _ hRLP hLPInPre x hx)
      · exact hB' x hxLo (hNotHdr _ hRLP hLPInPre x hx)
          (p4_not_inSpanNat_253_of_ne_acc hWf hP0 hRLP hRV hLPInPre ndV hLPNeV hx)
          (p4_not_inSpanNat_253_of_ne_acc hWf hP0 hRLP hRLT hLPInPre ndLT hLPNeLT hx)
    rw [← hLPLenU]; exact (readU64_eq_of_memEqRange (by rw [u64_add_nw (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (fun x hx => hHdrLP x (by unfold inSpan at hx; unfold inSpanNat; rw [u64_add_nw (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))).symm
  have hLPSz := slot_size_of_readU64 hB hjlp hndLP hLPLen
  have ⟨_, hLPHi⟩ := (hWf n _ ixS pid hP0).1 _ hRLP hLPInPre
  let lData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp)
  have hLPNW : lData.toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hLPLen] at hLPHi; omega
  let R12m1 : UInt64 → Prop := fun x => R12a x ∨ inSpanNat lData PflOff.size.toNat x ∨ inSpanNat (mData + MktOff.activeLegs) 8 x
  obtain ⟨liqSlot, u1, b1, ku⟩ := bind_ok_elim ku
  have hSlLpLt : liqSlot.toNat < MAX_LEGS.toNat := ChainOpSplSwaps.findOrAllocLegSlot_lt_max b1
  have ⟨_, _, hSp1Le, hSp1Lo, hM1⟩ := (cfs_findOrAllocLegSlot_in (R := R12m1) hLPNW (fun _ h => Or.inr (Or.inl h))).2 u liqSlot u1 (by omega) hSpUHi b1
  have hLpNW : (Program.legPtrAt fData sl).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
    have := UserSecurity.legPtrAt_bounds fData sl hPNW hSlLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLiqLpNW : (Program.legPtrAt lData liqSlot).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
    have := UserSecurity.legPtrAt_bounds lData liqSlot hLPNW hSlLpLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLpR : ∀ x, inSpanNat (Program.legPtrAt fData sl) PflOff.legStride.toNat x → R12m1 x := fun x hx =>
    Or.inl (Or.inr (Or.inr (by have := UserSecurity.legPtrAt_bounds fData sl hPNW hSlLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
  have hLiqLpR : ∀ x, inSpanNat (Program.legPtrAt lData liqSlot) PflOff.legStride.toNat x → R12m1 x := fun x hx =>
    Or.inr (Or.inl (by have := UserSecurity.legPtrAt_bounds lData liqSlot hLPNW hSlLpLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
  have h336 : (mData + MktOff.activeLegs).toNat = mData.toNat + 336 := u64_add_nw (by have : MktOff.activeLegs.toNat = 336 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  have hAddAct : CpiFreeSpec R12m1 0 (Program.addU64At mData MktOff.activeLegs 1) := by
    unfold Program.addU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
      cfs_rawStoreU64 _ _ (by rw [h336]; have : MktOff.size.toNat = 416 := rfl; omega) (fun _ _ h => Or.inr (Or.inr h))
  have hSubAct : CpiFreeSpec R12m1 0 (Program.subU64At mData MktOff.activeLegs 1) := by
    unfold Program.subU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
      cfs_rawStoreU64 _ _ (by rw [h336]; have : MktOff.size.toNat = 416 := rfl; omega) (fun _ _ h => Or.inr (Or.inr h))
  have hM1Tail : CpiFreeSpec R12m1 400 (do
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
      if liqSide == SIDE_FLAT then do
        storeU8 liqLp LegOff.side side; storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At liqLp LegOff.rawBasis rawClose
      Program.syncLegMargins mData lData liqSlot curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      storeU64 (Program.legPtrAt fData sl) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData sl) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData sl curSlot; Program.freeLegIfEmpty fData sl
      log64 EvtTag.liquidate ((mid <<< 8) ||| (1 : UInt8).toUInt64) rawClose liqFee sf) := by
    apply cfs_bind0 (cfs_loadU8 _ _); intro liqSide
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind_le (d1 := 56) (d2 := 344) (by omega) (cfs_settleAndRefreshLeg_in256 false false hDNW hMNW256 hLPNW hSlLpLt (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inl h))); intro _
    have hRest : ∀ _ : Unit, CpiFreeSpec R12m1 344 (do
        Program.addU64At (Program.legPtrAt lData liqSlot) LegOff.rawBasis rawClose
        Program.syncLegMargins mData lData liqSlot curSlot
        Program.requirePortfolioIm lData freshCtx curSlot
        storeU64 (Program.legPtrAt fData sl) LegOff.rawBasis remRaw
        if remRaw == 0 then do storeU8 (Program.legPtrAt fData sl) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData sl curSlot; Program.freeLegIfEmpty fData sl
        log64 EvtTag.liquidate ((mid <<< 8) ||| (1 : UInt8).toUInt64) rawClose liqFee sf) := fun _ =>
      cfs_bind0 (cfs_addU64At_in hLiqLpNW (by decide) hLiqLpR) fun _ =>
      cfs_bind_le (d1 := 40) (d2 := 304) (by omega) (cfs_syncLegMargins_in hLPNW hSlLpLt (fun _ h => Or.inr (Or.inl h))) fun _ =>
      cfs_bind_le (d1 := 192) (d2 := 112) (by omega) (cfs_requirePortfolioIm _ _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in hLpNW (by decide) hLpR) fun _ =>
      have hEnd : ∀ _ : Unit, CpiFreeSpec R12m1 40 (do
          Program.syncLegMargins mData fData sl curSlot; Program.freeLegIfEmpty fData sl
          log64 EvtTag.liquidate ((mid <<< 8) ||| (1 : UInt8).toUInt64) rawClose liqFee sf) := fun _ =>
        cfs_bind_r0 (cfs_syncLegMargins_in hPNW hSlLt (fun _ h => Or.inl (Or.inr (Or.inr h)))) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_in hPNW hSlLt (fun _ h => Or.inl (Or.inr (Or.inr h)))) fun _ => cfs_log64 _ _ _ _ _
      cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpNW (by decide) hLpR) fun _ => cfs_bind0 hSubAct fun _ => cfs_le (by omega) (hEnd ())) fun _ => cfs_le (by omega) (hEnd ())
    exact cfs_ite (fun _ =>
      cfs_bind0 (cfs_storeU8_in hLiqLpNW (by decide) hLiqLpR) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in hLiqLpNW (by decide) hLiqLpR) fun _ =>
      cfs_bind0 hAddAct hRest) fun _ => hRest ()
  have ⟨_, _, _, _, hMT⟩ := hM1Tail.2 u1 () sPost (by omega) (by omega) ku
  intro j hj hnd hOwnJ hSzJ x hx
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzJ] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
  have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
  have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
    rw [hSzJ]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
  have hNR12a : ¬ R12a x := fun hr => by
    rcases hr with hd | hm | hp
    · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; rw [hSzJ] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) hd
    · by_cases hEq : j = jm
      · subst hEq; dsimp only [mData] at hm; unfold inSpanNat at hm; omega
      · exact not_in_other_slot_data (progId := progId) (szJ := 256) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; decide) hm
    · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; rw [hSzJ] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) hp
  have hNRm1 : ¬ R12m1 x := fun hr => by
    rcases hr with ha | hlp | h336x
    · exact hNR12a ha
    · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjlp (fun h => by subst h; rw [hSzJ] at hLPSz; exact absurd hLPSz (by decide)) hnd hndLP hxIn (by rw [hLPSz]; omega) hlp
    · by_cases hEq : j = jm
      · subst hEq; dsimp only [mData] at h336 h336x; unfold inSpanNat at h336x; rw [h336] at h336x; omega
      · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) (by dsimp only [mData] at h336 h336x; unfold inSpanNat at h336x ⊢; rw [h336] at h336x; have : MktOff.size.toNat = 416 := rfl; omega)
  have hUX : u.mem x = sPre.mem x := by
    rcases hMemU with hA | ⟨hVO, hLTO, hB'⟩
    · exact hA x hxLo hNR12a
    · have hNeSplS : ∀ (js : Nat) (hjs : js < metas.length) (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
          LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun js hjs hndS hOwnS h => by
        subst h; exact hNeSpl (hOwnJ.symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
      exact hB' x hxLo hNR12a
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplS jv hjv hndV hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplS jlt hjlt hndLT hLTO) hnd hndLT hxIn (by omega))
  exact (hMT x hxLo hNRm1).trans ((hM1 x hxLo hNRm1).trans hUX)

/-- **Direct Compiled Link (`p4_compiled_op12_mode0_adl_bridge`)**:
    Instantiates `U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded` directly under
    `ChainSplLaws.safeSplCpiHandler` (discharged with ZERO axioms via `ChainSplLaws.safeSplCpiHandler_splLaw`)! -/
abbrev p4_compiled_op12_mode0_adl_bridge
    {dexKey vaultPdaKey : Pubkey} {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = ChainSplCpi.safeSplCpiHandler dexKey vaultPdaKey)
    (hSpLo : 3072 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ UserSecurity.STACK_MEM_HI.toNat)
    (hCall : Program.handleLiquidate input s = .ok () s') :=
  U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded hSpLo hSpHi
    (hCpi ▸ ChainSplLaws.safeSplCpiHandler_splLaw dexKey vaultPdaKey) hCall

/-- Helper: Mode 0 tail of `Program.handleLiquidate` on market `mData` (100% CPI-free) produces
    exact `oiL' = oiL - eff`, `oiS' = oiS - eff`, `oiL' ≤ rL'`, `oiS' ≤ rS'`, and downward-rounded
    `adlL'`, `adlS'` via `T10.compiled_deriveAdlU64_rounds_down`, while leaving all 6 `InMktAdl`
    fields untouched through `syncLegMargins` / `freeLegIfEmpty` / `log64`! -/
private theorem p4_op12_mode0_tail_adl
    {dData mData fData slotIdx curSlot mid rawClose remRaw liqFee shortfall : UInt64} {side : UInt8}
    {sMid sPost : SvmState}
    (hL1 : UserSecurity.ValidLayout1 dData mData fData) (hSlLt : slotIdx.toNat < MAX_LEGS.toNat)
    (hSpLo : 600 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (k : (do
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let minOi := if oiL < oiS then oiL else oiS
      let oiSide := if side == SIDE_LONG then oiL else oiS; let rawSide := if side == SIDE_LONG then rL else rS
      let effProp ← Program.proportionalOiForRawU64 rawClose oiSide rawSide
      let mut eff := if effProp < minOi then effProp else minOi
      let rL' ← checkedSub64 rL (if side == SIDE_LONG then rawClose else 0)
      let rS' ← checkedSub64 rS (if side == SIDE_SHORT then rawClose else 0)
      if eff < minOi then
        let remOi := minOi - eff
        if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then eff := minOi
      let oiL' := oiL - eff; let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) sMid = .ok () sPost) :
    ∃ (eff oiL' oiS' rL' rS' adlL' adlS' : UInt64),
      let oiL0 := sMid.readU64 (mData + MktOff.oiLong); let oiS0 := sMid.readU64 (mData + MktOff.oiShort)
      eff.toNat ≤ oiL0.toNat ∧ eff.toNat ≤ oiS0.toNat ∧
      oiL'.toNat = oiL0.toNat - eff.toNat ∧ oiS'.toNat = oiS0.toNat - eff.toNat ∧
      sPost.readU64 (mData + MktOff.oiLong) = oiL' ∧ sPost.readU64 (mData + MktOff.oiShort) = oiS' ∧
      sPost.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ sPost.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
      sPost.readU64 (mData + MktOff.adlLong) = adlL' ∧ sPost.readU64 (mData + MktOff.adlShort) = adlS' ∧
      oiL'.toNat ≤ rL'.toNat ∧ oiS'.toNat ≤ rS'.toNat ∧
      (0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat) ∧
      (0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat) := by
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  obtain ⟨oiL, _, m1, k⟩ := bind_ok_elim k; have ⟨hOiL, hsm1⟩ := UserSecurity.loadU64_ok_pure m1; rw [hsm1] at k
  obtain ⟨oiS, _, m2, k⟩ := bind_ok_elim k; have ⟨hOiS, hsm2⟩ := UserSecurity.loadU64_ok_pure m2; rw [hsm2] at k
  obtain ⟨rL, _, m3, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure m3).2] at k
  obtain ⟨rS, _, m4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure m4).2] at k
  let minOi := if oiL < oiS then oiL else oiS
  have hMinLe : minOi.toNat ≤ oiL.toNat ∧ minOi.toNat ≤ oiS.toNat := by
    by_cases h : oiL < oiS
    · simp only [minOi, h, ↓reduceIte]; exact ⟨Nat.le_refl _, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)⟩
    · simp only [minOi, h, ↓reduceIte]; have := Nat.le_of_not_lt (fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)); exact ⟨this, Nat.le_refl _⟩
  obtain ⟨effProp, u1, m5, k⟩ := bind_ok_elim k
  have ⟨_, _, hSp1Le, hSp1Lo, _⟩ := (cfs_proportionalOiForRawU64 (R := fun _ => False) _ _ _).2 sMid effProp u1 (by omega) hSpHi m5
  let eff0 := if effProp < minOi then effProp else minOi
  have hEff0Le : eff0.toNat ≤ minOi.toNat := by
    by_cases h : effProp < minOi
    · simp only [eff0, h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [eff0, h, ↓reduceIte]; exact Nat.le_refl _
  obtain ⟨rL', _, m6, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedSub64_ok_pure m6).2.2.2] at k
  obtain ⟨rS', _, m7, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedSub64_ok_pure m7).2.2.2] at k
  have hAfterEff : ∀ (eff : UInt64) (u2 : SvmState),
      eff.toNat ≤ minOi.toNat → u2.stackSp.toNat ≤ u1.stackSp.toNat → u1.stackSp.toNat ≤ u2.stackSp.toNat + 16 →
      (let oiL' := oiL - eff; let oiS' := oiS - eff; do
        SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
        if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) u2 = .ok () sPost →
      ∃ (eff oiL' oiS' rL' rS' adlL' adlS' : UInt64),
        let oiL0 := sMid.readU64 (mData + MktOff.oiLong); let oiS0 := sMid.readU64 (mData + MktOff.oiShort)
        eff.toNat ≤ oiL0.toNat ∧ eff.toNat ≤ oiS0.toNat ∧
        oiL'.toNat = oiL0.toNat - eff.toNat ∧ oiS'.toNat = oiS0.toNat - eff.toNat ∧
        sPost.readU64 (mData + MktOff.oiLong) = oiL' ∧ sPost.readU64 (mData + MktOff.oiShort) = oiS' ∧
        sPost.readU64 (mData + MktOff.rawBasisLong) = rL' ∧ sPost.readU64 (mData + MktOff.rawBasisShort) = rS' ∧
        sPost.readU64 (mData + MktOff.adlLong) = adlL' ∧ sPost.readU64 (mData + MktOff.adlShort) = adlS' ∧
        oiL'.toNat ≤ rL'.toNat ∧ oiS'.toNat ≤ rS'.toNat ∧
        (0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat) ∧
        (0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat) := by
    intro eff u2 hEffLe hSp2Le hSp2Lo k
    let oiL' := oiL - eff; let oiS' := oiS - eff
    have hOiL'N : oiL'.toNat = oiL.toNat - eff.toNat := u64_sub_nw (by omega)
    have hOiS'N : oiS'.toNat = oiS.toNat - eff.toNat := u64_sub_nw (by omega)
    obtain ⟨_, _, w0, k⟩ := bind_ok_elim k; have ⟨hReqLe, hsw0⟩ := UserSecurity.require_ok_elim w0; rw [hsw0] at k
    have hOiLLe : oiL'.toNat ≤ rL'.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hReqLe).1)
    have hOiSLe : oiS'.toNat ≤ rS'.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hReqLe).2)
    obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k
    obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k
    obtain ⟨adlL', b5a, hb5a, k⟩ := bind_ok_elim k; obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k
    obtain ⟨adlS', b6a, hb6a, k⟩ := bind_ok_elim k; obtain ⟨_, b6, hb6, k⟩ := bind_ok_elim k
    have hSp4 : b4.stackSp = u2.stackSp := by unfold storeU64 rawStoreU64 at hb1 hb2 hb3 hb4; cases hb1; cases hb2; cases hb3; cases hb4; rfl
    have ⟨_, _, hSp5aLe, hSp5aLo, hM5a⟩ := (cfs_deriveAdlU64 (R := fun _ => False) oiL' rL').2 b4 adlL' b5a (by rw [hSp4]; omega) (by rw [hSp4]; omega) hb5a
    have hSp5 : b5.stackSp = b5a.stackSp := by unfold storeU64 rawStoreU64 at hb5; cases hb5; rfl
    have ⟨_, _, hSp6aLe, hSp6aLo, hM6a⟩ := (cfs_deriveAdlU64 (R := fun _ => False) oiS' rS').2 b5 adlS' b6a (by rw [hSp5]; rw [hSp4] at hSp5aLo; omega) (by rw [hSp5]; rw [hSp4] at hSp5aLe; omega) hb6a
    have hSp6 : b6.stackSp = b6a.stackSp := by unfold storeU64 rawStoreU64 at hb6; cases hb6; rfl
    have hAdlLB : 0 < rL'.toNat → adlL'.toNat * rL'.toNat ≤ ADL_ONE.toNat * oiL'.toNat := fun _ => by
      by_cases hlt : oiL'.toNat < rL'.toNat
      · exact (T10.compiled_deriveAdlU64_rounds_down oiL' rL' adlL' b4 b5a (by rw [hSp4]; omega) hlt hb5a).2
      · have hEq : rL' = oiL' := UserSecurity.u64_eq_of_toNat (by omega)
        subst hEq; dsimp only [oiL'] at hb5a; unfold Program.deriveAdlU64 at hb5a
        have hCond : (oiL - eff == 0 || decide (oiL - eff ≥ oiL - eff)) = true := by simp
        simp only [hCond, ↓reduceIte] at hb5a
        cases hb5a; exact Nat.le_refl _
    have hAdlSB : 0 < rS'.toNat → adlS'.toNat * rS'.toNat ≤ ADL_ONE.toNat * oiS'.toNat := fun _ => by
      by_cases hlt : oiS'.toNat < rS'.toNat
      · exact (T10.compiled_deriveAdlU64_rounds_down oiS' rS' adlS' b5 b6a (by rw [hSp5]; rw [hSp4] at hSp5aLo; omega) hlt hb6a).2
      · have hEq : rS' = oiS' := UserSecurity.u64_eq_of_toNat (by omega)
        subst hEq; dsimp only [oiS'] at hb6a; unfold Program.deriveAdlU64 at hb6a
        have hCond : (oiS - eff == 0 || decide (oiS - eff ≥ oiS - eff)) = true := by simp
        simp only [hCond, ↓reduceIte] at hb6a
        cases hb6a; exact Nat.le_refl _
    have hRd6 : ∀ {off v : UInt64} {sA sB : SvmState}, off.toNat + 8 ≤ MktOff.size.toNat → storeU64 mData off v sA = .ok () sB →
        sB.readU64 (mData + off) = v ∧ ∀ off2, off2.toNat + 8 ≤ MktOff.size.toNat → (off2.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ off2.toNat) → sB.readU64 (mData + off2) = sA.readU64 (mData + off2) := fun {off v sA sB} hof hs => by
      have hMHi := hL1.mHi
      unfold storeU64 rawStoreU64 at hs; cases hs
      have ho := u64_add_nw (a := mData) (b := off) (by omega)
      refine ⟨UserSecurity.readU64_writeU64_same_pure _ _ _, fun off2 hof2 hd => ?_⟩
      have ho2 := u64_add_nw (a := mData) (b := off2) (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨h1, h2⟩ => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; rcases hd with d | d <;> omega)
    have hRdMem : ∀ {off : UInt64} {sA sB : SvmState}, off.toNat + 8 ≤ MktOff.size.toNat → (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sB.mem x = sA.mem x) → sB.readU64 (mData + off) = sA.readU64 (mData + off) := fun {off _ _} hof hm => by
      have hMHi := hL1.mHi
      have ho := u64_add_nw (a := mData) (b := off) (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hm x (by unfold inSpan at hx; have := hL1.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega))
    have ⟨hb1R, hb1O⟩ := hRd6 (by decide) hb1; have ⟨hb2R, hb2O⟩ := hRd6 (by decide) hb2
    have ⟨hb3R, hb3O⟩ := hRd6 (by decide) hb3; have ⟨hb4R, hb4O⟩ := hRd6 (by decide) hb4
    have ⟨hb5R, hb5O⟩ := hRd6 (by decide) hb5; have ⟨hb6R, hb6O⟩ := hRd6 (by decide) hb6
    have hPL : ∀ x, inSpanNat fData PflOff.size.toNat x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1.mHi hA; unfold inSpanNat at hx; have : MktOff.size.toNat = 416 := rfl; rcases hL1.mp with d | d <;> omega
    have hM256 : ∀ x, inSpanNat mData 256 x → ¬ InMktAdl mData x := fun x hx hA => by
      have ⟨h1, _⟩ := inMktAdl_to_bounds hL1.mHi hA; unfold inSpanNat at hx; omega
    have hLpNW : (Program.legPtrAt fData slotIdx).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := hL1.pHi; have := UserSecurity.legPtrAt_bounds fData slotIdx hL1.pHi hSlLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLpN : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → ¬ InMktAdl mData x := fun x hx =>
      hPL x (by have := UserSecurity.legPtrAt_bounds fData slotIdx hL1.pHi hSlLt; unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hMNW256 : mData.toNat + 256 ≤ 2 ^ 64 := by have := hL1.mHi; have : MktOff.size.toNat = 416 := rfl; omega
    have h336 : (mData + MktOff.activeLegs).toNat = mData.toNat + 336 := u64_add_nw (by have := hL1.mHi; have : MktOff.activeLegs.toNat = 336 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    have hSubAct : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 0 (Program.subU64At mData MktOff.activeLegs 1) := by
      unfold Program.subU64At; exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
        cfs_rawStoreU64 _ _ (by rw [h336]; have := hL1.mHi; have : MktOff.size.toNat = 416 := rfl; omega)
          (fun x _ hx hA => by have ⟨h1, h2⟩ := inMktAdl_to_bounds hL1.mHi hA; unfold inSpanNat at hx; rw [h336] at hx; omega)
    have hTailN : CpiFreeSpec (fun x => ¬ InMktAdl mData x) 40 (do
        if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
        storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
        if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
        log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) :=
      have hAfterDef : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 40 (do
          storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
          if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
          log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) := fun _ =>
        cfs_bind0 (cfs_storeU64_in hLpNW (by decide) hLpN) fun _ =>
        have hAfter0 : ∀ _ : Unit, CpiFreeSpec (fun x => ¬ InMktAdl mData x) 40 (do
            Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
            log64 EvtTag.liquidate ((mid <<< 8) ||| (0 : UInt8).toUInt64) rawClose liqFee shortfall) := fun _ =>
          cfs_bind_r0 (cfs_syncLegMargins_in hL1.pHi hSlLt hPL) fun _ =>
          cfs_bind0 (cfs_freeLegIfEmpty_in hL1.pHi hSlLt hPL) fun _ => cfs_log64 _ _ _ _ _
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpNW (by decide) hLpN) fun _ => cfs_bind0 hSubAct hAfter0) fun _ => hAfter0 ()
      cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hMNW256 (by decide) hM256) hAfterDef) fun _ => hAfterDef ()
    have ⟨_, _, _, _, hMT⟩ := hTailN.2 b6 () sPost (by rw [hSp6]; rw [hSp5] at hSp6aLo; rw [hSp4] at hSp5aLo; omega) (by rw [hSp6]; rw [hSp5] at hSp6aLe; rw [hSp4] at hSp5aLe; omega) k
    have hPostEq : ∀ off : UInt64, 256 ≤ off.toNat → off.toNat + 8 ≤ 304 → sPost.readU64 (mData + off) = b6.readU64 (mData + off) := fun off h1 h2 =>
      readU64_eq_of_inMktAdl hL1.mHi h1 h2 fun x hx => hMT x (by have ⟨h1', _⟩ := inMktAdl_to_bounds hL1.mHi hx; have := hL1.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega) (fun h => h hx)
    refine ⟨eff, oiL', oiS', rL', rS', adlL', adlS', by rw [← hOiL]; omega, by rw [← hOiS]; omega, by rw [← hOiL]; exact hOiL'N, by rw [← hOiS]; exact hOiS'N,
      ?_, ?_, ?_, ?_, ?_, ?_, hOiLLe, hOiSLe, hAdlLB, hAdlSB⟩
    · rw [hPostEq MktOff.oiLong (by decide) (by decide), hb6O MktOff.oiLong (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM6a x hx id), hb5O MktOff.oiLong (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM5a x hx id), hb4O MktOff.oiLong (by decide) (Or.inl (by decide)), hb3O MktOff.oiLong (by decide) (Or.inl (by decide)), hb2O MktOff.oiLong (by decide) (Or.inl (by decide)), hb1R]
    · rw [hPostEq MktOff.oiShort (by decide) (by decide), hb6O MktOff.oiShort (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM6a x hx id), hb5O MktOff.oiShort (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM5a x hx id), hb4O MktOff.oiShort (by decide) (Or.inl (by decide)), hb3O MktOff.oiShort (by decide) (Or.inl (by decide)), hb2R]
    · rw [hPostEq MktOff.rawBasisLong (by decide) (by decide), hb6O MktOff.rawBasisLong (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM6a x hx id), hb5O MktOff.rawBasisLong (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM5a x hx id), hb4O MktOff.rawBasisLong (by decide) (Or.inl (by decide)), hb3R]
    · rw [hPostEq MktOff.rawBasisShort (by decide) (by decide), hb6O MktOff.rawBasisShort (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM6a x hx id), hb5O MktOff.rawBasisShort (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM5a x hx id), hb4R]
    · rw [hPostEq MktOff.adlLong (by decide) (by decide), hb6O MktOff.adlLong (by decide) (Or.inl (by decide)), hRdMem (by decide) (fun x hx => hM6a x hx id), hb5R]
    · rw [hPostEq MktOff.adlShort (by decide) (by decide), hb6R]
  rcases ite_ok_elim k with ⟨_, hT⟩ | ⟨_, hF⟩
  · obtain ⟨d1, u1b, hb1, hT⟩ := bind_ok_elim hT
    have ⟨_, _, hle1, hlo1, _⟩ := (cfs_deriveAdlU64 (R := fun _ => False) _ _).2 u1 d1 u1b (by omega) (by omega) hb1
    obtain ⟨d2, u2, hb2, hT⟩ := bind_ok_elim hT
    have ⟨_, _, hle2, hlo2, _⟩ := (cfs_deriveAdlU64 (R := fun _ => False) _ _).2 u1b d2 u2 (by omega) (by omega) hb2
    rcases ite_ok_elim hT with ⟨_, k1⟩ | ⟨_, k2⟩
    · exact hAfterEff minOi u2 (Nat.le_refl _) (by omega) (by omega) k1
    · exact hAfterEff eff0 u2 hEff0Le (by omega) (by omega) k2
  · exact hAfterEff eff0 u1 hEff0Le (Nat.le_refl _) (by omega) hF

/-- **Op 12 (`handleLiquidate`) P4 Step Theorem**:
    - If `mKey` is NOT `metas[1].key` (another market), OR `mode = 1` (takeover): preserves `ChainMktNoAdl`!
    - If `mKey = metas[1].key` AND `mode = 0` (bankruptcy / ADL fallback): produces **`Op12Mode0AdlWitness`**
      (establishing `ChainMktAdlProRataInv` AND pro-rata haircut bound `≤ eff` via `T10.compiled_deriveAdlU64_rounds_down` +
      `LeanSVM.Verify.proRata_adl_sum_le_shortfall`, with ZERO `ChainVaultMetaOk` assumption)! -/
private theorem p4_op12_mkt_adl_step
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : df.percProgId ≠ splTokenProgId)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl df.percProgId mA)
    (hPres : Z1BirthParams.DispatchSlotPres c metas signers ix df.percProgId sPost)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    (∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧
      (ChainMktNoAdl df.percProgId mA' ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mA')) ∨
    Op12Mode0AdlWitness df mKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hv := serializeTx_valid_input c metas signers ix df.percProgId hB.1 hB.2.1 hB.2.2
  have hVal := LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid hv
  have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
  have hLenN : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = metas.length := by
    rw [txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.1; omega)]
  -- Peel `op12_phase12` once to get `n ≥ 7`, cursors, non-dup, and `kPost'`!
  obtain ⟨_, _, mkt', pfl', liqTok', _, vp', tokP', _, _, freshCtx', slotIdx', curSlot', mid', rawClose', remRaw', liqFee', shortfall', mode', side', sMid',
    hP0', hn7', hCR0', hCR1', hCR2', hCR3', hCR5', hCR6', ndD', ndM', ndP', ndLT', ndV', ndT', hDLen', hMLen', hPLen', hLt8', _,
    hSpMLo', hSpMHi', hNotHdr', hMidCase', kPost'⟩ := op12_phase12 hB hCall
  rw [hVal] at hP0'; cases hP0'
  have hn7 : 7 ≤ metas.length := by rwa [hLenN] at hn7'
  have h1 : 1 < metas.length := by omega
  have h01 := hv.nextCursor_at (k := 0) (by rw [txAccSpecs_length]; omega)
  have h12 := hv.nextCursor_at (k := 1) (by rw [txAccSpecs_length]; omega)
  have h23 := hv.nextCursor_at (k := 2) (by rw [txAccSpecs_length]; omega)
  have h34 := hv.nextCursor_at (k := 3) (by rw [txAccSpecs_length]; omega)
  have h45 := hv.nextCursor_at (k := 4) (by rw [txAccSpecs_length]; omega)
  have h56 := hv.nextCursor_at (k := 5) (by rw [txAccSpecs_length]; omega)
  -- Uniquely pin `mkt', pfl', liqTok', vp', tokP'` to exact slot indices `1, 2, 3, 5, 6`!
  have hMkt1 : mkt' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 := p4_cursorReachableN_unique hCR1' (.next .zero h01)
  have hPfl2 : pfl' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 := p4_cursorReachableN_unique hCR2' (.next (.next .zero h01) h12)
  have hLt3 : liqTok' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 := p4_cursorReachableN_unique hCR3' (.next (.next (.next .zero h01) h12) h23)
  have hVp5 : vp' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 := p4_cursorReachableN_unique hCR5' (.next (.next (.next (.next (.next .zero h01) h12) h23) h34) h45)
  have hTp6 : tokP' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 := p4_cursorReachableN_unique hCR6' (.next (.next (.next (.next (.next (.next .zero h01) h12) h23) h34) h45) h56)
  have hModeByte : (if ix.size > 1 then byteArrayRead ix 1 else 0) = 0 ∨ (if ix.size > 1 then byteArrayRead ix 1 else 0) = 1 := by
    unfold Program.handleLiquidate at hCall
    obtain ⟨⟨_, _, _, _⟩, _, hp0, k⟩ := bind_ok_elim hCall; have hsp0 := UserSecurity.parseIxOnly_ok_pure hp0; rw [hsp0] at hp0 k; rw [hVal] at hp0; cases hp0
    obtain ⟨_, _, q1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim q1).2] at k
    obtain ⟨_, _, q2, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q2] at k
    obtain ⟨_, _, q3, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q3] at k
    obtain ⟨_, _, q4, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q4] at k
    obtain ⟨_, _, q5, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q5] at k
    obtain ⟨_, _, q6, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q6] at k
    obtain ⟨_, _, q7, k⟩ := bind_ok_elim k; rw [UserSecurity.nextCursor_ok_pure q7] at k
    obtain ⟨_, _, q8, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q8).2] at k
    obtain ⟨_, _, q9, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q9).2] at k
    obtain ⟨_, _, q10, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q10).2] at k
    obtain ⟨_, _, q11, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q11).2] at k
    obtain ⟨_, _, q12, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q12).2] at k
    obtain ⟨_, _, q13, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q13).2] at k
    obtain ⟨_, _, q14, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok q14).2] at k
    obtain ⟨mVal, sM, hm, k⟩ := bind_ok_elim k
    have ⟨hmEq, hsM⟩ : mVal = (if ix.size > 1 then byteArrayRead ix 1 else 0) ∧ sM = sPre := by
      unfold Program.loadOptU8 at hm
      rcases ite_ok_elim hm with ⟨hGe, hLd⟩ | ⟨hNG, hRet⟩
      · have hgt : 1 < ix.size := by have := UInt64.lt_iff_toNat_lt.mp hGe; rw [hIxN] at this; exact this
        have ⟨hv', hs⟩ := UserSecurity.loadU8_ok_pure hLd
        simp only [gt_iff_lt, hgt, ↓reduceIte]; exact ⟨hv'.trans (serializeTx_ix_byte c metas signers ix df.percProgId hB.2.2 (i := 1) hgt), hs⟩
      · have hngt : ¬ (1 < ix.size) := fun hgt => hNG (UInt64.lt_iff_toNat_lt.mpr (by rw [hIxN]; exact hgt))
        cases hRet; simp only [gt_iff_lt, hngt, ↓reduceIte]; exact ⟨trivial, rfl⟩
    rw [hsM] at k
    obtain ⟨_, _, q15, _⟩ := bind_ok_elim k; have ⟨hle1, _⟩ := UserSecurity.require_ok_elim q15
    have hleN : mVal.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hle1)
    rw [← hmEq]
    have : mVal.toNat = 0 ∨ mVal.toNat = 1 := by omega
    rcases this with h0 | h1n
    · left; cases mVal; congr; exact BitVec.eq_of_toNat_eq (by simpa [UInt8.toNat] using h0)
    · right; cases mVal; congr; exact BitVec.eq_of_toNat_eq (by simpa [UInt8.toNat] using h1n)
  -- Case 1: Mode 1 → `p4_op12_mode1_inMktAdl`!
  rcases hModeByte.symm with hMode1 | hMode0
  · left
    refine commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres fun j hj hnd hkj _ => ?_
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    exact mktNoAdlState_of_inMktAdl_eq hJNW
      (p4_op12_mode1_inMktAdl hB hNeSpl hMode1 hCall j hj hnd (by rw [hOr]; exact hNoAdl.1) (by rw [hOr]; exact hNoAdl.2.1))
      (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
  -- Resolve non-dup flags for slots 0, 1, 2, 3, 5, 6 directly via `ValidSerializedInput.slotsValid`!
  have hNDOf : ∀ (k : Nat) (hk : k < metas.length), sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) = ABI.nonDupMarker →
      ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false := fun k hk hMk => by
    have hk' : k < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hk
    have hSv := hv.slotsValid k hk'; unfold LeanSVM.Verify.ValidAccSlot at hSv
    cases hD : ((txAccSpecs c metas signers)[k]'hk').isDup with
    | false => rfl
    | true => simp only [hD, ↓reduceIte] at hSv; exact absurd (hSv.1.symm.trans hMk) hSv.2
  have hnd0 := hNDOf 0 (by omega) ndD'
  have hnd1 := hNDOf 1 h1 (hMkt1 ▸ ndM')
  have hnd2 := hNDOf 2 (by omega) (hPfl2 ▸ ndP')
  have hnd3 := hNDOf 3 (by omega) (hLt3 ▸ ndLT')
  have hnd5 := hNDOf 5 (by omega) (hVp5 ▸ ndV')
  have hDSz := slot_size_of_readU64 hB (j := 0) (by omega) hnd0 hDLen'
  have hMSz := slot_size_of_readU64 hB (j := 1) h1 hnd1 (hMkt1 ▸ hMLen')
  have hPSz := slot_size_of_readU64 hB (j := 2) (by omega) hnd2 (hPfl2 ▸ hPLen')
  -- Case 2: Mode 0 — split on whether `(metas[1]'h1).key = mKey`!
  by_cases hOwnMkt : (metas[1]'h1).key = mKey
  · -- Mode 0 ON `mKey`: peel `handleLiquidate` via `p4_op12_phase12_in256` (leaving `InMktAdl mData` untouched!) + `p4_op12_mode0_tail_adl`!
    right
    obtain ⟨_, _, mktA, pflA, liqTokA, _, vpA, tokPA, _, _, _, sl, curSlot, mid, rawClose, remRaw, liqFee, sf, modeA, side, sMid,
      hP0a, _, _, hCR1a, hCR2a, hCR3a, hCR5a, hCR6a, _, _, _, _, _, _, _, _, _, hSlLt,
      hModeEqA, hMktWrA, hMktStA, hSpMLo, hSpMHi, _, hMidMem, kMid⟩ := p4_op12_phase12_in256 hB hCall
    rw [hVal] at hP0a; cases hP0a
    have hMkt1A : mktA = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 := p4_cursorReachableN_unique hCR1a (.next .zero h01)
    have hPfl2A : pflA = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 := p4_cursorReachableN_unique hCR2a (.next (.next .zero h01) h12)
    have hLt3A : liqTokA = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 := p4_cursorReachableN_unique hCR3a (.next (.next (.next .zero h01) h12) h23)
    have hVp5A : vpA = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 := p4_cursorReachableN_unique hCR5a (.next (.next (.next (.next (.next .zero h01) h12) h23) h34) h45)
    subst hMkt1A; subst hPfl2A; subst hLt3A; subst hVp5A
    have hMo0 : modeA = 0 := hModeEqA.trans hMode0
    subst hMo0
    let dData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)
    let mData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)
    let fData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
    let R12a : UInt64 → Prop := fun x => inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData 256 x ∨ inSpanNat fData PflOff.size.toNat x
    have hL1 := validLayout1_of_slots c metas signers ix df.percProgId hB (jd := 0) (jm := 1) (jp := 2) (by omega) h1 (by omega) hnd0 hnd1 hnd2
      (by decide) (by decide) (by decide) (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hPSz.symm)
    -- Simplify `if (0 : UInt8) == 1` in `kMid` and call `p4_op12_mode0_tail_adl`!
    simp only [show ((0 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at kMid
    obtain ⟨eff, oiL', oiS', rL', rS', adlL', adlS', hEffL, hEffS, hOiL'N, hOiS'N,
      hPostOiL, hPostOiS, hPostRL, hPostRS, hPostAdlL, hPostAdlS, hOiLLe, hOiSLe, hAdlLB, hAdlSB⟩ :=
      p4_op12_mode0_tail_adl hL1 hSlLt (by omega) hSpMHi kMid
    -- Show `sMid` agrees with `sPre` on ALL of `InMktAdl mData`!
    have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
    have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mA := by unfold Chain.acctOrEmpty; rw [hOwnMkt, hOld]
    have hMidInAdl : ∀ x, InMktAdl mData x → sMid.mem x = sPre.mem x := fun x hx => by
      have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hL1.mHi hx
      have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hL1.mLo; have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; omega
      have hDN1 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := hI1.2.1; omega)
      have hxIn1 : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (88 + (c.acctOrEmpty (metas[1]'h1).key).data.size) x := by
        rw [hOr1, hNoAdl.2.1]; unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega
      have hNR12a : ¬ R12a x := fun hr => by
        rcases hr with hd | hm | hp
        · exact not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB h1 (by omega) (by decide) hnd1 hnd0 hxIn1 (by rw [hDSz]; omega) hd
        · dsimp only [mData] at hm; unfold inSpanNat at hm; omega
        · exact not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB h1 (by omega) (by decide) hnd1 hnd2 hxIn1 (by rw [hPSz]; omega) hp
      rcases hMidMem with hA | ⟨_, _, hB'⟩
      · exact hA x hxLo hNR12a
      · exact hB' x hxLo hNR12a
          (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB h1 (by omega) (by decide) hnd1 hnd5 hxIn1 (by omega))
          (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB h1 (by omega) (by decide) hnd1 hnd3 hxIn1 (by omega))
    have hOiLMidEq : sMid.readU64 (mData + MktOff.oiLong) = sPre.readU64 (mData + MktOff.oiLong) :=
      readU64_eq_of_inMktAdl hL1.mHi (by decide) (by decide) hMidInAdl
    have hOiSMidEq : sMid.readU64 (mData + MktOff.oiShort) = sPre.readU64 (mData + MktOff.oiShort) :=
      readU64_eq_of_inMktAdl hL1.mHi (by decide) (by decide) hMidInAdl
    -- Commit writable slot `1`!
    have hWrtM : metaIsWritable metas mKey = true := by
      have hW := hI1.2.2.2.2.2.2.2.2.1; rw [hOwnMkt] at hW; exact hW.mp hMktWrA
    have ⟨hO1, hL1P, hBirthOrC⟩ := hPres.mktBirthOrClose 1 h1 hnd1 (by rw [hOr1]; exact hNoAdl.1) (by rw [hOr1]; exact hNoAdl.2.1) (by rw [hOr1]; exact hNoAdl.2.2.1)
    obtain ⟨mA₂, hA₂, hOwn₂, hSz₂, _, _, _, hU32₂, hU64₂, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hOld 1 h1 hOwnMkt hnd1 hWrtM hO1 hL1P
    have hMag₂ : byteArrayReadU32 mA₂.data 0 = MAGIC_MARKET := by
      have hMagPre := (mktNoAdlState_of_pre_slot hB hOld hNoAdl h1 hOwnMkt hnd1).1
      have hMagRd : byteArrayReadU32 mA₂.data 0 = sPost.readU32 mData := by
        simpa [mData, u64_add_0] using hU32₂ 0 (by rw [hNoAdl.2.1]; decide)
      rcases hBirthOrC with hBirth | ⟨hTomb, _⟩
      · rw [hMagRd]; unfold SvmState.readU32 at hMagPre ⊢
        have hb0 := hBirth 0 (by decide) (Or.inl (by decide)); rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hb0
        have hb1 := hBirth 1 (by decide) (Or.inl (by decide)); rw [show UInt64.ofNat 1 = (1 : UInt64) from rfl] at hb1
        have hb2 := hBirth 2 (by decide) (Or.inl (by decide)); rw [show UInt64.ofNat 2 = (2 : UInt64) from rfl] at hb2
        have hb3 := hBirth 3 (by decide) (Or.inl (by decide)); rw [show UInt64.ofNat 3 = (3 : UInt64) from rfl] at hb3
        dsimp only; rw [hb0, hb1, hb2, hb3]; exact hMagPre
      · exfalso
        have hB4 := hI1.2.2.2.2.2.2.2.2.2 MktOff.status.toNat (by rw [hOr1, hNoAdl.2.1]; decide)
        rw [hOr1] at hB4
        have hEq4 : sPre.readU8 (mData + MktOff.status) = byteArrayRead mA.data MktOff.status.toNat := by
          unfold SvmState.readU8; simpa [mData, MktOff.status] using hB4
        have hTomb' : byteArrayRead mA.data MktOff.status.toNat = STATUS_TOMBSTONED := by rwa [hOr1] at hTomb
        exact absurd (hMktStA.symm.trans (hEq4.trans hTomb')) (by decide)
    have hMHiL1 : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hL1.mHi
    have hRdPre : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
        sPre.readU64 (mData + off) = byteArrayReadU64 mA.data off.toNat := fun off hoff => by
      have hAdd0 := u64_add_nw (a := mData) (b := off) (by omega)
      have hb : ∀ k' : Nat, k' < 8 → sPre.mem ((mData + off) + UInt64.ofNat k') = byteArrayRead mA.data (off.toNat + k') := fun k' hk' => by
        have hEqP : (mData + off) + UInt64.ofNat k' = mData + UInt64.ofNat (off.toNat + k') :=
          u64_eq_of_toNat (by rw [u64_add_ofNat_toNat_noWrap (by omega), hAdd0, u64_add_ofNat_toNat_noWrap (by omega)]; omega)
        rw [hEqP]; have := hI1.2.2.2.2.2.2.2.2.2 (off.toNat + k') (by rw [hOr1, hNoAdl.2.1]; omega); rwa [hOr1] at this
      unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
      have h0 := hb 0 (by decide); rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0, Nat.add_zero] at h0
      have h4p : ∀ j' : Nat, j' < 4 → ((mData + off) + 4) + UInt64.ofNat j' = (mData + off) + UInt64.ofNat (4 + j') := fun j' hj' =>
        u64_eq_of_toNat (by
          have h4 := u64_add_nw (a := mData + off) (b := 4) (by have : (4 : UInt64).toNat = 4 := rfl; omega)
          rw [u64_add_ofNat_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega), h4, u64_add_ofNat_toNat_noWrap (by omega)]
          have : (4 : UInt64).toNat = 4 := rfl; omega)
      have h4_0 := h4p 0 (by decide); rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h4_0
      have h4_1 := h4p 1 (by decide); have h4_2 := h4p 2 (by decide); have h4_3 := h4p 3 (by decide)
      dsimp only
      rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl, show (3 : UInt64) = UInt64.ofNat 3 from rfl]
      rw [h0, h4_1, h4_2, h4_3, h4_0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
    have hRdPost : ∀ (off : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
        byteArrayReadU64 mA₂.data off.toNat = sPost.readU64 (mData + off) := fun off hoff => by
      simpa [mData, UInt64.ofNat_toNat] using hU64₂ off.toNat (by rw [hNoAdl.2.1]; omega)
    have hOiL1 : sMid.readU64 (mData + MktOff.oiLong) = byteArrayReadU64 mA.data MktOff.oiLong.toNat := hOiLMidEq.trans (hRdPre MktOff.oiLong (by decide))
    have hOiS1 : sMid.readU64 (mData + MktOff.oiShort) = byteArrayReadU64 mA.data MktOff.oiShort.toNat := hOiSMidEq.trans (hRdPre MktOff.oiShort (by decide))
    have hOiL2 : byteArrayReadU64 mA₂.data MktOff.oiLong.toNat = oiL' := (hRdPost MktOff.oiLong (by decide)).trans hPostOiL
    have hOiS2 : byteArrayReadU64 mA₂.data MktOff.oiShort.toNat = oiS' := (hRdPost MktOff.oiShort (by decide)).trans hPostOiS
    have hRL2 : byteArrayReadU64 mA₂.data MktOff.rawBasisLong.toNat = rL' := (hRdPost MktOff.rawBasisLong (by decide)).trans hPostRL
    have hRS2 : byteArrayReadU64 mA₂.data MktOff.rawBasisShort.toNat = rS' := (hRdPost MktOff.rawBasisShort (by decide)).trans hPostRS
    have hAdlL2 : byteArrayReadU64 mA₂.data MktOff.adlLong.toNat = adlL' := (hRdPost MktOff.adlLong (by decide)).trans hPostAdlL
    have hAdlS2 : byteArrayReadU64 mA₂.data MktOff.adlShort.toNat = adlS' := (hRdPost MktOff.adlShort (by decide)).trans hPostAdlS
    rw [hOiL1] at hEffL hOiL'N; rw [hOiS1] at hEffS hOiS'N
    have hInv₂ : ChainMktAdlProRataInv df.percProgId mA₂ := by
      refine ⟨hOwn₂.trans hNoAdl.1, hSz₂.trans hNoAdl.2.1, hMag₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hOiL2, hRL2]; exact hOiLLe
      · rw [hOiS2, hRS2]; exact hOiSLe
      · rw [hAdlL2, hRL2, hOiL2]; exact hAdlLB
      · rw [hAdlS2, hRS2, hOiS2]; exact hAdlSB
      · intro legRaws hR hSum; rw [hAdlL2, hOiL2]; rw [hRL2] at hR hSum; exact proRata_eff_oi_le_of_adl_bound hR (hAdlLB hR) hSum
      · intro legRaws hR hSum; rw [hAdlS2, hOiS2]; rw [hRS2] at hR hSum; exact proRata_eff_oi_le_of_adl_bound hR (hAdlSB hR) hSum
    exact ⟨mA, mA₂, metas, signers, ix, sPost, h1, hOld, hA₂, rfl, hCall, hOwnMkt, hMode0, hInv₂,
      by rw [hOiL2, hOiL'N]; omega, by rw [hOiS2, hOiS'N]; omega, by rw [hOiL2, hOiS2, hOiL'N, hOiS'N]; omega,
      fun legQtys adlOld hPos hLe hSum => LeanSVM.Verify.proRata_adl_sum_le_shortfall legQtys adlOld (byteArrayReadU64 mA₂.data MktOff.adlLong.toNat).toNat ((byteArrayReadU64 mA.data MktOff.oiLong.toNat).toNat - (byteArrayReadU64 mA₂.data MktOff.oiLong.toNat).toNat) hPos hLe hSum,
      fun legQtys adlOld hPos hLe hSum => LeanSVM.Verify.proRata_adl_sum_le_shortfall legQtys adlOld (byteArrayReadU64 mA₂.data MktOff.adlShort.toNat).toNat ((byteArrayReadU64 mA.data MktOff.oiLong.toNat).toNat - (byteArrayReadU64 mA₂.data MktOff.oiLong.toNat).toNat) hPos hLe hSum⟩
  · -- Mode 0 on a DIFFERENT market (`(metas[1]'h1).key ≠ mKey`): `mKey` is strictly outside `op12` writes!
    left
    refine commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres fun j hj hnd hkj _ => ?_
    have hNeM : j ≠ 1 := fun h => hOwnMkt (by subst h; exact hkj)
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    refine mktNoAdlState_of_inMktAdl_eq hJNW (fun x hx => ?_) (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
    have ⟨h1', h2'⟩ := inMktAdl_to_bounds hJNW hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := hIj.1; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); omega
    have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
      rw [hOr, hNoAdl.2.1]; unfold inSpanNat; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega); have : MktOff.size.toNat = 416 := rfl; omega
    let dex0 := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0
    let R12 : UInt64 → Prop := fun y => inSpanNat (AccountView.dataPtr dex0) DexOff.size.toNat y ∨ inSpanNat (AccountView.dataPtr mkt') MktOff.size.toNat y ∨
      inPflHdr4 (AccountView.dataPtr pfl') y ∨ inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') PflOff.legStride.toNat y
    have hNP := not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj (by omega) (fun h => by subst h; rw [hOr, hNoAdl.2.1] at hPSz; exact absurd hPSz (by decide)) hnd hnd2 hxIn (by rw [hPSz]; omega)
    have hNR12 : ¬ R12 x := fun hr => by
      rcases hr with hd | hm | hh | hl
      · exact not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj (by omega) (fun h => by subst h; rw [hOr, hNoAdl.2.1] at hDSz; exact absurd hDSz (by decide)) hnd hnd0 hxIn (by rw [hDSz]; omega) hd
      · exact not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj h1 hNeM hnd hnd1 hxIn (by rw [hMSz]; omega) (hMkt1 ▸ hm)
      · exact hNP (by rw [← hPfl2]; unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      · exact hNP (by
          have hIp := serializeTx_slot_info c metas signers ix df.percProgId hB (j := 2) (by omega) hnd2
          have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)).toNat + PflOff.size.toNat < 2 ^ 64 := by
            rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          rw [hPfl2] at hl; unfold inSpanNat at hl ⊢
          have := UserSecurity.legPtrAt_bounds (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) slotIdx' hPNW hLt8'
          have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hMidX : sMid'.mem x = sPre.mem x := by
      rcases hMidCase' with hA | ⟨hVO, hLTO, hB'⟩
      · exact hA x hxLo hNR12
      · have hNeSplS : ∀ (js : Nat) (hjs : js < metas.length) (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
            LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun js hjs hndS hOwnS h => by
          subst h; have hOwnJ := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndS).2.2.2.2.1; rw [hOr] at hOwnJ
          exact hNeSpl (hNoAdl.1.symm.trans (hOwnJ.symm.trans hOwnS))
        exact hB' x hxLo hNR12
          (hVp5 ▸ not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj (by omega) (hNeSplS 5 (by omega) hnd5 (hVp5 ▸ hVO)) hnd hnd5 hxIn (by omega))
          (hLt3 ▸ not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj (by omega) (hNeSplS 3 (by omega) hnd3 (hLt3 ▸ hLTO)) hnd hnd3 hxIn (by omega))
    have ⟨_, hMHi'⟩ := (hWf _ dex0 _ _ hVal).1 mkt' ⟨1, by rw [hLenN]; omega, hCR1'⟩ ndM'
    have ⟨_, hPHi'⟩ := (hWf _ dex0 _ _ hVal).1 pfl' ⟨2, by rw [hLenN]; omega, hCR2'⟩ ndP'
    have hMNW' : (AccountView.dataPtr mkt').toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen'] at hMHi'; omega
    have hPNW' : (AccountView.dataPtr pfl').toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen'] at hPHi'; omega
    have hLpNW' : (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx').toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
      have := UserSecurity.legPtrAt_bounds _ slotIdx' hPNW' hLt8'; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hEndCfs : CpiFreeSpec R12 40 (do
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.rawBasis remRaw'
        if remRaw' == 0 then do storeU8 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.side SIDE_FLAT; Program.subU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
        Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
        Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
        log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') :=
      cfs_bind0 (cfs_storeU64_in hLpNW' (by decide) (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ =>
      have hAfter0 : ∀ _ : Unit, CpiFreeSpec R12 40 (do
          Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
          Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
          log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') := fun _ =>
        cfs_bind_r0 (cfs_syncLegMargins_hdr_leg hPNW' hLt8' (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ =>
        cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hPNW' hLt8' (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ => cfs_log64 _ _ _ _ _
      cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLpNW' (by decide) (fun _ h => Or.inr (Or.inr (Or.inr h)))) fun _ => cfs_bind0 (cfs_subU64At_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) hAfter0) fun _ => hAfter0 ()
    by_cases hMode1' : (mode' == 1) = true
    · simp only [hMode1', ↓reduceIte] at kPost'
      obtain ⟨_, _, a1, k1⟩ := bind_ok_elim kPost'; rw [(UserSecurity.require_ok_elim a1).2] at k1
      obtain ⟨_, _, a2, k1⟩ := bind_ok_elim k1; have ⟨hn9B, hsa2⟩ := UserSecurity.require_ok_elim a2; rw [hsa2] at k1
      have hn9 : 9 ≤ metas.length := by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9B); rwa [hLenN] at this
      obtain ⟨liqPfl, _, a3, k1⟩ := bind_ok_elim k1; have hsa3 := UserSecurity.nextCursor_ok_pure a3; rw [hsa3] at a3 k1
      obtain ⟨_, _, a4, k1⟩ := bind_ok_elim k1; rw [UserSecurity.nextCursor_ok_pure a4] at k1
      obtain ⟨_, _, a5, k1⟩ := bind_ok_elim k1; have ⟨ndLPm, hsa5⟩ := ChainOpSplSwaps.perc_requireNonDup_ok a5; rw [hsa5] at k1
      obtain ⟨_, _, a6, k1⟩ := bind_ok_elim k1; rw [(ChainOpSplSwaps.perc_requireNonDup_ok a6).2] at k1
      obtain ⟨_, _, a7, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireSigner_ok_pure a7).1] at k1
      obtain ⟨_, _, a8, k1⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure a8] at k1
      obtain ⟨_, _, a9, k1⟩ := bind_ok_elim k1; rw [(ChainOpSplSwaps.requireKeyNe_ok a9).1] at k1
      obtain ⟨_, _, a10, k1⟩ := bind_ok_elim k1; have ⟨hsa10, _, hLPLenM, _⟩ := UserSecurity.checkOwnedMagic_ok_pure a10; rw [hsa10] at k1
      obtain ⟨_, _, a11, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure a11).1] at k1
      obtain ⟨_, _, a12, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure a12).1] at k1
      obtain ⟨_, _, a13, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure a13).2] at k1
      obtain ⟨_, _, a14, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.require_ok_elim a14).2] at k1
      have hRT' : UserSecurity.AccInTx (UInt64.ofNat (txAccSpecs c metas signers).length) dex0 sPre tokP' := ⟨6, by rw [hLenN]; omega, hCR6'⟩
      have hRV' : UserSecurity.AccInTx (UInt64.ofNat (txAccSpecs c metas signers).length) dex0 sPre vp' := ⟨5, by rw [hLenN]; omega, hCR5'⟩
      have hRLT' : UserSecurity.AccInTx (UInt64.ofNat (txAccSpecs c metas signers).length) dex0 sPre liqTok' := ⟨3, by rw [hLenN]; omega, hCR3'⟩
      have hTNeV : tokP' ≠ vp' := cursorReachable_ptr_ne hB hVal (by rw [hLenN]; omega) (by rw [hLenN]; omega) (by decide) hCR6' hCR5'
      have hTNeLT : tokP' ≠ liqTok' := cursorReachable_ptr_ne hB hVal (by rw [hLenN]; omega) (by rw [hLenN]; omega) (by decide) hCR6' hCR3'
      have ⟨hTLo', hTHi'⟩ := (hWf _ dex0 _ _ hVal).1 tokP' hRT' ndT'
      have hMemTok : ∀ y, inSpanNat tokP' 88 y → sMid'.mem y = sPre.mem y := fun y hy => by
        have hyLo : ACC_MEM_LO.toNat ≤ y.toNat := by unfold inSpanNat at hy; omega
        rcases hMidCase' with hA | ⟨_, _, hB'⟩
        · exact hA y hyLo (hNotHdr' tokP' hRT' ndT' y hy)
        · exact hB' y hyLo (hNotHdr' tokP' hRT' ndT' y hy)
            (p4_not_inSpanNat_253_of_ne_acc hWf hVal hRT' hRV' ndT' ndV' hTNeV hy)
            (p4_not_inSpanNat_253_of_ne_acc hWf hVal hRT' hRLT' ndT' ndLT' hTNeLT hy)
      have hN7' : AccountView.nextCursor tokP' sPre = .ok liqPfl sPre := p4_nextCursor_eq_of_hdr_agree (by omega) ndT' hMemTok a3
      have h67 := hv.nextCursor_at (k := 6) (by rw [txAccSpecs_length]; omega)
      have hLp7 : liqPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 := by
        rw [hTp6] at hN7'; rw [h67] at hN7'; cases hN7'; rfl
      have hCR7' : UserSecurity.CursorReachableN dex0 sPre 7 liqPfl := .next hCR6' hN7'
      have hRLP' : UserSecurity.AccInTx (UInt64.ofNat (txAccSpecs c metas signers).length) dex0 sPre liqPfl := ⟨7, by rw [hLenN]; omega, hCR7'⟩
      have hLPNeV : liqPfl ≠ vp' := cursorReachable_ptr_ne hB hVal (by rw [hLenN]; omega) (by rw [hLenN]; omega) (by decide) hCR7' hCR5'
      have hLPNeLT : liqPfl ≠ liqTok' := cursorReachable_ptr_ne hB hVal (by rw [hLenN]; omega) (by rw [hLenN]; omega) (by decide) hCR7' hCR3'
      have hndLP' : sPre.mem liqPfl = ABI.nonDupMarker :=
        Classical.byContradiction fun hDup => by
          rw [hLp7] at hDup ndLPm
          have hIlpLo := p4_slot_lo_any hB (j := 7) (by omega)
          have hNotIn : ∀ (j2 : Nat) (hj2 : j2 < metas.length) (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false),
              7 ≠ j2 → ∀ sz2, sz2 ≤ (c.acctOrEmpty (metas[j2]'hj2).key).data.size + 10240 →
              ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2) (88 + sz2) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) := fun j2 hj2 hnd2 hne sz2 hsz2 hIn => by
            have hDisj := p4_slot_disj_any_of_ne (progId := df.percProgId) hB (by omega) hj2 hne hnd2
            unfold inSpanNat at hIn; rcases hDisj with d | d <;> omega
          have hNR : ¬ R12 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) := fun hr => by
            rcases hr with hd | hm | hh | hl
            · exact hNotIn 0 (by omega) hnd0 (by decide) DexOff.size.toNat (by rw [hDSz]; omega) (by dsimp only [dex0] at hd; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB (j := 0) (by omega) hnd0).2.1; omega); unfold inSpanNat at hd ⊢; omega)
            · exact hNotIn 1 h1 hnd1 (by decide) MktOff.size.toNat (by rw [hMSz]; omega) (by rw [hMkt1] at hm; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1).2.1; omega); unfold inSpanNat at hm ⊢; omega)
            · exact hNotIn 2 (by omega) hnd2 (by decide) PflOff.size.toNat (by rw [hPSz]; omega) (by rw [hPfl2] at hh; unfold inPflHdr4 at hh; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB (j := 2) (by omega) hnd2).2.1; omega); unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
            · exact hNotIn 2 (by omega) hnd2 (by decide) PflOff.size.toNat (by rw [hPSz]; omega) (by rw [hPfl2] at hl; have := UserSecurity.legPtrAt_bounds _ slotIdx' (hPfl2 ▸ hPNW') hLt8'; have := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) (by have := (serializeTx_slot_info c metas signers ix df.percProgId hB (j := 2) (by omega) hnd2).2.1; omega); unfold inSpanNat at hl ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
          have hM0 : sMid'.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = sPre.mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) := by
            rcases hMidCase' with hA | ⟨_, _, hB'⟩
            · exact hA _ hIlpLo hNR
            · exact hB' _ hIlpLo hNR (fun hv' => hNotIn 5 (by omega) hnd5 (by decide) 165 (by omega) (by rw [hVp5] at hv'; unfold inSpanNat at hv' ⊢; omega))
                (fun hl' => hNotIn 3 (by omega) hnd3 (by decide) 165 (by omega) (by rw [hLt3] at hl'; unfold inSpanNat at hl' ⊢; omega))
          exact hDup (hM0.symm.trans ndLPm)
      have hndLP := hNDOf 7 (by omega) (hLp7 ▸ hndLP')
      have ⟨hLPLo, hLPHi⟩ := (hWf _ dex0 _ _ hVal).1 liqPfl hRLP' hndLP'
      have hLPLen : sPre.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
        have hHdrLP : ∀ y, inSpanNat liqPfl 88 y → sMid'.mem y = sPre.mem y := fun y hy => by
          have hyLo : ACC_MEM_LO.toNat ≤ y.toNat := by unfold inSpanNat at hy; omega
          rcases hMidCase' with hA | ⟨_, _, hB'⟩
          · exact hA y hyLo (hNotHdr' liqPfl hRLP' hndLP' y hy)
          · exact hB' y hyLo (hNotHdr' liqPfl hRLP' hndLP' y hy)
              (p4_not_inSpanNat_253_of_ne_acc hWf hVal hRLP' hRV' hndLP' ndV' hLPNeV hy)
              (p4_not_inSpanNat_253_of_ne_acc hWf hVal hRLP' hRLT' hndLP' ndLT' hLPNeLT hy)
        rw [← hLPLenM]; exact (readU64_eq_of_memEqRange (by rw [u64_add_nw (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) (fun y hy => hHdrLP y (by unfold inSpan at hy; unfold inSpanNat; rw [u64_add_nw (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hy; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega))).symm
      have hLPSz := slot_size_of_readU64 hB (j := 7) (by omega) hndLP (hLp7 ▸ hLPLen)
      have ⟨_, hDHi'⟩ := (hWf _ dex0 _ _ hVal).1 dex0 ⟨0, by rw [hLenN]; omega, hCR0'⟩ ndD'
      have hDNW' : (AccountView.dataPtr dex0).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen'] at hDHi'; omega
      have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hLPLen] at hLPHi; omega
      let R12x : UInt64 → Prop := fun y => R12 y ∨ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat y
      obtain ⟨liqSlot, u1, b1, k1⟩ := bind_ok_elim k1
      have hSlLpLt := ChainOpSplSwaps.findOrAllocLegSlot_lt_max b1
      have ⟨_, _, hSp1Le, hSp1Lo, hM1⟩ := (cfs_findOrAllocLegSlot_in (R := R12x) hLPNW (fun _ h => Or.inr h)).2 sMid' liqSlot u1 (by omega) hSpMHi' b1
      have hLiqLpNW : (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot).toNat + PflOff.legStride.toNat ≤ 2 ^ 64 := by
        have := UserSecurity.legPtrAt_bounds _ liqSlot hLPNW hSlLpLt; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
      have hLiqLpR : ∀ y, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat y → R12x y := fun y hy =>
        Or.inr (by have := UserSecurity.legPtrAt_bounds _ liqSlot hLPNW hSlLpLt; unfold inSpanNat at hy ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      have hTailM1 : CpiFreeSpec R12x 400 (do
          let liqLp := Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot
          let liqSide ← loadU8 liqLp LegOff.side; SolanaM.require (liqSide == SIDE_FLAT || liqSide == side') PErr.invalidSide
          let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex0) (AccountView.dataPtr mkt') (AccountView.dataPtr liqPfl) liqSlot curSlot' false false
          if liqSide == SIDE_FLAT then do
            storeU8 liqLp LegOff.side side'; storeU64 liqLp LegOff.entryK (← loadU64 (AccountView.dataPtr mkt') (if side' == SIDE_LONG then MktOff.kLong else MktOff.kShort))
            Program.addU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
          Program.addU64At liqLp LegOff.rawBasis rawClose'
          Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr liqPfl) liqSlot curSlot'
          Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx' curSlot'
          storeU64 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.rawBasis remRaw'
          if remRaw' == 0 then do storeU8 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.side SIDE_FLAT; Program.subU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
          Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
          Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
          log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') :=
        cfs_bind0 (cfs_loadU8 _ _) fun liqSide => cfs_bind0 (cfs_require _ _) fun _ =>
        cfs_bind_le (d1 := 56) (d2 := 344) (by omega) (cfs_settleAndRefreshLeg_in256 false false hDNW' (by have : MktOff.size.toNat = 416 := rfl; omega) hLPNW hSlLpLt (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl (by unfold inSpanNat at h ⊢; have : MktOff.size.toNat = 416 := rfl; omega)))) (fun _ h => Or.inr h)) fun _ =>
        have hR : ∀ _ : Unit, CpiFreeSpec R12x 344 (do
            Program.addU64At (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) LegOff.rawBasis rawClose'
            Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr liqPfl) liqSlot curSlot'
            Program.requirePortfolioIm (AccountView.dataPtr liqPfl) freshCtx' curSlot'
            storeU64 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.rawBasis remRaw'
            if remRaw' == 0 then do storeU8 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.side SIDE_FLAT; Program.subU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
            Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
            Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
            log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') := fun _ =>
          cfs_bind0 (cfs_addU64At_in hLiqLpNW (by decide) hLiqLpR) fun _ =>
          cfs_bind_le (d1 := 40) (d2 := 304) (by omega) (cfs_syncLegMargins_in hLPNW hSlLpLt (fun _ h => Or.inr h)) fun _ =>
          cfs_bind_le (d1 := 192) (d2 := 112) (by omega) (cfs_requirePortfolioIm _ _ _) fun _ => hEndCfs.mono (fun _ h => Or.inl h) (by omega)
        cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hLiqLpNW (by decide) hLiqLpR) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_storeU64_in hLiqLpNW (by decide) hLiqLpR) fun _ => cfs_bind0 (cfs_addU64At_in hMNW' (by decide) (fun _ h => Or.inl (Or.inr (Or.inl h)))) hR) fun _ => hR ()
      have ⟨_, _, _, _, hMT⟩ := hTailM1.2 u1 () sPost (by omega) (by omega) k1
      have hNRx : ¬ R12x x := fun h => h.elim hNR12 (fun h7 => not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj (by omega) (fun hEq => by subst hEq; rw [hOr, hNoAdl.2.1] at hLPSz; exact absurd hLPSz (by decide)) hnd hndLP hxIn (by rw [hLPSz]; omega) (hLp7 ▸ h7))
      exact (hMT x hxLo hNRx).trans ((hM1 x hxLo hNRx).trans hMidX)
    · simp only [hMode1', Bool.false_eq_true, ↓reduceIte] at kPost'
      have hM0Cfs : CpiFreeSpec R12 120 (do
          let oiL ← loadU64 (AccountView.dataPtr mkt') MktOff.oiLong; let oiS ← loadU64 (AccountView.dataPtr mkt') MktOff.oiShort
          let rL ← loadU64 (AccountView.dataPtr mkt') MktOff.rawBasisLong; let rS ← loadU64 (AccountView.dataPtr mkt') MktOff.rawBasisShort
          let minOi := if oiL < oiS then oiL else oiS
          let oiSide := if side' == SIDE_LONG then oiL else oiS; let rawSide := if side' == SIDE_LONG then rL else rS
          let effProp ← Program.proportionalOiForRawU64 rawClose' oiSide rawSide
          let mut eff := if effProp < minOi then effProp else minOi
          let rL' ← checkedSub64 rL (if side' == SIDE_LONG then rawClose' else 0)
          let rS' ← checkedSub64 rS (if side' == SIDE_SHORT then rawClose' else 0)
          if eff < minOi then
            let remOi := minOi - eff
            if (rL' > 0 && (← Program.deriveAdlU64 remOi rL') == 0) || (rS' > 0 && (← Program.deriveAdlU64 remOi rS') == 0) then eff := minOi
          let oiL' := oiL - eff; let oiS' := oiS - eff
          SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
          storeU64 (AccountView.dataPtr mkt') MktOff.oiLong oiL'; storeU64 (AccountView.dataPtr mkt') MktOff.oiShort oiS'
          storeU64 (AccountView.dataPtr mkt') MktOff.rawBasisLong rL'; storeU64 (AccountView.dataPtr mkt') MktOff.rawBasisShort rS'
          storeU64 (AccountView.dataPtr mkt') MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 (AccountView.dataPtr mkt') MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt') MktOff.totalPosPnl) == 0 then storeU8 (AccountView.dataPtr mkt') MktOff.deficitMode 0
          storeU64 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.rawBasis remRaw'
          if remRaw' == 0 then do storeU8 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.side SIDE_FLAT; Program.subU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
          Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
          Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
          log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') :=
        cfs_bind0 (cfs_loadU64 _ _) fun oiL => cfs_bind0 (cfs_loadU64 _ _) fun oiS =>
        cfs_bind0 (cfs_loadU64 _ _) fun rL => cfs_bind0 (cfs_loadU64 _ _) fun rS =>
        cfs_bind_le (d1 := 8) (d2 := 112) (by omega) (cfs_proportionalOiForRawU64 _ _ _) fun effProp =>
        cfs_bind0 (cfs_checkedSub64 _ _ _) fun rL' => cfs_bind0 (cfs_checkedSub64 _ _ _) fun rS' =>
        have hAfterEff : ∀ (_ : Unit) (eff : UInt64), CpiFreeSpec R12 72 (do
            let oiL' := oiL - eff; let oiS' := oiS - eff
            SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
            storeU64 (AccountView.dataPtr mkt') MktOff.oiLong oiL'; storeU64 (AccountView.dataPtr mkt') MktOff.oiShort oiS'
            storeU64 (AccountView.dataPtr mkt') MktOff.rawBasisLong rL'; storeU64 (AccountView.dataPtr mkt') MktOff.rawBasisShort rS'
            storeU64 (AccountView.dataPtr mkt') MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 (AccountView.dataPtr mkt') MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
            if rL' == 0 && rS' == 0 && (← loadU64 (AccountView.dataPtr mkt') MktOff.totalPosPnl) == 0 then storeU8 (AccountView.dataPtr mkt') MktOff.deficitMode 0
            storeU64 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.rawBasis remRaw'
            if remRaw' == 0 then do storeU8 (Program.legPtrAt (AccountView.dataPtr pfl') slotIdx') LegOff.side SIDE_FLAT; Program.subU64At (AccountView.dataPtr mkt') MktOff.activeLegs 1
            Program.syncLegMargins (AccountView.dataPtr mkt') (AccountView.dataPtr pfl') slotIdx' curSlot'
            Program.freeLegIfEmpty (AccountView.dataPtr pfl') slotIdx'
            log64 EvtTag.liquidate ((mid' <<< 8) ||| mode'.toUInt64) rawClose' liqFee' shortfall') := fun _ eff =>
          cfs_bind0 (cfs_require _ _) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 64) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 56) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
          cfs_bind0 (cfs_storeU64_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ =>
          cfs_bind0 (cfs_loadU64 _ _) fun _ =>
          cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in hMNW' (by decide) (fun _ h => Or.inr (Or.inl h))) fun _ => cfs_le (by omega) hEndCfs) fun _ => cfs_le (by omega) hEndCfs
        cfs_ite (fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 104) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
          cfs_bind_le (d1 := 8) (d2 := 96) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
          cfs_ite (fun _ => cfs_le (by omega) (hAfterEff () _)) fun _ => cfs_le (by omega) (hAfterEff () _))
          fun _ => cfs_le (by omega) (hAfterEff () _)
      have ⟨_, _, _, _, hMT⟩ := hM0Cfs.2 sMid' () sPost (by omega) hSpMHi' kPost'
      exact (hMT x hxLo hNR12).trans hMidX

/-- **Op 23 `settleMatcherOffersLoop` P4 Loop**: preserves `MktNoAdlState` for EVERY active market! -/
private theorem p4_op23_settle_loop
    {dData fTData fLData ctxBuf mktArr argsBuf kU : Ptr} {mkts : List AccountView}
    (hKLen : mkts.length = kU.toNat) (hk8 : kU.toNat ≤ MAX_LEGS.toNat)
    (hArgsCtx : argsBuf.toNat + 40 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hMktsOk : ∀ m ∈ mkts, UserSecurity.ValidLayout2 dData (AccountView.dataPtr m) fTData fLData)
    {targetMData : Ptr} (hTgtHi : targetMData.toNat + MktOff.size.toNat < 2 ^ 64)
    (hTgtLo : ACC_MEM_LO.toNat ≤ targetMData.toNat)
    (hTgtDisjD : UserSecurity.spansDisjoint dData DexOff.size targetMData MktOff.size)
    (hTgtDisjT : UserSecurity.spansDisjoint fTData PflOff.size targetMData MktOff.size)
    (hTgtDisjL : UserSecurity.spansDisjoint fLData PflOff.size targetMData MktOff.size)
    (hTgtDisjOtherM : ∀ m ∈ mkts, AccountView.dataPtr m ≠ targetMData →
      UserSecurity.spansDisjoint (AccountView.dataPtr m) MktOff.size targetMData MktOff.size)
    (rem : Nat) :
    ∀ (idx : UInt64) (u v : SvmState),
      idx.toNat + rem = kU.toNat →
      rem * 3200 ≤ u.stackSp.toNat → u.stackSp.toNat ≤ ctxBuf.toNat →
      u.readU64 (ctxBuf + 8) = mktArr → u.readU64 (ctxBuf + 24) = kU → u.readU64 (ctxBuf + 32) = argsBuf →
      (∀ (l : Nat) (hl : l < mkts.length), u.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) →
      MktNoAdlState targetMData u →
      Program.settleMatcherOffersLoop dData fTData fLData ctxBuf idx u = .ok () v →
      MktNoAdlState targetMData v := by
  induction rem with
  | zero =>
    intro idx u v hRem _ _ _ hRd24 _ _ hNo hLoop
    unfold Program.settleMatcherOffersLoop at hLoop
    by_cases hLtM : idx < MAX_LEGS
    · simp only [hLtM, ↓reduceDIte] at hLoop
      obtain ⟨_, _, h1, k⟩ := bind_ok_elim hLoop; have ⟨h1v, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k
      have hGe : ¬ (idx < kU) := fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega
      rw [h1v, hRd24] at k; simp only [hGe, ↓reduceIte] at k; cases k; exact hNo
    · simp only [hLtM, ↓reduceDIte] at hLoop; cases hLoop; exact hNo
  | succ r ih =>
    intro idx u v hRem hSpLo hSpHi hRd8 hRd24 hRd32 hArr hNo hLoop
    have hIdxLt : idx.toNat < kU.toNat := by omega
    have hIdxLtU : idx < kU := UInt64.lt_iff_toNat_lt.mpr hIdxLt
    have hIdxLtM : idx < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hIdxM : idx.toNat < mkts.length := by omega
    unfold Program.settleMatcherOffersLoop at hLoop
    simp only [hIdxLtM, ↓reduceDIte] at hLoop
    obtain ⟨kCnt, _, h1, k⟩ := bind_ok_elim hLoop; have ⟨hkCnt, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k
    have hkEq : kCnt = kU := hkCnt.trans hRd24
    rw [hkEq] at k; simp only [hIdxLtU, ↓reduceIte] at k
    obtain ⟨_, _, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h2).2] at k
    obtain ⟨mArr', _, h3, k⟩ := bind_ok_elim k; have ⟨hmArr', hs3⟩ := UserSecurity.loadU64_ok_pure h3; rw [hs3] at k
    have hmArrEq : mArr' = mktArr := hmArr'.trans hRd8
    obtain ⟨_, _, h4, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h4).2] at k
    obtain ⟨aBuf', _, h5, k⟩ := bind_ok_elim k; have ⟨haBuf', hs5⟩ := UserSecurity.loadU64_ok_pure h5; rw [hs5] at k
    have haBufEq : aBuf' = argsBuf := haBuf'.trans hRd32
    obtain ⟨mkt, _, h6, k⟩ := bind_ok_elim k; have ⟨hMktV, hs6⟩ := UserSecurity.loadU64_ok_pure h6; rw [hs6] at k
    have hMktEq : mkt = mkts[idx.toNat]'hIdxM := by
      rw [hMktV, hmArrEq]; simpa [UInt64.ofNat_toNat] using hArr idx.toNat hIdxM
    have hMktMem : mkt ∈ mkts := by rw [hMktEq]; exact List.getElem_mem hIdxM
    have hL2 := hMktsOk mkt hMktMem
    obtain ⟨_, _, h7, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h7).2] at k
    obtain ⟨tl, _, h8, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h8).2] at k
    obtain ⟨_, _, h9, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h9).2] at k
    obtain ⟨_, _, h10, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h10).2] at k
    obtain ⟨⟨execP, fillQ⟩, uV, h11, k11⟩ := bind_ok_elim k
    have huVEq : uV = u := (T3.validateMatcherLeg_enforces_limit h11).1
    subst uV
    have hStkPres : ∀ {u1 u2 : SvmState}, (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → u2.mem x = u1.mem x) →
        u1.readU64 (ctxBuf + 8) = mktArr → u1.readU64 (ctxBuf + 24) = kU → u1.readU64 (ctxBuf + 32) = argsBuf →
        (∀ (l : Nat) (hl : l < mkts.length), u1.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) →
        u2.readU64 (ctxBuf + 8) = mktArr ∧ u2.readU64 (ctxBuf + 24) = kU ∧ u2.readU64 (ctxBuf + 32) = argsBuf ∧
        (∀ (l : Nat) (hl : l < mkts.length), u2.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) := fun hEq h8' h24' h32' hA' => by
      have hSHi : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hALo : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      refine ⟨?_, ?_, ?_, fun l hl => ?_⟩
      · rw [← h8']; exact readU64_eq_of_memEqRange (by rw [u64_add_nw (by omega)]; omega) (fun x hx => hEq x (by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hx; omega) (by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hx; omega))
      · rw [← h24']; exact readU64_eq_of_memEqRange (by rw [u64_add_nw (by have : (24 : UInt64).toNat = 24 := rfl; omega)]; have : (24 : UInt64).toNat = 24 := rfl; omega) (fun x hx => hEq x (by unfold inSpan at hx; rw [u64_add_nw (by have : (24 : UInt64).toNat = 24 := rfl; omega)] at hx; have : (24 : UInt64).toNat = 24 := rfl; omega) (by unfold inSpan at hx; rw [u64_add_nw (by have : (24 : UInt64).toNat = 24 := rfl; omega)] at hx; have : (24 : UInt64).toNat = 24 := rfl; omega))
      · rw [← h32']; exact readU64_eq_of_memEqRange (by rw [u64_add_nw (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; have : (32 : UInt64).toNat = 32 := rfl; omega) (fun x hx => hEq x (by unfold inSpan at hx; rw [u64_add_nw (by have : (32 : UInt64).toNat = 32 := rfl; omega)] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega) (by unfold inSpan at hx; rw [u64_add_nw (by have : (32 : UInt64).toNat = 32 := rfl; omega)] at hx; have : (32 : UInt64).toNat = 32 := rfl; omega))
      · rw [← hA' l hl]
        have hl8 : l < 8 := by have : MAX_LEGS.toNat = 8 := rfl; omega
        have hm8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          rw [UInt64.toNat_mul, UInt64.toNat_ofNat', h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact readU64_eq_of_memEqRange (by rw [u64_add_nw (by omega)]; omega) (fun x hx => hEq x (by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hx; omega) (by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hx; omega))
    have hNextIdx : (idx + 1).toNat + r = kU.toNat := by
      have : (idx + 1).toNat = idx.toNat + 1 := u64_add_nw (by have : (1 : UInt64).toNat = 1 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
      omega
    have hAfterFill : ∀ (w : SvmState), r * 3200 ≤ w.stackSp.toNat → w.stackSp.toNat ≤ ctxBuf.toNat →
        w.readU64 (ctxBuf + 8) = mktArr → w.readU64 (ctxBuf + 24) = kU → w.readU64 (ctxBuf + 32) = argsBuf →
        (∀ (l : Nat) (hl : l < mkts.length), w.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) →
        MktNoAdlState targetMData w →
        Program.settleMatcherOffersLoop dData fTData fLData ctxBuf (idx + 1) w = .ok () v →
        MktNoAdlState targetMData v := fun w hwLo hwHi hw8 hw24 hw32 hwArr hwNo kw =>
      ih (idx + 1) w v hNextIdx hwLo hwHi hw8 hw24 hw32 hwArr hwNo kw
    have hStA64 : ∀ {off val : Ptr} {u1 u2 : SvmState}, off.toNat + 8 ≤ 40 → storeU64 aBuf' off val u1 = .ok () u2 →
        u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun {off val _ _} ho hu => by
      rw [haBufEq] at hu; unfold storeU64 rawStoreU64 at hu; cases hu
      have hbo := u64_add_nw (a := argsBuf) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
      exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x val (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) fun ⟨_, h2⟩ => by omega⟩
    have hStA8 : ∀ {off : Ptr} {val : UInt8} {u1 u2 : SvmState}, off.toNat < 40 → storeU8 aBuf' off val u1 = .ok () u2 →
        u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun {off val _ _} ho hu => by
      rw [haBufEq] at hu; unfold storeU8 rawStoreU8 at hu; cases hu
      have hbo := u64_add_nw (a := argsBuf) (b := off) (by have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega)
      exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x val fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
    obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k11; have ⟨sa1, ma1⟩ := hStA64 (by decide) ha1
    obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨sa2, ma2⟩ := hStA64 (by decide) ha2
    obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨sa3, ma3⟩ := hStA8 (by decide) ha3
    obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨sa4, ma4⟩ := hStA64 (by decide) ha4
    obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨sa5, ma5⟩ := hStA64 (by decide) ha5
    have hA5Sp : a5.stackSp = u.stackSp := by rw [sa5, sa4, sa3, sa2, sa1]
    have hA5Ctx : ∀ x, ctxBuf.toNat ≤ x.toNat → a5.mem x = u.mem x := fun x hx => (ma5 x hx).trans ((ma4 x hx).trans ((ma3 x hx).trans ((ma2 x hx).trans (ma1 x hx))))
    have ⟨hA58, hA524, hA532, hA5Arr⟩ := hStkPres (fun x h1 _ => hA5Ctx x h1) hRd8 hRd24 hRd32 hArr
    have hA5No : MktNoAdlState targetMData a5 := mktNoAdlState_of_inMktAdl_eq hTgtHi (fun x hx => hA5Ctx x (by have ⟨h1', _⟩ := inMktAdl_to_bounds hTgtHi hx; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)) hNo
    have hRunCore : ∀ {f1 f2 : Ptr} {w : SvmState}, UserSecurity.ValidLayout2 dData (AccountView.dataPtr mkt) f1 f2 →
        (f1 = fTData ∧ f2 = fLData ∨ f1 = fLData ∧ f2 = fTData) →
        Program.tradeCore dData (AccountView.dataPtr mkt) f1 f2 aBuf' a5 = .ok () w →
        r * 3200 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ ctxBuf.toNat ∧
        (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → w.mem x = a5.mem x) ∧
        MktNoAdlState targetMData w := fun {f1 f2 w} hL2' hF hC => by
      have ⟨hOut, hSpLe, hSpLo', hStk⟩ := tradeCore_frame_outside hL2' (by rw [hA5Sp]; omega) (by rw [hA5Sp]; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) hC
      have hNoW : MktNoAdlState targetMData w := by
        by_cases hEq : AccountView.dataPtr mkt = targetMData
        · rw [hEq] at hL2' hC; exact (tradeCore_preserves_mktNoAdl hL2' (by rw [hA5Sp]; omega) (by rw [hA5Sp]; omega) hA5No hC).2.2
        · refine mktNoAdlState_of_inMktAdl_eq hTgtHi (fun x hx => ?_) hA5No
          have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hTgtHi hx
          have hMSz416 : MktOff.size.toNat = 416 := rfl
          have hND : ¬ inSpanNat dData DexOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjD with d | d <;> omega
          have hNM : ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjOtherM mkt hMktMem hEq with d | d <;> omega
          have hNT : ¬ inSpanNat fTData PflOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjT with d | d <;> omega
          have hNL : ¬ inSpanNat fLData PflOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjL with d | d <;> omega
          rcases hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hOut x (by omega) hND hNM hNT hNL
          · exact hOut x (by omega) hND hNM hNL hNT
      have hWLo : r * 3200 ≤ w.stackSp.toNat := by
        have hE : (r + 1) * 3200 = r * 3200 + 3200 :=
          (Nat.add_mul r 1 3200).trans (congrArg (r * 3200 + ·) (Nat.one_mul 3200))
        have h1 : r * 3200 + 3200 ≤ u.stackSp.toNat := hE ▸ hSpLo
        rw [hA5Sp] at hSpLo'
        exact Nat.le_of_add_le_add_right (b := 3200) (Nat.le_trans h1 (Nat.le_trans hSpLo' (Nat.add_le_add_left (by decide : 1024 ≤ 3200) _)))
      exact ⟨hWLo, by rw [hA5Sp] at hSpLe; exact Nat.le_trans hSpLe hSpHi, fun x h1 h2 => hStk x (by rw [hA5Sp]; exact Nat.le_trans hSpHi h1) h2, hNoW⟩
    have hRunNet : ∀ {f1 f2 : Ptr} {w : SvmState}, UserSecurity.ValidLayout2 dData (AccountView.dataPtr mkt) f1 f2 →
        (f1 = fTData ∧ f2 = fLData ∨ f1 = fLData ∧ f2 = fTData) →
        Program.tradeNettedCore dData (AccountView.dataPtr mkt) f1 f2 aBuf' a5 = .ok () w →
        r * 3200 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ ctxBuf.toNat ∧
        (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → w.mem x = a5.mem x) ∧
        MktNoAdlState targetMData w := fun {f1 f2 w} hL2' hF hC => by
      have ⟨hOut, hSpLe, hSpLo', hStk⟩ := tradeNettedCore_frame_outside hL2' (by rw [hA5Sp]; omega) (by rw [hA5Sp]; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; omega) hC
      have hNoW : MktNoAdlState targetMData w := by
        by_cases hEq : AccountView.dataPtr mkt = targetMData
        · rw [hEq] at hL2' hC; exact (tradeNettedCore_preserves_mktNoAdl hL2' (by rw [hA5Sp]; omega) (by rw [hA5Sp]; omega) hA5No hC).2.2
        · refine mktNoAdlState_of_inMktAdl_eq hTgtHi (fun x hx => ?_) hA5No
          have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hTgtHi hx
          have hMSz416 : MktOff.size.toNat = 416 := rfl
          have hND : ¬ inSpanNat dData DexOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjD with d | d <;> omega
          have hNM : ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjOtherM mkt hMktMem hEq with d | d <;> omega
          have hNT : ¬ inSpanNat fTData PflOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjT with d | d <;> omega
          have hNL : ¬ inSpanNat fLData PflOff.size.toNat x := fun h => by unfold inSpanNat at h; rcases hTgtDisjL with d | d <;> omega
          rcases hF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hOut x (by omega) hND hNM hNT hNL
          · exact hOut x (by omega) hND hNM hNL hNT
      have hWLo : r * 3200 ≤ w.stackSp.toNat := by
        have hE : (r + 1) * 3200 = r * 3200 + 3200 :=
          (Nat.add_mul r 1 3200).trans (congrArg (r * 3200 + ·) (Nat.one_mul 3200))
        have h1 : r * 3200 + 3200 ≤ u.stackSp.toNat := hE ▸ hSpLo
        rw [hA5Sp] at hSpLo'
        exact Nat.le_of_add_le_add_right (b := 3200) (Nat.le_trans h1 hSpLo')
      exact ⟨hWLo, by rw [hA5Sp] at hSpLe; exact Nat.le_trans hSpLe hSpHi, fun x h1 h2 => hStk x (by rw [hA5Sp]; exact Nat.le_trans hSpHi h1) h2, hNoW⟩
    rcases ite_ok_elim k with ⟨_, hM4⟩ | ⟨_, hNM4⟩
    · obtain ⟨_, w, hw, kw⟩ := bind_ok_elim hM4
      have ⟨hwLo, hwHi, hwStk, hwNo⟩ := (by
        by_cases hB : (tl != 0) = true
        · simp only [hB, ↓reduceIte] at hw; exact hRunNet hL2 (Or.inl ⟨rfl, rfl⟩) hw
        · simp only [hB] at hw; exact hRunNet hL2.swap (Or.inr ⟨rfl, rfl⟩) hw :
        r * 3200 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ ctxBuf.toNat ∧
        (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → w.mem x = a5.mem x) ∧ MktNoAdlState targetMData w)
      have ⟨hw8, hw24, hw32, hwArr⟩ := hStkPres hwStk hA58 hA524 hA532 hA5Arr
      exact hAfterFill w hwLo hwHi hw8 hw24 hw32 hwArr hwNo kw
    · obtain ⟨_, w, hw, kw⟩ := bind_ok_elim hNM4
      have ⟨hwLo, hwHi, hwStk, hwNo⟩ := (by
        by_cases hB : (tl != 0) = true
        · simp only [hB, ↓reduceIte] at hw; exact hRunCore hL2 (Or.inl ⟨rfl, rfl⟩) hw
        · simp only [hB] at hw; exact hRunCore hL2.swap (Or.inr ⟨rfl, rfl⟩) hw :
        r * 3200 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ ctxBuf.toNat ∧
        (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → w.mem x = a5.mem x) ∧ MktNoAdlState targetMData w)
      have ⟨hw8, hw24, hw32, hwArr⟩ := hStkPres hwStk hA58 hA524 hA532 hA5Arr
      exact hAfterFill w hwLo hwHi hw8 hw24 hw32 hwArr hwNo kw

/-- **Op 23 (`handleTradeWithMatcher`) P4 Preservation** against ANY external PropAMM matcher `hCpi`
    satisfying `CpiPolicy df.percProgId hCpi`! -/
private theorem p4_op23_matcher_mktNoAdl
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId mKey : Pubkey} {mA : ChainAcct} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl progId mA)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧
      (ChainMktNoAdl progId mA' ∨ Z1BirthParams.ChainIsClosedMarket progId mA') := by
  have hPres := Z1BirthParams.percolator_op23_matcher_slotPres hB hPol hOp23 hDisp
  have hCall := dispatch_op23_eq_handleTradeWithMatcher hB hOp23 hDisp
  have ⟨hMemW, hSpW, hCpiW, _, _, _, hRdPkW⟩ := serializeTxWithCpi_fields c metas signers ix progId hCpi
  have ⟨hParseSwap, hReachSwap, hWfW, hAllLoW, hReachNeW, hPidEqW⟩ := op23_matcher_p1_sW_hyps (progId := progId) (hCpi := hCpi) hB
  obtain ⟨n, dex, takerPfl, lpPfl, matcherProg, matcherCtx, ixS, pid, kU, mktArr, ctxBuf, argsBuf, mcLen, mkts, w5,
    h0W, hCR0W, hCR1W, hCR3W, hCR5W, hn6k, ndDex, ndTp, ndLp, ndMc, hDexLen, hTpLen, hLpLen, _, _, hTpNeLpK,
    hMpNePid, hMcOwnMp, hmcLen, hk8, hMktsLenK, hMktsValidW, _, _, _, _, _, _,
    hArgsCtx, hCtxMkt, hMktHi, hW5SpLo, hW5SpHi, hW5Rd8, hW5Rd24, hW5Rd32, hW5Arr, hW5Pre, kw5⟩ :=
    op23_matcher_p1_phase1 hPol hCpiW hSpW hWfW hAllLoW hReachNeW hPidEqW hCall
  have h0 := hParseSwap _ h0W
  have hCR0 := hReachSwap _ _ _ hCR0W; have hCR1 := hReachSwap _ _ _ hCR1W
  have hCR3 := hReachSwap _ _ _ hCR3W; have hCR5 := hReachSwap _ _ _ hCR5W
  have hPidEq : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) pid = progId := hPidEqW n dex ixS pid h0W (by omega)
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨0, by omega, hCR0⟩
  obtain ⟨jtp, hjtp, hTpEq, _, hndTpFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨1, by omega, hCR1⟩
  obtain ⟨jlp, hjlp, hLpEq, _, hndLpFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨3, by omega, hCR3⟩
  obtain ⟨jmc, hjmc, hMcEq, _, hndMcFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨5, by omega, hCR5⟩
  have hRd64W : ∀ p, (serializeTxWithCpi c metas signers ix progId hCpi).readU64 p = (serializeTx c metas signers ix progId).readU64 p := fun p => by
    unfold SvmState.readU64 SvmState.readU32; simp only [hMemW]
  have hndD := hndDFn (by rw [← congrFun hMemW]; exact ndDex)
  have hndTp := hndTpFn (by rw [← congrFun hMemW]; exact ndTp)
  have hndLp := hndLpFn (by rw [← congrFun hMemW]; exact ndLp)
  have hndMc := hndMcFn (by rw [← congrFun hMemW]; exact ndMc)
  have hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat :=
    slot_size_of_readU64 hB hjd hndD ((hRd64W _).symm.trans (by rw [← hDEq]; exact hDexLen))
  have hTpSz : (c.acctOrEmpty (metas[jtp]'hjtp).key).data.size = PflOff.size.toNat :=
    slot_size_of_readU64 hB hjtp hndTp ((hRd64W _).symm.trans (by rw [← hTpEq]; exact hTpLen))
  have hLpSz : (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat :=
    slot_size_of_readU64 hB hjlp hndLp ((hRd64W _).symm.trans (by rw [← hLpEq]; exact hLpLen))
  have hMcLenEq : mcLen.toNat = (c.acctOrEmpty (metas[jmc]'hjmc).key).data.size := by
    have hI := serializeTx_slot_info c metas signers ix progId hB hjmc hndMc
    have hSm := hB.2.1 (metas[jmc]'hjmc) (List.getElem_mem hjmc)
    rw [hmcLen, hRd64W, hMcEq, hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have hMktIdx : ∀ m ∈ mkts, ∃ (jm : Nat) (hjm : jm < metas.length)
      (_hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false),
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∧ (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat := fun m hm => by
    obtain ⟨⟨st, _, hstN, hCRmW⟩, ndM, hMLen, _⟩ := hMktsValidW m hm
    obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨st, hstN, hReachSwap _ _ _ hCRmW⟩
    have hndM := hndMFn (by rw [← congrFun hMemW]; exact ndM)
    exact ⟨jm, hjm, hndM, hMEq, slot_size_of_readU64 hB hjm hndM (by rw [← hMEq, ← hRd64W]; exact hMLen)⟩
  have hTpNeLp : jtp ≠ jlp := fun h => by subst h; rw [hTpEq, hLpEq] at hTpNeLpK; exact hTpNeLpK rfl
  have hMktsOk := op23_matcher_p1_mktsOk (progId := progId) hB hjd hjtp hjlp hndD hndTp hndLp hDEq hTpEq hLpEq hDSz hTpSz hLpSz hTpNeLp hMktIdx
  refine commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres fun j hj hnd hkj _ => ?_
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = mA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hOr, hNoAdl.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hJLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat := by
    rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.1; omega
  have hNeMc : j ≠ jmc := fun h => by
    subst h
    have hOwnJ : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = progId :=
      hIj.2.2.2.2.1.trans (by rw [hOr]; exact hNoAdl.1)
    have hOwnJW : LeanSVM.Verify.readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = progId :=
      (hRdPkW _).trans hOwnJ
    have hPidW : LeanSVM.Verify.readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) pid = progId :=
      (hRdPkW _).trans hPidEq
    exact hMpNePid (by rw [← hMcOwnMp, hMcEq, hOwnJW, hPidW])
  have hW5No : MktNoAdlState (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) w5 := by
    refine mktNoAdlState_of_inMktAdl_eq hJNW (fun x hx => ?_) (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
    have ⟨hx1, hx2⟩ := inMktAdl_to_bounds hJNW hx
    have hD := slot_disj_span_of_ne (progId := progId) hB hj hjmc hNeMc hnd hndMc
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    rw [hDN] at hx1 hx2
    exact (hW5Pre x (by omega) fun ⟨h1, h2⟩ => by
      rw [hMcEq] at h1 h2; rw [hMcLenEq] at h2; rw [hOr, hNoAdl.2.1] at hD; have : MktOff.size.toNat = 416 := rfl; rcases hD with d | d <;> omega).trans (congrFun hMemW x)
  have hDisjSlot : ∀ (j2 : Nat) (hj2 : j2 < metas.length) (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false)
      {sz2 : UInt64} (hsz : sz2.toNat = (c.acctOrEmpty (metas[j2]'hj2).key).data.size) (hne : j ≠ j2),
      UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) MktOff.size := fun j2 hj2 hnd2 {sz2} hsz hne => by
    have hI2 := serializeTx_slot_info c metas signers ix progId hB hj2 hnd2
    have hD := slot_disj_span_of_ne (progId := progId) hB hj hj2 hne hnd hnd2
    unfold UserSecurity.spansDisjoint
    rw [dataPtr_toNat_of_lt (by have := hI2.2.1; omega), dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]
    rw [hOr, hNoAdl.2.1] at hD
    rcases hD with d | d
    · right; omega
    · left; omega
  exact p4_op23_settle_loop hMktsLenK hk8 hArgsCtx hCtxMkt hMktHi (fun m hm => (hMktsOk m hm).1)
    hJNW hJLo
    (by rw [hDEq]; exact hDisjSlot jd hjd hndD hDSz.symm (fun h => by subst h; rw [hOr, hNoAdl.2.1] at hDSz; exact absurd hDSz (by decide)))
    (by rw [hTpEq]; exact hDisjSlot jtp hjtp hndTp hTpSz.symm (fun h => by subst h; rw [hOr, hNoAdl.2.1] at hTpSz; exact absurd hTpSz (by decide)))
    (by rw [hLpEq]; exact hDisjSlot jlp hjlp hndLp hLpSz.symm (fun h => by subst h; rw [hOr, hNoAdl.2.1] at hLpSz; exact absurd hLpSz (by decide)))
    (fun m hm hNeData => by
      obtain ⟨jm, hjm, hndM, hMEq, hMSz⟩ := hMktIdx m hm
      rw [hMEq]; exact hDisjSlot jm hjm hndM hMSz.symm (fun h => hNeData (by rw [hMEq, h])))
    kU.toNat 0 w5 sPost (Nat.zero_add _) (Nat.le_trans (Nat.mul_le_mul_right 3200 hk8) hW5SpLo) hW5SpHi hW5Rd8 hW5Rd24 hW5Rd32 hW5Arr hW5No kw5

/-- **Master P4 24-Opcode Dispatch Step (`defaultCpiHandler`)**:
    Across ALL 24 opcodes of compiled `Program.dispatch` under `defaultCpiHandler`:
    if market `mKey` has `ChainMktNoAdl df.percProgId mA`, then after the transaction EITHER:
    1. `mKey` still has `ChainMktNoAdl` (ZERO ADL!) OR was cleanly closed after tombstone (`ChainIsClosedMarket`), OR
    2. the transaction was Op 12 Mode 0 on `mKey`, with full compiled `Op12Mode0AdlWitness`! -/
private theorem p4_dispatch_mkt_adl_step
    {df : DeploymentFacts} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {mKey : Pubkey} {mA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : df.percProgId ≠ splTokenProgId)
    (hOld : c.accts mKey = some mA) (hNoAdl : ChainMktNoAdl df.percProgId mA)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    (∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧
      (ChainMktNoAdl df.percProgId mA' ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mA')) ∨
    Op12Mode0AdlWitness df mKey c (commitTx c metas signers sPost) := by
  have hPres := Z1BirthParams.percolator_dispatch_slotPres hB hNeSpl hDisp
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  have hSzM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.2.1
  have hOwnM : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = mKey → (c.acctOrEmpty (metas[j]'hj).key).owner = df.percProgId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hNoAdl.1
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = mKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnM j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix df.percProgId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  have hInMkt : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := fun j hj hnd hkj x hx => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    rw [hSzM j hj hkj]; exact ⟨by have := hIj.1; omega, by unfold inSpanNat; have : MktOff.size.toNat = 416 := rfl; omega⟩
  have hNoAdlOfEq : (∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = mKey → sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_MARKET →
      ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x → sPost.mem x = sPre.mem x) →
      ∃ mA', (commitTx c metas signers sPost).accts mKey = some mA' ∧
        (ChainMktNoAdl df.percProgId mA' ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mA') := fun H =>
    commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres fun j hj hnd hkj hMag => by
      have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
      have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
        rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      exact mktNoAdlState_of_inMktAdl_eq hJNW (H j hj hnd hkj hMag) (mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).2
  have hNotLam : ∀ (j ja : Nat) (hj : j < metas.length) (hja : ja < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hndA : ((txAccSpecs c metas signers)[ja]'(by rw [txAccSpecs_length]; exact hja)).isDup = false),
      (metas[j]'hj).key = mKey → ∀ x, InMktAdl (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x →
      ¬ UserSecurity.inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja + ABI.accLamportsOffset) 8 x := fun j ja hj hja hnd hndA hkj x hx hLam => by
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hIa := serializeTx_slot_info c metas signers ix df.percProgId hB hja hndA
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [hDN]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1, h2⟩ := inMktAdl_to_bounds hJNW hx
    have h72 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (b := ABI.accLamportsOffset) (by have := hIa.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    unfold UserSecurity.inSpan at hLam; rw [h72] at hLam; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
    by_cases hEq : j = ja
    · subst hEq; omega
    · have hD := slot_disj_span_of_ne (progId := df.percProgId) hB hj hja hEq hnd hndA
      rw [hSzM j hj hkj] at hD; have : MktOff.size.toNat = 416 := rfl; rcases hD with d | d <;> omega
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨op, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h2).2] at k
  by_cases h00 : (op == IxOp.initDex) = true
  · simp only [h00, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, adm, vp, _, _, hP0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen, _, hFr⟩ :=
      ChainOpFrames.op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRA
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRV
    have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hVSz := slot_size_of_readU64 hB hjv hndV hVLen
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (fun hl => hNotLam j ja hj hja hnd hndA hkj x hx hl)
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjv (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hVSz; exact absurd hVSz (by decide)) hnd hndV hxIn (by omega))
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h01 : (op == IxOp.updateCreateFee) = true
  · simp only [h01, ↓reduceIte] at k; unfold Program.handleUpdateCreateFee at k; cases k
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h02 : (op == IxOp.createMarket) = true
  · simp only [h02, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, mkt, _, cTok, fvTok, _, _, cf, hP0, hRD, hRM, _, hRC, hRF, ndD, ndM, _, ndC, ndF, hMMag0, hDLen, hMLen, _, _, _, _, hZ, hNZ⟩ :=
      ChainOpFrames.op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRM
    obtain ⟨jc, hjc, rfl, _, hndCFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRC
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRF
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC; have hndF := hndFFn ndF
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hId := serializeTx_slot_info c metas signers ix df.percProgId hB hjd hndD
    have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hId.2.1; omega), ← hDSz]; have := hId.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hND : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := fun h =>
      not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun hEq => by subst hEq; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
        (by have hOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextMarketId) (by have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
            unfold inSpanNat at h ⊢; rw [hOff] at h; have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
    have hNeM : j ≠ jm := fun h => by subst h; exact absurd ((mktNoAdlState_of_pre_slot hB hOld hNoAdl hj hkj hnd).1.symm.trans hMMag0) (by decide)
    have hNM := not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj hjm hNeM hnd hndM hxIn (by rw [hMSz]; omega)
    by_cases hcf : cf = 0
    · exact hZ hcf x hxLo hND hNM
    · have ⟨hCO, hFO, _, _, _, _, hFr, _⟩ := hNZ hcf
      exact hFr x hxLo hND hNM (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjc (hNeSplSlot j jc hj hjc hndC hkj hCO) hnd hndC hxIn (by omega))
        (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFO) hnd hndF hxIn (by omega))
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h03 : (op == IxOp.updateMarketAuth) = true
  · simp only [h03, ↓reduceIte] at k; unfold Program.handleUpdateMarketAuth at k; cases k
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h04 : (op == IxOp.updateOracle) = true
  · simp only [h04, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op4_inMktAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h05 : (op == IxOp.initPortfolio) = true
  · simp only [h05, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, pfl, _, _, hP0, hRD, hRP, ndD, ndP, hDLen, hPLen, _, hFr⟩ := op5_pfl_frame (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRP
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega))
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h06 : (op == IxOp.depositCollateral) = true
  · simp only [h06, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, pfl, oTok, vp, _, _, hP0, hRD, hRP, hRO, hRV, ndD, ndP, ndO, ndV, hDLen, hPLen, hOO, hVO, hFr⟩ :=
      op6_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRP
    obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRO
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (fun hh => not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjo (hNeSplSlot j jo hj hjo hndO hkj hOO) hnd hndO hxIn (by omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h07 : (op == IxOp.withdrawCollateral) = true
  · simp only [h07, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, pfl, dTok, vp, _, _, hP0, hRD, hRP, hRDT, hRV, ndD, ndP, ndDT, ndV, hDLen, hPLen, hVO, hDTO, hFr⟩ :=
      op7_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRP
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (fun hh => not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega) (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h08 : (op == IxOp.depositInsurance) = true
  · simp only [h08, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op8_inMktAdl hB hNeSpl hOld hNoAdl k j hj hnd hkj)
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h09 : (op == IxOp.withdrawInsurance) = true
  · simp only [h09, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op9_inMktAdl hB hNeSpl hOld hNoAdl k j hj hnd hkj)
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h10 : (op == IxOp.refreshLeg) = true
  · simp only [h10, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op10_inMktAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h11 : (op == IxOp.trade) = true
  · simp only [h11, ↓reduceIte] at k; left; exact commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres (fun j hj hnd hkj _ => p4_op11_mktNoAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h12 : (op == IxOp.liquidate) = true
  · simp only [h12, ↓reduceIte] at k; exact p4_op12_mkt_adl_step hB hNeSpl hOld hNoAdl hPres k
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h13 : (op == IxOp.clearDeadLeg) = true
  · simp only [h13, ↓reduceIte] at k; left; exact commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres (fun j hj hnd hkj _ => p4_op13_mktNoAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h14 : (op == IxOp.startWindDown) = true
  · simp only [h14, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
    obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1', _⟩ := inMktAdl_to_bounds hJNW hx
    have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    have h128 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.windDownSlot) (by have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    refine hFr x hxLo (fun hEq4 => ?_) (fun hIn128 => ?_)
    · by_cases hEq : j = jm
      · subst hEq; rw [hEq4, h4] at h1'; have : MktOff.status.toNat = 4 := rfl; omega
      · exact not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) (by unfold inSpanNat; rw [hEq4, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    · by_cases hEq : j = jm
      · subst hEq; unfold UserSecurity.inSpan at hIn128; rw [h128] at hIn128; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
      · exact not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) (by unfold UserSecurity.inSpan at hIn128; rw [h128] at hIn128; unfold inSpanNat; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h15 : (op == IxOp.forceClosePair) = true
  · simp only [h15, ↓reduceIte] at k; left; exact commitTx_mktNoAdl_or_closed_of_pres hB hOld hNoAdl hPres (fun j hj hnd hkj _ => p4_op15_mktNoAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h16 : (op == IxOp.resolveMarket) = true
  · simp only [h16, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op16_inMktAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h17 : (op == IxOp.claimResolved) = true
  · simp only [h17, ↓reduceIte] at k; left; exact hNoAdlOfEq (fun j hj hnd hkj _ => p4_op17_inMktAdl hB hOld hNoAdl k j hj hnd hkj)
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h18 : (op == IxOp.tombstoneMarket) = true
  · simp only [h18, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec k
    obtain ⟨_, hP0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict1_nonDup hP1); have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    intro j hj hnd hkj _ x hx; have ⟨_, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨h1', _⟩ := inMktAdl_to_bounds hJNW hx
    refine hFr x fun hEq4 => ?_
    by_cases hEq : j = jm
    · subst hEq; rw [hEq4, h4] at h1'; have : MktOff.status.toNat = 4 := rfl; omega
    · exact not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) (by unfold inSpanNat; rw [hEq4, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h19 : (op == IxOp.closeAccount) = true
  · simp only [h19, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨acc, auth, destRaw, dest, _, _, sz, hP3, hResDup, _, _, hSzLe, _, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec k
    obtain ⟨n, hP0, _, _, hRAcc, hRAuth, hRDestRaw⟩ := UserSecurity.parse3_reach hP3
    have ⟨ndAcc, ndAuth, hAccNeDestK⟩ : sPre.mem acc = ABI.nonDupMarker ∧ sPre.mem auth = ABI.nonDupMarker ∧
        LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr acc) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr dest) := by
      unfold Program.handleCloseAccount at k
      obtain ⟨⟨_, _, _, _, _⟩, s0', hp0, k0⟩ := bind_ok_elim k; have _ := UserSecurity.parse3_ok_pure hp0; subst s0'; rw [hP3] at hp0; cases hp0
      obtain ⟨_, a1, ha1, k1⟩ := bind_ok_elim k0; have ⟨d1, hs1⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha1; rw [hs1] at k1
      obtain ⟨_, a2, ha2, k2⟩ := bind_ok_elim k1; have ⟨d2, hs2⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha2; rw [hs2] at k2
      obtain ⟨_, a3, ha3, k3⟩ := bind_ok_elim k2; have hs3 := (UserSecurity.resolveDup_ok_pure ha3).1; rw [hs3] at ha3 k3; rw [hResDup] at ha3; cases ha3
      obtain ⟨_, a4, ha4, k4⟩ := bind_ok_elim k3; rw [(UserSecurity.requireSigner_ok_pure ha4).1] at k4
      obtain ⟨_, _, ha5, k5⟩ := bind_ok_elim k4; rw [UserSecurity.requireWritable_ok_pure ha5] at k5
      obtain ⟨_, _, ha6, k6⟩ := bind_ok_elim k5; rw [UserSecurity.requireWritable_ok_pure ha6] at k6
      obtain ⟨_, _, ha7, _⟩ := bind_ok_elim k6; exact ⟨d1, d2, (ChainOpSplSwaps.requireKeyNe_ok ha7).2⟩
    have ⟨hRDest, ndDest⟩ : UserSecurity.AccInTx n acc sPre dest ∧ sPre.mem dest = ABI.nonDupMarker := by
      unfold AccountView.resolveDup at hResDup
      obtain ⟨b, s', hb, hResDup⟩ := bind_ok_elim hResDup; have ⟨hbe, _⟩ : b = sPre.mem destRaw ∧ s' = sPre := by unfold rawLoadU8 at hb; cases hb; exact ⟨rfl, rfl⟩
      subst s'; by_cases hnd' : (b == ABI.nonDupMarker) = true
      · simp only [hnd', ↓reduceIte] at hResDup; cases hResDup; exact ⟨hRDestRaw, by rw [← hbe]; exact beq_iff_eq.mp hnd'⟩
      · simp only [hnd', Bool.false_eq_true, ↓reduceIte] at hResDup; obtain ⟨_, _, hReq, hResDup⟩ := bind_ok_elim hResDup; rw [(UserSecurity.require_ok_elim hReq).2] at hResDup; cases hResDup; exact ⟨hRAuth, ndAuth⟩
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRAcc
    obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRDest
    have hndA := hndAFn ndAcc; have hndDst := hndDstFn ndDest
    have hIa := serializeTx_slot_info c metas signers ix df.percProgId hB hja hndA; have hIdst := serializeTx_slot_info c metas signers ix df.percProgId hB hjdst hndDst
    have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
      have hSm := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
      rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
    have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
      have hD := slot_disj_span_of_ne (progId := df.percProgId) hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
      have hPDa := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by have := hIa.2.1; omega)
      have hL72 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst) (b := ABI.accLamportsOffset) (by have := hIdst.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
      unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      rcases hD with d | d
      · left; omega
      · right; omega
    obtain ⟨hClosedA, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hja hndA (sz := sz) hSzLeC)
      (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjdst hndDst (sz := 0) (Nat.zero_le _)) hDisjADst
    intro j hj hnd hkj hMagPost x hx; have ⟨_, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hNeA : j ≠ ja := fun h => by subst h; exact absurd (hMagPost.symm.trans hClosedA) (by decide)
    exact hFr x (not_in_other_slot_data (progId := df.percProgId) (szJ := sz.toNat) hB hj hja hNeA hnd hndA hxIn (by omega))
      (hNotLam j ja hj hja hnd hndA hkj x hx) (hNotLam j jdst hj hjdst hnd hndDst hkj x hx)
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h20 : (op == IxOp.sweepSurplus) = true
  · simp only [h20, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, fvTok, vp, _, _, hP0, hRD, hRFV, hRV, ndD, ndFV, ndV, hDLen, _, hVO, hFVO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRFV
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRV
    have hndD := hndDFn ndD; have hndF := hndFFn ndFV; have hndV := hndVFn ndV; have hDSz := slot_size_of_readU64 hB hjd hndD hDLen
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFVO) hnd hndF hxIn (by omega))
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h21 : (op == IxOp.claimReward) = true
  · simp only [h21, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨_, dex, mkt, dTok, vp, _, _, hP0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, _, _, hVO, hDTO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRM
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hIm := serializeTx_slot_info c metas signers ix df.percProgId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have h360 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    intro j hj hnd hkj _ x hx; have ⟨hxLo, hxIn⟩ := hInMkt j hj hnd hkj x hx
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd
    have hJNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; have := hIj.2.1; rw [hSzM j hj hkj] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have ⟨_, h2'⟩ := inMktAdl_to_bounds hJNW hx
    exact hFr x hxLo (not_in_other_slot_data (progId := df.percProgId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (fun h360x => by
        by_cases hEq : j = jm
        · subst hEq; unfold inSpanNat at h360x; rw [h360] at h360x; have : MktOff.rewardAccrued.toNat = 360 := rfl; omega
        · exact not_in_other_slot_data (progId := df.percProgId) (szJ := MktOff.size.toNat) hB hj hjm hEq hnd hndM hxIn (by rw [hMSz]; omega) (by unfold inSpanNat at h360x ⊢; rw [h360] at h360x; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := df.percProgId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h22 : (op == IxOp.setPortfolioMatcher) = true
  · simp only [h22, ↓reduceIte] at k; left; apply hNoAdlOfEq
    obtain ⟨n, pfl, _, _, _, hP0, hn2, _, _, _, hPLen, _, _, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec k
    have ndP : sPre.mem pfl = ABI.nonDupMarker := by
      unfold Program.handleSetPortfolioMatcher at k
      obtain ⟨⟨_, _, _, _⟩, s0', hp0, k0⟩ := bind_ok_elim k; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0'; rw [hP0] at hp0; cases hp0
      obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim ha1).2] at k0
      obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; rw [UserSecurity.nextCursor_ok_pure ha2] at k0
      obtain ⟨_, _, ha3, _⟩ := bind_ok_elim k0; exact (ChainOpSplSwaps.perc_requireNonDup_ok ha3).1
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix df.percProgId hB hP0 ⟨0, by omega, .zero⟩
    have hndP := hndPFn ndP; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    obtain ⟨_, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
    have hIp := serializeTx_slot_info c metas signers ix df.percProgId hB hjp hndP
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hMcOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (b := PflOff.matcherCtx) (by have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    intro j hj hnd hkj _ x hx; have ⟨_, hxIn⟩ := hInMkt j hj hnd hkj x hx
    exact hFr x fun hMc => not_in_other_slot_data (progId := df.percProgId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; have := hSzM j hj hkj; rw [this] at hPSz; exact absurd hPSz (by decide)) hnd hndP hxIn (by rw [hPSz]; omega)
      (by unfold UserSecurity.inSpan at hMc; rw [hMcOff] at hMc; unfold inSpanNat; have : PflOff.matcherCtx.toNat = 112 := rfl; have : (32 : UInt64).toNat = 32 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h23 : (op == IxOp.tradeWithMatcher) = true
  · simp only [h23, ↓reduceIte] at k
    exact absurd k (ChainBridge.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _))
  · simp only [h23, Bool.false_eq_true, ↓reduceIte] at k; cases k

/-! ### Exported P4 Headline Theorems (`PercolatorBoundedStep` & `PercolatorBoundedTrace`) -/

/-- **P4 Single-Step ADL Bound (`p4_step_adl_only_on_own_market_mode0_liquidation`)**:
    Across ANY single `ChainBridge.PercolatorBoundedStep` (`tick`, `externalTx`, `targetTx`, `inboundCpi`,
    or `matcherTx` with ANY `CpiPolicy` external PropAMM):
    if market `mKey` currently has ZERO ADL (`ChainMktNoAdl df.percProgId mA`), then after the step EITHER:
    1. `mKey` STILL has ZERO ADL (`ChainMktNoAdl`), OR was cleanly closed after tombstone (`ChainIsClosedMarket`), OR
    2. the step executed compiled `Program.handleLiquidate` Mode 0 **specifically on `mKey`** (`metas[1].key = mKey`),
       producing full compiled `Op12Mode0AdlWitness` (establishing `ChainMktAdlProRataInv` AND pro-rata
       haircut bound `≤ eff` via `U4U6Compiled.compiled_handleLiquidate_mode0_adl_proRata_bounded` +
       `LeanSVM.Verify.proRata_adl_sum_le_shortfall`)! -/
theorem p4_step_adl_only_on_own_market_mode0_liquidation
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mKey : Pubkey} {mA : ChainAcct} {c₁ c₂ : Chain}
    (hOld : c₁.accts mKey = some mA) (hNoAdl : ChainMktNoAdl df.percProgId mA)
    (hStep : PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c₁ c₂) :
    (∃ mA', c₂.accts mKey = some mA' ∧
      (ChainMktNoAdl df.percProgId mA' ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mA')) ∨
    Op12Mode0AdlWitness df mKey c₁ c₂ := by
  cases hStep with
  | tick _ hAccts =>
    exact Or.inl ⟨mA, by rw [hAccts]; exact hOld, Or.inl hNoAdl⟩
  | externalTx hProgOwned _ _ _ =>
    obtain ⟨lam', _, hEq'⟩ := hProgOwned mKey mA hOld hNoAdl.1
    exact Or.inl ⟨{ mA with lamports := lam' }, hEq', Or.inl hNoAdl⟩
  | targetTx metas signers ix _ hB =>
    unfold executeChainTxn; dsimp only
    cases hExec : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
    | err _ _ => exact Or.inl ⟨mA, hOld, Or.inl hNoAdl⟩
    | ok _ sPost => exact p4_dispatch_mkt_adl_step hB df.percProgNeSpl hOld hNoAdl hExec
  | inboundCpi metas signers ix _ hB =>
    unfold executeChainTxn; dsimp only
    cases hExec : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
    | err _ _ => exact Or.inl ⟨mA, hOld, Or.inl hNoAdl⟩
    | ok _ sPost => exact p4_dispatch_mkt_adl_step hB df.percProgNeSpl hOld hNoAdl hExec
  | matcherTx metas signers ix hCpi hPol hOp23 _ hB =>
    unfold executeChainTxnWithCpi; dsimp only
    cases hExec : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c₁ metas signers ix df.percProgId hCpi) with
    | err _ _ => exact Or.inl ⟨mA, hOld, Or.inl hNoAdl⟩
    | ok _ sPost => exact Or.inl (p4_op23_matcher_mktNoAdl hB hPol hOp23 hOld hNoAdl hExec)

/-- **P4 Headline Multi-Transaction ADL Bound (`p4_adl_only_on_own_market_bankruptcy_and_prorata`)**:
    Across ANY arbitrary-length `ChainBridge.PercolatorBoundedTrace` (`c₀ →* cₙ`) with arbitrary
    ticks, external programs, Percolator transactions, inbound CPIs, and external `CpiPolicy` PropAMM matchers:
    starting from ANY active market `mKey` with ZERO ADL (`ChainMktNoAdl df.percProgId mA₀`), EITHER:
    1. `mKey` STILL has ZERO ADL (`ChainMktNoAdl`, hence `ChainMktAdlProRataInv`) at `cₙ`, OR
    2. `mKey` was cleanly tombstoned & closed (`ChainIsClosedMarket`) with ZERO ADL throughout its entire lifetime, OR
    3. there EXISTS a concrete step `cA → cB` along the trace (`PercolatorBoundedTrace c₀ cA ∧ PercolatorBoundedTrace cB cₙ`)
       where compiled `Program.handleLiquidate` Mode 0 executed **specifically on `mKey`**, with full
       compiled `Op12Mode0AdlWitness df mKey cA cB` (proving `ChainMktAdlProRataInv` AND pro-rata haircut bound `≤ eff`)! -/
theorem p4_adl_only_on_own_market_bankruptcy_and_prorata
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {mKey : Pubkey} {mA₀ : ChainAcct} {c₀ cₙ : Chain}
    (hOld₀ : c₀.accts mKey = some mA₀) (hNoAdl₀ : ChainMktNoAdl df.percProgId mA₀)
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ) :
    (∃ mAₙ, cₙ.accts mKey = some mAₙ ∧
      (ChainMktNoAdl df.percProgId mAₙ ∨ Z1BirthParams.ChainIsClosedMarket df.percProgId mAₙ)) ∨
    (∃ cA cB,
      PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cA ∧
      Op12Mode0AdlWitness df mKey cA cB ∧
      PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas cB cₙ) := by
  induction hTr with
  | refl => exact Or.inl ⟨mA₀, hOld₀, Or.inl hNoAdl₀⟩
  | @step cMid cNext hPre hStep ih =>
    rcases ih with ⟨mAMid, hOldMid, hNoMid | hClosedMid⟩ | ⟨cA, cB, hPreA, hWit, hPostB⟩
    · rcases p4_step_adl_only_on_own_market_mode0_liquidation df tcb hOldMid hNoMid hStep with hPres | hWit
      · exact Or.inl hPres
      · exact Or.inr ⟨cMid, cNext, hPre, hWit, .refl _⟩
    · -- `ChainIsClosedMarket` is permanently absorbing across every `PercolatorBoundedStep`!
      have hClosedNext : ∃ mA', cNext.accts mKey = some mA' ∧ Z1BirthParams.ChainIsClosedMarket df.percProgId mA' := by
        cases hStep with
        | tick _ hAccts => exact ⟨mAMid, by rw [hAccts]; exact hOldMid, hClosedMid⟩
        | externalTx hProgOwned _ _ _ =>
          obtain ⟨lam', _, hEq'⟩ := hProgOwned mKey mAMid hOldMid hClosedMid.1
          exact ⟨{ mAMid with lamports := lam' }, hEq', hClosedMid⟩
        | targetTx metas signers ix _ hB =>
          unfold executeChainTxn; dsimp only
          cases hExec : Program.dispatch ACC_MEM_LO (serializeTx cMid metas signers ix df.percProgId) with
          | err _ _ => exact ⟨mAMid, hOldMid, hClosedMid⟩
          | ok _ sPost =>
            obtain ⟨a', h1, h2, _⟩ := Z1BirthParams.percolator_dispatch_closedMarket_absorbing hB df.percProgNeSpl hOldMid hClosedMid hExec
            exact ⟨a', h1, h2⟩
        | inboundCpi metas signers ix _ hB =>
          unfold executeChainTxn; dsimp only
          cases hExec : Program.dispatch ACC_MEM_LO (serializeTx cMid metas signers ix df.percProgId) with
          | err _ _ => exact ⟨mAMid, hOldMid, hClosedMid⟩
          | ok _ sPost =>
            obtain ⟨a', h1, h2, _⟩ := Z1BirthParams.percolator_dispatch_closedMarket_absorbing hB df.percProgNeSpl hOldMid hClosedMid hExec
            exact ⟨a', h1, h2⟩
        | matcherTx metas signers ix hCpi hPol hOp23 _ hB =>
          unfold executeChainTxnWithCpi; dsimp only
          cases hExec : Program.dispatch ACC_MEM_LO (serializeTxWithCpi cMid metas signers ix df.percProgId hCpi) with
          | err _ _ => exact ⟨mAMid, hOldMid, hClosedMid⟩
          | ok _ sPost =>
            obtain ⟨a', h1, h2, _⟩ := Z1BirthParams.percolator_op23_matcher_closedMarket_absorbing hB hPol hOp23 hOldMid hClosedMid hExec
            exact ⟨a', h1, h2⟩
      obtain ⟨mA', hA', hC'⟩ := hClosedNext
      exact Or.inl ⟨mA', hA', Or.inr hC'⟩
    · exact Or.inr ⟨cA, cB, hPreA, hWit, .step hPostB hStep⟩

end Percolator.Verify.UserPromises
