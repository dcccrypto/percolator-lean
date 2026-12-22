import Percolator.Matchers.Proofs.OracleAmmMatcherSvm

/-!
# Percolator.Matchers.Proofs.OracleAmmMatcherInitSvm

Abstract `SvmState` verification lemma for `OracleAmmMatcher` Op 0 (`handleInitOracleAmm`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.HandlerContract LeanSVM.CPI
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 2. `initOracleAmm_svm` (Op 0) -/

private theorem writeU8_mem_ne' {s : SvmState} {p x : Ptr} {v : UInt8} (h : x ≠ p) :
    (s.writeU8 p v).mem x = s.mem x := by
  simp [SvmState.writeU8, h]

private theorem writeU16_off_out {s : SvmState} {d o x : Ptr} {v : UInt16}
    (hD : d.toNat + 1856 < 2 ^ 64) (ho : o.toNat + 2 ≤ 1856)
    (hx : x.toNat < d.toNat + o.toNat ∨ d.toNat + o.toNat + 2 ≤ x.toNat) :
    (s.writeU16 (d + o) v).mem x = s.mem x := by
  have hA : (d + o).toNat = d.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  exact writeU16_mem_outside' (by omega) (by omega)

private theorem writeU64_off_out {s : SvmState} {d o x : Ptr} {v : UInt64}
    (hD : d.toNat + 1856 < 2 ^ 64) (ho : o.toNat + 8 ≤ 1856)
    (hx : x.toNat < d.toNat + o.toNat ∨ d.toNat + o.toNat + 8 ≤ x.toNat) :
    (s.writeU64 (d + o) v).mem x = s.mem x := by
  have hA : (d + o).toNat = d.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  exact writeU64_mem_outside (by omega) (by omega)

private theorem readU64_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → s.mem (p + UInt64.ofNat k) = 0) : s.readU64 p = 0 := by
  have hEq : s.readU64 p = ({ s with mem := fun _ => 0 } : SvmState).readU64 p :=
    readU64_eq_of_mem_eq h
  rw [hEq]
  simp [SvmState.readU64, SvmState.readU32]

private theorem u14_after5_mem {s : SvmState} {d x : Ptr}
    {impactBps confMultBps maxUtil : UInt64}
    {crossB toxB basB quadB volB decayB : UInt16}
    (hD : d.toNat + 1856 < 2 ^ 64)
    (h1 : x.toNat < d.toNat + 170 ∨ d.toNat + 176 ≤ x.toNat)
    (h2 : x.toNat < d.toNat + 240 ∨ d.toNat + 270 ≤ x.toNat) :
    (((((((((s.writeU16 (d + AmmOff.crossBetaBps) crossB).writeU16
      (d + AmmOff.toxicFlowMaxBps) toxB).writeU16
      (d + AmmOff.basisSurchargeBps) basB).writeU64
      (d + AmmOff.impactBps) impactBps).writeU64
      (d + AmmOff.confMultBps) confMultBps).writeU64
      (d + AmmOff.maxUtilBps) maxUtil).writeU16
      (d + AmmOff.quadImpactBps) quadB).writeU16
      (d + AmmOff.volMultBps) volB).writeU16
      (d + AmmOff.ewmaDecaySlots) decayB).mem x = s.mem x := by
  have h14 : AmmOff.ewmaDecaySlots.toNat = 268 := rfl
  have h13 : AmmOff.volMultBps.toNat = 266 := rfl
  have h12 : AmmOff.quadImpactBps.toNat = 264 := rfl
  have h11 : AmmOff.maxUtilBps.toNat = 256 := rfl
  have h10 : AmmOff.confMultBps.toNat = 248 := rfl
  have h9 : AmmOff.impactBps.toNat = 240 := rfl
  have h8 : AmmOff.basisSurchargeBps.toNat = 174 := rfl
  have h7 : AmmOff.toxicFlowMaxBps.toNat = 172 := rfl
  have h6 : AmmOff.crossBetaBps.toNat = 170 := rfl
  exact (writeU16_off_out hD (by decide) (by omega)).trans <|
    (writeU16_off_out hD (by decide) (by omega)).trans <|
    (writeU16_off_out hD (by decide) (by omega)).trans <|
    (writeU64_off_out hD (by decide) (by omega)).trans <|
    (writeU64_off_out hD (by decide) (by omega)).trans <|
    (writeU64_off_out hD (by decide) (by omega)).trans <|
    (writeU16_off_out hD (by decide) (by omega)).trans <|
    (writeU16_off_out hD (by decide) (by omega)).trans <|
    writeU16_off_out hD (by decide) (by omega)

private theorem u14_mem_outside {s : SvmState} {d x : Ptr}
    {baseSp redSp maxSkew impactBps confMultBps maxUtil : UInt64}
    {paused nMkts8 : UInt8} {crossB toxB basB quadB volB decayB : UInt16}
    (hD : d.toNat + 1856 < 2 ^ 64)
    (h1 : x.toNat < d.toNat + 144 ∨ d.toNat + 176 ≤ x.toNat)
    (h2 : x.toNat < d.toNat + 240 ∨ d.toNat + 270 ≤ x.toNat) :
    ((((((((((((((s.writeU64 (d + AmmOff.baseSpreadBps) baseSp).writeU64
      (d + AmmOff.reduceSpreadBps) redSp).writeU64
      (d + AmmOff.maxSkewBps) maxSkew).writeU8
      (d + AmmOff.paused) paused).writeU8
      (d + AmmOff.allowedCount) nMkts8).writeU16
      (d + AmmOff.crossBetaBps) crossB).writeU16
      (d + AmmOff.toxicFlowMaxBps) toxB).writeU16
      (d + AmmOff.basisSurchargeBps) basB).writeU64
      (d + AmmOff.impactBps) impactBps).writeU64
      (d + AmmOff.confMultBps) confMultBps).writeU64
      (d + AmmOff.maxUtilBps) maxUtil).writeU16
      (d + AmmOff.quadImpactBps) quadB).writeU16
      (d + AmmOff.volMultBps) volB).writeU16
      (d + AmmOff.ewmaDecaySlots) decayB).mem x = s.mem x := by
  rw [u14_after5_mem hD (by omega) h2]
  have hOff : ∀ (o : UInt64), o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hO144 := hOff AmmOff.baseSpreadBps (by decide)
  have hO152 := hOff AmmOff.reduceSpreadBps (by decide)
  have hO160 := hOff AmmOff.maxSkewBps (by decide)
  have hO168 := hOff AmmOff.paused (by decide)
  have hO169 := hOff AmmOff.allowedCount (by decide)
  have hN144 : AmmOff.baseSpreadBps.toNat = 144 := rfl
  have hN152 : AmmOff.reduceSpreadBps.toNat = 152 := rfl
  have hN160 : AmmOff.maxSkewBps.toNat = 160 := rfl
  have hN168 : AmmOff.paused.toNat = 168 := rfl
  have hN169 : AmmOff.allowedCount.toNat = 169 := rfl
  have h5ne : x ≠ d + AmmOff.allowedCount := fun hEq => by
    have := congrArg UInt64.toNat hEq
    omega
  have h4ne : x ≠ d + AmmOff.paused := fun hEq => by
    have := congrArg UInt64.toNat hEq
    omega
  have h3a : (d + AmmOff.maxSkewBps).toNat + 8 ≤ 2 ^ 64 := by omega
  have h3b : x.toNat < (d + AmmOff.maxSkewBps).toNat ∨
      (d + AmmOff.maxSkewBps).toNat + 8 ≤ x.toNat := by omega
  have h2a : (d + AmmOff.reduceSpreadBps).toNat + 8 ≤ 2 ^ 64 := by omega
  have h2b : x.toNat < (d + AmmOff.reduceSpreadBps).toNat ∨
      (d + AmmOff.reduceSpreadBps).toNat + 8 ≤ x.toNat := by omega
  have h1a : (d + AmmOff.baseSpreadBps).toNat + 8 ≤ 2 ^ 64 := by omega
  have h1b : x.toNat < (d + AmmOff.baseSpreadBps).toNat ∨
      (d + AmmOff.baseSpreadBps).toNat + 8 ≤ x.toNat := by omega
  exact (writeU8_mem_ne' h5ne).trans <|
    (writeU8_mem_ne' h4ne).trans <|
    (writeU64_mem_outside h3a h3b).trans <|
    (writeU64_mem_outside h2a h2b).trans <|
    writeU64_mem_outside h1a h1b

private theorem initOracleAmm_tail_svm
    {d ixPtr lpKey percKey feed0 curSlot baseSp redSp maxSkew impactBps confMultBps maxUtil
     cooldownSlots nMkts : UInt64}
    {paused nMkts8 : UInt8}
    {crossB toxB basB quadB volB decayB : UInt16}
    {lpPflAcc percProg : AccountView}
    {s post : SvmState}
    (hLpKey : lpKey = keyPtr lpPflAcc)
    (hPercKey : percKey = keyPtr percProg)
    (hNMkts : nMkts ≤ 8)
    (hD : d.toNat + 1856 < 2 ^ 64)
    (hDLo : ACC_MEM_LO.toNat ≤ d.toNat)
    (hLpNW : lpKey.toNat + 32 ≤ 2 ^ 64)
    (hPercNW : percKey.toNat + 32 ≤ 2 ^ 64)
    (hLpDisj : spansDisjoint d 1856 lpKey 32)
    (hPercDisj : spansDisjoint d 1856 percKey 32)
    (hLpAbove : STACK_MEM_HI.toNat ≤ lpKey.toNat)
    (hPercAbove : STACK_MEM_HI.toNat ≤ percKey.toNat)
    (hLo : 1152 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : (do
      zeroWords d 0 (AmmOff.size >>> 3)
      storeU32 d AmmOff.magic MAGIC_MRET
      storeU32 d AmmOff.status 0
      storeU64 d AmmOff.cooldownSlots cooldownSlots
      storeU64 d AmmOff.startSlot curSlot
      storeU64 d AmmOff.lastRewardSlot curSlot
      seedAmmMinEquity d lpPflAcc percProg
      pubkeyCopy (d + AmmOff.lpPfl) (AccountView.keyPtr lpPflAcc)
      pubkeyCopy (d + AmmOff.percolatorProg) (AccountView.keyPtr percProg)
      storeU64 d AmmOff.baseSpreadBps baseSp
      storeU64 d AmmOff.reduceSpreadBps redSp
      storeU64 d AmmOff.maxSkewBps maxSkew
      storeU8 d AmmOff.paused paused
      storeU8 d AmmOff.allowedCount nMkts8
      storeU16 d AmmOff.crossBetaBps crossB
      storeU16 d AmmOff.toxicFlowMaxBps toxB
      storeU16 d AmmOff.basisSurchargeBps basB
      storeU64 d AmmOff.impactBps impactBps
      storeU64 d AmmOff.confMultBps confMultBps
      storeU64 d AmmOff.maxUtilBps maxUtil
      storeU16 d AmmOff.quadImpactBps quadB
      storeU16 d AmmOff.volMultBps volB
      storeU16 d AmmOff.ewmaDecaySlots decayB
      initAmmMarketsLoop d ixPtr (AccountView.keyPtr percProg) feed0 0 nMkts) s = .ok () post) :
    post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    post.readU32 (d + AmmOff.status) = 0 ∧
    readPubkey post (d + AmmOff.lpPfl) = readPubkey s lpKey ∧
    readPubkey post (d + AmmOff.percolatorProg) = readPubkey s percKey ∧
    post.readU8 (d + AmmOff.allowedCount) = nMkts8 ∧
    post.readU64 (d + AmmOff.baseSpreadBps) = baseSp ∧
    post.readU64 (d + AmmOff.reduceSpreadBps) = redSp ∧
    post.readU64 (d + AmmOff.maxSkewBps) = maxSkew ∧
    post.readU64 (d + AmmOff.cooldownSlots) = cooldownSlots ∧
    post.readU64 (d + AmmOff.startSlot) = curSlot ∧
    post.readU64 (d + AmmOff.exitRequestSlot) = 0 ∧
    post.readU64 (d + AmmOff.exitUnlockSlot) = 0 ∧
    MemStackOr s post (inSpanNat d 1856) := by
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨_, sZ, hZ, hOk⟩ := step_bind hOk
  have hZWords : (AmmOff.size >>> 3).toNat = 232 := by decide
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have hZSpec := zeroWords_mem_spec (base := d) (off := 0) (nWords := AmmOff.size >>> 3)
    (by
      rw [hZWords, h0N]
      omega) hZ
  have hZSp : sZ.stackSp = s.stackSp := hZSpec.1
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  cases h1
  obtain ⟨_, s2, h2, hOk⟩ := step_bind hOk
  cases h2
  obtain ⟨_, s3, h3, hOk⟩ := step_bind hOk
  cases h3
  obtain ⟨_, s4, h4, hOk⟩ := step_bind hOk
  cases h4
  obtain ⟨_, s5, h5, hOk⟩ := step_bind hOk
  cases h5
  let t1 := sZ.writeU32 (d + AmmOff.magic) MAGIC_MRET
  let t2 := t1.writeU32 (d + AmmOff.status) 0
  let t3 := t2.writeU64 (d + AmmOff.cooldownSlots) cooldownSlots
  let t4 := t3.writeU64 (d + AmmOff.startSlot) curSlot
  let t5 := t4.writeU64 (d + AmmOff.lastRewardSlot) curSlot
  obtain ⟨_, sSeed, hSeed, hOk⟩ := step_bind hOk
  have ⟨hSeedFr, hSeedSt⟩ := of_act (seedMinEq_Foot (d := d)) (Nat.zero_le _) hSeed
  have hSeedMem := hSeedFr.1
  have hSeedSp : sSeed.stackSp = s.stackSp := by
    have hLo1 := hSeedSt.1
    have hHi1 := hSeedSt.2
    apply UInt64.toNat_inj.mp
    change sSeed.stackSp.toNat = s.stackSp.toNat
    have h5Sp : t5.stackSp = s.stackSp := hZSp
    rw [h5Sp] at hLo1 hHi1
    omega
  obtain ⟨_, sLp, hLpCopy, hOk⟩ := step_bind hOk
  obtain ⟨_, sPerc, hPercCopy, hOk⟩ := step_bind hOk
  obtain ⟨_, sB1, hB1, hOk⟩ := step_bind hOk
  cases hB1
  obtain ⟨_, sB2, hB2, hOk⟩ := step_bind hOk
  cases hB2
  obtain ⟨_, sB3, hB3, hOk⟩ := step_bind hOk
  cases hB3
  obtain ⟨_, sB4, hB4, hOk⟩ := step_bind hOk
  cases hB4
  obtain ⟨_, sB5, hB5, hOk⟩ := step_bind hOk
  cases hB5
  obtain ⟨_, sB6, hB6, hOk⟩ := step_bind hOk
  cases hB6
  obtain ⟨_, sB7, hB7, hOk⟩ := step_bind hOk
  cases hB7
  obtain ⟨_, sB8, hB8, hOk⟩ := step_bind hOk
  cases hB8
  obtain ⟨_, sB9, hB9, hOk⟩ := step_bind hOk
  cases hB9
  obtain ⟨_, sB10, hB10, hOk⟩ := step_bind hOk
  cases hB10
  obtain ⟨_, sB11, hB11, hOk⟩ := step_bind hOk
  cases hB11
  obtain ⟨_, sB12, hB12, hOk⟩ := step_bind hOk
  cases hB12
  obtain ⟨_, sB13, hB13, hOk⟩ := step_bind hOk
  cases hB13
  obtain ⟨_, sB14, hB14, hOk⟩ := step_bind hOk
  cases hB14
  let u1 := sPerc.writeU64 (d + AmmOff.baseSpreadBps) baseSp
  let u2 := u1.writeU64 (d + AmmOff.reduceSpreadBps) redSp
  let u3 := u2.writeU64 (d + AmmOff.maxSkewBps) maxSkew
  let u4 := u3.writeU8 (d + AmmOff.paused) paused
  let u5 := u4.writeU8 (d + AmmOff.allowedCount) nMkts8
  let u6 := u5.writeU16 (d + AmmOff.crossBetaBps) crossB
  let u7 := u6.writeU16 (d + AmmOff.toxicFlowMaxBps) toxB
  let u8 := u7.writeU16 (d + AmmOff.basisSurchargeBps) basB
  let u9 := u8.writeU64 (d + AmmOff.impactBps) impactBps
  let u10 := u9.writeU64 (d + AmmOff.confMultBps) confMultBps
  let u11 := u10.writeU64 (d + AmmOff.maxUtilBps) maxUtil
  let u12 := u11.writeU16 (d + AmmOff.quadImpactBps) quadB
  let u13 := u12.writeU16 (d + AmmOff.volMultBps) volB
  let u14 := u13.writeU16 (d + AmmOff.ewmaDecaySlots) decayB
  have hOff : ∀ (o : UInt64), o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hOff80 := hOff AmmOff.lpPfl (by decide)
  have hOff272 := hOff AmmOff.percolatorProg (by decide)
  have hN80 : AmmOff.lpPfl.toNat = 80 := rfl
  have hN272 : AmmOff.percolatorProg.toNat = 272 := rfl
  have h1856 : (1856 : UInt64).toNat = 1856 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hDjLp : spansDisjoint (d + AmmOff.lpPfl) 32 (keyPtr lpPflAcc) 32 := by
    rw [← hLpKey]
    unfold spansDisjoint at hLpDisj ⊢
    omega
  have hDjPerc : spansDisjoint (d + AmmOff.percolatorProg) 32 (keyPtr percProg) 32 := by
    rw [← hPercKey]
    unfold spansDisjoint at hPercDisj ⊢
    omega
  have hLpSp : sLp.stackSp = sSeed.stackSp := by
    rw [(pubkeyCopy_ok_iff _ _ _ _ hDjLp (by omega) (by
      rw [← hLpKey]
      omega)).mp hLpCopy]
    rfl
  have hPercSp : sPerc.stackSp = sLp.stackSp := by
    rw [(pubkeyCopy_ok_iff _ _ _ _ hDjPerc (by omega) (by
      rw [← hPercKey]
      omega)).mp hPercCopy]
    rfl
  have hLoopSp : 144 * (nMkts.toNat - (0 : UInt64).toNat) ≤ u14.stackSp.toNat := by
    have hNM8 : nMkts.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hNMkts
    change 144 * (nMkts.toNat - (0 : UInt64).toNat) ≤ sPerc.stackSp.toNat
    rw [hPercSp, hLpSp, hSeedSp]
    omega
  have ⟨hLoopFr, _⟩ := of_act (initMarketsLoop_Foot (d := d) hNMkts feed0 0) hLoopSp hOk
  have hLoopMem := hLoopFr.1
  have hSpPre : u14.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    change sPerc.stackSp.toNat ≤ STACK_MEM_HI.toNat
    rw [hPercSp, hLpSp, hSeedSp]
    exact hHi
  -- Loop preserves any byte outside stack & outside {dex=112..144, allowed=176..240, slots=384..1856}
  have hLoopPres : ∀ x : Ptr,
      STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < d.toNat + 112 ∨ d.toNat + 144 ≤ x.toNat) →
      (x.toNat < d.toNat + 176 ∨ d.toNat + 240 ≤ x.toNat) →
      (x.toNat < d.toNat + 384 ∨ d.toNat + 1856 ≤ x.toNat) →
      post.mem x = u14.mem x := by
    intro x hSt hDex hAll hSl
    apply hLoopMem x
    intro hBad
    rcases hBad with hLoSt | hDexIn | hAllIn | hSlIn
    · omega
    · have hO := hOff AmmOff.dex (by decide)
      have hN : AmmOff.dex.toNat = 112 := rfl
      have ⟨h1, h2⟩ := rec_imp_inSpanNat (by omega) hDexIn
      omega
    · have hO := hOff AmmOff.allowedMarkets (by decide)
      have hN : AmmOff.allowedMarkets.toNat = 176 := rfl
      have ⟨h1, h2⟩ := rec_imp_inSpanNat (by omega) hAllIn
      omega
    · have hO := hOff AmmOff.slotsBase (by decide)
      have hN : AmmOff.slotsBase.toNat = 384 := rfl
      have ⟨h1, h2⟩ := rec_imp_inSpanNat (by omega) hSlIn
      omega
  -- B1..B14 write ONLY in [d+144, d+176) ∪ [d+240, d+270)
  have hB14Pres : ∀ x : Ptr,
      (x.toNat < d.toNat + 144 ∨ d.toNat + 176 ≤ x.toNat) →
      (x.toNat < d.toNat + 240 ∨ d.toNat + 270 ≤ x.toNat) →
      u14.mem x = sPerc.mem x := fun x h1 h2 => u14_mem_outside hD h1 h2
  -- Seed writes ONLY in [d+336, d+384)
  have hSeedPres : ∀ x : Ptr,
      STACK_MEM_HI.toNat ≤ x.toNat →
      (x.toNat < d.toNat + 336 ∨ d.toNat + 384 ≤ x.toNat) →
      sSeed.mem x = t5.mem x := by
    intro x hSt hOut
    apply hSeedMem x
    intro hBad
    rcases hBad with hLoSt | hIn
    · have h5Sp : t5.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat hZSp
      change x.toNat < t5.stackSp.toNat at hLoSt
      omega
    · have hO := hOff 336 (by decide)
      have h336 : (336 : UInt64).toNat = 336 := rfl
      have ⟨h1, h2⟩ := rec_imp_inSpanNat (by omega) hIn
      omega
  -- t5 writes ONLY in [d, d+8) ∪ [d+304, d+320) ∪ [d+368, d+376)
  have hS5Pres : ∀ x : Ptr,
      (x.toNat < d.toNat ∨ d.toNat + 8 ≤ x.toNat) →
      (x.toNat < d.toNat + 304 ∨ d.toNat + 320 ≤ x.toNat) →
      (x.toNat < d.toNat + 368 ∨ d.toNat + 376 ≤ x.toNat) →
      t5.mem x = sZ.mem x := by
    intro x h1 h2 h3
    have hO0 := hOff AmmOff.magic (by decide)
    have hO4 := hOff AmmOff.status (by decide)
    have hO304 := hOff AmmOff.cooldownSlots (by decide)
    have hO312 := hOff AmmOff.startSlot (by decide)
    have hO368 := hOff AmmOff.lastRewardSlot (by decide)
    have hN0 : AmmOff.magic.toNat = 0 := rfl
    have hN4 : AmmOff.status.toNat = 4 := rfl
    have hN304 : AmmOff.cooldownSlots.toNat = 304 := rfl
    have hN312 : AmmOff.startSlot.toNat = 312 := rfl
    have hN368 : AmmOff.lastRewardSlot.toNat = 368 := rfl
    rw [writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU64_mem_outside (by omega) (by omega),
        writeU32_mem_outside' (by omega) (by omega),
        writeU32_mem_outside' (by omega) (by omega)]
  -- PubkeyCopy framing helpers
  have hPercMemOut : ∀ x : Ptr, (x.toNat < d.toNat + 272 ∨ d.toNat + 304 ≤ x.toNat) →
      sPerc.mem x = sLp.mem x := fun x hx =>
    pubkeyCopy_mem_outside hDjPerc (by omega) (by
      rw [← hPercKey]
      omega) (by omega) hPercCopy
  have hLpMemOut : ∀ x : Ptr, (x.toNat < d.toNat + 80 ∨ d.toNat + 112 ≤ x.toNat) →
      sLp.mem x = sSeed.mem x := fun x hx =>
    pubkeyCopy_mem_outside hDjLp (by omega) (by
      rw [← hLpKey]
      omega) (by omega) hLpCopy
  -- Helper: bytes outside [d, d+1856) and above stack are preserved from s to sSeed
  have hOutsideToSeed : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpanNat d 1856 x →
      sSeed.mem x = s.mem x := by
    intro x hSt hOut
    have hDisj : x.toNat < d.toNat ∨ d.toNat + 1856 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    rw [hSeedPres x hSt (by omega), hS5Pres x (by omega) (by omega) (by omega)]
    have hZOut := hZSpec.2.2 x
    apply hZOut
    intro hIn
    have hD0 : d + 0 = d := by simp
    rw [hD0, hZWords] at hIn
    exact hOut hIn
  have hLpSrcEq : readPubkey sSeed lpKey = readPubkey s lpKey := by
    apply readPubkey_eq_of_memEqRange hLpNW
    intro x hx
    have ⟨hxLo, hxHi⟩ : lpKey.toNat ≤ x.toNat ∧ x.toNat < lpKey.toNat + 32 := hx
    apply hOutsideToSeed x (by omega)
    intro hIn
    unfold inSpanNat at hIn
    unfold spansDisjoint at hLpDisj
    omega
  have hPercSrcEq : readPubkey sLp percKey = readPubkey s percKey := by
    apply readPubkey_eq_of_memEqRange hPercNW
    intro x hx
    have ⟨hxLo, hxHi⟩ : percKey.toNat ≤ x.toNat ∧ x.toNat < percKey.toNat + 32 := hx
    have hOut : ¬ inSpanNat d 1856 x := by
      intro hIn
      unfold inSpanNat at hIn
      unfold spansDisjoint at hPercDisj
      omega
    have hDisj : x.toNat < d.toNat ∨ d.toNat + 1856 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    rw [hLpMemOut x (by omega)]
    exact hOutsideToSeed x (by omega) hOut
  -- Helper for bytes in [d, d+8) or [d+304, d+336) preserved from t5 to post
  have hPreToPost : ∀ x : Ptr,
      ((d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 8) ∨
       (d.toNat + 304 ≤ x.toNat ∧ x.toNat < d.toNat + 336)) →
      post.mem x = t5.mem x := by
    intro x hx
    rw [hLoopPres x (by omega) (by omega) (by omega) (by omega),
        hB14Pres x (by omega) (by omega),
        hPercMemOut x (by omega),
        hLpMemOut x (by omega),
        hSeedPres x (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- magic = MAGIC_MRET
    have hEq : post.readU32 (d + AmmOff.magic) = t1.readU32 (d + AmmOff.magic) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      have hO0 := hOff AmmOff.magic (by decide)
      have hN0 : AmmOff.magic.toNat = 0 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.magic) (k := k) (by omega)
      rw [hPreToPost _ (Or.inl (by omega))]
      have hO4 := hOff AmmOff.status (by decide)
      have hO304 := hOff AmmOff.cooldownSlots (by decide)
      have hO312 := hOff AmmOff.startSlot (by decide)
      have hO368 := hOff AmmOff.lastRewardSlot (by decide)
      have hN4 : AmmOff.status.toNat = 4 := rfl
      have hN304 : AmmOff.cooldownSlots.toNat = 304 := rfl
      have hN312 : AmmOff.startSlot.toNat = 312 := rfl
      have hN368 : AmmOff.lastRewardSlot.toNat = 368 := rfl
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega),
          writeU32_mem_outside' (by omega) (by omega)]
    exact hEq.trans (readU32_writeU32_same sZ (d + AmmOff.magic) MAGIC_MRET)
  · -- status = 0
    have hEq : post.readU32 (d + AmmOff.status) = t2.readU32 (d + AmmOff.status) := by
      apply readU32_eq_of_mem_eq
      intro k hk
      have hO4 := hOff AmmOff.status (by decide)
      have hN4 : AmmOff.status.toNat = 4 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.status) (k := k) (by omega)
      rw [hPreToPost _ (Or.inl (by omega))]
      have hO304 := hOff AmmOff.cooldownSlots (by decide)
      have hO312 := hOff AmmOff.startSlot (by decide)
      have hO368 := hOff AmmOff.lastRewardSlot (by decide)
      have hN304 : AmmOff.cooldownSlots.toNat = 304 := rfl
      have hN312 : AmmOff.startSlot.toNat = 312 := rfl
      have hN368 : AmmOff.lastRewardSlot.toNat = 368 := rfl
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (readU32_writeU32_same t1 (d + AmmOff.status) 0)
  · -- lpPfl
    have hEq : readPubkey post (d + AmmOff.lpPfl) = readPubkey sLp (d + AmmOff.lpPfl) := by
      apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      have ⟨hxLo, hxHi⟩ : (d + AmmOff.lpPfl).toNat ≤ x.toNat ∧ x.toNat < (d + AmmOff.lpPfl).toNat + 32 := hx
      rw [hLoopPres x (by omega) (by omega) (by omega) (by omega),
          hB14Pres x (by omega) (by omega),
          hPercMemOut x (by omega)]
    rw [hEq, pubkeyCopy_read_same hDjLp (by omega) (by
      rw [← hLpKey]
      omega) hLpCopy, ← hLpKey, hLpSrcEq]
  · -- percolatorProg
    have hEq : readPubkey post (d + AmmOff.percolatorProg) =
        readPubkey sPerc (d + AmmOff.percolatorProg) := by
      apply readPubkey_eq_of_memEqRange (by omega)
      intro x hx
      have ⟨hxLo, hxHi⟩ : (d + AmmOff.percolatorProg).toNat ≤ x.toNat ∧
          x.toNat < (d + AmmOff.percolatorProg).toNat + 32 := hx
      rw [hLoopPres x (by omega) (by omega) (by omega) (by omega),
          hB14Pres x (by omega) (by omega)]
    rw [hEq, pubkeyCopy_read_same hDjPerc (by omega) (by
      rw [← hPercKey]
      omega) hPercCopy, ← hPercKey, hPercSrcEq]
  · -- allowedCount
    have hO169 := hOff AmmOff.allowedCount (by decide)
    have hN169 : AmmOff.allowedCount.toNat = 169 := rfl
    change post.mem (d + AmmOff.allowedCount) = nMkts8
    rw [hLoopPres _ (by omega) (by omega) (by omega) (by omega),
        u14_after5_mem hD (by omega) (by omega)]
    simp [u5, SvmState.writeU8]
  · -- baseSpreadBps
    have hEq : post.readU64 (d + AmmOff.baseSpreadBps) = u1.readU64 (d + AmmOff.baseSpreadBps) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hO144 := hOff AmmOff.baseSpreadBps (by decide)
      have hO152 := hOff AmmOff.reduceSpreadBps (by decide)
      have hO160 := hOff AmmOff.maxSkewBps (by decide)
      have hO168 := hOff AmmOff.paused (by decide)
      have hO169 := hOff AmmOff.allowedCount (by decide)
      have hN144 : AmmOff.baseSpreadBps.toNat = 144 := rfl
      have hN152 : AmmOff.reduceSpreadBps.toNat = 152 := rfl
      have hN160 : AmmOff.maxSkewBps.toNat = 160 := rfl
      have hN168 : AmmOff.paused.toNat = 168 := rfl
      have hN169 : AmmOff.allowedCount.toNat = 169 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.baseSpreadBps) (k := k) (by omega)
      have h5ne : d + AmmOff.baseSpreadBps + UInt64.ofNat k ≠ d + AmmOff.allowedCount := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      have h4ne : d + AmmOff.baseSpreadBps + UInt64.ofNat k ≠ d + AmmOff.paused := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      have h3a : (d + AmmOff.maxSkewBps).toNat + 8 ≤ 2 ^ 64 := by omega
      have h3b : (d + AmmOff.baseSpreadBps + UInt64.ofNat k).toNat < (d + AmmOff.maxSkewBps).toNat ∨
          (d + AmmOff.maxSkewBps).toNat + 8 ≤ (d + AmmOff.baseSpreadBps + UInt64.ofNat k).toNat := by omega
      have h2a : (d + AmmOff.reduceSpreadBps).toNat + 8 ≤ 2 ^ 64 := by omega
      have h2b : (d + AmmOff.baseSpreadBps + UInt64.ofNat k).toNat < (d + AmmOff.reduceSpreadBps).toNat ∨
          (d + AmmOff.reduceSpreadBps).toNat + 8 ≤ (d + AmmOff.baseSpreadBps + UInt64.ofNat k).toNat := by omega
      exact (hLoopPres _ (by omega) (by omega) (by omega) (by omega)).trans <|
        (u14_after5_mem hD (by omega) (by omega)).trans <|
        (writeU8_mem_ne' h5ne).trans <|
        (writeU8_mem_ne' h4ne).trans <|
        (writeU64_mem_outside h3a h3b).trans <|
        writeU64_mem_outside h2a h2b
    exact hEq.trans (SvmState.readU64_writeU64_same sPerc (d + AmmOff.baseSpreadBps) baseSp)
  · -- reduceSpreadBps
    have hEq : post.readU64 (d + AmmOff.reduceSpreadBps) = u2.readU64 (d + AmmOff.reduceSpreadBps) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hO152 := hOff AmmOff.reduceSpreadBps (by decide)
      have hO160 := hOff AmmOff.maxSkewBps (by decide)
      have hO168 := hOff AmmOff.paused (by decide)
      have hO169 := hOff AmmOff.allowedCount (by decide)
      have hN152 : AmmOff.reduceSpreadBps.toNat = 152 := rfl
      have hN160 : AmmOff.maxSkewBps.toNat = 160 := rfl
      have hN168 : AmmOff.paused.toNat = 168 := rfl
      have hN169 : AmmOff.allowedCount.toNat = 169 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.reduceSpreadBps) (k := k) (by omega)
      have h5ne : d + AmmOff.reduceSpreadBps + UInt64.ofNat k ≠ d + AmmOff.allowedCount := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      have h4ne : d + AmmOff.reduceSpreadBps + UInt64.ofNat k ≠ d + AmmOff.paused := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      have h3a : (d + AmmOff.maxSkewBps).toNat + 8 ≤ 2 ^ 64 := by omega
      have h3b : (d + AmmOff.reduceSpreadBps + UInt64.ofNat k).toNat < (d + AmmOff.maxSkewBps).toNat ∨
          (d + AmmOff.maxSkewBps).toNat + 8 ≤ (d + AmmOff.reduceSpreadBps + UInt64.ofNat k).toNat := by omega
      exact (hLoopPres _ (by omega) (by omega) (by omega) (by omega)).trans <|
        (u14_after5_mem hD (by omega) (by omega)).trans <|
        (writeU8_mem_ne' h5ne).trans <|
        (writeU8_mem_ne' h4ne).trans <|
        writeU64_mem_outside h3a h3b
    exact hEq.trans (SvmState.readU64_writeU64_same u1 (d + AmmOff.reduceSpreadBps) redSp)
  · -- maxSkewBps
    have hEq : post.readU64 (d + AmmOff.maxSkewBps) = u3.readU64 (d + AmmOff.maxSkewBps) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hO160 := hOff AmmOff.maxSkewBps (by decide)
      have hO168 := hOff AmmOff.paused (by decide)
      have hO169 := hOff AmmOff.allowedCount (by decide)
      have hN160 : AmmOff.maxSkewBps.toNat = 160 := rfl
      have hN168 : AmmOff.paused.toNat = 168 := rfl
      have hN169 : AmmOff.allowedCount.toNat = 169 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.maxSkewBps) (k := k) (by omega)
      have h5ne : d + AmmOff.maxSkewBps + UInt64.ofNat k ≠ d + AmmOff.allowedCount := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      have h4ne : d + AmmOff.maxSkewBps + UInt64.ofNat k ≠ d + AmmOff.paused := fun hE => by
        have := congrArg UInt64.toNat hE
        omega
      exact (hLoopPres _ (by omega) (by omega) (by omega) (by omega)).trans <|
        (u14_after5_mem hD (by omega) (by omega)).trans <|
        (writeU8_mem_ne' h5ne).trans <|
        writeU8_mem_ne' h4ne
    exact hEq.trans (SvmState.readU64_writeU64_same u2 (d + AmmOff.maxSkewBps) maxSkew)
  · -- cooldownSlots
    have hEq : post.readU64 (d + AmmOff.cooldownSlots) = t3.readU64 (d + AmmOff.cooldownSlots) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hO304 := hOff AmmOff.cooldownSlots (by decide)
      have hN304 : AmmOff.cooldownSlots.toNat = 304 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.cooldownSlots) (k := k) (by omega)
      rw [hPreToPost _ (Or.inr (by omega))]
      have hO312 := hOff AmmOff.startSlot (by decide)
      have hO368 := hOff AmmOff.lastRewardSlot (by decide)
      have hN312 : AmmOff.startSlot.toNat = 312 := rfl
      have hN368 : AmmOff.lastRewardSlot.toNat = 368 := rfl
      rw [writeU64_mem_outside (by omega) (by omega),
          writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same t2 (d + AmmOff.cooldownSlots) cooldownSlots)
  · -- startSlot
    have hEq : post.readU64 (d + AmmOff.startSlot) = t4.readU64 (d + AmmOff.startSlot) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hO312 := hOff AmmOff.startSlot (by decide)
      have hN312 : AmmOff.startSlot.toNat = 312 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.startSlot) (k := k) (by omega)
      rw [hPreToPost _ (Or.inr (by omega))]
      have hO368 := hOff AmmOff.lastRewardSlot (by decide)
      have hN368 : AmmOff.lastRewardSlot.toNat = 368 := rfl
      rw [writeU64_mem_outside (by omega) (by omega)]
    exact hEq.trans (SvmState.readU64_writeU64_same t3 (d + AmmOff.startSlot) curSlot)
  · -- exitRequestSlot = 0
    have hZero : ∀ k, k < 8 → post.mem (d + AmmOff.exitRequestSlot + UInt64.ofNat k) = 0 := by
      intro k hk
      have hO320 := hOff AmmOff.exitRequestSlot (by decide)
      have hN320 : AmmOff.exitRequestSlot.toNat = 320 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitRequestSlot) (k := k) (by omega)
      rw [hPreToPost _ (Or.inr (by omega)),
          hS5Pres _ (by omega) (by omega) (by omega)]
      have hD0 : d + 0 = d := by simp
      exact hZSpec.2.1 _ (by
        rw [hD0, hZWords]
        exact ⟨by omega, by omega⟩)
    exact readU64_zero_of_mem_zero hZero
  · -- exitUnlockSlot = 0
    have hZero : ∀ k, k < 8 → post.mem (d + AmmOff.exitUnlockSlot + UInt64.ofNat k) = 0 := by
      intro k hk
      have hO328 := hOff AmmOff.exitUnlockSlot (by decide)
      have hN328 : AmmOff.exitUnlockSlot.toNat = 328 := rfl
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.exitUnlockSlot) (k := k) (by omega)
      rw [hPreToPost _ (Or.inr (by omega)),
          hS5Pres _ (by omega) (by omega) (by omega)]
      have hD0 : d + 0 = d := by simp
      exact hZSpec.2.1 _ (by
        rw [hD0, hZWords]
        exact ⟨by omega, by omega⟩)
    exact readU64_zero_of_mem_zero hZero
  · -- MemStackOr s post (inSpanNat d 1856)
    intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat d 1856 x := fun h => hx (Or.inr h)
    have hDisj : x.toNat < d.toNat ∨ d.toNat + 1856 ≤ x.toNat :=
      Classical.byContradiction fun h => hOut ⟨by omega, by omega⟩
    rw [hLoopPres x (by omega) (by omega) (by omega) (by omega),
        hB14Pres x (by omega) (by omega),
        hPercMemOut x (by omega),
        hLpMemOut x (by omega)]
    exact hOutsideToSeed x (by omega) hOut

theorem initOracleAmm_svm
    {input : Ptr} {s post : SvmState} {n : UInt64} {ctx lpPflAcc percProg feed0 : Ptr}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParseIx : Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s)
    (hNext1 : AccountView.nextCursor ctx s = .ok lpPflAcc s)
    (hNext2 : AccountView.nextCursor lpPflAcc s = .ok percProg s)
    (hNext3 : AccountView.nextCursor percProg s = .ok feed0 s)
    (hOk : handleInitOracleAmm input s = .ok () post)
    (hCtx : ctx.toNat + 88 + 1856 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hLpNW : (keyPtr lpPflAcc).toNat + 32 ≤ 2 ^ 64)
    (hPercNW : (keyPtr percProg).toNat + 32 ≤ 2 ^ 64)
    (hLpDisj : spansDisjoint (dataPtr ctx) 1856 (keyPtr lpPflAcc) 32)
    (hPercDisj : spansDisjoint (dataPtr ctx) 1856 (keyPtr percProg) 32)
    (hLpAbove : STACK_MEM_HI.toNat ≤ (keyPtr lpPflAcc).toNat)
    (hPercAbove : STACK_MEM_HI.toNat ≤ (keyPtr percProg).toNat)
    (hLo : 1200 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    let d := dataPtr ctx
    let nMkts := (s.readU8 (ix.ptr + 2)).toNat
    let baseSp := s.readU64 (ix.ptr + 4)
    let redSp := s.readU64 (ix.ptr + 12)
    let maxSkew := s.readU64 (ix.ptr + 20)
    let maxUtil := s.readU64 (ix.ptr + 44)
    let crossB := (s.readU16 (ix.ptr + 52)).toUInt64
    s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size ∧
    s.readU32 d = 0 ∧
    readPubkey s (keyPtr lpPflAcc) ≠ Pubkey.zero ∧
    s.readU8 (percProg + ABI.accIsExecutableOffset) ≠ 0 ∧
    readPubkey s (keyPtr percProg) ≠ readPubkey s progId ∧
    1 ≤ nMkts ∧ nMkts ≤ MAX_LEGS.toNat ∧ 64 + nMkts * 80 ≤ ix.len.toNat ∧
    1 ≤ baseSp ∧ redSp ≤ baseSp ∧ baseSp ≤ BPS_DEN ∧ crossB ≤ baseSp ∧
    maxSkew ≤ BPS_DEN ∧ maxSkew.toNat + crossB.toNat ≤ baseSp.toNat + redSp.toNat ∧
    1 ≤ maxUtil ∧ maxUtil ≤ 20_000 ∧
    post.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
    post.readU32 (d + AmmOff.status) = 0 ∧
    readPubkey post (d + AmmOff.lpPfl) = readPubkey s (keyPtr lpPflAcc) ∧
    readPubkey post (d + AmmOff.percolatorProg) = readPubkey s (keyPtr percProg) ∧
    post.readU8 (d + AmmOff.allowedCount) = s.readU8 (ix.ptr + 2) ∧
    post.readU64 (d + AmmOff.baseSpreadBps) = baseSp ∧
    post.readU64 (d + AmmOff.reduceSpreadBps) = redSp ∧
    post.readU64 (d + AmmOff.maxSkewBps) = maxSkew ∧
    post.readU64 (d + AmmOff.cooldownSlots) ≤ MAX_AMM_COOLDOWN ∧
    post.readU64 (d + AmmOff.startSlot) = s.slot ∧
    post.readU64 (d + AmmOff.exitRequestSlot) = 0 ∧
    post.readU64 (d + AmmOff.exitUnlockSlot) = 0 ∧
    MemStackOr s post (inSpanNat d 1856) := by
  dsimp only
  let d := dataPtr ctx
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : d.toNat = ctx.toNat + 88 := by
    change (ctx + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [h88]
      omega), h88]
  have hD88' : (dataPtr ctx).toNat = ctx.toNat + 88 := hD88
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold handleInitOracleAmm at hOk
  obtain ⟨⟨n', ctx', ix', progId'⟩, s0, hP, hOk⟩ := step_bind hOk
  cases hParseIx.symm.trans hP
  obtain ⟨_, sR1, hR1, hOk⟩ := step_bind hOk
  have hSR1 := ReadOnly.require _ _ hR1
  rw [hSR1] at hR1 hOk
  obtain ⟨lp', sN1, hN1, hOk⟩ := step_bind hOk
  cases hNext1.symm.trans hN1
  obtain ⟨perc', sN2, hN2, hOk⟩ := step_bind hOk
  cases hNext2.symm.trans hN2
  obtain ⟨f0', sN3, hN3, hOk⟩ := step_bind hOk
  cases hNext3.symm.trans hN3
  -- Peel remaining pure/read-only checks up to `getClockSlot`
  obtain ⟨_, s1, h1, hOk⟩ := step_bind hOk
  cases h1
  obtain ⟨_, s2, h2, hOk⟩ := step_bind hOk
  cases h2
  obtain ⟨_, s3, h3, hOk⟩ := step_bind hOk
  cases h3
  obtain ⟨_, sR2, hR2, hOk⟩ := step_bind hOk
  have hS_hR2 := ReadOnly.require _ _ hR2
  rw [hS_hR2] at hR2 hOk
  obtain ⟨vSig, s4, h4, hOk⟩ := step_bind hOk
  cases h4
  obtain ⟨_, sR3, hR3, hOk⟩ := step_bind hOk
  have hS_hR3 := ReadOnly.require _ _ hR3
  rw [hS_hR3] at hR3 hOk
  have hSig : s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 := by
    unfold SolanaM.require at hR3
    split at hR3
    · rename_i hb
      intro hc
      rw [hc] at hb
      exact absurd hb (by decide)
    · cases hR3
  obtain ⟨vWr, s5, h5, hOk⟩ := step_bind hOk
  cases h5
  obtain ⟨_, sR4, hR4, hOk⟩ := step_bind hOk
  have hS_hR4 := ReadOnly.require _ _ hR4
  rw [hS_hR4] at hR4 hOk
  have hWr : s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 := by
    unfold SolanaM.require at hR4
    split at hR4
    · rename_i hb
      intro hc
      rw [hc] at hb
      exact absurd hb (by decide)
    · cases hR4
  obtain ⟨bOwn, s6, h6, hOk⟩ := step_bind hOk
  have hS_h6 := ReadOnly.pubkeyEq' _ _ h6
  rw [hS_h6] at h6 hOk
  obtain ⟨_, sR5, hR5, hOk⟩ := step_bind hOk
  have hS_hR5 := ReadOnly.require _ _ hR5
  rw [hS_hR5] at hR5 hOk
  have hOwn : readPubkey s (ownerPtr ctx) = readPubkey s progId := by
    unfold SolanaM.require at hR5
    split at hR5
    · rename_i hb
      subst hb
      exact decide_eq_true_iff.mp ((pubkeyEq_ok_iff _ _ true s s).mp h6).1.symm
    · cases hR5
  obtain ⟨vLen, s7, h7, hOk⟩ := step_bind hOk
  cases h7
  obtain ⟨_, sR6, hR6, hOk⟩ := step_bind hOk
  have hS_hR6 := ReadOnly.require _ _ hR6
  rw [hS_hR6] at hR6 hOk
  have hLen : s.readU64 (ctx + ABI.accDataLenOffset) = AmmOff.size := by
    unfold SolanaM.require at hR6
    split at hR6
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hR6
  obtain ⟨vMag, s8, h8, hOk⟩ := step_bind hOk
  cases h8
  obtain ⟨_, sR7, hR7, hOk⟩ := step_bind hOk
  have hS_hR7 := ReadOnly.require _ _ hR7
  rw [hS_hR7] at hR7 hOk
  have hMag0 : s.readU32 d = 0 := by
    unfold SolanaM.require at hR7
    split at hR7
    · rename_i hb
      simpa [d] using beq_iff_eq.mp hb
    · cases hR7
  obtain ⟨bZ, s9, h9, hOk⟩ := step_bind hOk
  obtain ⟨hS9, hNotZeroSpec⟩ := ammPubkeyIsZero_spec h9
  rw [hS9] at h9 hOk
  obtain ⟨_, sR8, hR8, hOk⟩ := step_bind hOk
  have hS_hR8 := ReadOnly.require _ _ hR8
  rw [hS_hR8] at hR8 hOk
  have hLpNonZero : readPubkey s (keyPtr lpPflAcc) ≠ Pubkey.zero := by
    unfold SolanaM.require at hR8
    split at hR8
    · rename_i hb
      have hbF : bZ = false := by
        cases bZ
        · rfl
        · cases hb
      exact hNotZeroSpec hbF
    · cases hR8
  obtain ⟨vEx, s10, h10, hOk⟩ := step_bind hOk
  cases h10
  obtain ⟨_, sR9, hR9, hOk⟩ := step_bind hOk
  have hS_hR9 := ReadOnly.require _ _ hR9
  rw [hS_hR9] at hR9 hOk
  have hExec : s.readU8 (percProg + ABI.accIsExecutableOffset) ≠ 0 := by
    unfold SolanaM.require at hR9
    split at hR9
    · rename_i hb
      intro hc
      rw [hc] at hb
      exact absurd hb (by decide)
    · cases hR9
  obtain ⟨bPe, s11, h11, hOk⟩ := step_bind hOk
  have hS_h11 := ReadOnly.pubkeyEq' _ _ h11
  rw [hS_h11] at h11 hOk
  obtain ⟨_, sR10, hR10, hOk⟩ := step_bind hOk
  have hS_hR10 := ReadOnly.require _ _ hR10
  rw [hS_hR10] at hR10 hOk
  have hPercNe : readPubkey s (keyPtr percProg) ≠ readPubkey s progId := by
    unfold SolanaM.require at hR10
    split at hR10
    · rename_i hb
      have hbF : bPe = false := by
        cases bPe
        · rfl
        · cases hb
      subst hbF
      have hDec := ((pubkeyEq_ok_iff _ _ false s s).mp h11).1.symm
      exact decide_eq_false_iff_not.mp hDec
    · cases hR10
  obtain ⟨paused, s12, h12, hOk⟩ := step_bind hOk
  cases h12
  obtain ⟨nMkts8, s13, h13, hOk⟩ := step_bind hOk
  cases h13
  obtain ⟨_, sR11, hR11, hOk⟩ := step_bind hOk
  have hS_hR11 := ReadOnly.require _ _ hR11
  rw [hS_hR11] at hR11 hOk
  have ⟨hNMGe1, hNMLe8⟩ : 1 ≤ (s.readU8 (ix.ptr + 2)).toNat ∧
      (s.readU8 (ix.ptr + 2)).toNat ≤ MAX_LEGS.toNat := by
    unfold SolanaM.require at hR11
    split at hR11
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have h1 := UInt64.le_iff_toNat_le.mp hb.1.2
      have h2 := UInt64.le_iff_toNat_le.mp hb.2
      have hOne : (1 : UInt64).toNat = 1 := rfl
      have hU := UInt8.toNat_toUInt64 (s.readU8 (ix.ptr + 2))
      exact ⟨by omega, by omega⟩
    · cases hR11
  obtain ⟨_, sR12, hR12, hOk⟩ := step_bind hOk
  have hS_hR12 := ReadOnly.require _ _ hR12
  rw [hS_hR12] at hR12 hOk
  have hIxLen : 64 + (s.readU8 (ix.ptr + 2)).toNat * 80 ≤ ix.len.toNat := by
    unfold SolanaM.require at hR12
    split at hR12
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hL := UInt64.le_iff_toNat_le.mp hb.2
      have hU := UInt8.toNat_toUInt64 (s.readU8 (ix.ptr + 2))
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have hMul : ((s.readU8 (ix.ptr + 2)).toUInt64 * 80).toNat = (s.readU8 (ix.ptr + 2)).toNat * 80 := by
        rw [UInt64.toNat_mul, hU]
        have h80 : (80 : UInt64).toNat = 80 := rfl
        rw [h80, Nat.mod_eq_of_lt (by omega)]
      have hAdd : (64 + (s.readU8 (ix.ptr + 2)).toUInt64 * 80).toNat =
          64 + (s.readU8 (ix.ptr + 2)).toNat * 80 := by
        have h64 : (64 : UInt64).toNat = 64 := rfl
        rw [u64_add_toNat_noWrap (by
          rw [h64, hMul]
          omega), h64, hMul]
      omega
    · cases hR12
  obtain ⟨baseSp, s14, h14, hOk⟩ := step_bind hOk
  cases h14
  obtain ⟨redSp, s15, h15, hOk⟩ := step_bind hOk
  cases h15
  obtain ⟨maxSkew, s16, h16, hOk⟩ := step_bind hOk
  cases h16
  obtain ⟨impactBps, s17, h17, hOk⟩ := step_bind hOk
  cases h17
  obtain ⟨confMultBps, s18, h18, hOk⟩ := step_bind hOk
  cases h18
  obtain ⟨maxUtil, s19, h19, hOk⟩ := step_bind hOk
  cases h19
  obtain ⟨crossB, s20, h20, hOk⟩ := step_bind hOk
  cases h20
  obtain ⟨toxB, s21, h21, hOk⟩ := step_bind hOk
  cases h21
  obtain ⟨basB, s22, h22, hOk⟩ := step_bind hOk
  cases h22
  obtain ⟨quadB, s23, h23, hOk⟩ := step_bind hOk
  cases h23
  obtain ⟨volB, s24, h24, hOk⟩ := step_bind hOk
  cases h24
  obtain ⟨decayB, s25, h25, hOk⟩ := step_bind hOk
  cases h25
  obtain ⟨_, sR13, hR13, hOk⟩ := step_bind hOk
  have hS_hR13 := ReadOnly.require _ _ hR13
  rw [hS_hR13] at hR13 hOk
  have ⟨hBase1, hRedLe, hBaseDen, hCrossLe, hSkewDen, hEvPlus, hUtil1, hUtilMax⟩ :
      1 ≤ s.readU64 (ix.ptr + 4) ∧ s.readU64 (ix.ptr + 12) ≤ s.readU64 (ix.ptr + 4) ∧
      s.readU64 (ix.ptr + 4) ≤ BPS_DEN ∧
      (s.readU16 (ix.ptr + 52)).toUInt64 ≤ s.readU64 (ix.ptr + 4) ∧
      s.readU64 (ix.ptr + 20) ≤ BPS_DEN ∧
      (s.readU64 (ix.ptr + 20)).toNat + (s.readU16 (ix.ptr + 52)).toUInt64.toNat ≤
        (s.readU64 (ix.ptr + 4)).toNat + (s.readU64 (ix.ptr + 12)).toNat ∧
      1 ≤ s.readU64 (ix.ptr + 44) ∧ s.readU64 (ix.ptr + 44) ≤ 20_000 := by
    unfold SolanaM.require at hR13
    split at hR13
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hB1 : 1 ≤ s.readU64 (ix.ptr + 4) := hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      have hRL : s.readU64 (ix.ptr + 12) ≤ s.readU64 (ix.ptr + 4) := hb.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hBD : s.readU64 (ix.ptr + 4) ≤ BPS_DEN := hb.1.1.1.1.1.1.1.1.1.1.1.1.2
      have hCL : (s.readU16 (ix.ptr + 52)).toUInt64 ≤ s.readU64 (ix.ptr + 4) :=
        hb.1.1.1.1.1.1.1.1.1.1.1.2
      have hSD : s.readU64 (ix.ptr + 20) ≤ BPS_DEN := hb.1.1.1.1.1.1.1.1.1.1.2
      have hEV : s.readU64 (ix.ptr + 20) + (s.readU16 (ix.ptr + 52)).toUInt64 ≤
          s.readU64 (ix.ptr + 4) + s.readU64 (ix.ptr + 12) := hb.1.1.1.1.1.1.1.1.1.2
      have hU1 : 1 ≤ s.readU64 (ix.ptr + 44) := hb.1.2
      have hU2 : s.readU64 (ix.ptr + 44) ≤ 20_000 := hb.2
      have hDenN : BPS_DEN.toNat = 10_000 := rfl
      have hB_le : (s.readU64 (ix.ptr + 4)).toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp hBD
      have hR_le : (s.readU64 (ix.ptr + 12)).toNat ≤ 10_000 :=
        Nat.le_trans (UInt64.le_iff_toNat_le.mp hRL) hB_le
      have hS_le : (s.readU64 (ix.ptr + 20)).toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp hSD
      have hC_le : (s.readU16 (ix.ptr + 52)).toUInt64.toNat ≤ 10_000 :=
        Nat.le_trans (UInt64.le_iff_toNat_le.mp hCL) hB_le
      have hEvN := UInt64.le_iff_toNat_le.mp hEV
      rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hEvN
      exact ⟨hB1, hRL, hBD, hCL, hSD, hEvN, hU1, hU2⟩
    · cases hR13
  obtain ⟨cd, sCd, hCd, hOk⟩ := step_bind hOk
  have hSCd : sCd = s := by
    unfold ammOptIxU64 at hCd
    split at hCd
    · cases hCd
      rfl
    · cases hCd
      rfl
  rw [hSCd] at hOk
  obtain ⟨_, sR14, hR14, hOk⟩ := step_bind hOk
  have hS_hR14 := ReadOnly.require _ _ hR14
  rw [hS_hR14] at hR14 hOk
  have hCdLe : cd ≤ MAX_AMM_COOLDOWN := by
    unfold SolanaM.require at hR14
    split at hR14
    · rename_i hb
      exact decide_eq_true_iff.mp hb
    · cases hR14
  obtain ⟨curSlot, sClk, hClk, hOk⟩ := step_bind hOk
  have hClkRes := getClockSlot_ok_spec _ s sClk (by omega) hSpNe hClk
  have hCurSlot : curSlot = s.slot := hClkRes.1
  subst hCurSlot
  have hClkSp : sClk.stackSp = s.stackSp - 40 := hClkRes.2.1
  have hClkMem := hClkRes.2.2
  have hClkAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sClk.mem x = s.mem x := by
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
  have hClkSpNat : sClk.stackSp.toNat = s.stackSp.toNat - 40 := by
    rw [hClkSp]
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [h40]
      omega)), h40]
  have hNM8 : (s.readU8 (ix.ptr + 2)).toUInt64 ≤ 8 := by
    apply UInt64.le_iff_toNat_le.mpr
    have hU := UInt8.toNat_toUInt64 (s.readU8 (ix.ptr + 2))
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have h8' : (8 : UInt64).toNat = 8 := rfl
    omega
  obtain ⟨hPMag, hPStat, hPLp, hPPerc, hPAllow, hPBase, hPRed, hPSkew, hPCd, hPStart,
          hPExReq, hPExUnl, hPFrame⟩ :=
    initOracleAmm_tail_svm rfl rfl hNM8 (by omega) (by omega) hLpNW hPercNW hLpDisj hPercDisj
      hLpAbove hPercAbove (by omega) (by omega) hOk
  have hLpClk : readPubkey sClk (keyPtr lpPflAcc) = readPubkey s (keyPtr lpPflAcc) := by
    apply readPubkey_eq_of_memEqRange hLpNW
    intro x hx
    have ⟨hxLo, _⟩ : (keyPtr lpPflAcc).toNat ≤ x.toNat ∧ x.toNat < (keyPtr lpPflAcc).toNat + 32 := hx
    exact hClkAbove x (by omega)
  have hPercClk : readPubkey sClk (keyPtr percProg) = readPubkey s (keyPtr percProg) := by
    apply readPubkey_eq_of_memEqRange hPercNW
    intro x hx
    have ⟨hxLo, _⟩ : (keyPtr percProg).toNat ≤ x.toNat ∧ x.toNat < (keyPtr percProg).toNat + 32 := hx
    exact hClkAbove x (by omega)
  rw [hLpClk] at hPLp
  rw [hPercClk] at hPPerc
  refine ⟨hSig, hWr, hOwn, hLen, hMag0, hLpNonZero, hExec, hPercNe,
    hNMGe1, hNMLe8, hIxLen, hBase1, hRedLe, hBaseDen, hCrossLe, hSkewDen, hEvPlus, hUtil1, hUtilMax,
    hPMag, hPStat, hPLp, hPPerc, hPAllow, hPBase, hPRed, hPSkew,
    hPCd.symm ▸ hCdLe, hPStart, hPExReq, hPExUnl, ?_⟩
  intro x hx
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
  exact (hPFrame x hx).trans (hClkAbove x (by omega))

/-! ### 3. `quoteOracleAmm_svm` (Op 2) -/

end Percolator.Matchers.Proofs
